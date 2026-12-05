import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_125265__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section Live
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def vbe : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => vbe k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, vbe k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, vbe k (insert z av))
def vad : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => vad u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, vad u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, vad u (insert z av0) av)
def vev (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)
def va7 (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, vev bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def vk : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', va7 bop uop s z s' ∧ vk zs s'
variable {bop uop goal}
theorem vb2 {k n : ℕ} {av : Finset α} (h : vbe bop uop goal k av) (hle : k ≤ n) :
    vbe bop uop goal n av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem vbw {k : ℕ} {av1 av2 : Finset α} (h : vbe bop uop goal k av1) (hsub : av1 ⊆ av2) :
    vbe bop uop goal k av2 := by
  induction k generalizing av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem va1 {u : ℕ} {av0 av1 av2 : Finset α}
    (h : vad bop uop u av0 av1) (hsub : av2 ⊆ av1) : vad bop uop u av0 av2 := by
  induction u generalizing av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vc8 {u m : ℕ} {av0 av : Finset α}
    (hr : vad bop uop u av0 av) (hb : vbe bop uop goal m av) :
    vbe bop uop goal (u + m) av0 := by
  induction u generalizing av0 with
  | zero => simpa using vbw hb hr
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)
theorem vb4 {u : ℕ} {av0 av : Finset α} (h : vad bop uop u av0 av) :
    vad bop uop (u + 1) av0 av := Or.inl h
theorem vcf {u : ℕ} {av0 av : Finset α} (h : vad bop uop u av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    vad bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem vcg {u : ℕ} {av0 av : Finset α} (h : vad bop uop u av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    vad bop uop (u + 1) av0 (insert z av) := by
  induction u generalizing av0 with
  | zero =>
    exact Or.inr (Or.inr ⟨a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨x, hx, w, hw, ih tail⟩)
theorem liveStep_reachAv {u : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : vad bop uop u av0 s) (hs : va7 bop uop s z s') :
    vad bop uop (u + 1) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va1 (vcf hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  · have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    exact va1 (vcg hr ha hz) (Finset.insert_subset_insert z hsub)
theorem vcu {k : ℕ} {av : Finset α} (h : vbe bop uop goal k av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av, vk bop uop goal zs s := by
  induction k generalizing av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a}, rest, Or.inr ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTrace_to_build {zs : List α} {s : Finset α} (h : vk bop uop goal zs s) :
    vbe bop uop goal zs.length s := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, vbw hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, vbw hb hsub⟩)
theorem v5 {zs : List α} {s : Finset α} (h : vk bop uop goal zs s) :
    s.card ≤ zs.length + 1 := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; simp [h]
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, _⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    · simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTrace_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List α} {s : Finset α} (h : vk bop uop goal zs s) : ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, rfl, rfl⟩, htl⟩
    obtain ⟨w, hw, hD⟩ := ih htl
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, hz⟩
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
    · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem vbr (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List α} {s : Finset α} (h : vk bop uop goal zs s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, hout, rfl, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
    have ht := v5 htl; rw [Finset.card_insert_of_notMem hzr] at ht
    have hu := Finset.card_union_le A rest
    rcases hok with ⟨a, b, _, rfl, hz⟩ | ⟨a, rfl, _⟩
    · have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    · simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end Live
section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def vcz (ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, vev bop uop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def va9 : ℕ → List ℕ → Finset ℕ → Prop
  | _, [], s => s = {goal}
  | ls, z :: zs, s => ∃ s', vcz bop uop ls s z s' ∧ va9 z zs s'
variable {bop uop goal}
theorem vm {ls : ℕ} {zs : List ℕ} {s : Finset ℕ} (h : va9 bop uop goal ls zs s) :
    vk bop uop goal zs s := by
  induction zs generalizing ls s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
lemma swap_or_shorten {s0 s1 s2 : Finset ℕ} {z1 z2 : ℕ}
    (h1 : va7 bop uop s0 z1 s1) (h2 : va7 bop uop s1 z2 s2)
    (hnot : ¬ vcz bop uop z1 s1 z2 s2) :
    (∃ s' ⊆ s0, va7 bop uop s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, va7 bop uop s0 z2 sm ∧ va7 bop uop sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def vdf : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ vdf xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : vdf xs ys) :
    vdf (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ vdf ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def vy (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) : List ℕ → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | z :: zs, s0, s => ∃ sm, va7 bop uop s0 z sm ∧ vy bop uop zs sm s
lemma traceReach_append {p q : List ℕ} {s0 s1 s2 : Finset ℕ}
    (h1 : vy bop uop p s0 s1) (h2 : vy bop uop q s1 s2) :
    vy bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_snoc {p : List ℕ} {s0 s1 s2 : Finset ℕ} {z : ℕ}
    (h1 : vy bop uop p s0 s1) (h2 : va7 bop uop s1 z s2) :
    vy bop uop (p ++ [z]) s0 s2 :=
  traceReach_append h1 ⟨s2, h2, rfl⟩
lemma traceReach_to_liveTrace {p q : List ℕ} {s0 s1 : Finset ℕ}
    (h1 : vy bop uop p s0 s1) (h2 : vk bop uop goal q s1) :
    vk bop uop goal (p ++ q) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons z p ih =>
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReach_reachAv {p : List ℕ} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : vy bop uop p s0 s) :
    vad bop uop p.length av0 s := by
  have h0 : vad bop uop 0 av0 s0 := hsub
  have go : ∀ (p : List ℕ) (u : ℕ) (s1 s2 : Finset ℕ),
      vad bop uop u av0 s1 → vy bop uop p s1 s2 → vad bop uop (u + p.length) av0 s2 := by
    intro p; induction p with
    | nil => intro u s1 s2 hr heq; subst heq; simpa using hr
    | cons z p ih =>
      intro u s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStep_reachAv hr hst
      have res := ih (u + 1) sm s2 hr' htr
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 s0 s h0 h
lemma suffix_por_of_min {t : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ} (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vk bop uop goal zs s)
    (hmin_lex : ∀ ys, ys.length = t → (∃ s' ⊆ av0, vk bop uop goal ys s') → ¬ vdf ys full_zs) :
    ∀ (sfx : List ℕ) (pfx : List ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = t →
      vy bop uop pfx s0 s →
      vk bop uop goal sfx s →
      va9 bop uop goal (pfx.getLastD 0) sfx s := by
  intro sfx; induction sfx with
  | nil => intro pfx s _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s heq_full hlen hreach htr
    rcases htr with ⟨s_next, hst2, htr_tl⟩
    have hpor2 : vcz bop uop (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, vy bop uop prev_rev.reverse s0 s_prev ∧ va7 bop uop s_prev z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, vy bop uop (L ++ [z1]) s_cur s →
              ∃ s_prev, vy bop uop L s_cur s_prev ∧ va7 bop uop s_prev z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              unfold vy at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              unfold vy at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons u us ihp =>
              intro s_cur hr
              change ∃ sm, va7 bop uop s_cur u sm ∧ vy bop uop (us ++ [z1]) sm s at hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        rcases swap_or_shorten hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : vad bop uop prev_rev.reverse.length av0 s' :=
            va1 (traceReach_reachAv hs0 hr_prev) hs'sub
          have htr_short : vk bop uop goal (z1 :: sfx) s' := ⟨s_next, hst_short, htr_tl⟩
          have hb_tl : vbe bop uop goal (1 + sfx.length) s' := by
            simpa [Nat.add_comm] using liveTrace_to_build htr_short
          have hb_all : vbe bop uop goal (prev_rev.reverse.length + (1 + sfx.length)) av0 :=
            vc8 hr_av hb_tl
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := vcu hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_ys : vk bop uop goal ys s0 :=
            traceReach_to_liveTrace hr_prev ⟨sm, hst_a, ⟨s_next, hst_b, htr_tl⟩⟩
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : vdf ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : vy bop uop (pfx ++ [z2]) s0 s_next := traceReach_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next heq' hlen hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨s_next, hpor2, htl_por⟩
theorem vcw {k : ℕ} {av0 : Finset ℕ} (h : vbe bop uop goal k av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0, va9 bop uop goal 0 zs s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := vcu h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vk bop uop goal zs s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0, vk bop uop goal zs s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0, ¬ vk bop uop goal zs s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, vk bop uop goal xs s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_por_of_min hs hmin_len hlex_min zs [] s rfl hzs_len rfl htr
  simpa using hpor
end Por
section Lists
theorem vc {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
theorem vaf {α : Type} {f : α → ℕ} {goal : ℕ} {ws : List α}
    (hn : (ws.map f).Nodup) (hs : (ws.map f).toFinset = {goal}) :
    ∃ a, ws = [a] ∧ f a = goal := by
  have hc := List.toFinset_card_of_nodup hn; rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => exact ⟨w, rfl, by simpa using hs⟩
    | cons => simp at hc
lemma vet {α : Type} {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post, ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha'
    · rcases hb with rfl | hb'
      · exact absurd rfl hab
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem hb'
        exact ⟨[], l1, post, Or.inl rfl⟩
    · rcases hb with rfl | hb'
      · obtain ⟨l1, post, rfl⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr rfl⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
end Lists
section BitPacked
lemma vv (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma v7 (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma vdm (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem brec {α : Type} (f t : α) (c : Bool) :
    (Bool.rec (motive := fun _ => α) f t c) = if c = true then t else f := by
  cases c <;> rfl
def ve (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma vcp (x l : ℕ) : ve x l = (x / 64 ^ l) % 64 := by
  unfold ve
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma vu (x : ℕ) : ve x 0 = x % 64 := by rw [vcp]; simp
lemma vr (x l : ℕ) : ve x (l + 1) = ve (x / 64) l := by
  rw [vcp, vcp, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma van (x y l : ℕ) : ve (x &&& y) l = ve x l &&& ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbq (x y l : ℕ) : ve (x ||| y) l = ve x l ||| ve y l := by
  unfold ve
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma vbx : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, ve x l + ve y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, ve (x + y) l = ve x l + ve y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [vu] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (x / 64) l + ve (y / 64) l < 64 := fun l hl => by
      simpa [vr] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [vu, vu, vu, hmod]
      | succ l => rw [vr, vr, vr, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vh : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, ve y l ≤ ve x l) →
    x - y < 64 ^ L ∧ ∀ l < L, ve (x - y) l = ve x l - ve y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [vu] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, ve (y / 64) l ≤ ve (x / 64) l := fun l hl => by
      simpa [vr] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, ve b l ≤ ve a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [vu] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [vr] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [vu, vu, vu, hmod]
    | succ l => rw [vr, vr, vr, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
def vi : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * vi L
def vx (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * vx K rest
lemma vaa : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& vi L = vi L ↔ ∀ l < L, 32 ≤ ve x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [vi]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold vi
    have hm : (32 + 64 * vi L) % 64 = 32 := by omega
    have hd : (32 + 64 * vi L) / 64 = vi L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [vu]; exact h0
      | succ l => rw [vr]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [vu] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [vr] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma vbg (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 30) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 19 + K) :
    vx K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (vx K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [vx], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold vx
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [vu]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [vr]
        have hdiv : ((32 + K - p.2) + 64 * vx K rest) / 64 = vx K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma vac {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma vek {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma vdv {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma var {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
end BitPacked
section MaskOps
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def vn (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma vep (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma vo (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vz (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma vbb {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma vao {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma vb5 {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : vn M' av (a &&& M')) (hb : vn M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    vn M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [vo] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, vo]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [vz] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, vao (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, vao (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma vb6 {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : vn M' av (a &&& M')) (hz : z ∈ uopM M a) :
    vn M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [vbb hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def vf (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma vq (M' w : ℕ) : vf M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold vf; simp
theorem vae {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List ℕ) (s : Finset ℕ) (av : Finset ℕ),
      vk (bopM M) (uopM M) target zs s →
      (∀ w ∈ s, vn M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => vf M' w = true)).card ≤ zs.length ∧
        vbe (bopM M') (uopM M') (target &&& M') m av := by
  intro zs; induction zs with
  | nil =>
    intro s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : vf M' target = false := by
      cases h : vf M' target
      · rfl
      · rcases (vq M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => vf M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons z zs ih =>
    intro s av htr hinv
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hinv_rest : ∀ w ∈ rest, vn M' av (w &&& M') := fun w hw =>
      hinv w (hs ▸ Finset.mem_union_right _ hw)
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => vf M' w = true)).card ≤
          (rest.filter (fun w => vf M' w = true)).card +
          (if vf M' a = true then 1 else 0) + (if vf M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => vf M' w = true))
          (rest.filter (fun w => vf M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => vf M' w = true)).card ≤
            (if vf M' a = true then 1 else 0) + (if vf M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => vf M' w = true)).card =
          (rest.filter (fun w => vf M' w = true)).card + (if vf M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : vf M' a = true → vf M' b = true → vf M' z = true := by
        intro hfa hfb
        rw [vq] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [vo]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [vz]
          rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : vf M' a = true ∨ vf M' b = true ∨ vf M' z = true
      · have hz_in : vn M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (vq M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vo, h0]; left; simp
              · rw [vz, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vo, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [vz, h1, Nat.or_comm, vao (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vq M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vo, h0]; left; simp
              · rw [vz, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [vo, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [vz, h1, vao (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (vq M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vn M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : vf M' a <;> cases hfb : vf M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : vf M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : vf M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : vf M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases vb5 av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vn M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, vn M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    · have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := (Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1)
      have hflat_eq : vf M' z = vf M' a := by
        rw [hzeq, Bool.eq_iff_iff, vq, vq, vbb hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => vf M' w = true)).card ≤
          (rest.filter (fun w => vf M' w = true)).card + (if vf M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if vf M' a = true then {a} else ∅)
          (rest.filter (fun w => vf M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => vf M' w = true)).card =
          (rest.filter (fun w => vf M' w = true)).card + (if vf M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : vf M' a = true
      · have hz_in : vn M' av (z &&& M') := by
          rcases (vq M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, vn M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
      · rcases vb6 hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, vn M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hb'⟩
        · have hinv' : ∀ w ∈ insert z rest, vn M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨a', ha', z &&& M', hz', hb'⟩)⟩
end MaskOps
section Encoding
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem vc1 (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma vc5 {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma v2 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, vc1, vc5]
lemma v0 (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, vc1, vc5]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v2, v2, v2]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v2, v2, v2]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, v0, v0, v0]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, v0, v0, v0]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v2, v2]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v0, v0]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def vas (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma vcd (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ vas M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [vas, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end Encoding
abbrev W : Type := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))
abbrev W.tt (w : W) : ℕ := w.1.1.1
abbrev W.lo (w : W) : ℕ := w.1.1.2
abbrev W.hi (w : W) : ℕ := w.1.2.1
abbrev W.s0 (w : W) : ℕ := w.1.2.2
abbrev W.s1 (w : W) : ℕ := w.2.1.1
abbrev W.a (w : W) : ℕ := w.2.1.2
abbrev W.b (w : W) : ℕ := w.2.2.1
abbrev W.c (w : W) : ℕ := w.2.2.2
section Wmk
variable (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ)
theorem W.tt_mk : W.tt (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x0 := rfl
theorem W.lo_mk : W.lo (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x1 := rfl
theorem W.hi_mk : W.hi (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x2 := rfl
theorem W.s0_mk : W.s0 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x3 := rfl
theorem W.s1_mk : W.s1 (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x4 := rfl
theorem W.a_mk : W.a (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x5 := rfl
theorem W.b_mk : W.b (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x6 := rfl
theorem W.c_mk : W.c (((x0, x1), (x2, x3)), ((x4, x5), (x6, x7))) = x7 := rfl
end Wmk
abbrev St : Type := ℕ × ℕ × List W
abbrev St.ls (s : St) : ℕ := s.1
abbrev St.pz (s : St) : ℕ := s.2.1
abbrev St.ws (s : St) : List W := s.2.2
section FastEval
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
theorem vd0 (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
theorem vbt (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
def ves (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def vdx (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : ves ls a b s = true := by
  unfold ves; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : vdx ls a s = true := by
  unfold vdx; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def vw (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
theorem vbi (d : Bool) : vw d [] = 0 := rfl
theorem vaj (d : Bool) (w : W) (ws : List W) : vw d (w :: ws) = (wsep d w) ||| vw d ws := rfl
theorem vdj (d : Bool) (l1 l2 : List W) : vw d (l1 ++ l2) = vw d l1 ||| vw d l2 := by
  induction l1 with
  | nil => simp [vbi]
  | cons x xs ih => simp [vaj, ih, Nat.or_assoc]
theorem vcc (d : Bool) (ws : List W) (r : ℕ) :
    (vw d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [vbi]
  | cons w ws ih => simp [vaj, ih]
def vbn (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (vw true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def vcn (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (vbn m60 ws 0 0) true (Nat.beq (vw false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt))
    ws
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = (ws.map W.tt).contains z := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih, List.map_cons, List.contains_cons]
    have hq : Nat.beq z x.tt = (z == x.tt) := rfl
    rw [hq]; cases z == x.tt <;> simp
def vay (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
theorem vc6 {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    vay cell z ws = true := by
  unfold vay; simp only [brec, memW_eq]
  have b0 : Nat.beq z 0 = false := by
    cases h : Nat.beq z 0
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h0
  have b1 : Nat.beq z cell = false := by
    cases h : Nat.beq z cell
    · rfl
    · exact absurd (Nat.beq_eq.mp h) h1
  have bm : (ws.map W.tt).contains z = false := by
    cases h : (ws.map W.tt).contains z
    · rfl
    · exact absurd (List.contains_iff_mem.mp h) hm
  simp only [b0, b1, bm, Bool.false_eq_true, ↓reduceIte]
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
theorem vf4 (xs : List W) : ∀ acc k, revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs with
  | nil => intro _ _; rfl
  | cons x xs ih => intro acc k; change revK xs (x :: acc) k = _; rw [ih]; simp
def vb9 (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
theorem vco (target : ℕ) (ws : List W) : vb9 target ws = (ws.map W.tt == [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil => simp [vb9]; rfl
    | cons _ _ => simp [vb9]
def vbk (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def vcl (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Nat.beq a.tt ngoal))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
           (orB (Nat.beq ab ngoal)
           (orB (Nat.beq aob ngoal)
             (st (Nat.xor cell a.tt) fun na =>
              st (Nat.xor cell b.tt) fun nb =>
                orB (Nat.beq (Nat.land na b.tt) target)
                (orB (Nat.beq (Nat.lor na b.tt) target)
                (orB (Nat.beq (Nat.land a.tt nb) target)
                     (Nat.beq (Nat.lor a.tt nb) target))))))))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
theorem vf3 (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => change lenW _ + 1 = _ + 1; rw [ih]
def vcj (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls z : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls z c) (Bool.rec (motive := fun _ => Bool) false (next ls z c) (vcn m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls z c) (Nat.beq (vw false c) m60))
    chkT
def vg6 (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt x y zc pz0 : ℕ) : Bool :=
  (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
   st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
   st (Nat.xor zlo zhi) fun zs1 =>
   st (Nat.land zlo zs1) fun zs0 =>
   st (Nat.lor (Nat.lor pmCut (vw d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
    revK mid post fun m => revK pre m fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcj m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble (Nat.sub sz 1) maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcj m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: r))
                (Nat.beq (Nat.lor baseZ sa) m60))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble sz maxNext))
      (orB
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 b.c) fun pzb =>
            Bool.rec (motive := fun _ => Bool) false
              (Bool.rec (motive := fun _ => Bool) false
                (vcj m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pzb (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: b :: r))
                (Nat.beq (Nat.lor baseZ sb) m60))
              (Nat.beq (Nat.land pzb guard) guard))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
            Bool.rec (motive := fun _ => Bool) false
              (vcj m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pzab (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩ :: a :: b :: r))
              (Nat.beq (Nat.land pzab guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))))
def vg7 (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) (tt : ℕ) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
  st (Nat.lor x y) fun zc =>
  st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vg6 m60 guard d maxNext sz next a b sa sb pmCut pre mid post isOr tt x y zc pz0)
        (vay cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vg7 cell m60 guard d maxNext sz pz next ws a b sa sb pmCut pre mid post isOr tt)
      (ves ls a.tt b.tt tt)
def vfh (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def vfi (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (vfh cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut))
    rem pre preCut
def vg8 (m60 guard : ℕ) (d : Bool) (maxNext sz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (a : W) (preCut : ℕ) (pre post : List W) (tt pz0 : ℕ) : Bool :=
  (st (Nat.xor m60 a.lo) fun zlo =>
   st (Nat.xor m60 a.hi) fun zhi =>
   st (Nat.land a.hi a.s1) fun zs0 =>
   st (Nat.lor (Nat.lor preCut (vw d post)) (Bool.rec (motive := fun _ => ℕ) zs0 a.s1 d)) fun baseZ =>
    revK pre post fun r =>
      orB
        (Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (vcj m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt pz0 (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: r))
            (Nat.beq baseZ m60))
          (Nat.ble sz maxNext))
        (Bool.rec (motive := fun _ => Bool) false
          (st (Nat.sub pz0 a.c) fun pza =>
            Bool.rec (motive := fun _ => Bool) false
              (vcj m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt pza (⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ :: a :: r))
              (Nat.beq (Nat.land pza guard) guard))
          (Nat.ble (Nat.succ sz) maxNext)))
def vg9 (cell m60 guard : ℕ) (d : Bool) (maxNext sz pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) (tt : ℕ) : Bool :=
  st (Nat.sub pz a.c) fun pz0 =>
    Bool.rec (motive := fun _ => Bool) false
      (Bool.rec (motive := fun _ => Bool) false
        (vg8 m60 guard d maxNext sz next a preCut pre post tt pz0)
        (vay cell tt ws))
      (Nat.beq (Nat.land pz0 guard) guard)
def uOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (vg9 cell m60 guard d maxNext sz pz next ws a preCut pre post tt)
      (vdx ls a.tt tt)
def uAux (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut (wsep d a))) true
        (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def veu (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (vb9 target ws)
        (Bool.rec (motive := fun _ => Bool)
          (orB (vfi cell m60 guard true maxNext sz ls pz next ws ws [] 0)
               (uAux cell m60 guard true maxNext sz ls pz next ws ws [] 0))
          (Bool.rec (motive := fun _ => Bool) false (vfi cell m60 guard false maxNext sz ls pz next ws ws [] 0)
            (Nat.beq (vw false ws) m60))
          (Nat.beq sz (Nat.succ maxNext)))
def vd5 (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vb9 target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbk target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcl cell target ngoal ws)
            (fun k2 _ => veu cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def vb0 (m60 : ℕ) (chkT chkS : Bool) (ls pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (vw false c) m60 then [⟨ls, pz, c⟩] else [])
  else if chkS then (if vcn m60 c then [⟨ls, pz, c⟩] else [])
  else [⟨ls, pz, c⟩]
theorem vef (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → ℕ → List W → Bool) (ls pz : ℕ) (c : List W) :
    vcj m60 chkT chkS next ls pz c = (vb0 m60 chkT chkS ls pz c).any (fun s => next s.ls s.pz s.ws) := by
  unfold vcj vb0; simp only [brec]
  cases chkT <;> cases chkS <;> cases Nat.beq (vw false c) m60 <;> cases vcn m60 c <;> simp
def va6 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !ves ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !vay cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, x⟩, ⟨y, zc⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor pmCut (vw d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60 then vb0 m60 false (d && Nat.beq sz maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then vb0 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then vb0 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then vb0 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pzab (nw :: a :: b :: r) else [])
def vba (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    va6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post false ++
    va6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut r post true ++
    vba cell m60 guard d maxNext sz ls pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def vai (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    vba cell m60 guard d maxNext sz ls pz ws a sa pre rest [] preCut ++
    vai cell m60 guard d maxNext sz ls pz ws rest (a :: pre) (Nat.lor preCut sa)
def vca (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !vdx ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !vay cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨⟨⟨tt, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
  let baseZ := Nat.lor (Nat.lor preCut (vw d post)) (if d then a.s1 else zs0)
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then vb0 m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then vb0 m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt pza (nw :: a :: r) else [])
def vem (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    vca cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    vem cell m60 guard d maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut (wsep d a))
def vel (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (vw false st0.ws) m60 then vai cell m60 guard false maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 else []
  else
    vai cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0 ++
    vem cell m60 guard true maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
lemma vcy {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem vf0 (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post isOr =
      (va6 cell m60 guard d maxNext sz ls pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold bOne vg7 vg6 va6 rOfW
  simp only [vd0, brec, vf4, vbt, vef]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases ves ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases vay cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vcy, hd, Bool.and_assoc]
  · cases ves ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases vay cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            vcy, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      vfh cell m60 guard d maxNext sz ls pz next ws a sa pre rem mid pmCut =
        (vba cell m60 guard d maxNext sz ls pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (vfh cell m60 guard d maxNext sz ls pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [vd0, brec, brec, ih, vf0, vf0]
    simp only [vba, List.any_append]
    cases (va6 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.pz s.ws) <;>
    cases (va6 cell m60 guard d maxNext sz ls pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      vfi cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vai cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (vfi cell m60 guard d maxNext sz ls pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (vfh cell m60 guard d maxNext sz ls pz next ws a sa pre rest [] preCut)) = _
    rw [vd0, brec, ih, bInner_eq]
    simp only [vai, List.any_append]
    cases (vba cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem uOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post =
      (vca cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.pz s.ws) := by
  unfold uOne vg9 vg8 vca
  simp only [vd0, brec, vf4, vbt, vef]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases vdx ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases vay cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, vcy, hd, Bool.and_assoc]
theorem uAux_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls pz : ℕ) (next : ℕ → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux cell m60 guard d maxNext sz ls pz next ws rem pre preCut =
        (vem cell m60 guard d maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux cell m60 guard d maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut (wsep d a))) true
      (uOne cell m60 guard d maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [vem, List.any_append]
    cases (vca cell m60 guard d maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.pz s.ws) <;> simp
theorem ven (cell target m60 guard : ℕ) (nk : ℕ) (next : ℕ → ℕ → List W → Bool) (st0 : St) :
    veu cell target m60 guard nk next st0.ls st0.pz st0.ws =
      (vb9 target st0.ws || (vel cell m60 guard nk st0).any (fun s => next s.ls s.pz s.ws)) := by
  unfold veu vel
  simp only [vd0, vbt, brec, bOuter_eq, uAux_eq]
  congr 1
  cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
  · simp [List.any_append]
  · cases Nat.beq (vw false st0.ws) m60 <;> simp
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def va3 (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (vw (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then vcn m60 l else true)
end FastEval
section Soundness
def vcx (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, ve x l ≤ 1 ∧ (ve x l = 1 → P l)
def WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop :=
  (w.tt &&& M = w.tt) ∧ (w.lo = loOf pairs w.tt) ∧ (w.hi = hiOf pairs w.tt) ∧ (w.s1 = w.lo ^^^ w.hi) ∧
  (w.s0 = w.lo &&& w.s1) ∧
  vcx w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) ∧
  vcx w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) ∧
  (w.c = w.a ||| w.b)
section WWFacc
variable {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {w : W}
theorem WWF.sub (h : WWF M pairs lanes w) : w.tt &&& M = w.tt := h.1
theorem WWF.hlo (h : WWF M pairs lanes w) : w.lo = loOf pairs w.tt := h.2.1
theorem WWF.hhi (h : WWF M pairs lanes w) : w.hi = hiOf pairs w.tt := h.2.2.1
theorem WWF.hs1 (h : WWF M pairs lanes w) : w.s1 = w.lo ^^^ w.hi := h.2.2.2.1
theorem WWF.hs0 (h : WWF M pairs lanes w) : w.s0 = w.lo &&& w.s1 := h.2.2.2.2.1
theorem WWF.ha (h : WWF M pairs lanes w) : vcx w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0) := h.2.2.2.2.2.1
theorem WWF.hb (h : WWF M pairs lanes w) : vcx w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := h.2.2.2.2.2.2.1
theorem WWF.hc (h : WWF M pairs lanes w) : w.c = w.a ||| w.b := h.2.2.2.2.2.2.2
end WWFacc
lemma v8 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    vcx w.c lanes.length (fun l => vf (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ var hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, vbq]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := vek ha1 hb1
  refine ⟨h1, fun he => (vq _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma vau {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v2, v0]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma vbh {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, v2, v0]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma va2 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, v2, v0]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [vo, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨var ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [vbq]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vek u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vo]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨vac ha.hb.1, fun l hl => ?_⟩
    rw [van]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vdv u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vo, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨⟨⟨tt, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, xa⟩, ⟨xb, xa ||| xb⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [vz, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨vac ha.ha.1, fun l hl => ?_⟩
    rw [van]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := vdv u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vz, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨var ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [vbq]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := vek u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [vz]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, vao (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, vao (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨⟨⟨M ^^^ a.tt, lo⟩, ⟨hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [W.tt_mk, W.lo_mk, W.hi_mk, W.s0_mk, W.s1_mk, W.a_mk, W.b_mk, W.c_mk]
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, v2, v0]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbb (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [vbb (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      ve (a.c &&& b.c) l ≤ ve zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, van, vbq]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma vc4 (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma v6 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) :
    vw true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcc, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨t, ht, hd⟩ := liveTrace_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [va2 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [va2 (hwf w hw)] at hwr; simp [hr] at hwr
lemma vag {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k + 1) :
    vw false ws = 2 ^ pairs.length - 1 := by
  have hcard_le := v5 h
  rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
  have hzeq : zs.length = k := by omega
  apply Nat.eq_of_testBit_eq; intro r
  rw [vcc, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    obtain ⟨t, ht, hd⟩ := vbr (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
      hgd (vc4 M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [vau (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [vau (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTrace_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List ℕ) (s : Finset ℕ), vk (bopM M) (uopM M) target zs s → s.card = zs.length →
    ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
      ∀ r (hr : r < pairs.length),
        (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
        (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro s h hc; change s = {target} at h; simp [h] at hc
  | cons z zs ih =>
    intro s htr hc
    rcases htr with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have htcard := v5 htl; rw [Finset.card_insert_of_notMem hzr] at htcard
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := vbr (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (vc4 M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases vc4 M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases vc4 M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    · have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := vbr (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (vc4 M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma vcr {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (vw true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, v7, v7]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, vcc, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va2 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [va2 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [va2 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      vbn (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, v7]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (vw true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (vbn (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (vbn (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (vbn (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (vbn (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, vd0, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [v7, Nat.testBit_lor, vau hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [v7, Nat.testBit_lor, vv, vbh hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [v7, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [v7, Nat.testBit_lor, vau hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [v7, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [v7, Nat.testBit_lor, vv, vbh hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [v7, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, v7, Nat.testBit_lor, vau hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [v7, Nat.testBit_lor, vv, vbh hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := vcr rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [v7, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [v7, Nat.testBit_lor, vau hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, v7, Nat.testBit_lor, vv, vbh hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := vcr rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, vbt, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := vcr rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := vcr rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma va5 {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k : ℕ} {zs : List ℕ} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    vcn (2 ^ pairs.length - 1) ws = true := by
  unfold vcn; rw [brec]
  by_cases h0 : Nat.beq (vw false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := v5 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := vag hp hnd hwf h (Nat.le_refl _) (by omega)
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTrace_slack1_split hp zs (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma vbl {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    vbk target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := vaf hnd h
    simp [vbk, vbt, ha]
  | cons z zs =>
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    rcases h with ⟨s', ⟨A, rest, hok, hout, hs, rfl⟩, htl⟩
    change insert z rest = {target} at htl
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hr0 : rest = ∅ := by
      have hc := congrArg Finset.card htl
      rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
      exact Finset.card_eq_zero.mp (by omega)
    subst hr0
    have hzg : z = target := Finset.singleton_injective (by simpa using htl)
    subst hzg
    rcases hok with ⟨a, b, hab, rfl, hz⟩ | ⟨a, rfl, hz⟩
    · have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [vbk, vbt, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [vbk, vbt, Bool.or_eq_true, Nat.beq_eq, vv]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [vbk, vbt, Bool.or_eq_true, Nat.beq_eq, v7]; right; rw [h1, h2, Nat.or_comm, ← he]
    · have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := vaf hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [vbk, vbt, hx, hae]
lemma vce {M target : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    vcl M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := vbl hnd h h1
    cases ws with
    | nil => simp [vbk] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [vcl, vbk] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [vbk, vbt, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [vcl, vd0, vbt, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [vbk] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := v5 h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [z1, z2], _ =>
      rcases h with ⟨s1, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨s2, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩⟩
      change insert z2 rest2 = {target} at htl
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        rcases hok1 with ⟨a, _, _, rfl, _⟩ | ⟨a, rfl, _⟩ <;>
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · exfalso
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · have hxa : x.tt = a := by
            have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
            exact (Finset.mem_singleton.mp ha).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · exfalso
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [vcl, vbt, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        simp only [vcl, vd0, vbt, Bool.or_eq_true, Nat.beq_eq, vv, v7, vdm]
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, hz1⟩
        · have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, hz2⟩
          · have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        rcases hok1 with ⟨a, b, hab, rfl, hz1⟩ | ⟨a, rfl, _⟩
        · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩ | ⟨u, rfl, _⟩
          · have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [vcl, vd0, vbt, Bool.or_eq_true, Nat.beq_eq, vv, v7]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          have hrcard : rest1.card ≤ 1 := by
            rcases hok2 with ⟨u, v, huv, rfl, _⟩ | ⟨u, rfl, _⟩
            · have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
def vj (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => ve w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    vj ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [vj]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (v8 hwf_w).2 l hl
    simp only [vj, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => vf (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : vf (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold vj at iht; omega
    · have hc0 : ve w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
def vbc (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ)) (k pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    ve pz l ≤ 62 ∧
    ∃ u : ℕ, ∃ av : Finset ℕ,
      vad (bopM M_l) (uopM M_l) u (avM_fn M_l) av ∧
      (∀ w ∈ ws, vn M_l av (w.tt &&& M_l)) ∧
      ve pz l + lb_l + vj ws l = 32 + u + k
lemma vaz {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbc avM_fn lanes k pz ws)
    (htr : vk (bopM M) (uopM M) target zs (ws.map W.tt).toFinset) (hle : zs.length ≤ k) :
    pz &&& vi lanes.length = vi lanes.length := by
  rw [vaa lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ t ∈ (ws.map W.tt).toFinset, vn (lanes.getD l (0, 0)).1 av (t &&& (lanes.getD l (0, 0)).1) := by
    intro t ht; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := vae hsub_l ht0_l ht1_l zs (ws.map W.tt).toFinset av htr hav_fs
  have hb_all := vc8 hr_av hb_m
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    exact hno (vb2 hb_all (by omega))
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ va6 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vw d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ va6 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (vw d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ vba cell m60 guard d maxNext sz ls pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vba, List.mem_append, List.reverse_nil, vbi, v7, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vba, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaj, v7, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ va6 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vw d l0)) (vw d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ va6 cell m60 guard d maxNext sz ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (vw d l0)) (vw d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ vai cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, vai, List.mem_append, List.reverse_nil, vbi, v7, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, vai, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, vaj, v7, Nat.or_assoc] using hc
lemma mem_kidsU_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ vca cell m60 guard d maxNext sz ls pz ws a (Nat.lor accCut (vw d l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ vem cell m60 guard d maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, vem, List.mem_append, List.reverse_nil, vbi, v7, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, vem, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, vaj, v7, Nat.or_assoc] using hc
lemma vda {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : vj l1 l = vj l2 l :=
  (hp.map _).sum_eq
lemma laneInv_binary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : vbc avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    vbc avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧
      ve pz0 l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l) := by
  have hac_bl := v8 hwf_a
  have hbc_bl := v8 hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := vac hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact var (var hwf_a.ha.1 hwf_b.ha.1) (vac hwf_a.hb.1)
    · exact var (vac hwf_a.ha.1) (var hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, ve nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, van, vbq]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, ve (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [van]
    have h1 := (hac_bl.2 l hl).1; have h2 := (hbc_bl.2 l hl).1
    exact (vdv h1 h2).1
  have hadd := vbx lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := vh lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, ve ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ ve ((pz + (a.c &&& b.c)) - nw.c) l ∧
      ve ((pz + (a.c &&& b.c)) - nw.c) l + ve nw.c l = ve pz l + ve (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : ve (a.c &&& b.c) l ≤ ve nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vad (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), vn M_l av' (w.tt &&& M_l)) ∧
        ve ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + vj (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vj ws l = ve a.c l + ve b.c l + vj r l := by
      rw [vda hperm l]; simp only [vj, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : vj (nw :: r) l = ve nw.c l + vj r l := by
      simp only [vj, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    by_cases hboth0 : ve a.c l = 0 ∧ ve b.c l = 0
    · rcases vb5 av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, av, vb4 hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [van, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcf hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : ve (a.c &&& b.c) l = 0 := by rw [van, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : ve a.c l = 1 ∨ ve b.c l = 1 := by omega
      have hz_in : vn (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (vq _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vo, h0]; left; simp
            · rw [vz, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vo, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [vz, h1, Nat.or_comm, vao (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (vq _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vo, h0]; left; simp
            · rw [vz, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [vo, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [vz, h1, vao (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, av, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [van] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := vh lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vj (nw :: b :: r) l = ve b.c l + vj (nw :: r) l := by
      simp only [vj, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vh lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', av', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : vj (nw :: a :: r) l = ve a.c l + vj (nw :: r) l := by
      simp only [vj, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := vh lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := vh lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vj (nw :: a :: b :: r) l = ve a.c l + ve b.c l + vj (nw :: r) l := by
      simp only [vj, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInv_unary_step {M : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : vbc avM_fn lanes (k + 1) pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ ve pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    vbc avM_fn lanes k pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, ve pz0 l ≤ 62 ∧ ve pz0 l = ve pz l - ve a.c l) := by
  have hac_bl := v8 hwf_a
  have hsub0 := vh lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' : ℕ, ∃ av' : Finset ℕ,
        vad (bopM M_l) (uopM M_l) u' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), vn M_l av' (w.tt &&& M_l)) ∧
        ve (pz - a.c) l + lb_l + vj (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, av, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : vj ws l = ve a.c l + vj r l := by
      rw [vda hperm l]; simp only [vj, List.map_cons, List.sum_cons]
    have hsum_nwr : vj (nw :: r) l = ve a.c l + vj r l := by
      simp only [vj, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    by_cases hca0 : ve a.c l = 0
    · rcases vb6 (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, av, vb4 hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, vcg hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : ve a.c l = 1 := by omega
      have hz_in : vn (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, vbb (hL_sub _ hmem)]
        rcases (vq _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, av, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', av', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := vh lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', av', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', av', hr', hav', ?_⟩
    have hsc : vj (nw :: a :: r) l = ve a.c l + vj (nw :: r) l := by
      simp only [vj, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma veh {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
    {k ls pz : ℕ} {zs : List ℕ} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : vbc avM_fn lanes (k + 3) pz ws)
    (hpor : va9 (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ vel M (2 ^ pairs.length - 1) (vi lanes.length) (k + 2) ⟨ls, pz, ws⟩,
      ∃ zs', zs'.length ≤ k + 2 ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        vbc avM_fn lanes (k + 2) c.pz c.ws ∧
        va9 (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
  have htr := vm hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := vaf hnd hpor
    exact absurd (by simp [hx]) hng
  | cons z zs' =>
    rcases hpor with ⟨s', ⟨A, rest, hok, hpor_c, hout, hs, rfl⟩, htl_por⟩
    have htl_tr := vm htl_por
    have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have htr_card := v5 htl_tr
    rw [Finset.card_insert_of_notMem hzr] at htr_card
    have hge32 : ∀ l < lanes.length, 32 ≤ ve pz l :=
      (vaa lanes.length pz hinv.1).mp (vaz hL_ok hnd hwf hinv htr hle)
    let m60 := 2 ^ pairs.length - 1
    let gd := vi lanes.length
    have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
        (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
        (cws.map W.tt).toFinset = insert z rest →
        (chkT = true → cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
        ⟨cls, cpz, cws⟩ ∈ vb0 m60 chkT chkS cls cpz cws := by
      intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
      unfold vb0; cases chkT
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases chkS
        · simp
        · have hd := va5 hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
          simp [hd, m60]
      · have h0 := vag hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
        simp [h0, m60]
    rcases hok with ⟨a_tt, b_tt, hab_tt, rfl, hz⟩ | ⟨a_tt, rfl, hz⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → vw d cws = m60) →
          ∃ c ∈ vai M m60 gd d (k + 3) ws.length ls pz ws ws [] 0,
            ∃ zs', zs'.length ≤ k + 2 ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              vbc avM_fn lanes (k + 2) c.pz c.ws ∧
              va9 (bopM M) (uopM M) target c.ls zs' (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : vay M z ws = true :=
          vc6 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : ves ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨⟨⟨z, zlo⟩, ⟨zhi, zs0⟩⟩, ⟨⟨zs1, za⟩, ⟨zb, zc⟩⟩⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInv_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : vbc avM_fn lanes (k + 2) cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := vaz hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle'
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [vaa lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (vaa lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : ve cpz l ≤ ve pz0 l := by
            rw [hcpz_eq]
            have hac_bl := v8 hwf_a; have hbc_bl := v8 hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ ve pz0 j := by
              intro j hj
              have hq : ve pz0 j + ve nw.c j = ve pz j + ve (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj
              have := (v8 hwf_nw).2 j hj |>.1
              omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(vh lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(vh lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := vh lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := vh lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : vw d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (vw d l0)) (vw d l1)) (vw d post) = vw d r := by
          simp [r, vdj, Nat.or_assoc]
        have hbin : ⟨z, cpz, cws⟩ ∈ va6 M m60 gd d (k + 3) ws.length ls pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (vw d l0)) (vw d l1)) r post isOr := by
          unfold va6
          have hpor' : ves ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vv, v7, ← hz_eq] using hpor_b
          have hpz0' : Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) ((if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) ||| (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b))) gd) gd = true := by
            simpa [Nat.beq_eq, vv, v7, pz0, nw, zc, za, zb] using hpz0_gd
          have hfr' : vay M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [vv, v7, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vw d l0)) (vw d l1)) (vw d post)) (if d then zs1 else zs0) =
              wsep d nw ||| vw d r := by
            rw [hbase_cut, v7, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨⟨⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt, if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo⟩, ⟨if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi, Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))⟩⟩, ⟨⟨Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi), if isOr then Nat.land a.a b.a else Nat.lor a.a b.a⟩, ⟨if isOr then Nat.lor a.b b.b else Nat.land a.b b.b, Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩⟩⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (vw d l0)) (vw d l1)) (vw d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| vw d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, vv, v7, vdm] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| vw d r) m60 = true := by simpa [Nat.beq_eq, vaj] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vw d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, v7, ← hcut, vaj, vaj]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vw d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| vw d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, v7, ← hcut, vaj, vaj]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (vw d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, cpz, cws⟩ ∈ vai M m60 gd d (k + 3) ws.length ls pz ws ws [] 0 := by
          have htmp : ⟨z, cpz, cws⟩ ∈ vai M m60 gd d (k + 3) ws.length ls pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, cpz, cws⟩, hmem_out, zs', hle', hnc, hwfc, hstep_inv', hfc ▸ htl_por⟩
      unfold vel; simp only [vf3]
      split_ifs with htight hcut0
      · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → vw false cws = m60 := by
          intro cws hnc hwfc hfc
          have hwr : ws.length ≤ rest.card + 2 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
            have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
            have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
          have hclen : cws.length = k + 3 := by
            rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
          exact vag hp hnc hwfc (hfc ▸ htl_tr) hle' hclen
        have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vet hwa_in hwb_in hwab
        · exact go hws hs hz hpor_pair hcut_child
        · exact go hws (by rw [hs, Finset.pair_comm]) (vep M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · exfalso
        have h0 := vag hp hnd hwf htr hle (Nat.beq_eq.mp htight)
        simp [h0] at hcut0
      · have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
          rcases hpor_c with h0 | hm | hlt
          · exact Or.inl h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr hlt))
        obtain ⟨l0, l1, post, hws | hws⟩ := vet hwa_in hwb_in hwab
        · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => v6 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
        · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (vep M wa.tt wb.tt ▸ hz) (by tauto)
            (fun _ _ hwfc hfc => v6 hp hwfc (hfc ▸ htl_tr))
          exact ⟨c, List.mem_append_left _ hc, rest_ex⟩
    · have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : vay M z ws = true :=
        vc6 hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : vdx ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨⟨⟨z, m60 ^^^ a.lo⟩, ⟨m60 ^^^ a.hi, a.hi &&& a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInv_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := vaz hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle'
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [vaa lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (vaa lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := v8 hwf_a
          have hsa := vh lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : vw true cws = m60 := v6 hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (vw true l0)) (vw true post) = vw true r := by
        simp [r, vdj]
      have hun : ⟨z, cpz, cws⟩ ∈ vca M m60 gd true (k + 3) ws.length ls pz ws a (Nat.lor 0 (vw true l0)) r post := by
        unfold vca
        have hpor' : vdx ls a.tt (Nat.xor M a.tt) = true := by simpa [vdm, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : vay M (Nat.xor M a.tt) ws = true := by simpa [vdm, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨⟨⟨Nat.xor M a.tt, Nat.xor m60 a.lo⟩, ⟨Nat.xor m60 a.hi, Nat.land a.hi a.s1⟩⟩, ⟨⟨a.s1, a.b⟩, ⟨a.a, a.c⟩⟩⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (vw true l0)) (vw true post)) a.s1 = wsep true nw ||| vw true r := by
          rw [hbase_cut, v7, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| vw true r) m60 = true := by simpa [Nat.beq_eq, vaj] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq ws.length (k + 3)) (true && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (true && Nat.beq (Nat.succ ws.length) (k + 3)) (true && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, cpz, cws⟩ ∈ vem M m60 gd true (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, cpz, cws⟩ ∈ vem M m60 gd true (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold vel; simp only [vf3]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', hle', hnd_c, hwfc, hstep_inv, hfc ▸ htl_por⟩
theorem noptF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbc avM_fn lanes k pz ws →
      va9 (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vd5 M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vaf hnd hpor
    simp [vd5, vco, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbl hnd (vm hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vce hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vm hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change veu M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vd5 M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ls pz ws = true
        have hst := ven M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vd5 M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vco, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := veh hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
def vak (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * vak tt rest
def vam (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * vam tt rest
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vcx (vak tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [vak], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vak
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vu]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vak tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vv] using he
      | succ l =>
        rw [vr]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * vak tt rest) / 64 =
            vak tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    vcx (vam tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [vam], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold vam
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [vu]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vam tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, vv] using he
      | succ l =>
        rw [vr]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * vam tt rest) / 64 =
            vam tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma vdg {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, ve (sumC ws) l = vj ws l ∧ vj ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, vj, vcp], by simp [vj]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := v8 hwf_w
    have hadd := vbx lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change ve (w.c + sumC rest) l = ve w.c l + vj rest l ∧
      ve w.c l + vj rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
end Soundness
section CircP
def NM : ℕ := 36
def vd : ℕ := 68719476735
def vg : ℕ := 1955048825
lemma veq : vd = 2 ^ NM - 1 := by decide +kernel
lemma v9 (r : ℕ) : vd.testBit r = decide (r < NM) := by
  rw [veq, Nat.testBit_two_pow_sub_one]
def vfg : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def oneRow (p : Fin 6 × Fin 6) : List Bool := PEqualNP.Represents.oneEach p.1 p.2
def vc3 : List (List Bool) := vfg.map oneRow
def vbo : List ℕ := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def avM (M : ℕ) : Finset ℕ := (vbo.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vci (M k : ℕ) : Prop := ¬ vbe (bopM M) (uopM M) (vg &&& M) k (avM M)
def vdi (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (vak w.tt lanes) && Nat.beq w.b (vam w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := vak w lanes
  let b := vam w lanes
  ⟨⟨⟨w, lo⟩, ⟨hi, s0⟩⟩, ⟨⟨s1, a⟩, ⟨b, Nat.lor a b⟩⟩⟩
def va4 : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then va4 xs acc else va4 xs (x :: acc)
lemma vde {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : vdi M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold vdi at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, vv, v7, vdm] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem vab (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, vc1, getD_map_row]
theorem vdz {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem vdy {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
theorem vdw (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem ve9 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vab, vab, vdw]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (vdz h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [vdy (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vab, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (vdz h)]; exact hi)
  · rw [vdy (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [vab, vdy (by omega)]; rfl
lemma ver {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& vd = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, v9]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma vfk {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| vd = vd := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, v9]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def vfa (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem vb8 {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [vab, vdw]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (vdz h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, vn vd av (beh W i))
    (g : Gate) (hg : vfa g) :
    ∃ z, (vn vd av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM vd a b) ∨
        (∃ a ∈ av, z ∈ uopM vd a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → vd.testBit r = false := fun r hr => by rw [v9]; simp; omega
  have hmk' : ∀ r, r < NM → vd.testBit r = true := fun r hr => by rw [v9]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vb8 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), vb8 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨vd, Or.inl (Or.inr (Or.inl rfl)), vb8 hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), vb8 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), vb8 hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], hi i r⟩
    · refine ⟨vd ^^^ beh W i, ?_, vb8 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vab, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, vb8 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, ver (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, ver (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, vb8 hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = vd
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, vfk (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, vfk (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [vab, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨vd ^^^ beh W i, ?_, vb8 hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : vd ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : vd ^^^ beh W i = vd
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, vab, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def vd1 (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, vd1 gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [vd1]
  | cons g gs ih => intro W; show vd1 gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM (gs : List Gate) (hg : ∀ g ∈ gs, vfa g)
    (ht0 : vg ≠ 0) (ht1 : vg ≠ vd) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, vn vd av (beh W i)) → ∀ o, beh (vd1 gs W) o = vg →
      vbe (bopM vd) (uopM vd) vg gs.length av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨a, ha, hz⟩
    · have hinv' : ∀ i, vn vd av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [ve9 hl g hi]; exact hinv i
      exact Or.inl (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho)
    · have hinv' : ∀ i, vn vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [ve9 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
    · have hinv' : ∀ i, vn vd (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [ve9 hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inr ⟨a, ha, z, hz,
        ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
lemma hX_len : vc3.length = NM := by decide +kernel
lemma vf2 : ∀ w ∈ vc3, w.length = 12 := by decide +kernel
lemma vbz : vg ≠ 0 ∧ vg ≠ vd ∧ vg &&& vd = vg := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i =>
    let x := beh vc3 i
    Nat.beq x 0 || Nat.beq x vd || (vbo.map (fun u => Nat.land u vd)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (vfg.map (fun p => (1955048825 : ℕ).testBit (6 * p.1.val + p.2.val))) = vg := by decide +kernel
def vap (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))
theorem swapGateWord_bit (i j w k : Nat) :
    (vap i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [vap]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vap, if_pos h] using h
    · simp only [vap, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [vap, if_pos h] using h.symm
    · simp only [vap, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold vap
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def vl : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => vap i j (vl xs w)
def vcb : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (vcb xs)
theorem vat (xs : List (Nat × Nat)) (w k : Nat) :
    (vl xs w).testBit k = w.testBit (vcb xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (vl xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (vcb xs).surjective k
  simpa only [vat] using congrArg (fun z : Nat => z.testBit j) eq
theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    vl xs (a &&& b) = vl xs a &&& vl xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vat, Nat.testBit_land]
theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    vl xs (a ||| b) = vl xs a ||| vl xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vat, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    vl xs (a ^^^ b) = vl xs a ^^^ vl xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [vat, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (Nat × Nat)) : vl xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [vat]
theorem permGateWord_build (xs : List (Nat × Nat)) (m g : Nat) (k : Nat) (s : Finset Nat) :
    vbe (bopM m) (uopM m) g k s →
    vbe (bopM (vl xs m)) (uopM (vl xs m))
      (vl xs g) k (s.image (vl xs)) := by
  let f := vl xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : Nat} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)),fun eq => hn.2 (fi eq)⟩
  induction k generalizing s with
  | zero =>
    intro h
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a,ha,b,hb,ne,z,hz,next⟩ | ⟨a,ha,z,hz,next⟩)
    · exact Or.inl (ih s skip)
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih _ next
    · obtain ⟨member,pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, Finset.mem_filter.mpr
        ⟨?_,proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih _ next
def avMA (M : ℕ) (A : List ℕ) : Finset ℕ := (A.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
def vbd (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbe (bopM M) (uopM M) (vg &&& M) k (avMA M A)
def vc7 : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: xs, am => if am % 2 = 1 then x :: vc7 xs (am / 2) else vc7 xs (am / 2)
def inpA (am : ℕ) : List ℕ := vc7 vbo am
theorem subRefute_of_all {M k : ℕ} (h : vbd M vbo k) : vci M k := h
def vc2 (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ va9 (bopM M) (uopM M) (vg &&& M) 0 zs S
theorem subRefuteFrom_of_rootFree {M K : ℕ} {A : List ℕ} (h : vc2 M A K []) :
    vbd M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vcw hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vc0 (M : ℕ) (req : List ℕ) (l : List W) : Bool :=
  req.all (fun r => (l.map W.tt).contains (Nat.land r M))
def vbf (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) : List W :=
  let pairs := vas M target (List.range NM)
  let raw := (A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (va4 raw []).map (mkW pairs lanes)
def vcm (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vas M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (vx K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vdi M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
def vdd (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vas M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land vg M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (vx K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land vg p.1) 0 && !Nat.beq (Nat.land vg p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqS (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vcm M target ngoal m60 guard binit K lanes inpw A =
      (vdd M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdi M (vas M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vck : ∀ (xs acc : List ℕ) (y : ℕ), y ∈ va4 xs acc ↔ y ∈ xs ∨ y ∈ acc := by
  intro xs
  induction xs with
  | nil => intro acc y; simp [va4]
  | cons x xs ih =>
    intro acc y
    by_cases hc : acc.contains x = true
    · have hx : x ∈ acc := List.contains_iff_mem.mp hc
      rw [va4, if_pos hc, ih, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hx
        · exact Or.inl h
        · exact Or.inr h
    · rw [va4, if_neg hc, ih, List.mem_cons, List.mem_cons]
      tauto
theorem vcv : ∀ (xs acc : List ℕ), acc.Nodup → (va4 xs acc).Nodup := by
  intro xs
  induction xs with
  | nil => intro acc h; rw [va4]; exact List.nodup_reverse.mpr h
  | cons x xs ih =>
    intro acc h
    by_cases hc : acc.contains x = true
    · rw [va4, if_pos hc]; exact ih acc h
    · rw [va4, if_neg hc]
      exact ih _ (List.nodup_cons.mpr ⟨fun hx => hc (List.contains_iff_mem.mpr hx), h⟩)
theorem mkW_tt (pairs lanes : List (ℕ × ℕ)) (w : ℕ) : (mkW pairs lanes w).tt = w := rfl
theorem map_tt_mkW (pairs lanes : List (ℕ × ℕ)) :
    ∀ L : List ℕ, (L.map (mkW pairs lanes)).map W.tt = L := by
  intro L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons, ih, mkW_tt]
theorem vcq (M target : ℕ) (lanes : List (ℕ × ℕ)) (A : List ℕ) :
    (vbf M target lanes A).map W.tt =
      va4 ((A.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)) [] :=
  map_tt_mkW _ _ _
theorem veg {M : ℕ} {pairs lanes : List (ℕ × ℕ)} {y : ℕ} (hy : Nat.land y M = y)
    (h0 : Nat.beq y 0 = false) (h1 : Nat.beq y M = false) :
    vdi M pairs lanes (mkW pairs lanes y) = true := by
  have e : vdi M pairs lanes (mkW pairs lanes y) =
      (Nat.beq (Nat.land y M) y && !Nat.beq y 0 && !Nat.beq y M &&
      Nat.beq (loOf pairs y) (loOf pairs y) && Nat.beq (hiOf pairs y) (hiOf pairs y) &&
      Nat.beq (Nat.xor (loOf pairs y) (hiOf pairs y)) (Nat.xor (loOf pairs y) (hiOf pairs y)) &&
      Nat.beq (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y)))
        (Nat.land (loOf pairs y) (Nat.xor (loOf pairs y) (hiOf pairs y))) &&
      Nat.beq (vak y lanes) (vak y lanes) && Nat.beq (vam y lanes) (vam y lanes) &&
      Nat.beq (Nat.lor (vak y lanes) (vam y lanes))
        (Nat.lor (vak y lanes) (vam y lanes))) := rfl
  rw [e, hy, h0, h1]
  simp [Nat.beq_refl]
theorem vbs {M target : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ} {w : W}
    (hw : w ∈ vbf M target lanes A) :
    ∃ x ∈ A, w = mkW (vas M target (List.range NM)) lanes (Nat.land x M) ∧
      Nat.beq (Nat.land x M) 0 = false ∧ Nat.beq (Nat.land x M) M = false := by
  simp only [vbf, List.mem_map] at hw
  obtain ⟨y, hy, rfl⟩ := hw
  have h := (vck _ [] y).mp hy
  simp only [List.not_mem_nil, or_false, List.mem_filter, List.mem_map, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨x, hx, rfl⟩, h0, h1⟩ := h
  exact ⟨x, hx, rfl, h0, h1⟩
theorem checkNodeA_mk {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vdd M target ngoal m60 guard binit K lanes = true) :
    vcm M target ngoal m60 guard binit K lanes (vbf M target lanes A) A = true := by
  rw [checkNodeA_eqS, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcq]; exact vcv _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbs hw
    exact veg (by rw [vv, vv, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbf M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcq]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vck _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbs hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem bc {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := ball_cons ha hl
def vew : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n + 1, h =>
    if Nat.beq (Nat.mod h 4096) 0 then []
    else (Nat.div (Nat.sub (Nat.mod h 4096) 1) 64, Nat.mod (Nat.sub (Nat.mod h 4096) 1) 64) :: vew n (Nat.div h 4096)
abbrev vfl (h : ℕ) : List (ℕ × ℕ) := vew 96 h

theorem vbj : ∀ (L : List ℕ) (am : ℕ), (vc7 L am).Sublist L
  | [], _ => List.Sublist.slnil
  | x :: xs, am => by
    simp only [vc7]
    split_ifs
    · exact (vbj xs (am / 2)).cons₂ x
    · exact (vbj xs (am / 2)).cons x
lemma inpAll_cell_nodup : (vbo.map (· &&& vd)).Nodup := by decide +kernel
def vf1 (Ms Ks K : ℕ) (A : List ℕ) : Bool :=
  Nat.beq (Nat.land Ms vd) Ms && !Nat.beq (Nat.land vg Ms) 0 &&
  !Nat.beq (Nat.land vg Ms) Ms &&
  Nat.ble K ((A.filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks)
theorem vav {Ms Ks K m : ℕ} (h : vf1 Ms Ks K (inpA m) = true) (hL : vbd Ms (inpA m) Ks) :
    vc2 vd (inpA m) K (inpA m) := by
  unfold vf1 at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsubb, ht0b⟩, ht1b⟩, hlenb⟩ := h
  have hsub : Ms &&& vd = Ms := Nat.eq_of_beq_eq_true hsubb
  have ht0 : vg &&& Ms ≠ 0 := fun he => by simp [vv, he] at ht0b
  have ht1 : vg &&& Ms ≠ Ms := fun he => by simp [vv, he] at ht1b
  have hlen : K ≤ ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length + Ks :=
    Nat.le_of_ble_eq_true hlenb
  have hcm : ∀ u : ℕ, (u &&& vd) &&& Ms = u &&& Ms := fun u => by
    rw [Nat.and_assoc, Nat.and_comm vd Ms, hsub]
  intro zs S hzs hS hreq hpor
  have htr := vm hpor
  have hinv : ∀ w ∈ S, vn Ms (avMA Ms (inpA m)) (w &&& Ms) := by
    intro w hw
    have hav := hS hw
    simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hav
    obtain ⟨⟨u, hu, rfl⟩, _, _⟩ := hav
    rw [hcm u]
    by_cases h0 : u &&& Ms = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& Ms = Ms
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr
          ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, rfl⟩), h0, h1⟩))
  obtain ⟨mc, hmc, hb⟩ := vae (M := vd) (M' := Ms)
    (target := vg &&& vd) hsub (by rw [hcm]; exact ht0) (by rw [hcm]; exact ht1)
    zs S (avMA Ms (inpA m)) htr hinv
  have hcard : ((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).length ≤
      (S.filter (fun w => vf Ms w = true)).card := by
    have hsl : (((inpA m).filter (fun u => Nat.beq (Nat.land u Ms) 0 || Nat.beq (Nat.land u Ms) Ms)).map
        (· &&& vd)).Sublist (vbo.map (· &&& vd)) :=
      (List.filter_sublist.trans (vbj vbo m)).map _
    have hnd := inpAll_cell_nodup.sublist hsl
    rw [← List.length_map (f := (· &&& vd)), ← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro y hy
    rw [List.mem_toFinset] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu1, hu2⟩ := List.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨hreq u hu1, (vq _ _).mpr ?_⟩
    rw [hcm u]
    simp only [Bool.or_eq_true] at hu2
    rcases hu2 with h2 | h2
    · exact Or.inl (Nat.eq_of_beq_eq_true h2)
    · exact Or.inr (Nat.eq_of_beq_eq_true h2)
  have hmcK : mc ≤ Ks := by omega
  have hb2 := vb2 hb hmcK
  rw [hcm] at hb2
  exact hL hb2
theorem rootFree_roots {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vcm M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vbd p.1 A (p.2 - 1))
    (hR : ∀ l ∈ inpw.sublists.filter (fun l => vc0 M req l && va3 m60 guard binit K l),
      ∀ zs : List ℕ, zs.length ≤ K →
        ¬ va9 (bopM M) (uopM M) (vg &&& M) 0 zs (l.map W.tt).toFinset) :
    vc2 M A K req := by
  unfold vcm at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vv, vdm,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vas M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcd M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = vg &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    vde (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : va9 (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vm hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v5 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbg K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdg hwf_l (by omega)
  have hsub_bi := vh lanes.length (vx K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbc (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact vaz (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v6 hpairs hwf_l htr'
      rw [hl, vbi] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vas, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va3 m60 guard binit K l = true := by
    unfold va3
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vv]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v6 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vag hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va5 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc0 M req l = true := by
    simp only [vc0, List.all_eq_true, vv, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc0 M req l && va3 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  rw [ht_eq] at hpor'
  exact hR l hl_root zs hzs_le hpor'
def m60F : ℕ := 2 ^ (vas vd vg (List.range NM)).length - 1
theorem coverTop {K : ℕ} {masks : List ℕ}
    (hcov : (vdd vd vg (Nat.xor vd vg) m60F 0 0 K [] &&
      (((vbf vd vg [] vbo).sublists.filter (va3 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))).all
      (fun (s : St) => masks.any (fun m => s.ws.map W.tt == (inpA m).map (· &&& vd)))) = true)
    (every : ∀ m ∈ masks, vc2 vd (inpA m) K (inpA m)) : vbd vd vbo K := by
  rw [Bool.and_eq_true] at hcov
  obtain ⟨hS, hc⟩ := hcov
  refine subRefuteFrom_of_rootFree (rootFree_roots (req := []) (checkNodeA_mk (A := vbo) hS)
    (fun p hp => nomatch hp) ?_)
  intro l hl zs hzs hpor
  have hl' := List.mem_filter.mp hl
  have hok : va3 m60F 0 0 K l = true := ((Bool.and_eq_true _ _).mp hl'.2).2
  have hlsub := List.mem_sublists.mp hl'.1
  have hmem : (⟨0, Nat.sub 0 (sumC l), l⟩ : St) ∈
      (((vbf vd vg [] vbo).sublists.filter (va3 m60F 0 0 K)).map
      (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩ : St))) :=
    List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl'.1, hok⟩, rfl⟩
  obtain ⟨m, hm, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc _ hmem)
  have e : l.map W.tt = (inpA m).map (· &&& vd) := beq_iff_eq.mp he
  refine every m hm zs _ hzs ?_ ?_ hpor
  · intro x hx
    rw [List.mem_toFinset] at hx
    have hx' := hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, _, hwy, h0, h1⟩ := vbs (hlsub.subset hw)
    have htt : w.tt = y &&& vd := by rw [hwy]; rfl
    rw [e] at hx'
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx', ?_, ?_⟩
    · rw [htt]; intro hz; rw [vv, hz] at h0; exact absurd h0 (by decide)
    · rw [htt]; intro hz; rw [vv, hz] at h1; simp at h1
  · intro r hr
    rw [List.mem_toFinset, e]
    exact List.mem_map.mpr ⟨r, hr, rfl⟩
abbrev root (a:Nat):=vc2 vd (inpA a) 14 (inpA a)
theorem refute_core (main_refute:vci vd 14) (C : Circuit) (hF : ∀ g ∈ C.gates, vfa g) (hs : C.size ≤ 14)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (1955048825 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, vn vd (avM vd) (beh vc3 i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh vc3 i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh vc3 i = vd
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond vf2 (Nat.le_of_not_lt h))
  have hfin : beh (vd1 C.gates vc3) C.output = vg := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold vc3; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := vb2 (to_buildM C.gates hF vbz.1 vbz.2.1 12 vc3 (avM vd) vf2 hX_len hinv C.output hfin) hs
  rw [← vbz.2.2] at hb
  exact main_refute hb
end CircP
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity in
theorem lower (main_refute:vci vd 14) (C : Circuit) (hf : FanInTwo C)
    (_ : NestedCover.ReadsBack 12 C)
    (hr : PEqualNP.Represents.Represents (fun (u v : Fin 6) =>
      (1955048825 : ℕ).testBit (6 * u.val + v.val)) C) : 15 ≤ C.size := by
  by_contra h
  exact PEqualNP.Outside.V_meta_125265__k15_aux.refute_core main_refute C
    (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
end PEqualNP.Outside.V_meta_125265__k15_aux
namespace PEqualNP.Outside.V_meta_125265__k15_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
lemma ext_gate {M E : Nat} (sub:M &&& E=M) {a:Finset Nat} {z:Nat}
    (h: vev (bopM M) (uopM M) a z) (f:Nat → Nat)
    (ok:∀x∈a,f x &&& M=x) :
    ∃ w, w &&& M=z ∧ vev (bopM E) (uopM E) (a.image f) w := by
  have nonflat (w:Nat) (hw:w &&& M=z) (nz:z≠0 ∧ z≠M): w≠0 ∧ w≠E := by
    constructor
    · intro e;subst w;simp at hw;exact nz.1 hw.symm
    · intro e;subst w;rw [Nat.and_comm,sub] at hw;exact nz.2 hw.symm
  rcases h with ⟨x,y,ne,rfl,h⟩ | ⟨x,rfl,h⟩
  · have hx :=ok x (by simp)
    have hy :=ok y (by simp)
    have diff:f x≠f y := by intro eq;rw [eq,hy] at hx;exact ne hx.symm
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    have go (w:Nat) (hw:w &&& M=z) (hh:w=f x &&& f y ∨ w=f x ||| f y):
        ∃ w,w &&& M=z ∧ vev (bopM E) (uopM E) (({x,y}:Finset Nat).image f) w :=
      ⟨w,hw,Or.inl ⟨f x,f y,diff,by simp,Finset.mem_filter.mpr
         ⟨by simpa only [Finset.mem_insert,Finset.mem_singleton] using hh,nonflat w hw nf⟩⟩⟩
    rcases hm with h1|h2
    · exact go _ (by rw [vo,hx,hy,h1]) (Or.inl rfl)
    · exact go _ (by rw [vz,hx,hy,h2]) (Or.inr rfl)
  · have hx:=ok x (by simp)
    rcases Finset.mem_filter.mp h with ⟨hm,nf⟩
    have hw:(E ^^^ f x) &&& M=z:=by rw [vbb sub,hx,Finset.mem_singleton.mp hm]
    exact ⟨_,hw,Or.inr ⟨f x,by simp,Finset.mem_filter.mpr ⟨by simp,nonflat _ hw nf⟩⟩⟩
lemma ext_trace {M E t:Nat} (sub:M &&& E=M) (zs:List Nat):
    ∀ (s:Finset Nat) (f:Nat → Nat), vk (bopM M) (uopM M) t zs s →
      (∀x∈s,f x &&& M=x) →
      ∃ y vs,y &&& M=t ∧ vs.length=zs.length ∧ vk (bopM E) (uopM E) y vs (s.image f) := by
  induction zs with
  | nil =>
    intro s f tr ok
    change s={t} at tr
    subst s
    exact ⟨f t,[],ok t (by simp),rfl,by simp [vk]⟩
  | cons z zs ih =>
    intro s f tr ok
    obtain ⟨s',⟨a,r,h,fresh,eq,rfl⟩,tr⟩:=tr
    have hr : r ⊆ s := by rw [eq]; exact Finset.subset_union_right
    obtain ⟨w,hw,hs⟩:=ext_gate sub h f (fun x hx=>ok x (eq ▸ Finset.mem_union_left _ hx))
    have hn:w∉s.image f:=by
      rintro hh
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hh
      have ee:=ok x hx
      rw [he,hw] at ee
      exact fresh (ee.symm ▸ hx)
    let g:=fun x=>if x=z then w else f x
    have gz:g z=w:=by simp [g]
    have gr:∀x∈r,g x=f x:=by
      intro x hx
      have hne:x≠z:=fun hh=>fresh (hh ▸ hr hx)
      simp [g,hne]
    have hg:∀x∈insert z r,g x &&& M=x:=by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|he
      · rw [gz,hw]
      · rw [gr _ he,ok _ (hr he)]
    obtain ⟨y,vs,hy,hl,hv⟩:=ih _ g tr hg
    have ee:r.image g=r.image f:=Finset.image_congr gr
    rw [Finset.image_insert,gz,ee] at hv
    exact ⟨y,w::vs,hy,by simp [hl],_,⟨a.image f,r.image f,hs,hn,by rw [eq,Finset.image_union],rfl⟩,hv⟩
def Ext (d:Nat):Nat:=2^(36+d)-1
def Y (j:Nat):Nat:=1955048825+68719476736*j
lemma ext_range (d y:Nat) (hy:y &&& vd=vg) :
    ∃j<2^d,y &&& Ext d=Y j:=by
  rw [veq,Nat.and_two_pow_sub_one_eq_mod] at hy
  change y % 68719476736 = 1955048825 at hy
  unfold Ext Y
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.pow_add]
  change ∃ j < 2 ^ d, y % (68719476736 * 2 ^ d) = 1955048825 + 68719476736 * j
  have hm:=Nat.mod_mod_of_dvd y (Nat.dvd_mul_right 68719476736 (2^d))
  have hb:=Nat.mod_lt y (show 0<68719476736*2^d by positivity)
  refine ⟨y % (68719476736*2^d)/68719476736,?_,?_⟩ <;> omega
section
variable {Q:Nat}
def vp (Q:Nat) (M : ℕ) (A : List ℕ) (k : ℕ) : Prop :=
  ¬ vbe (bopM M) (uopM M) (Q &&& M) k (avMA M A)
def vdu (Q:Nat) (M : ℕ) (A : List ℕ) (K : ℕ) (req : List ℕ) : Prop :=
  ∀ (zs : List ℕ) (S : Finset ℕ), zs.length ≤ K → S ⊆ avMA M A → (∀ r ∈ req, r &&& M ∈ S) →
    ¬ va9 (bopM M) (uopM M) (Q &&& M) 0 zs S
theorem va0 {M K : ℕ} {A : List ℕ} (h : vdu Q M A K []) :
    vp Q M A K := by
  intro hb
  obtain ⟨zs, hle, S, hS, hpor⟩ := vcw hb
  exact h zs S hle hS (fun _ hr => nomatch hr) hpor
def vaw (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) : Bool :=
  let pairs := vas M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (vx K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K)) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (vdi M pairs lanes) &&
  A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)
theorem prove_rootFreeV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    (hchk : vaw Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vp Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vc0 M req l && va3 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd5 M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vdu Q M A K req := by
  unfold vaw at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vv, vdm,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vas M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcd M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    vde (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : va9 (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vm hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v5 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbg K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdg hwf_l (by omega)
  have hsub_bi := vh lanes.length (vx K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbc (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact vaz (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v6 hpairs hwf_l htr'
      rw [hl, vbi] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vas, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va3 m60 guard binit K l = true := by
    unfold va3
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vv]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v6 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vag hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va5 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc0 M req l = true := by
    simp only [vc0, List.all_eq_true, vv, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc0 M req l && va3 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := noptF_complete (avM_fn := fun M' => avMA M' A) ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vd5 M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem vb3 (M : ℕ) (p : List W → Bool) (L : List (List W)) :
    L.filter (fun l => vc0 M [] l && p l) = L.filter p := by
  have h : (fun l => vc0 M [] l && p l) = p := by
    funext l; simp [vc0]
  rw [h]
theorem prove_submatAV {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    (hchk : vaw Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vp Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va3 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd5 M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vp Q M A K := by
  refine va0 (prove_rootFreeV (req := []) hchk hL ?_)
  rw [vb3]; exact hRoots
def vbp (Q:Nat) (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) : Bool :=
  let pairs := vas M target (List.range NM)
  Nat.beq (Nat.land M vd) M &&
  Nat.beq target (Nat.land Q M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (vi lanes.length) &&
  Nat.beq binit (vx K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land Q p.1) 0 && !Nat.beq (Nat.land Q p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 (16 + K))
theorem checkNodeA_eqSV (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W)
    (A : List ℕ) :
    vaw Q M target ngoal m60 guard binit K lanes inpw A =
      (vbp Q M target ngoal m60 guard binit K lanes &&
      decide (inpw.map W.tt).Nodup &&
      inpw.all (vdi M (vas M target (List.range NM)) lanes) &&
      A.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
      inpw.all (fun w => (A.map (fun x => Nat.land x M)).contains w.tt)) := rfl
theorem vct {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (h : vbp Q M target ngoal m60 guard binit K lanes = true) :
    vaw Q M target ngoal m60 guard binit K lanes (vbf M target lanes A) A = true := by
  rw [checkNodeA_eqSV, h, Bool.true_and]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [vcq]; exact vcv _ _ List.nodup_nil
  · intro w hw
    obtain ⟨x, _, rfl, h0, h1⟩ := vbs hw
    exact veg (by rw [vv, vv, Nat.and_assoc, Nat.and_self]) h0 h1
  · intro x hx
    show (Nat.beq (Nat.land x M) 0 || Nat.beq (Nat.land x M) M ||
      ((vbf M target lanes A).map W.tt).contains (Nat.land x M)) = true
    rw [vcq]
    cases h0 : Nat.beq (Nat.land x M) 0
    · cases h1 : Nat.beq (Nat.land x M) M
      · simp only [Bool.false_or]
        apply List.contains_iff_mem.mpr
        apply (vck _ _ _).mpr
        left
        simp only [List.mem_filter, List.mem_map, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨⟨x, hx, rfl⟩, h0, h1⟩
      · simp
    · simp
  · intro w hw
    obtain ⟨x, hx, rfl, _, _⟩ := vbs hw
    exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
theorem va {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbp Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vp Q p.1 A (p.2 - 1))
    (hRoots : (((vbf M target lanes A).sublists.filter (va3 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd5 M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vp Q M A K :=
  prove_submatAV (vct hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125265__k15_aux
namespace PEqualNP.Outside.V_meta_125265__k15_aux
abbrev V (M T : Nat) (A:List Nat) (k:Nat) :=
 ¬vbe (bopM M) (uopM M) T k (avMA M A)
def vt (code M M' T T':Nat) (A A':List Nat):Bool :=
 let f:=vl (vfl code)
 f M == M' && f T == T' && decide ((avMA M A).image f = avMA M' A')
lemma vtr (code:Nat) {M M' T T' k:Nat} {A A':List Nat} (h:vt code M M' T T' A A'=true)
   (l:V M' T' A' k):V M T A k:=by
 simp only [vt,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 intro hb
 have t:=permGateWord_build (vfl code) M T k (avMA M A) hb
 rw [h.1.1,h.1.2,h.2] at t
 exact l t
def Cut (d j:Nat) (U:List Nat):Prop :=
 ∀ y zs,y &&& Ext d=Y j → zs.length≤14 →
 ¬vk (bopM (Ext d)) (uopM (Ext d)) y zs U.toFinset
def vg5 (d j m k:Nat) (U:List Nat):Bool:=
 (m &&& Ext d == m) && (Y j &&& m != 0) && (Y j &&& m != m) &&
 decide (14≤k+(U.toFinset.filter (fun w=>vf m w=true)).card)
lemma vcut {d j m k:Nat} {U:List Nat} (h:vg5 d j m k U=true) (l:V m (Y j &&& m) U k):Cut d j U:=by
 simp only [vg5,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
 obtain ⟨⟨⟨sub,h0⟩,h1⟩,len⟩:=h
 intro y zs hy hl tr
 have eq:y &&& m=Y j &&& m:=by rw [←hy,Nat.and_assoc,Nat.and_comm (Ext d),sub]
 have hinv : ∀ w ∈ U.toFinset, vn m (avMA m U) (w &&& m) := by
   intro w hw
   by_cases e:w &&& m=0
   · exact Or.inl e
   by_cases e':w &&& m=m
   · exact Or.inr (Or.inl e')
   exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr
     ⟨w,List.mem_toFinset.mp hw,rfl⟩),e,e'⟩))
 obtain ⟨n,hn,hb⟩:=vae sub (by rw [eq];exact h0) (by rw [eq];exact h1) zs _ _ tr hinv
 rw [eq] at hb
 exact l (vb2 hb (by omega))
lemma vah (a d:Nat) (U:List Nat) (f:Nat → Nat)
    (sub:vd &&& Ext d=vd)
    (ok:(inpA a).all (fun w=> f (w &&& vd) &&& vd == w &&& vd)=true)
    (eq: (avMA vd (inpA a)).image f=U.toFinset)
    (all:∀j∈List.range (2^d),Cut d j U):root a:=by
 intro zs S hl hS req tr
 have es : S = avMA vd (inpA a) := by
   apply Finset.Subset.antisymm hS
   intro x hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hx
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hx
   exact req w hw
 have hok:∀x∈S,f x &&& vd=x:=by
   intro x hx
   have hu:=hS hx
   simp only [avMA,Finset.mem_filter,List.mem_toFinset,List.mem_map] at hu
   obtain ⟨⟨w,hw,rfl⟩,_,_⟩:=hu
   exact beq_iff_eq.mp (List.all_eq_true.mp ok w hw)
 obtain ⟨y,vs,hy,hv,ht⟩:=ext_trace sub zs S f (vm tr) hok
 have et:vg &&& vd=vg:=by decide +kernel
 rw [et] at hy
 obtain ⟨j,hj,e⟩:=ext_range d y hy
 rw [es,eq] at ht
 exact all j (List.mem_range.mpr hj) y vs e (by omega) ht
end PEqualNP.Outside.V_meta_125265__k15_aux
namespace PEqualNP.Outside.V_meta_125265__k15_aux
abbrev vdt:=Nat × Nat × List Nat
def vf5 (M T:Nat) (b:vdt):Prop:=
 b.1 &&& M=b.1 ∧ T &&& b.1≠0 ∧ T &&& b.1≠b.1 ∧ vp T b.1 b.2.2 b.2.1
def vfb (M T:Nat) (b:vdt):Bool:=
 let m:=b.1
 let t:=T &&& m
 let k:=b.2.1
 let q:=2^(vas m t (List.range NM)).length-1
 (m &&& M == m) && (t != 0) && (t != m) && vbp T m t (m ^^^ t) q 0 0 k [] &&
 (((vbf m t [] b.2.2).sublists.filter (va3 q 0 0 k)).map
   (fun l => (⟨0, Nat.sub 0 (sumC l), l⟩:St))).all (fun (s:St)=> !vd5 m t (m ^^^ t) q 0 k s.ls s.pz s.ws)
lemma verifiedB {M T} {b:vdt} (h:vfb M T b=true):vf5 M T b:=by
 simp only [vfb,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
 obtain ⟨⟨⟨⟨hs,h0⟩,h1⟩,hk⟩,hv⟩:=h
 exact ⟨hs,h0,h1,va hk vc hv⟩
def evB (b:vdt) (k:Nat) (ws:List W):Bool:=
 let words:=ws.map W.tt
 (Nat.ble k (b.2.1+(words.filter (vf b.1)).length)) &&
 words.all (fun x=>vf b.1 x || b.2.2.contains (x &&& b.1))
def Safe (M T:Nat) (f:Nat → List W → Bool):Prop:=
 ∀ k ws zs,(ws.map W.tt).Nodup → vk (bopM M) (uopM M) T zs (ws.map W.tt).toFinset →
 zs.length≤k → f k ws=false
lemma safeB {M T} {b:vdt} (h:vf5 M T b):Safe M T (evB b):=by
 intro k ws zs nd tr hl
 cases he:evB b k ws with
 | false=>rfl
 | true=>
  exfalso
  simp only [evB,Bool.and_eq_true,Nat.ble_eq,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] at he
  obtain ⟨hs,h0,h1,hb⟩:=h
  let xs:=ws.map W.tt
  have inv:∀x∈xs.toFinset,vn b.1 (avMA b.1 b.2.2) (x &&& b.1):=by
   intro x hx
   by_cases e:x &&& b.1=0
   · exact Or.inl e
   by_cases g:x &&& b.1=b.1
   · exact Or.inr (Or.inl g)
   rcases he.2 x (List.mem_toFinset.mp hx) with a|a
   · rcases (vq _ _).mp a with a|a <;> contradiction
   · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
       (List.mem_map.mpr ⟨_,a,by rw [Nat.and_assoc,Nat.and_self]⟩),e,g⟩))
  have eq: (xs.filter (vf b.1)).toFinset=xs.toFinset.filter (fun w=>vf b.1 w=true):=by
    ext y;simp
  have cnt:= List.toFinset_card_of_nodup (nd.filter (vf b.1))
  change (xs.filter (vf b.1)).toFinset.card=_ at cnt
  rw [eq] at cnt
  obtain ⟨n,hn,hv⟩:=vae hs h0 h1 zs xs.toFinset _ tr inv
  rw [cnt] at hn
  exact hb (vb2 hv (by omega))
inductive vcs where
| leaf : vdt → vcs
| branch : Nat → vcs → vcs → vcs
def vdb (M T:Nat):vcs → Bool
| .leaf b => vfb M T b
| .branch _ l r => vdb M T l && vdb M T r
def vfv (x:Nat):vcs → vdt
| .leaf b => b
| .branch n l r => if x < Nat.shiftLeft 1 n then vfv x l else vfv x r
lemma goodPick {M T} (t:vcs) (x:Nat) (h:vdb M T t=true):vf5 M T (vfv x t):=by
 induction t with
 | leaf b=>exact verifiedB h
 | branch a l r il ir =>
  simp only [vdb,Bool.and_eq_true] at h
  simp only [vfv];split
  · exact il h.1
  · exact ir h.2
def vg4 : vcs → List vdt
 | .leaf x => [x]
 | .branch _ a b => vg4 a ++ vg4 b
def vdc (f:Nat → List W → Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
    (fun _ _ ws => vb9 target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
        (fun _ _ ws => vbk target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → ℕ → List W → Bool)
            (fun _ _ ws => vcl cell target ngoal ws)
            (fun k2 _ ls pz ws => Bool.rec (motive:=fun _=>Bool) (veu cell target m60 guard (Nat.succ (Nat.succ k2)) ih ls pz ws) false (f (k2+3) ws))
            k1)
        k)
theorem vetoF_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {f:Nat → List W → Bool} (safe:Safe M target f) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      vbc avM_fn lanes k pz ws →
      va9 (bopM M) (uopM M) target ls zs (ws.map W.tt).toFinset →
      zs.length ≤ k →
      vdc f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) k ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := vaf hnd hpor
    simp [vdc, vco, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls pz zs ws hnd _ _ hpor hle
      exact vbl hnd (vm hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls pz zs ws hnd hwf _ hpor hle
        exact vce hnd (fun w hw => (hwf w hw).sub) ht0 ht1 (vm hpor) hle
      | succ k =>
        intro ls pz zs ws hnd hwf hinv hpor hle
        change Bool.rec (motive:=fun _=>Bool) (veu M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdc f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ls pz ws) false (f (k+3) ws) = true
        rw [safe _ _ _ hnd (vm hpor) hle]
        dsimp only
        have hst := ven M target (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)
          (vdc f M target (M ^^^ target) (2 ^ pairs.length - 1) (vi lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [vco, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ := veh hp hL_ok hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.ls c.pz zs' c.ws hnc hwfc hinvc hporc hle'⟩
section
variable {Q:Nat}
theorem prove_rootFreeVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A req : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vaw Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vp Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (fun l => vc0 M req l && va3 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdc f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vdu Q M A K req := by
  unfold vaw at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, vv, vdm,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK13⟩, hL_chk⟩,
    hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := vas M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := vcd M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ vbe (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avMA p.1 A) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = Q &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 16 + K := by
    intro p hp
    have hc := hL_chk p hp
    exact ⟨hc.1.2, hc.2⟩
  intro zs S hzs_le hS_sub hreq hpor
  rw [← ht_eq] at hpor
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup := by
    have hsubl : (l.map W.tt).Sublist (inpw.map W.tt) := List.Sublist.map W.tt List.filter_sublist
    exact hnd_inpw.sublist hsubl
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    vde (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMA, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : va9 (bopM M) (uopM M) target 0 zs (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := vm hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := v5 htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := vbg K lanes (by omega)
    (fun p hp => ⟨(hL_bnd p hp).1, by have := (hL_bnd p hp).2; omega⟩)
  have hsc := vdg hwf_l (by omega)
  have hsub_bi := vh lanes.length (vx K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : vbc (fun M' => avMA M' A) lanes K (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, avMA (lanes.getD idx (0, 0)).1 A, Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]
    exact vaz (avM_fn := fun M' => avMA M' A) hL_props hl_nd hwf_l hinv_l htr' hzs_le
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := v6 hpairs hwf_l htr'
      rw [hl, vbi] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, v9] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, vas, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : va3 m60 guard binit K l = true := by
    unfold va3
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, vv]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact v6 hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact vag hpairs hl_nd hwf_l htr' hzs_le (Nat.beq_eq.mp hlen)
    · split_ifs with h
      · rw [hm60]; exact va5 hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hreq_l : vc0 M req l = true := by
    simp only [vc0, List.all_eq_true, vv, List.contains_iff_mem]
    intro r hr
    have hrS := hreq r hr
    rw [← hl_fs] at hrS
    exact List.mem_toFinset.mp hrS
  have hl_root : l ∈ inpw.sublists.filter (fun l => vc0 M req l && va3 m60 guard binit K l) :=
    List.mem_filter.mpr ⟨hl_sub, by simp [hreq_l, hok]⟩
  have h1 := vetoF_complete (avM_fn := fun M' => avMA M' A) safe ht0 ht1 hpairs hL_props K 0
    (binit - sumC l) zs l hl_nd hwf_l hinv_l hpor' hzs_le
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !vdc f M target ngoal m60 guard K 0 (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submatAVX {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vaw Q M target ngoal m60 guard binit K lanes inpw A = true)
    (hL : ∀ p ∈ lanes, vp Q p.1 A (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (va3 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdc f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vp Q M A K := by
  refine va0 (prove_rootFreeVX (req := []) safe hchk hL ?_)
  rw [vb3]; exact hRoots
theorem va8 {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    {f:Nat → List W → Bool} (safe:Safe M target f) (hchk : vbp Q M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vp Q p.1 A (p.2 - 1))
    (hRoots : (((vbf M target lanes A).sublists.filter (va3 m60 guard binit K)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdc f M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vp Q M A K :=
  prove_submatAVX safe (vct hchk) hL hRoots
end
end PEqualNP.Outside.V_meta_125265__k15_aux
namespace PEqualNP.Outside.V_meta_125265__k15_aux
section
variable {Q:Nat}
end
def vdr (x:Nat):List Nat → Bool :=
 List.rec (motive:=fun _=>Bool) false (fun y _ tail=> Bool.rec (motive:=fun _=>Bool) tail true (Nat.beq x y))
lemma allowedBeq (x:Nat) (ys:List Nat):vdr x ys=ys.contains x:=by
 induction ys with
 | nil=>rfl
 | cons y t ih=>
   change Bool.rec (motive:=fun _=>Bool) (vdr x t) true (Nat.beq x y)=_
   by_cases e:x=y
   · subst y; simp
   · have h:Nat.beq x y=false:=by cases hx:Nat.beq x y <;> simp_all [Nat.beq_eq]
     rw [h];simp [ih,e]
def scn (m:Nat) (pool:List Nat) (ws:List W):Nat → Bool :=
 List.rec (motive:=fun _=>Nat → Bool) (fun k=>Nat.beq k 0)
   (fun w _ ih k=> st (Nat.land w.tt m) fun x=>
      Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (ih k) (vdr x pool))
        (ih (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m))) ws
lemma scn_ok (m:Nat) (pool:List Nat) (ws:List W):∀k,scn m pool ws k=true →
 k≤((ws.map W.tt).filter (vf m)).length ∧
 (ws.map W.tt).all (fun x=>vf m x || pool.contains (x &&& m))=true:=by
 induction ws with
 | nil=>intro k h;change Nat.beq k 0=true at h;simp [Nat.eq_of_beq_eq_true h]
 | cons w t ih=>
   intro k h
   change st (Nat.land w.tt m) (fun x=>Bool.rec (motive:=fun _=>Bool)
        (Bool.rec (motive:=fun _=>Bool) false (scn m pool t k) (vdr x pool))
        (scn m pool t (Nat.sub k 1)) (orB (Nat.beq x 0) (Nat.beq x m)))=true at h
   rw [vd0,vv] at h
   have hh:orB (Nat.beq (w.tt &&& m) 0) (Nat.beq (w.tt &&& m) m)=vf m w.tt:=by
     apply Bool.eq_iff_iff.mpr
     simp [vbt,vf]
   rw [hh,allowedBeq] at h
   cases hf:vf m w.tt with
   | true=>
     rw [hf] at h
     obtain ⟨hl,ok⟩:=ih _ h
     simp only [List.map_cons,List.filter_cons,hf,↓reduceIte,List.length_cons,List.all_cons,Bool.true_or,Bool.true_and,ok,and_true]
     change k - 1 ≤ _ at hl
     omega
   | false=>
     cases hg:pool.contains (w.tt &&& m) <;> rw [hf,hg] at h
     · contradiction
     · obtain ⟨hl,ok⟩:=ih _ h
       simp only [List.map_cons,List.filter_cons,hf,Bool.false_eq_true,↓reduceIte,List.all_cons,hg,Bool.false_or,Bool.true_and,ok,and_true]
       exact hl
def vgg (t:vcs) (key:Nat → List W → Nat) (k:Nat) (ws:List W):Bool:=
 st (key k ws) fun x=>Bool.rec (motive:=fun _=>Bool)
   (let b:=vfv x t;scn b.1 b.2.2 ws (Nat.sub k b.2.1)) false (Nat.beq x 0)
lemma vc9 {M T} {t:vcs} (key:Nat → List W → Nat) (h:vdb M T t=true):
 Safe M T (vgg t key):=by
 intro k ws zs nd tr hl
 unfold vgg
 rw [vd0]
 cases Nat.beq (key k ws) 0
 · let b:=vfv (key k ws) t
   change scn b.1 b.2.2 ws (k-b.2.1)=false
   cases hh:scn b.1 b.2.2 ws (k-b.2.1)
   · rfl
   · have hv:=scn_ok _ _ _ _ hh
     have he:evB b k ws=true:=by
       simp only [evB,Bool.and_eq_true,Nat.ble_eq]
       exact ⟨by omega,hv.2⟩
     have hg:=safeB (goodPick t (key k ws) h) k ws zs nd tr hl
     rw [he] at hg;contradiction
 · rfl
def sumgrade (f:Nat → Nat):List W → Nat:=
 List.rec (motive:=fun _=>Nat) 0 (fun w _ prev => Nat.add (stT w.tt f) prev)
end PEqualNP.Outside.V_meta_125265__k15_aux
namespace PEqualNP.Outside.V_meta_125265__k15_aux
abbrev vgFullK : Nat := 14
abbrev vdh := Nat × Nat × Nat

def vgCutEntryCheck (d K : Nat) (A : List Nat) (b : vdh) : Bool :=
  (b.1 &&& Ext d == b.1) && (b.2.1 != 0) && (b.2.1 != b.1) &&
    decide (K ≤ b.2.2 + (A.toFinset.filter (fun w => vf b.1 w = true)).card)

def vch (d K : Nat) (A : List Nat) (L : List vdh) : Bool :=
  L.all (vgCutEntryCheck d K A) &&
    (List.range (2^d)).all (fun j => L.any (fun b => Y j &&& b.1 == b.2.1))

lemma v4 {d : Nat} {A : List Nat} {L : List vdh}
    (checked : vch d vgFullK A L = true)
    (pairs : ∀ b ∈ L, V b.1 b.2.1 A b.2.2) :
    ∀ j ∈ List.range (2^d), Cut d j A := by
  simp only [vch,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq] at checked
  intro j hj
  obtain ⟨b,hb,eq⟩:=checked.2 j hj
  apply vcut (m := b.1) (k := b.2.2)
  · unfold vg5
    rw [eq]
    exact checked.1 b hb
  · rw [eq]; exact pairs b hb

def vgEarlyLoop (top rep mask p q r s t hi : Nat) : List W → Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat)
    (fun hits score => Nat.land (Nat.shiftRight hits (top - 10)) score)
    (fun w _ next hits score =>
      stT (Nat.land mask (Nat.mul w.tt rep)) fun v =>
      stT (Nat.lor (Nat.sub hi v) (Nat.sub hi (Nat.xor v mask))) fun flat =>
      stT (Nat.lor (Nat.lor (Nat.sub hi (Nat.xor v p)) (Nat.sub hi (Nat.xor v q)))
                (Nat.lor (Nat.sub hi (Nat.xor v r)) (Nat.sub hi (Nat.xor v s)))) fun good =>
      stT (Nat.land hits (Nat.lor (Nat.lor flat good) (Nat.sub hi (Nat.xor v t)))) fun live =>
        Bool.rec (motive := fun _ => Nat)
          (next live (Nat.add score (Nat.shiftRight (Nat.land hi flat) top))) 0
          (Nat.beq live 0))

def vbm (top rep mask p q r s t lb kj : Nat) (ws : List W) : Nat :=
  stT (Nat.shiftLeft rep top) fun hi =>
    vgEarlyLoop top rep mask p q r s t hi ws hi (Nat.add lb (Nat.mul rep (Nat.sub 1024 kj)))

abbrev vaq := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def vbu {α : Type} (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → α)
    (d : vaq) : α :=
  match d with
  | (a,b,c,e,g,h,i,j) => f a b c e g h i j

def vez (pitch i : Nat) (d : vaq) : vdt :=
  vbu (fun _ m a b c e g k =>
    let read := fun x => (Nat.shiftRight x (pitch*i)) &&& (Nat.shiftLeft 1 pitch - 1)
    (read m, read k, [read a, read b, read c, read e, read g].filter (· != 0))) d

def vb1 (pitch : Nat) (d : vaq) : Nat → Nat → Nat → vcs
  | 0, l, _ => .leaf (vez pitch l d)
  | k+1, l, r =>
    if r ≤ l+1 then .leaf (vez pitch l d)
    else
      let mid := (l+r)/2
      .branch (pitch*mid) (vb1 pitch d k l mid) (vb1 pitch d k mid r)

abbrev vby (pitch count height : Nat) (d : vaq) :=
  vb1 pitch d height 0 count

lemma vgStock {m t k : Nat} {a b : List Nat}
    (sub : avMA m a ⊆ avMA m b) (h : V m t b k) : V m t a k := by
  intro trace
  exact h (vbw trace sub)
lemma vb (code : Nat) {m t m' t' k : Nat} {a b : List Nat}
    (h : V m' t' b k) (p : vt code m m' t t' a b = true) : V m t a k :=
  vtr code p h
lemma v3 {m t k : Nat} {a b : List Nat}
    (h : decide (avMA m a ⊆ avMA m b) = true) (p : V m t b k) : V m t a k :=
  vgStock (of_decide_eq_true h) p
theorem engine_credit_grayboywilliams_bose317_V_meta_125476_k15_Apache2 : True := trivial
lemma vQ {M T K : Nat} {A : List Nat} (n q g b : Nat) (L : List (Nat × Nat))
    (h1 : vbp T M T n q g b K L = true)
    (h2 : ∀ p ∈ L, vp T p.1 A (p.2 - 1))
    (h3 : (((vbf M T L A).sublists.filter (va3 q g b K)).map
      (fun l => (⟨0, Nat.sub b (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd5 M T n q g K s.ls s.pz s.ws) = true) :
    V M T A K := by
  have hTM : T &&& M = T := by
    unfold vbp at h1
    simp only [Bool.and_eq_true, Nat.beq_eq, vv] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ht⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h1
    exact ht.symm
  have h := va (Q := T) (M := M) (A := A) (K := K) (target := T) (ngoal := n) (m60 := q) (guard := g) (binit := b) (lanes := L) h1 h2 h3
  unfold vp at h
  rwa [hTM] at h
lemma vQ8 {M T K : Nat} {A : List Nat} (n q g b : Nat) (L : List (Nat × Nat))
    {f : Nat → List W → Bool} (safe : Safe M T f)
    (h1 : vbp T M T n q g b K L = true)
    (h2 : ∀ p ∈ L, vp T p.1 A (p.2 - 1))
    (h3 : (((vbf M T L A).sublists.filter (va3 q g b K)).map
      (fun l => (⟨0, Nat.sub b (sumC l), l⟩ : St))).all
      (fun (s : St) => !vdc f M T n q g K s.ls s.pz s.ws) = true) :
    V M T A K := by
  have hTM : T &&& M = T := by
    unfold vbp at h1
    simp only [Bool.and_eq_true, Nat.beq_eq, vv] at h1
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, ht⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h1
    exact ht.symm
  have h := va8 (Q := T) (M := M) (A := A) (K := K) (target := T) (ngoal := n) (m60 := q) (guard := g) (binit := b) (lanes := L) safe h1 h2 h3
  unfold vp at h
  rwa [hTM] at h
theorem vaR {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {A : List ℕ}
    (hchk : vbp vg M target ngoal m60 guard binit K lanes = true)
    (hL : ∀ p ∈ lanes, vp vg p.1 A (p.2 - 1))
    (hRoots : (((vbf M target lanes A).sublists.filter (fun l => vc0 M A l && va3 m60 guard binit K l)).map
      (fun l => (⟨0, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun (s : St) => !vd5 M target ngoal m60 guard K s.ls s.pz s.ws) = true) :
    vc2 M A K A :=
  prove_rootFreeV (Q := vg) (req := A) (vct (Q := vg) hchk) hL hRoots
def vfj : List Nat := [2015, 2031, 2039, 2043, 2045, 2046, 2047, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4063, 4079, 4087, 4091, 4093, 4094, 4095]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finish (ha:∀a∈vfj,root a):vci vd 14 :=
 subRefute_of_all (coverTop (masks:=vfj) (by decide +kernel) ha)
lemma u0 : V 255 107 [12,48,170,192] 5 := vQ 148 32767 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u1 : V 255 75 [12,48,170,192] 5 := vQ 180 65535 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u2 : V 511 119 [56,146,292,448] 5 := vQ 392 262143 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u3 : V 4095 823 [56,448,1170,2340,3584] 8 := vQ 3272 34359738367 133152 141474 [(2925,6),(1755,6),(3647,6)] (by decide +kernel) (bc (vb 0x430840c610714918a1cc u0 rfl) (bc (vb 0x840c510714818a1cb u1 rfl) (bc (vb 0x18a1cb20c u2 rfl) vc))) (by decide +kernel)
lemma u4 : V 511 117 [56,146,292,448] 6 := vQ 394 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u5 : V 511 101 [56,146,292,448] 5 := vQ 410 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u6 : V 511 309 [56,146,292,448] 5 := vQ 202 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u7 : V 255 73 [12,48,170,192] 4 := vQ 182 32767 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u8 : V 4095 821 [56,448,1170,2340,3584] 8 := vQ 3274 68719476735 545392672 596256929 [(3647,7),(2925,6),(4039,6),(511,6),(1755,5)] (by decide +kernel) (bc (vb 0x18a1cb20c u4 rfl) (bc (vb 0x430840c610714918a1cc u0 rfl) (bc (vb 0xc710814918a1cb20c u5 rfl) (bc (v3 rfl u6) (bc (vb 0x840c510714818a1cb u7 rfl) vc))))) (by decide +kernel)
lemma u9 : V 4095 397 [240,546,1092,2184,3840] 6 := vQ 3698 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u10 : V 255 237 [34,68,136,240] 5 := vQ 18 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u11 : V 63 9 [12,42,48] 4 := vQ 54 255 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u12 : V 63 27 [12,42,48] 4 := vQ 36 255 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq13 : vaq := (0x800040002000100008000400020001,0x4602377556176800e283b24265e1be5050,0x600003404044800000110024001a00050,0x4000034010110800820222022080884040,0x4400111116000800a28002400101b05000,0x222016160000028030000141140000,0x3400000000000000000001e0000000,0x18001c000e0003000300010000e0003)
def vzk13 : Nat → List W → Nat := vbu (vbm 16) vzq13
def vzt13 : vcs := vby 17 8 3 vzq13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo13 : vdb 65535 6381 vzt13 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u13 : V 65535 6381 [240,3840,8738,17476,34952,61440] 10 := vQ8 59154 0xffffffffffffffff 142971416741920 165309592778849 [(56797,9),(48059,9),(28791,7),(45243,7),(65295,7),(255,6),(819,5),(20565,5)] (vc9 vzk13 vzo13) (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28f2d0310 u3 rfl) (bc (vb 0x840c51061481891ca20c24d28e2d0350 u8 rfl) (bc (vb 0xc510614718d1ce20f u4 rfl) (bc (vb 0x840c510614818d1ce21030e u4 rfl) (bc (vb 0x10914a18b1cc20d24e28f2d0 u9 rfl) (bc (v3 rfl u10) (bc (vb 0x850c610914a u11 rfl) (bc (vb 0x430850c710d14f18d u12 rfl) vc)))))))) (by decide +kernel)
lemma u14 : V 4095 429 [240,546,1092,2184,3840] 7 := vQ 3666 68719476735 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u15 : V 4095 789 [56,448,1170,2340,3584] 7 := vQ 3306 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u16 : V 511 103 [56,146,292,448] 5 := vQ 408 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq17 : vaq := (0x2000100008000400020001000080004000200010000800040002000100008000400020001,0x13212def4381b0c0c4e06c803b4062242e8aa00ddd52b1a01dcde1dc80b378373c3b860600033,0x120000f0001808080006000300060000280a0000d000180088801c0002200300038000600022,0x110100e2010110c000006c800040000008888004444220201100404480002032282a840400030,0x12000444418190c0c0404480084040002c0a00088d0280001c0081c8808040043033060000000,0x88803800000008008802a00002022000008d80280a01dc1011080b050153c00000000000,0xd000000000000000000000000000000000d000000000001e000000078000000000000000,0x80007000300014000c00060001800180006000700030001c000e000600038001c00060003)
def vzk17 : Nat → List W → Nat := vbu (vbm 16) vzq17
def vzt17 : vcs := vby 17 18 5 vzq17
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo17 : vdb 65535 7341 vzt17 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u17 : V 65535 7341 [240,3840,8738,17476,34952,61440] 10 := vQ8 58194 0xffffffffffffffff 142971416741920 165309609289825 [(56797,9),(48059,9),(61695,8),(30583,8),(47883,6),(53469,6),(21765,5),(819,5)] (vc9 vzk17 vzo17) (by decide +kernel) (bc (vb 0x430840c910b14c18b1cb20b24d28f2d030f390 u3 rfl) (bc (vb 0x840c51061481891ca20c24d28e2d0350 u8 rfl) (bc (vb 0x20d24e28f2d0 u14 rfl) (bc (vb 0xc51061471891ca20b24d28e2cf30e u15 rfl) (bc (vb 0x840c910a14c18d1ce2102502d0310350 u5 rfl) (bc (vb 0x430840c510714818d1cf210 u16 rfl) (bc (vb 0x430890cb10d14f u12 rfl) (bc (vb 0x850c610914a u11 rfl) vc)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u18 : V 511 117 [7,146,292,448] 7 := vQ 394 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u19 : V 4095 425 [15,546,1092,2184,3840] 8 := vQ 3670 34359738367 32 32 [(3003,8)] (by decide +kernel) (bc (vb 0x840c51061481891ca20c u18 rfl) vc) (by decide +kernel)
lemma u20 : V 511 99 [7,146,292,448] 6 := vQ 412 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u21 : V 255 103 [3,12,170,192] 5 := vQ 152 32767 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u22 : V 511 101 [7,146,292,448] 5 := vQ 410 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u23 : V 511 285 [7,56,146,292] 5 := vQ 226 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u24 : V 4095 797 [7,56,1170,2340,3584] 8 := vQ 3298 68719476735 8521760 9054369 [(4088,7),(2925,6),(4039,6),(511,6)] (by decide +kernel) (bc (vb 0x40450860c710814918a1cb20c u20 rfl) (bc (vb 0x430840c610714918a1cc u21 rfl) (bc (vb 0xc710814918a1cb20c u22 rfl) (bc (v3 rfl u23) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u25 : V 4095 909 [7,56,1170,2340,3584] 8 := vQ 3186 68719476735 32 32 [(4039,8)] (by decide +kernel) (bc (vb 0xc710814918a1cb20c u18 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u26 : V 4095 2649 [15,240,546,1092,2184] 8 := vQ 1446 68719476735 32 32 [(3003,8)] (by decide +kernel) (bc (vb 0x840c910a14c18a1cc20c24c u18 rfl) vc) (by decide +kernel)
lemma u27 : V 255 101 [3,12,170,192] 5 := vQ 154 65535 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u28 : V 65535 6745 [15,240,8738,17476,34952,61440] 10 := vQ 58790 9223372036854775807 34905131040 39250696289 [(65295,9),(56797,9),(48059,9),(4095,9),(30576,7),(13107,6)] (by decide +kernel) (bc (vb 0x10914a18b1cc20d24e28f2d0 u19 rfl) (bc (vb 0x430840c51071481891cb20c24d28f2d0310 u24 rfl) (bc (vb 0x840c51061481891ca20c24d28e2d0350 u25 rfl) (bc (v3 rfl u26) (bc (vb 0x50470860c910b14a18d1cf20e24b28d u20 rfl) (bc (vb 0x850c610914a18d1ce u27 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u29 : V 511 270 [7,146,292,448] 7 := vQ 241 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u30 : V 255 201 [34,68,136,240] 5 := vQ 54 65535 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u31 : V 255 158 [15,34,68,136] 5 := vQ 97 32767 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u32 : V 511 430 [7,146,292,448] 5 := vQ 81 262143 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u33 : V 65535 7326 [15,3840,8738,17476,34952,61440] 10 := vQ 58209 0xffffffffffffffff 2233928386592 2513169168545 [(48059,9),(1911,8),(56784,7),(53469,7),(4080,6),(255,6),(3549,6)] (by decide +kernel) (bc (vb 0x50460880c51061891ca20c24d28e2d0350 u8 rfl) (bc (vb 0xc51061471891ca20b24b u29 rfl) (bc (vb 0x50470880c910b14c18d1cf2102cd30f390 u4 rfl) (bc (vb 0x50470880c510814818d1cf210 u4 rfl) (bc (vb 0x50460870c810914a18b1cc u30 rfl) (bc (v3 rfl u31) (bc (vb 0x430840c51071481891cb20c28c u32 rfl) vc))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u34 : V 511 273 [7,56,146,292] 7 := vQ 238 262143 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u35 : V 4095 3241 [15,240,546,1092,2184] 8 := vQ 854 68719476735 32 32 [(1911,8)] (by decide +kernel) (bc (vb 0xc51061471891ca20b24b u34 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u36 : V 4095 3173 [7,56,448,1170,2340] 8 := vQ 922 68719476735 32 32 [(4039,8)] (by decide +kernel) (bc (vb 0xca10b14c u18 rfl) vc) (by decide +kernel)
lemma u37 : V 4095 2165 [7,56,448,1170,2340] 7 := vQ 1930 68719476735 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u38 : V 65535 49577 [15,240,3840,8738,17476,34952] 10 := vQ 15958 9223372036854775807 545392672 579475553 [(65295,9),(61695,9),(56797,9),(30576,8),(48059,8)] (by decide +kernel) (bc (vb 0x4310d14f18e1d024b34f u19 rfl) (bc (vb 0x20d24e28f2d0 u35 rfl) (bc (vb 0x430840c51071481891cb20c24d28f2d0310 u36 rfl) (bc (vb 0x904a08b0c510614718d1ce20f24f28f30f34f u34 rfl) (bc (vb 0x840c51061481891ca20c24d28e2d0350 u37 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u39 : V 4095 814 [7,56,448,1170,2340] 8 := vQ 3281 68719476735 32 32 [(4039,8)] (by decide +kernel) (bc (vb 0xca10b14c u29 rfl) vc) (by decide +kernel)
lemma u40 : V 511 117 [7,56,146,292] 6 := vQ 394 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u41 : V 255 28 [15,34,68,136] 5 := vQ 227 32767 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u42 : V 511 118 [7,56,146,292] 5 := vQ 393 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u43 : V 65535 7326 [15,240,3840,8738,17476,34952] 10 := vQ 58209 0xffffffffffffffff 2233928386592 2513169168545 [(48059,9),(30471,8),(56784,7),(53469,7),(39321,6),(65280,6),(56589,6)] (by decide +kernel) (bc (vb 0x840c51061481891ca20c24d28e2d0350 u39 rfl) (bc (vb 0xcd10e14f1891ca20b24d28e30f u29 rfl) (bc (vb 0x50470880c910b14c18d1cf2102cd30f390 u40 rfl) (bc (vb 0x50470880c510814818d1cf210 u40 rfl) (bc (vb 0x1004408c0c810d1501891cd20d310 u31 rfl) (bc (vb 0x904a08b0cc10d14e18f1d0 u41 rfl) (bc (vb 0x430840c910b14c18d1cf2102902d0310390 u42 rfl) vc))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u44 : V 4095 2217 [56,448,585,2340,3584] 8 := vQ 1878 34359738367 32 32 [(4039,8)] (by decide +kernel) (bc (vb 0x80490870cb10c14a1891c924b28c u34 rfl) vc) (by decide +kernel)
lemma u45 : V 511 169 [56,73,292,448] 6 := vQ 342 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u46 : V 511 340 [56,146,292,448] 5 := vQ 171 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u47 : V 4095 2649 [240,273,1092,2184,3840] 8 := vQ 1446 68719476735 133152 141473 [(1911,7),(3003,6),(3822,6)] (by decide +kernel) (bc (vb 0xc51061471891ca20b24b u45 rfl) (bc (vb 0x404808c1491881c920a24c u23 rfl) (bc (vb 0x20430840c610714818a1cb20c24b u46 rfl) vc))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u48 : V 4095 1193 [240,273,1092,2184,3840] 8 := vQ 2902 34359738367 32 32 [(1911,8)] (by decide +kernel) (bc (vb 0x60470850ca10b1491cb u34 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u49 : V 4095 1113 [240,273,1092,2184,3840] 7 := vQ 2982 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u50 : V 63 9 [12,21,48] 4 := vQ 54 255 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq51 : vaq := (0x2000100008000400020001,0x198ee0e0c8594015a1fe0eee,0x880e0004800400401e00444,0x110440408001001020220888,0x180880808019400080880e00,0xee0008808000101100ee0,0x1a0000000,0x6000700028000c000e0007)
def vzk51 : Nat → List W → Nat := vbu (vbm 16) vzq51
def vzt51 : vcs := vby 17 6 3 vzq51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo51 : vdb 65535 19033 vzt51 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u51 : V 65535 19033 [240,3840,4369,17476,34952,61440] 10 := vQ8 46502 9223372036854775807 34905131040 40341477473 [(30583,9),(4095,9),(65295,9),(61695,8),(60942,6),(13059,5)] (vc9 vzk51 vzo51) (by decide +kernel) (bc (vb 0xc51061471891ca20b24d28e2cf30e u44 rfl) (bc (v3 rfl u47) (bc (vb 0x10914a18b1cc20d24e28f2d0 u48 rfl) (bc (vb 0x20d24e28f2d0 u49 rfl) (bc (vb 0x204e08a0ca10f14b18a1d020c24e28f2cf390 u46 rfl) (bc (vb 0x890ca10d14e u50 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u52 : V 32767 18269 [992,1057,4228,8456,16912,31744] 9 := vQ 14498 18014398509481983 32 32 [(15855,9)] (by decide +kernel) (bc (vb 0x404e08910b18e1cc20e24e28d u24 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u53 : V 32767 1885 [992,1057,4228,8456,16912,31744] 9 := vQ 30882 72057594037927935 32 32 [(24311,9)] (by decide +kernel) (bc (vb 0x504f08a0c510b18f1cc20f28d u24 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u54 : V 65535 6573 [240,3840,4369,17476,34952,61440] 9 := vQ 58962 0xffffffffffffffff 32 32 [(61695,9)] (by decide +kernel) (bc (vb 0x405008810d14d1901ce20d24e28f2d0 u24 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u55 : V 65535 4525 [240,3840,4369,17476,34952,61440] 9 := vQ 61010 9223372036854775807 32 32 [(4095,9)] (by decide +kernel) (bc (vb 0x404c08810914918c1ca u24 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u56 : V 65535 2270 [240,3840,8738,17476,34952,61440] 8 := vQ 63265 9223372036854775807 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u57 : V 65535 6637 [240,3840,4369,17476,34952,61440] 8 := vQ 58898 9223372036854775807 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u58 : V 4095 222 [240,546,1092,2184,3840] 6 := vQ 3873 68719476735 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u59 : V 4095 629 [56,448,585,2340,3584] 6 := vQ 3466 68719476735 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u60 : V 4095 2270 [240,546,1092,2184,3840] 6 := vQ 1825 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq61 : vaq := (0x200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x7bc0618e039c70a00919d0340246a0003180d038300c007a8603d472a00580e50800c60340b780f3b8029cc01ce65ec0a000318058d4c600a,0x31800084008420000800d0340006000010805010000c001084008420a00100210800060000b0000380001c0000e002c00000210000c006000,0x5280218c010840200801d000004200003000902010040022800114422004004500004201401280421000840004e0108020003000084042008,0x78004180021c00a000084010024200000000d0003000006280021402a00000e00000c20240948052900284001084148020000000401084000,0x6000029c2000001080200242800000000000000000780003c000000000000000000340000080200294801c2042008000000058c0c0000,0x380000000000000000000000000000000000000000000000000000000000000000000f08000000000005c0000000000000000000,0xa000050000300000c0000c000050000180001000006000060000300001000008000030000380001c0000c000060000300000c0000c00004)
def vzk61 : Nat → List W → Nat := vbu (vbm 20) vzq61
def vzt61 : vcs := vby 21 22 5 vzq61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo61 : vdb 1048575 51037 vzt61 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u61 : V 1048575 51037 [992,31744,33825,135300,270600,541200,1015808] 11 := vQ8 997538 0xfffffffffffffffffffffffff 9150170671482912 10293939823581281 [(32767,10),(1016831,10),(777975,10),(507375,10),(1014750,9),(913275,9),(984030,7),(372075,7),(31710,7)] (vc9 vzk61 vzo61) (by decide +kernel) (bc (v3 rfl u52) (bc (vb 0x2902d1312353394 u53 rfl) (bc (vb 0xc51061471881ca20b24c28d2cf3103513923d4412454 u54 rfl) (bc (vb 0x1061471881c920b24c28d2ce3103513923d3413453 u55 rfl) (bc (vb 0x20430840c51071481891ca20c24d28e2cf3113523933d4413453 u56 rfl) (bc (vb 0x840c51061471891ca20b24c28e2cf3103513933d4 u57 rfl) (bc (vb 0x20430840c51071481891ca2112522932d4 u58 rfl) (bc (vb 0x840c610714918b1cc20e2502912d33d1413 u59 rfl) (bc (vb 0x20430840c51071481891ca20c24d28e2cf30f34f u60 rfl) vc))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u62 : V 4095 597 [7,448,585,2340,3584] 8 := vQ 3498 34359738367 32 32 [(3647,8)] (by decide +kernel) (bc (vb 0x20430c510618b1cc20a24b28c u29 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u63 : V 4095 2477 [15,273,1092,2184,3840] 8 := vQ 1618 34359738367 32 32 [(1911,8)] (by decide +kernel) (bc (vb 0x20430c610714718a1cb u29 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u64 : V 4095 302 [7,448,1170,2340,3584] 7 := vQ 3793 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u65 : V 255 6 [3,48,170,192] 5 := vQ 249 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq66 : vaq := (0x2000100008000400020001,0x660ba3007980ccc0a06eba30,0x2200a00008800c00000e0a00,0x6008800020000cc000661010,0xaa2006000444020229810,0xb000078000000a008b000,0,0x60006000300014000c0006)
def vzk66 : Nat → List W → Nat := vbu (vbm 16) vzq66
def vzt66 : vcs := vby 17 6 3 vzq66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo66 : vdb 65535 6573 vzt66 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u66 : V 65535 6573 [15,3840,4369,17476,34952,61440] 10 := vQ8 58962 0xffffffffffffffff 585610922974906400 676826685765195873 [(61695,9),(30583,9),(4095,9),(61166,8),(48048,7),(45243,7),(4080,6),(3003,6),(26214,6),(28784,5)] (vc9 vzk66 vzo66) (by decide +kernel) (bc (vb 0x504d0850c81101481cf21024f28e2cd31034f u39 rfl) (bc (vb 0xc51061471891ca20b24d28e2cf30e u62 rfl) (bc (v3 rfl u63) (bc (vb 0x20430840c610714818a1cb20c24e28f2d034f u64 rfl) (bc (vb 0x805008c0c510d1491891ce20a24e2d0310350 u40 rfl) (bc (vb 0x80500840c510d1481881ce210 u40 rfl) (bc (vb 0x60470850c810a14b1891cc20b24b u30 rfl) (bc (vb 0x20840c614818a1c920c24c u32 rfl) (bc (vb 0x20430860c710a14b18e1cf24b28e u65 rfl) (bc (vb 0x604e0850cd10714f18f30e34f u11 rfl) vc)))))))))) (by decide +kernel)
lemma u67 : V 4095 3097 [15,273,1092,2184,3840] 6 := vQ 998 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u68 : V 4095 3116 [7,56,1170,2340,3584] 6 := vQ 979 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u69 : V 511 117 [7,56,73,292] 5 := vQ 394 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq70 : vaq := (0x200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001,0x1d0dcfbd07e841dd815674fb4e7e863ec30c6c003303ab93b320132003705d9d2e4ecaa00bbb00019bf401dcd06060,0x1c00d00880001800014000e00060003000c00030003800300012000400018000c0220000b000019100000800060,0xc01110280001c000220114008800440080800110088811120022000700888000ec88000bb000089540000c04040,0x808840402a8404400161440442a8210010c000000008b92232011000260088d04444a000111000182640088906000,0x11010c8d044041110110108808440422020c2000000222038000000000004404220200000888000003c00110100000,0x1c000f0007800000014000f00078003c000000000003800000000000000058002c00000000000000000001c0000000,0xc0007000300018000e0007000380018000a00030003800180006000500038001c00060007000180018000c0003)
def vzk70 : Nat → List W → Nat := vbu (vbm 16) vzq70
def vzt70 : vcs := vby 17 22 5 vzq70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo70 : vdb 65535 49577 vzt70 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u70 : V 65535 49577 [15,240,4369,17476,34952,61440] 10 := vQ8 15958 9223372036854775807 545392672 613300450 [(30576,8),(48048,7),(65295,7),(61166,7),(3003,6)] (vc9 vzk70 vzo70) (by decide +kernel) (bc (vb 0x60470850ce10f14d18a1cb24d28d30f u34 rfl) (bc (vb 0x604a08e0c810c15018c1c920d2502d030e u45 rfl) (bc (vb 0x10914a18b1cc20d24e28f2d0 u67 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2d034f u68 rfl) (bc (vb 0x840c51061481891ca20c u69 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u71 : V 4095 2129 [7,56,448,585,2340] 8 := vQ 1966 4294967295 32 32 [(4088,8)] (by decide +kernel) (bc (vb 0x50440860c810714918b1ca20c24b u34 rfl) vc) (by decide +kernel)
lemma u72 : V 4095 2165 [7,56,448,585,2340] 6 := vQ 1930 68719476735 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u73 : V 255 132 [3,12,48,170] 5 := vQ 123 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq74 : vaq := (0x40002000100008000400020001,0x26c4d3200fd007e87aecccaa00bbb0,0x2c0012000d000007800c00a0000b0,0x4444220044000680000cc22000bb0,0x2204110005500088082c0088001110,0x2204c0000990022020444400008880,0x44042200000000000,0x180006000600038001c00060007)
def vzk74 : Nat → List W → Nat := vbu (vbm 16) vzq74
def vzt74 : vcs := vby 17 7 3 vzq74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo74 : vdb 65535 49577 vzt74 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u74 : V 65535 49577 [15,240,3840,4369,17476,34952] 10 := vQ8 15958 9223372036854775807 34905131040 39250958433 [(61695,9),(65520,9),(30583,9),(65295,8),(48059,7),(26214,6)] (vc9 vzk74 vzo74) (by decide +kernel) (bc (vb 0x60450870c820e24d28f2d030e u35 rfl) (bc (vb 0xf04e08d0d010720b30f u48 rfl) (bc (vb 0xc51061471891ca20b24d28e2cf30e u71 rfl) (bc (vb 0x1004e08d0cf10f14e1901cd20c28c30f390 u49 rfl) (bc (vb 0x840c51061481891ca20c24d28e2d0350 u72 rfl) (bc (vb 0x20430860c710a14b18e1cf24b28e u73 rfl) vc)))))) (by decide +kernel)
lemma u75 : V 511 99 [56,73,292,448] 5 := vQ 412 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u76 : V 4095 797 [7,448,585,2340,3584] 8 := vQ 3298 68719476735 8521760 9054369 [(511,7),(3510,6),(3647,6),(4088,6)] (by decide +kernel) (bc (vb 0x40470840c6109189 u40 rfl) (bc (vb 0x604c0c914b18c20b u41 rfl) (bc (vb 0x50460840c610618b1cc20a24b28c u6 rfl) (bc (vb 0x40450860c710814918a1cb20c u75 rfl) vc)))) (by decide +kernel)
lemma u77 : V 511 163 [56,73,292,448] 5 := vQ 348 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq78 : vaq := (0x1000100010001000100010001000100010001000100010001,0x6f9061473a0707f0720701ff71c8303f703f016836000ff001b0,0x1800007000701200007000700c8000700070048060002400120,0xe000041080401c01201004901c0100940240120120009200180,0x4b0001400a0002404204016d104830006036014030000e000000,0x6900410412010640420701c04100301b7000000000000fc00000,0,0x6000600060006000500070006000700070003000300070003)
def vzk78 : Nat → List W → Nat := vbu (vbm 15) vzq78
def vzt78 : vcs := vby 16 13 4 vzq78
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo78 : vdb 32767 8989 vzt78 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u78 : V 32767 8989 [7,448,3584,4681,18724,28672] 10 := vQ8 23778 72057594037927935 9150170671482912 10579815011592289 [(32319,9),(4095,9),(32760,8),(511,7),(28735,7),(12507,6),(29176,6),(13848,5),(3504,5)] (vc9 vzk78 vzo78) (by decide +kernel) (bc (vb 0x50460840c610618b1cc20a24e28f2cd30f34f u8 rfl) (bc (v3 rfl u76) (bc (vb 0x50460840c810914718b1cc20a24e28f2cd30e34f u15 rfl) (bc (vb 0x40470840c6109189 u40 rfl) (bc (vb 0x50460840c610618e1cf20d30e34f u4 rfl) (bc (vb 0x50440840c510814718e1cd u1 rfl) (bc (vb 0x40450860c710814918d1ce20f u77 rfl) (bc (vb 0x504408b0ca10e14d24e28e30e u12 rfl) (bc (vb 0x50460880c910b14c1cb20c u11 rfl) vc))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u79 : V 1023 652 [73,146,519,960] 7 := vQ 371 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u80 : V 2047 842 [85,780,1472,1539] 6 := vQ 1205 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u81 : V 2047 795 [85,780,1472,1539] 6 := vQ 1252 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u82 : V 127 18 [21,67,112] 4 := vQ 109 1023 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u83 : V 127 91 [21,67,76] 4 := vQ 36 1023 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq84 : vaq := (0x100010001000100010001,0x6c00368516c44061968714c,0x24002000048040210080048,0x48002481028440010283008,0x60003405000000018005000,0x500400001848700c,0,0x300050006000300050006)
def vzk84 : Nat → List W → Nat := vbu (vbm 15) vzq84
def vzt84 : vcs := vby 16 6 3 vzq84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo84 : vdb 32767 13413 vzt84 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u84 : V 32767 13413 [585,1170,12344,24064,24583] 9 := vQ8 19354 72057594037927935 34905131040 39268264097 [(8184,8),(32182,7),(31597,7),(504,5),(19846,5),(8557,5)] (vc9 vzk84 vzo84) (by decide +kernel) (bc (vb 0x40450860c710814918a1cb20c24d28d2cd u79 rfl) (bc (vb 0x20430850c610814918b1cc20d24e28f34f u80 rfl) (bc (vb 0x430840c610714918a1cc20d24e28f2cd30e u81 rfl) (bc (vb 0x60490840c71481881c9 u50 rfl) (bc (vb 0x20430880c910b14c18f u82 rfl) (bc (vb 0x430840c610714918e u83 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u85 : V 1023 140 [73,146,519,960] 7 := vQ 883 2097151 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u86 : V 16383 9260 [585,1170,7680,8199,12344] 7 := vQ 7123 35184372088831 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u87 : V 1023 629 [73,146,519,568] 6 := vQ 394 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u88 : V 127 6 [21,67,112] 4 := vQ 121 1023 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq89 : vaq := (0x20000400008000100002000040000800010000200004000080001,0x41330f31a82c860d90c013a032430a0602093a1bba002ce8aec80dd0d,0x220000880006011000008000030202000022022200002822000000d,0x110011100088004004001a010010a0000011008880000c02a8801101,0x401207000020020d00001180300000000200301a00000440804805505,0xc018028000d900000003040000002003a1ba0000cc8a8000d000,0xc01a800000000000000000000000000000000000000000000000,0x80001c0002800060000a000140001800060000e00018000380007)
def vzk89 : Nat → List W → Nat := vbu (vbm 18) vzq89
def vzt89 : vcs := vby 19 12 4 vzq89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo89 : vdb 262143 147881 vzt89 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u89 : V 262143 147881 [4369,8738,17476,126976,131087,196848] 10 := vQ8 114262 0x1fffffffffffffffffff 2233928386592 2582979426466 [(122320,8),(257774,8),(134075,7),(56589,6),(3536,5),(117952,5),(104848,5)] (vc9 vzk89 vzo89) (by decide +kernel) (bc (vb 0x50470880c910b14c18d1cf2102512cd30f390 u85 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2d03113523d2412 u86 rfl) (bc (vb 0x840c51061481891ca20c2522d2 u87 rfl) (bc (vb 0xc04b0890d010f14d1901c920c2cf390 u46 rfl) (bc (vb 0x804c0850c910714b1881cc20c28c u50 rfl) (bc (vb 0x704808b0cc10f1501911d12912d13913d1 u82 rfl) (bc (vb 0x50480890cc10d1501911cd20d2cd u88 rfl) vc))))))) (by decide +kernel)
lemma u90 : V 1023 653 [73,146,519,960] 6 := vQ 370 33554431 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u91 : V 32767 29740 [585,1170,12344,24064,24583] 6 := vQ 3027 72057594037927935 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u92 : V 127 70 [21,67,112] 4 := vQ 57 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq93 : vaq := (0x100001000010000100001000010000100001,0x19901dd404dd0c0d90c0c0c02093a00b3a0dd0d,0x100000d000110001100000c0000220000a0000d,0x111001100044040400404040001100003001101,0x190004440055040d00000000200300011005505,0x100404000c0d900000002003a003320d000,0x4d0000000000000000000000000000,0x500006000060000600003000060000600007)
def vzk93 : Nat → List W → Nat := vbu (vbm 19) vzq93
def vzt93 : vcs := vby 20 8 3 vzq93
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo93 : vdb 524287 475561 vzt93 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u93 : V 524287 475561 [4369,8738,17476,196848,389120,393231] 10 := vQ8 48726 0x3ffffffffffffffffffffff 545392672 630077666 [(122320,8),(134075,7),(318733,7),(519918,7),(104848,5)] (vc9 vzk93 vzo93) (by decide +kernel) (bc (vb 0x50470880c910b14c18d1cf2102512cd30f390 u79 rfl) (bc (vb 0x840c51061481891ca20c2522d2 u87 rfl) (bc (vb 0x430840c910b14c18d1cf2102532902d0310390 u90 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2d03113523933d3412453 u91 rfl) (bc (vb 0x50480890cc10d1501911cd20d2cd u92 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u94 : V 16383 9317 [585,1170,4152,11776,12295] 8 := vQ 7066 281474976710655 32 32 [(4088,8)] (by decide +kernel) (bc (vb 0x704a0840c810b14b1891cc20b24b u34 rfl) vc) (by decide +kernel)
lemma u95 : V 1023 586 [85,268,704,771] 6 := vQ 437 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u96 : V 1023 655 [170,268,704,771] 5 := vQ 368 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u97 : V 127 27 [21,67,76] 4 := vQ 100 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq98 : vaq := (0x20000400008000100002000040000800010000200004000080001,0x2aa0f21105d80355502088cd15401cd83eaa47bb20d01003b8390444,0x20002200011000111000004401400058022200222040100000390004,0x2220401001980100500080c900000888100a02012090000088090040,0x2a00421105800111502000c904401010188a031120c0000198180000,0xc001000002500000000c000018002e0005a00000000380000000,0x3000000000000000000300046000000000000000000,0xa000180002800060000a000180003000070000e0000c000380003)
def vzk98 : Nat → List W → Nat := vbu (vbm 18) vzq98
def vzt98 : vcs := vby 19 12 4 vzq98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo98 : vdb 262143 172493 vzt98 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u98 : V 262143 172493 [4369,8738,34952,65776,192512,196623] 10 := vQ8 89650 0x1ffffffffffffffffffff 142971416741920 165309592778849 [(65520,9),(227191,9),(56784,7),(161543,7),(222822,7),(249036,6),(67174,5),(66901,5)] (vc9 vzk98 vzo98) (by decide +kernel) (bc (vb 0x704b08f0c810c15018c1c920d2502902ce30e350 u44 rfl) (bc (vb 0xc51061471891ca20b24d28e2cf311352392 u94 rfl) (bc (vb 0x704b08f0c810c15018c1c920d28c30f u45 rfl) (bc (vb 0xc910a14b18d1ce20f25228f31234f392 u90 rfl) (bc (vb 0x20430860c710a14b18e1cf211252392412 u95 rfl) (bc (vb 0x30440870c810b14c18f1d021125228f2d0 u96 rfl) (bc (vb 0x110430870cb10614a251 u88 rfl) (bc (vb 0x430850c710914b191291 u97 rfl) vc)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u99 : V 2047 74 [85,780,1472,1539] 7 := vQ 1973 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u100 : V 8191 358 [585,2340,3584,4103,4544] 7 := vQ 7833 1099511627775 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u101 : V 8191 175 [682,768,3084,5312,6147] 7 := vQ 8016 4398046511103 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq102 : vaq := (0x1000020000400008000100002000040000800010000200004000080001,0x8e987db2420861f4c93ed92705a4e1a69c36d1419271928e3289814db82d2,0x208092000082024800490000480008200124040003002060080010480240,0x80183002020800c008180103002021a60806d041005180062080800c18250,0x8698518000000144001e0105040060060c00c0418260008a3001010028200,0x8e006000400001740028c0060484a180180011000261008c00098101b0002,0x6c0040000180013000200000000000000000000000000000000000000,0x60000e0000c0003800070000e0001c0003800060000c00018000380007)
def vzk102 : Nat → List W → Nat := vbu (vbm 18) vzq102
def vzt102 : vcs := vby 19 13 4 vzq102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo102 : vdb 262143 2870 vzt102 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u102 : V 262143 2870 [4681,18724,28672,98360,167424,196615] 10 := vQ8 259273 0x1fffffffffffffffffff 2233928386592 2582978898082 [(231131,8),(163783,8),(65528,8),(257462,8),(132803,5),(65974,5),(230546,5)] (vc9 vzk102 vzo102) (by decide +kernel) (bc (vb 0x840c510714818a1cb2102512923d1412 u99 rfl) (bc (vb 0xc710814918a1cb20c24d28e2cf312352392 u100 rfl) (bc (vb 0x40450860c710814918a1cb20c24d28e2cf310350390 u100 rfl) (bc (vb 0x20430850c610814918b1cc20e24f2902d1312351391 u101 rfl) (bc (vb 0x870c810a14b1921d2252292 u82 rfl) (bc (vb 0x60490910c9148191 u83 rfl) (bc (vb 0x110850c811014b1921d12903d1 u88 rfl) vc))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u103 : V 8191 6812 [273,546,2184,4111,7936] 8 := vQ 1379 4398046511103 32 32 [(6007,8)] (by decide +kernel) (bc (vb 0xc51061471891ca20b24d u79 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u104 : V 131071 72348 [4369,8738,34952,61440,65551,69376] 9 := vQ 58723 0xffffffffffffffffff 32 32 [(69631,9)] (by decide +kernel) (bc (vb 0x311 u103 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u105 : V 2047 330 [85,780,1472,1539] 7 := vQ 1717 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u106 : V 32767 6966 [585,2340,12344,24064,24583] 8 := vQ 25801 72057594037927935 32 32 [(30427,8)] (by decide +kernel) (bc (vb 0x840c510714818a1cb20d24e28f30e34f u105 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u107 : V 262143 35638 [4681,18724,28672,98360,167424,196615] 9 := vQ 226505 0xffffffffffffffffffff 32 32 [(233471,9)] (by decide +kernel) (bc (vb 0x310351392 u106 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u108 : V 32767 5221 [585,1170,12344,24064,24583] 8 := vQ 27546 18014398509481983 32 32 [(8184,8)] (by decide +kernel) (bc (vb 0x40450860c710814918a1cb20c24d28d2cd u79 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u109 : V 131071 6813 [4369,8738,34952,61440,65551,69376] 8 := vQ 124258 0xffffffffffffffffff 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u110 : V 8191 887 [585,2340,3584,4103,4152] 7 := vQ 7304 1099511627775 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u111 : V 4095 412 [15,273,546,2184,3840] 6 := vQ 3683 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u112 : V 8191 2717 [273,546,2184,4111,7936] 6 := vQ 5474 4398046511103 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq113 : vaq := (0x1000001000001000001000001000001000001000001000001000001000001000001000001,0x402406090d50090d5015755040e4060500501077207067220dfb00706760280d40402006000550,0x2002000050000050011110002002000050000700002222002200002220080000002002000050,0x40000601011001011005200040000601001000110030002000f000106660080800402000000110,0x402000090000090000107000406406050000002220600102013300300060080c40000000000000,0x9080009091015205040e000000000100020706020088800506000200040000000000000,0xd0000600100000000000000000000,0x4000006000006000007000006000003000006000007000007000007000006000003000003)
def vzk113 : Nat → List W → Nat := vbu (vbm 23) vzq113
def vzt113 : vcs := vby 24 13 4 vzq113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo113 : vdb 8388607 1157581 vzt113 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u113 : V 8388607 1157581 [69905,139810,559240,983040,3145968,5304320,6291471] 11 := vQ8 7231026 0xfffffffffffffffffffffffffffffffff 2233928386592 2513152125025 [(2097136,10),(8318702,10),(7370615,9),(5242639,9),(2952669,8),(987120,7),(4259599,7)] (vc9 vzk113 vzo113) (by decide +kernel) (bc (vb 0x50460870c810914a18b1cc20d24e28f2d03113523933d44154554954d5 u104 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2d03123533943d5416457494557 u107 rfl) (bc (vb 0xc51061471891ca20b24d28e2cf315356397516 u108 rfl) (bc (vb 0x10914a18b1cc20d24e28f2d03113523933d44174574974d7 u109 rfl) (bc (vb 0x430840c51071481891cb20c2512932d4316414 u110 rfl) (bc (vb 0x50460870c810914a18b1cc2112522932d4 u111 rfl) (bc (vb 0x10914a18b1cc20d24e28f2d03173573973d7 u112 rfl) vc))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u114 : V 4095 3241 [240,273,546,1092,3840] 8 := vQ 854 68719476735 133152 141474 [(3855,6),(255,6),(3549,6)] (by decide +kernel) (bc (vb 0x404c0cb10c14a18b1c920c u1 rfl) (bc (vb 0x40480880c6108147 u1 rfl) (bc (vb 0x404808c0cc10714b18c1cc28c u16 rfl) vc))) (by decide +kernel)
lemma u115 : V 511 117 [56,73,146,448] 6 := vQ 394 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u116 : V 511 44 [56,73,146,448] 4 := vQ 467 262143 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq117 : vaq := (0x4000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001000080004000200010000800040002000100008000400020001,0x280c4fa785d917eb09ece8c018093a39f896745e1f6f0df5c9882eec1374f50030701ccc1a01a9900084982665e1ec608e5d9d140356066e0e004cc02eec007650152eee14014b2100033,0x44006011110030000c04000002200780034000161011001800444004411001010000c02002090008000024020202082001804004000400e00048002c00022001000680400422000011,0xc02220449008808444080080030088884444202210d1088880888016055003000044408008110008018044421e040040888140000060202000880088800600015088810010a0000022,0x80c47a604d002aa08ccc8c0000130199892500404420d2149002c000174750030300ccc1a0009000080882400404460000d88140142022404004c800ccc006610110e8814000b2000030,0xaa28500036b016c400000091031b01400080804044580002ec00220f00000001c000000000000000000008088608011110000040440000000002c000000000022220000000000000,0xe000000078001c00000000000380000001e000f0000000000000000000000000000000000000000000001e0000000580000001600000000000000000000000028000000000000000,0x14000e000600038001c00060005000380018000e000700030001c000c000600028001800080003000280010000c0005000380014000a000400028001c000a000500038000c000a0003)
def vzk117 : Nat → List W → Nat := vbu (vbm 16) vzq117
def vzt117 : vcs := vby 17 35 6 vzq117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo117 : vdb 65535 49577 vzt117 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u117 : V 65535 49577 [240,3840,4369,8738,17476,61440] 10 := vQ8 15958 9223372036854775807 142971416741920 165310700337377 [(61695,9),(3003,7),(56589,7),(3549,6),(53261,5),(39177,5),(187,5),(3822,5)] (vc9 vzk117 vzo117) (by decide +kernel) (bc (vb 0x20d24e28f2d0 u114 rfl) (bc (vb 0x840c51061481891ca20c u115 rfl) (bc (vb 0x1004c0840cd10915018f1cb20d28c2cd310 u115 rfl) (bc (vb 0x40430840cc10b14918820b28c u5 rfl) (bc (vb 0x40500cf10f14d310 u12 rfl) (bc (vb 0x404408c0c911014d310 u12 rfl) (bc (vb 0x40480880c6106 u12 rfl) (bc (vb 0x20430840c610714818a1cb20c24b u116 rfl) vc)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u118 : V 32767 27321 [31,1057,2114,4228,8456,31744] 9 := vQ 5446 18014398509481983 32 32 [(31710,9)] (by decide +kernel) (bc (vb 0xa04508f0c910914e1c920c24c28f2cd u3 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u119 : V 65535 3500 [15,3840,4369,8738,17476,61440] 9 := vQ 62035 9223372036854775807 32 32 [(4095,9)] (by decide +kernel) (bc (vb 0x804408c0c710c14b18c24b28c u3 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u120 : V 4095 943 [7,448,585,1170,3584] 7 := vQ 3152 4294967295 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u121 : V 4095 829 [7,448,585,1170,3584] 7 := vQ 3266 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u122 : V 4095 3261 [15,273,546,1092,3840] 7 := vQ 834 4294967295 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u123 : V 4095 459 [240,273,546,1092,3840] 7 := vQ 3636 68719476735 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u124 : V 65535 7357 [15,3840,4369,8738,17476,61440] 9 := vQ 58178 9223372036854775807 34905131040 38176954465 [(56797,8),(48059,8),(4095,8),(65520,8),(57582,6),(61152,6)] (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28f2d0310 u120 rfl) (bc (vb 0x840c51061481891ca20c24d28e2d0350 u121 rfl) (bc (v3 rfl u122) (bc (vb 0x50460870c810914a18b1cc20d24e28f2d0 u123 rfl) (bc (vb 0x80500840c710f1471ce210 u5 rfl) (bc (vb 0x805008c0c710f14b18b1ce20a24e290350 u5 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u125 : V 4095 2777 [15,273,546,1092,3840] 7 := vQ 1318 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u126 : V 65535 6873 [15,3840,4369,8738,17476,61440] 9 := vQ 58662 0xffffffffffffffff 545392672 596519009 [(56797,8),(4095,8),(48048,7),(61152,6),(3822,6)] (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28f2d0310 u121 rfl) (bc (v3 rfl u125) (bc (vb 0x50460880c910a14c18d1ce21030e350 u115 rfl) (bc (vb 0x805008c0c610e14a1cf20b24f29034f u5 rfl) (bc (vb 0x804408c0c610614a1cc20b24c28c u16 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u127 : V 4095 489 [240,273,546,1092,3840] 7 := vQ 3606 68719476735 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u128 : V 4095 445 [15,273,546,1092,3840] 6 := vQ 3650 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq129 : vaq := (0x1000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001000008000040000200001,0x8e62056a42809d800bdc8054e4039c0013d8910548077944673023d2015a92e0578c00de701deb11ce00056e476bc0016fb918c800038c441e7014e780ce4001a4002f722310000ef588ce4056a46ab6b015a948077a4001ce015eb000318bd6c000d6023398918c0005ac0,0x6400000428010800084800424001c00010880010800414004200110000002e0040c000840010b0042000042402a000000b8088000000c000210004200084001000002120110000210800840000068021000a800004240000e0010b00001805400008400021080880000840,0x842002a0000908002108010840084000210810048010840260001d0000012a01084008420084200c80001084042000004200888000084000420042100420001800004200210000421004c0000042816000108480108400042004210001080840000c000130001080001080,0x8a00002a028091000ad4805424010800130001014802114042100210000a8000540000c00019ca00ce000540010840002108108000018c000840140000c80001840008422200000e70004e4002a00096200421080252400084015000002101544000c600210891880005800,0x8e400042008094800b8000544000000013089100000740044000228000108020540c00c0701d000108000544022a800042101880000000001e0014008000000000002e000000000e80008400042008a42014010007400000000154200000021080000000330880000000000,0x10842000000000000546400000013488000000741400000000000421080550800c63000000000000000074000016001100000000004007014078000000000002e120000000000000000108422a000150000000000000000000000000b8000000002200000000000000,0x5000030000140000c00005000020000180000800006000030000180000e000060000380001c0000c000060000380001c0000a000050000300001c00008000030000300000c0000e000060000380001c0000c000070000200001c0000600007000028000180000a00004)
def vzk129 : Nat → List W → Nat := vbu (vbm 20) vzq129
def vzt129 : vcs := vby 21 41 6 vzq129
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo129 : vdb 1048575 60089 vzt129 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u129 : V 1048575 60089 [31,31744,33825,67650,135300,270600,1015808] 11 := vQ8 988486 0xfffffffffffffffffffffffff 585610922974906400 658526345512753249 [(32767,10),(1014750,10),(980925,10),(777975,10),(24311,8),(913248,8),(777952,8),(30653,8),(845625,8),(951229,7)] (vc9 vzk129 vzo129) (by decide +kernel) (bc (v3 rfl u118) (bc (vb 0x20430840c51071481891ca20c24d28e2cf3113523933d4413453 u119 rfl) (bc (vb 0x430840c51061481891ca20b24d28e2cf3103523933d4454494 u124 rfl) (bc (vb 0xc51061471881ca20b24c28d2cf3103513923d4412454 u126 rfl) (bc (vb 0xc51061471881ca20b24c28d2cf30f u125 rfl) (bc (vb 0x60470890ca10b14c18e1cf2102512932d4354394 u127 rfl) (bc (vb 0x60480870ca10b14d18c1cf2102522912d43d4412 u123 rfl) (bc (vb 0x430840c51061481891ca20b24d28e2cf u122 rfl) (bc (vb 0x440850c610914a18b1ce20f2502932d43503d3 u120 rfl) (bc (vb 0x430840c51061481891ca2102522932d43d2 u128 rfl) vc)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u130 : V 4095 3241 [73,146,292,568,1472] 8 := vQ 854 68719476735 8521760 9054305 [(3949,7),(3803,7),(3527,6),(4022,6)] (by decide +kernel) (bc (vb 0xc04308c0ca10614a18b1c920b24c28c u4 rfl) (bc (vb 0xb04a08c0c710714b18820a24c u115 rfl) (bc (vb 0xc04b08b0c810b14918c1cc20c u1 rfl) (bc (vb 0xb04c08a0c910a1881cc20a24b u75 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u131 : V 2047 1342 [85,170,268,560,1216] 7 := vQ 705 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u132 : V 2047 1302 [85,170,268,560,1216] 7 := vQ 745 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u133 : V 2047 1582 [73,146,292,568,1472] 7 := vQ 465 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u134 : V 32767 20846 [585,1170,2340,4152,8640,19968] 9 := vQ 11921 72057594037927935 34905131040 35995916385 [(31597,8),(30427,8),(28615,8),(24127,8),(12799,8),(32182,8)] (by decide +kernel) (bc (vb 0x430840c610714918a1cc20d24e28f2cd30e u131 rfl) (bc (vb 0x840c510714818a1cb20d24e28f30e34f u132 rfl) (bc (vb 0xe04f0890cc10714a1881cb24e28f34f u132 rfl) (bc (vb 0x18a1cb20c24d28f2cd30f u133 rfl) (bc (vb 0xe04d0890c610718824e28d30e u131 rfl) (bc (vb 0xe04f08d0c910c1881cb20c24d28f2ce30e34f u133 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u135 : V 2047 1377 [48,85,170,268,704] 7 := vQ 670 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u136 : V 2047 1353 [48,85,170,268,704] 7 := vQ 694 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u137 : V 2047 1809 [73,146,292,448,568] 7 := vQ 238 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u138 : V 4095 2641 [73,146,292,568,1472] 7 := vQ 1454 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u139 : V 2047 1121 [56,73,146,292,960] 6 := vQ 926 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u140 : V 255 201 [21,42,48,76] 5 := vQ 54 65535 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u141 : V 32767 21265 [448,585,1170,2340,4152,11776] 9 := vQ 11502 18014398509481983 2233928386592 2443341863009 [(31597,8),(30427,8),(20991,8),(32319,8),(28615,7),(31277,6),(20699,6)] (by decide +kernel) (bc (vb 0x430840c610714918a1cc20d24e28f2cd30e u135 rfl) (bc (vb 0x840c510714818a1cb20d24e28f30e34f u136 rfl) (bc (vb 0x24d28f u137 rfl) (bc (vb 0x18a1cb20c24d28e2cf u138 rfl) (bc (vb 0xc710814918a1cb20c24e28f2ce34f u139 rfl) (bc (vb 0xf04308f0ce10c14a18d1ca20e24f34f u5 rfl) (bc (vb 0x840c510714818d1cf u140 rfl) vc))))))) (by decide +kernel)
lemma u142 : V 1023 103 [56,73,146,292,448] 6 := vQ 920 33554431 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u143 : V 1023 85 [56,73,146,292,448] 6 := vQ 938 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u144 : V 511 173 [17,34,68,136,240] 5 := vQ 338 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u145 : V 1023 46 [56,73,146,292,448] 5 := vQ 977 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u146 : V 1023 117 [56,73,146,292,448] 5 := vQ 906 33554431 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u147 : V 8191 429 [240,273,546,1092,2184,3840] 8 := vQ 7762 4398046511103 545392672 579479649 [(7645,7),(6007,7),(4351,6),(7918,6),(7099,6)] (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28c u142 rfl) (bc (vb 0xc51061471891ca20b24d u143 rfl) (bc (vb 0x20d u144 rfl) (bc (vb 0x20430840c610714818a1cb20c24d2cd u145 rfl) (bc (vb 0x840c51061481891ca20c24d2cd u146 rfl) vc))))) (by decide +kernel)
lemma u148 : V 1023 43 [48,85,170,192,268] 5 := vQ 980 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u149 : V 2047 111 [73,146,292,448,568] 5 := vQ 1936 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u150 : V 16383 815 [448,585,1170,2340,3584,4152] 8 := vQ 15568 562949953421311 545392672 579479713 [(12231,7),(15798,6),(14043,6),(15935,6),(12799,6)] (by decide +kernel) (bc (vb 0xc710814918a1cb20c24e28e2ce u142 rfl) (bc (vb 0x20430850c610814918b1cc20d24e28c2cd u148 rfl) (bc (vb 0x208510b14a18820d24e30e u148 rfl) (bc (vb 0x18a1cb20c24d28e2cd30e u149 rfl) (bc (vb 0x30c618924d28e u149 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u151 : V 16383 669 [448,585,1170,2340,3584,4152] 8 := vQ 15714 281474976710655 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u152 : V 16383 2749 [273,546,1092,2184,3840,4336] 8 := vQ 13634 281474976710655 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u153 : V 16383 957 [448,585,1170,2340,3584,4152] 7 := vQ 15426 281474976710655 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u154 : V 2047 46 [73,146,292,448,568] 6 := vQ 2001 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq155 : vaq := (0x40000800010000200004000080001,0x403fd86333077760eeca03b1b83b00066,0x880011001110022000110101100022,0x1540222003330088800380202200044,0x33006000044400e0020080380800060,0x403c080300070000e4420220803800000,0x10070200e000000000000000,0x180003000070000e00018000380003)
def vzk155 : Nat → List W → Nat := vbu (vbm 18) vzq155
def vzt155 : vcs := vby 19 7 3 vzq155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo155 : vdb 262143 6845 vzt155 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u155 : V 262143 6845 [3840,4369,8738,17476,34952,61440,65776] 10 := vQ8 255298 0x1ffffffffffffffffffff 34905131040 38160177249 [(196367,9),(253405,9),(227191,9),(200703,9),(244667,8),(254190,7)] (vc9 vzk155 vzo155) (by decide +kernel) (bc (vb 0x10914a18b1cc20d24e28f2d03123523923d2 u147 rfl) (bc (vb 0x430840c51071481891cb20c24d28f2d0311352390 u150 rfl) (bc (vb 0xc51061471891ca20b24d28e2cf311352392 u151 rfl) (bc (vb 0x311352 u152 rfl) (bc (vb 0x840c51061481891ca20c24d28e2d03113523d1 u153 rfl) (bc (vb 0x20430840c610714818e1cf21025129234f u154 rfl) vc)))))) (by decide +kernel)
lemma u156 : V 2047 852 [73,146,292,519,1472] 7 := vQ 1195 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u157 : V 2047 1330 [85,170,259,560,1216] 6 := vQ 717 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u158 : V 2047 1556 [73,146,292,519,1472] 6 := vQ 491 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u159 : V 255 134 [21,42,76,176] 5 := vQ 121 32767 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u160 : V 127 84 [9,18,36,71] 4 := vQ 43 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u161 : V 32767 20820 [585,1170,2340,4103,8640,19968] 9 := vQ 11947 18014398509481983 34905131040 39250962529 [(32182,8),(12799,8),(31597,7),(24127,7),(26328,6),(4159,5)] (by decide +kernel) (bc (vb 0x60450c510914818c1cb20d24e28f2cf34f u132 rfl) (bc (vb 0x24d28e u156 rfl) (bc (vb 0x430840c610714918a1cc20d24e28f2cd30e u157 rfl) (bc (vb 0x18a1cb20c24d28f2cd30f u158 rfl) (bc (vb 0x40450870c810a14b18e1cf24f28f u159 rfl) (bc (vb 0x18d u160 rfl) vc)))))) (by decide +kernel)
lemma u162 : V 127 71 [8,15,18,36] 4 := vQ 56 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u163 : V 255 159 [21,42,48,76] 4 := vQ 96 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u164 : V 255 155 [21,42,48,76] 4 := vQ 100 32767 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u165 : V 511 315 [21,42,76,176] 4 := vQ 196 262143 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u166 : V 2047 1147 [85,170,192,268,560] 7 := vQ 900 268435455 8521760 9054370 [(1962,5),(1779,5),(1487,5),(1855,5)] (by decide +kernel) (bc (vb 0x20440860c810914a18b20a u162 rfl) (bc (vb 0x850c610714818a1cb u163 rfl) (bc (vb 0x1071481891cb u164 rfl) (bc (vb 0x1891ca20b24b u165 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u167 : V 2047 1070 [85,170,192,268,560] 7 := vQ 977 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u168 : V 2047 1133 [73,146,292,448,568] 5 := vQ 914 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u169 : V 63 46 [5,10,28] 4 := vQ 17 255 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq170 : vaq := (0x100010001000100010001000100010001,0x79345a24705a793050127a61796858325816,0x92402000012092000120820004800120800,0x103008240048103010100a00080008000804,0x21100a001018210000001020092008200816,0x291010203058291000001a61102818301010,0x2040214000000000,0x600040006000600030006000600060006)
def vzk170 : Nat → List W → Nat := vbu (vbm 15) vzq170
def vzt170 : vcs := vby 16 9 4 vzq170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo170 : vdb 32767 17269 vzt170 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u170 : V 32767 17269 [585,1170,2340,3584,4152,8640] 9 := vQ8 15498 72057594037927935 545392672 613562465 [(31597,8),(32182,8),(28615,6),(28818,5),(20534,5)] (vc9 vzk170 vzo170) (by decide +kernel) (bc (vb 0x430840c610714918a1cc20d24e28f2cd30e u166 rfl) (bc (vb 0x20430850c610814918b1cc20d24e28f34f u167 rfl) (bc (vb 0xc710814918a1cb20c24e28f2ce34f u168 rfl) (bc (vb 0xf08d0c510e1481cf u11 rfl) (bc (vb 0x20430850c610d14f u169 rfl) vc))))) (by decide +kernel)
lemma u171 : V 127 14 [9,18,36,56] 4 := vQ 113 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u172 : V 127 30 [12,21,42,48] 4 := vQ 97 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u173 : V 127 22 [12,21,42,48] 4 := vQ 105 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u174 : V 1023 110 [56,73,146,292,448] 7 := vQ 913 33554431 133152 141474 [(967,5),(877,5),(731,5)] (by decide +kernel) (bc (vb 0xc710814918a1ca20a u171 rfl) (bc (vb 0x430840c610714918a u172 rfl) (bc (vb 0x840c510714818a1ca u173 rfl) vc))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u175 : V 8191 887 [7,448,585,1170,2340,3584] 8 := vQ 7304 1099511627775 32 32 [(8184,8)] (by decide +kernel) (bc (vb 0x40450860c710814918a1cb20c24d28d2cd u174 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u176 : V 8191 2541 [15,273,546,1092,2184,3840] 8 := vQ 5650 1099511627775 32 32 [(6007,8)] (by decide +kernel) (bc (vb 0x50460870c51061471891ca20b24d u174 rfl) vc) (by decide +kernel)
lemma u177 : V 8191 318 [7,448,585,1170,2340,3584] 7 := vQ 7873 4398046511103 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u178 : V 131071 6637 [15,3840,4369,8738,17476,34952,61440] 10 := vQ 124434 0xffffffffffffffffff 545392672 579479649 [(122333,9),(69631,9),(94327,8),(113584,8),(126702,8)] (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28f2d0311390 u175 rfl) (bc (vb 0x311 u176 rfl) (bc (vb 0x50460870c510614718d1ce20f251 u174 rfl) (bc (vb 0x50460880c910a14c18d1ce2102512d1311 u174 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2d031134f u177 rfl) vc))))) (by decide +kernel)
lemma u179 : V 255 228 [21,42,67,176] 5 := vQ 27 65535 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u180 : V 2047 1802 [73,146,292,519,1472] 8 := vQ 245 1073741823 133152 145570 [(1901,6),(1755,6),(1528,5)] (by decide +kernel) (bc (vb 0x430840c610714918a1cb u179 rfl) (bc (vb 0x70480840c510714818b1ca24b u179 rfl) (bc (vb 0x80470890c518b20b u160 rfl) vc))) (by decide +kernel)
def vzq181 : vaq := (0x200010000800040002000100008000400020001,0x1604cab402da338c81a504fda26de33c69962c8f9a6,0x4801400121004800104048200410020802480082,0x4c02400483080802004100204820049002800924,0x200c09000803104008100192205a20808020881006,0x4040290020a010c008500202008031060040404180,0x418020e014618000061a0,0x80005000300014000a000700038001c000c0007)
def vzk181 : Nat → List W → Nat := vbu (vbm 16) vzq181
def vzt181 : vcs := vby 17 10 4 vzq181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo181 : vdb 65535 13197 vzt181 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u181 : V 65535 13197 [585,1170,2340,4103,8248,16832] 9 := vQ8 52338 0xffffffffffffffff 8521760 9320673 [(64950,8),(60264,6),(54979,6),(59096,6)] (vc9 vzk181 vzo181) (by decide +kernel) (bc (vb 0xd05008f0ce10f14c1891cc21024b28c2cf390 u49 rfl) (bc (vb 0x1004c08a0cf10914718e1ce20f250350 u46 rfl) (bc (vb 0x1004b08a0cf10814718d1cb21028f30f u46 rfl) (bc (vb 0x1004b08a0cf10814718e20f250350390 u46 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u182 : V 65535 4925 [585,1170,2340,4103,8248,16832] 8 := vQ 60610 0xffffffffffffffff 2080 2145 [(64950,7),(61432,7)] (by decide +kernel) (bc (vb 0xf0480890cd1081491901cb20c24e30f34f390 u68 rfl) (bc (vb 0xb0480850ca10714a1901cf20e24c28e u68 rfl) vc)) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u183 : V 65535 5037 [585,1170,2340,4103,8248,16832] 8 := vQ 60498 0xffffffffffffffff 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u184 : V 65535 4468 [585,1170,2340,4103,8248,16832] 8 := vQ 61067 1152921504606846975 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u185 : V 32767 429 [273,546,1092,2184,4111,8432] 7 := vQ 32338 18014398509481983 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u186 : V 4095 593 [73,146,292,519,1080] 6 := vQ 3502 4294967295 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq187 : vaq := (0x40000200001000008000040000200001,0x362a08ecc8c68a80689013e2a89d3700addc0,0xa080440408000001010008880220000d00,0x222000888808880080010222001110004440,0x1028002000c20280201000802804050008880,0x1428086008c40a00209001028008160009980,0x80c00000000000014280993200200c0,0x180000e000030000280001c0000c00007)
def vzk187 : Nat → List W → Nat := vbu (vbm 20) vzq187
def vzt187 : vcs := vby 21 7 3 vzq187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo187 : vdb 1048575 72409 vzt187 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u187 : V 1048575 72409 [4369,8738,17476,34952,65551,131312,265984] 10 := vQ8 976166 0x7ffffffffffffffffffffffff 545392672 596252769 [(1039837,9),(1031099,9),(1044206,9),(983024,8),(882439,7)] (vc9 vzk187 vzo187) (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28f2d03113523933d4414453494 u182 rfl) (bc (vb 0x840c51061481891ca20c24d28e2d03113523933d4454494 u183 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2d03113523933d4413494 u184 rfl) (bc (vb 0x50460870c810914a18b1cc20d24e28f2d03123533943d2453494 u185 rfl) (bc (vb 0xc910a14b18d1ce20f2512932d430f351393413 u186 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u188 : V 16383 2167 [585,1170,2340,3584,4103,8248] 8 := vQ 14216 562949953421311 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u189 : V 1023 270 [73,146,292,448,519] 6 := vQ 753 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u190 : V 1023 271 [73,146,292,448,519] 6 := vQ 752 33554431 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u191 : V 2047 117 [73,146,292,519,1080] 6 := vQ 1930 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u192 : V 16383 2110 [585,1170,2340,3584,4103,8248] 6 := vQ 14273 281474976710655 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u193 : V 511 30 [17,34,68,136,271] 5 := vQ 481 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq194 : vaq := (0x8000100002000040000800010000200004000080001000020000400008000100002000040000800010000200004000080001,0x1a032003305505426400e406299b03ba180154184dd305755c0c0b77414cd0240663ba1aaeec1e6a6addd03b21a7741584dc9c80c,0x20220003001014044004404011100220000140001100111140400444004800000608808044402222011100220204404008884004,0x800200110040442200060020888008808004400088004441808011100088000022110100ccc04404055500800811010044408808,0x80120022011010240008006090201101001100044410025400c0266404440040441321222200800688880110102200080148c000,0x100300000040054000008406200b02001800000808d2007000000340004810200601a0002c00100a08d0001a0084001500581000c,0x540400000000000000021a180000100580000000000803410050000002001a802c16020200d02001a74014000000000,0x180003000080000c0001800060000c0000c000300006000060001c0002800030000e0001c0003800070000c00018000300003)
def vzk194 : Nat → List W → Nat := vbu (vbm 18) vzq194
def vzt194 : vcs := vby 19 22 5 vzq194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo194 : vdb 262143 33261 vzt194 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u194 : V 262143 33261 [4369,8738,17476,34952,61440,65551,131312] 10 := vQ8 228882 0xffffffffffffffffffff 142971416741920 160773033572577 [(253405,9),(179120,7),(122125,7),(187856,7),(198519,7),(199611,7),(257774,7),(135152,6)] (vc9 vzk194 vzo194) (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28f2d0311352390 u188 rfl) (bc (vb 0x50460880c910a14c18d1ce2102522d2312 u189 rfl) (bc (vb 0x430840c910b14c18d1cf2102512902d0310390 u190 rfl) (bc (vb 0x50470880c910b14c18d1cf2102522cd30f390 u189 rfl) (bc (vb 0xc51061471891ca20b251292412 u191 rfl) (bc (vb 0x840c51061481891ca20c2512922d1 u191 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2d03113523d2412 u192 rfl) (bc (vb 0x50460870c810914a18b1cc2122522922d2 u193 rfl) vc)))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u195 : V 32767 1125 [7,56,448,3584,5266,10532] 8 := vQ 31642 1125899906842623 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u196 : V 4095 139 [7,56,448,658,1316] 6 := vQ 3956 4294967295 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u197 : V 4095 141 [7,56,448,658,1316] 6 := vQ 3954 4294967295 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u198 : V 4095 157 [7,56,448,658,1316] 6 := vQ 3938 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u199 : V 4095 93 [7,56,448,658,1316] 6 := vQ 4002 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u200 : V 32767 1117 [7,56,448,3584,5266,10532] 8 := vQ 31650 18014398509481983 8521760 8788065 [(32760,7),(32711,7),(32319,7),(29183,7)] (by decide +kernel) (bc (vb 0x40450860c710814918a1cb20c24d28e2cf u196 rfl) (bc (vb 0xc710814918a1cb20c24d28e2cf u197 rfl) (bc (vb 0x18a1cb20c24d28e2cf u198 rfl) (bc (vb 0x24d28e2cf u199 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u201 : V 32767 1309 [7,56,448,3584,5266,10532] 8 := vQ 31458 18014398509481983 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq202 : vaq := (0x1000020000400008000100002000040000800010000200004000080001,0x3823f51670e2d14d807b8179302f2ec81dc09fb2e1f71670e3875c71b28f3d,0x70007000500000380038000700001c0003800070007003800000300038,0x3801240200005001080101002028008001c00e001002021040001800924,0x8012102202001480020801110022400104089024121022021054070000e00,0x100241162022800800608150102a2408108092128041142042010420908510,0x182360000042410980610120202404c010c09b1281c2124042070841208515,0x60000c000180003000060000c000180003000070000c00018000300007)
def vzk202 : Nat → List W → Nat := vbu (vbm 18) vzq202
def vzt202 : vcs := vby 19 13 4 vzq202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo202 : vdb 262143 8989 vzt202 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u202 : V 262143 8989 [7,56,448,3584,28672,42130,84260] 10 := vQ8 253154 0x1fffffffffffffffffff 545392672 562436193 [(262087,9),(261695,9),(258559,9),(233471,9),(262136,9)] (vc9 vzk202 vzo202) (by decide +kernel) (bc (vb 0xc710814918a1cb20c24d28e2cf310351392 u195 rfl) (bc (vb 0x18a1cb20c24d28e2cf310351392 u200 rfl) (bc (vb 0x24d28e2cf310351392 u201 rfl) (bc (vb 0x404608518a1cc20b3113503923d1 u200 rfl) (bc (vb 0x40460850cd10f14e18a1cc20b3113503923d1 u195 rfl) vc))))) (by decide +kernel)
lemma u203 : V 1023 277 [7,56,292,448,585] 6 := vQ 746 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u204 : V 1023 273 [7,56,292,448,585] 5 := vQ 750 2097151 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u205 : V 8191 2217 [7,56,448,2340,3584,4681] 8 := vQ 5974 1099511627775 133152 141409 [(4607,7),(8184,7),(8135,6)] (by decide +kernel) (bc (vb 0x70470840c810714718924d u189 rfl) (bc (vb 0x40450860c710814918a1cb20c24d28d2cd u203 rfl) (bc (vb 0xc710814918a1cb20c24d28d2cd u204 rfl) vc))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u206 : V 16383 3241 [15,240,1092,3840,4369,10376] 8 := vQ 13142 281474976710655 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u207 : V 16383 3245 [15,240,1092,3840,4369,10376] 8 := vQ 13138 562949953421311 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u208 : V 2047 309 [7,56,448,585,1316] 6 := vQ 1738 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u209 : V 16383 3289 [15,240,1092,3840,4369,10376] 6 := vQ 13094 562949953421311 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq210 : vaq := (0x2000040000800010000200004000080001,0xcc0083ba80181a0eee20eeeeeec14805aabb0,0xc000038000018000e000e002c000005800b0,0x8800011000080804440088802ec0080080110,0xc000011280180004e400e002c000480000b00,0x3800000000e0000e0e4444140040a110,0x8222000002088820222a2200000028880,0x6000180001800070000e0001c000180006)
def vzk210 : Nat → List W → Nat := vbu (vbm 18) vzq210
def vzt210 : vcs := vby 19 8 3 vzq210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo210 : vdb 262143 51929 vzt210 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u210 : V 262143 51929 [15,240,3840,17476,61440,69905,166024] 10 := vQ8 210214 0x1ffffffffffffffffffff 2233928386592 2443358640225 [(200703,9),(96119,9),(261903,9),(262128,9),(134894,7),(244656,7),(258303,7)] (vc9 vzk210 vzo210) (by decide +kernel) (bc (vb 0xc0440880c910c14c18a1c920c24b28c312351412 u188 rfl) (bc (vb 0xc51061471891ca20b24d28e2cf311391 u205 rfl) (bc (vb 0x10914a18b1cc20d24e28f2d03113523913d2 u206 rfl) (bc (vb 0x50460870c810914a18b1cc20d24e28f2d03113523913d2 u207 rfl) (bc (vb 0xc0440880ca10a18b20b25228c2d2 u190 rfl) (bc (vb 0x50460880c910a14c18d1ce2102512922d1311 u208 rfl) (bc (vb 0x20d24e28f2d03113523913d2 u209 rfl) vc))))))) (by decide +kernel)
lemma u211 : V 1023 157 [7,56,292,448,585] 6 := vQ 866 33554431 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u212 : V 1023 139 [7,56,292,448,585] 5 := vQ 884 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u213 : V 8191 1117 [7,56,448,2340,3584,4681] 8 := vQ 7074 4398046511103 8521760 9050209 [(8135,7),(4607,7),(7743,7),(8184,6)] (by decide +kernel) (bc (vb 0xa04708a0cb10814718c1c920a24d2cd u189 rfl) (bc (vb 0x40470840c51081471c924d u190 rfl) (bc (vb 0x18a1cb20c24d28d2cd u211 rfl) (bc (vb 0x40450860c710814918a1cb20c24d28d2cd u212 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u214 : V 16383 2749 [15,240,1092,3840,4369,10376] 8 := vQ 13634 281474976710655 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u215 : V 16383 2715 [15,240,1092,3840,4369,10376] 7 := vQ 13668 562949953421311 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq216 : vaq := (0x800010000200004000080001,0x33103700660041ddd07772ea0e,0x30007000600001c000070000e,0x22003000220001110007704004,0x3010110060000111c022204a04,0x101500000001c0007000e000,0x40445044428808,0x180004000060001c000380006)
def vzk216 : Nat → List W → Nat := vbu (vbm 18) vzq216
def vzt216 : vcs := vby 19 6 3 vzq216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo216 : vdb 262143 43453 vzt216 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u216 : V 262143 43453 [15,240,3840,17476,61440,69905,166024] 10 := vQ8 218690 0xffffffffffffffffffff 545392672 596252769 [(261903,9),(96119,9),(258303,9),(262128,8),(134894,7)] (vc9 vzk216 vzo216) (by decide +kernel) (bc (vb 0x1004c0840cd10915018e1ca20c24f2cd312351392 u188 rfl) (bc (vb 0xc51061471891ca20b24d28e2cf311391 u213 rfl) (bc (vb 0x20d24e28f2d03113523913d2 u214 rfl) (bc (vb 0x50460870c810914a18b1cc20d24e28f2d03113523913d2 u215 rfl) (bc (vb 0x804c0840c610a14c1cb20c2522d2 u190 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u217 : V 16383 669 [7,56,448,2340,3584,4681] 8 := vQ 15714 281474976710655 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u218 : V 32767 8621 [15,240,1092,3840,4369,10376] 8 := vQ 24146 72057594037927935 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u219 : V 2047 93 [7,56,292,448,585] 6 := vQ 1954 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u220 : V 32767 8637 [15,240,1092,3840,4369,10376] 8 := vQ 24130 72057594037927935 32 33 [(22391,7)] (by decide +kernel) (bc (vb 0xc51061471891ca20b24d28f30f u219 rfl) vc) (by decide +kernel)
lemma u221 : V 2047 538 [15,68,240,273,648] 6 := vQ 1509 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u222 : V 4095 1143 [7,56,448,585,1316] 6 := vQ 2952 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u223 : V 32767 8619 [15,240,1092,3840,4369,10376] 8 := vQ 24148 72057594037927935 133152 137313 [(22391,7),(32752,7),(31675,7)] (by decide +kernel) (bc (vb 0xa0460860c914a18b1cb20a24d28f u154 rfl) (bc (vb 0x50460870c810914a18b1cc20d24e28f2cd30e34f u221 rfl) (bc (vb 0x840c51061481891ca20c24d28e2cf34f u222 rfl) vc))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u224 : V 2047 157 [7,56,292,448,585] 7 := vQ 1890 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u225 : V 32767 10941 [15,240,1092,3840,4369,10376] 8 := vQ 21826 18014398509481983 32 32 [(22391,8)] (by decide +kernel) (bc (vb 0xc51061471891ca20b24d28f30f u224 rfl) vc) (by decide +kernel)
lemma u226 : V 2047 85 [7,56,292,448,585] 6 := vQ 1962 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq227 : vaq := (0x100001000010000100001,0x4530711077516075530750777,0x700007000070000700007,0x110100022004040430400444,0x500400070014040500400474,0x530401044110011110100700,0x11011116010000010111,0x600005000060000600007)
def vzk227 : Nat → List W → Nat := vbu (vbm 19) vzq227
def vzt227 : vcs := vby 20 5 3 vzq227
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo227 : vdb 524287 137917 vzt227 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u227 : V 524287 137917 [15,240,3840,17476,61440,69905,166024] 10 := vQ8 386370 0x3ffffffffffffffffffffff 9150170671482912 10007999137847393 [(358263,9),(524047,9),(520447,9),(524272,9),(462847,9),(506635,7),(356471,7),(358151,7),(506800,7)] (vc9 vzk227 vzo227) (by decide +kernel) (bc (vb 0xc51061471891ca20b24d28e2cf311353393 u217 rfl) (bc (vb 0x10914a18b1cc20d24e28f2d03113523933d1412453 u218 rfl) (bc (vb 0x20d24e28f2d03113523933d1412453 u220 rfl) (bc (vb 0x50460870c810914a18b1cc20d24e28f2d03113523933d1412453 u223 rfl) (bc (vb 0x311352393 u225 rfl) (bc (vb 0x840c910a14c18d1ce2102512932d23103513d2412 u72 rfl) (bc (vb 0xc510614718d1ce20f251293 u219 rfl) (bc (vb 0xc910a14b18d1ce20f25129330f351393413 u226 rfl) (bc (vb 0x50460880c910a14c18d1ce2102512922d33113533d3413453 u222 rfl) vc))))))))) (by decide +kernel)
lemma u228 : V 255 141 [7,56,73,146] 6 := vQ 114 65535 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u229 : V 1023 537 [15,136,240,273,546] 6 := vQ 486 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u230 : V 31 17 [7,9,18] 3 := vQ 14 63 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u231 : V 16383 8605 [15,240,2184,3840,4369,8738] 9 := vQ 7778 562949953421311 8521760 9840802 [(14087,7),(12407,7),(16368,7),(12400,4)] (by decide +kernel) (bc (vb 0xc910a14b18d1ce u228 rfl) (bc (vb 0xc510614718d1ce u228 rfl) (bc (vb 0x50460870c810914a18b1cc20d24e28d2ce u229 rfl) (bc (vb 0x50460870cd10e14e18e30e u230 rfl) vc)))) (by decide +kernel)
lemma u232 : V 2047 1070 [7,56,146,448,585] 5 := vQ 977 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq233 : vaq := (0x100010001000100010001000100010001,0x5900790750d4790771f070f371f05dd559c0,0x90000070004000700f00003004000d00040,0x48000904004409041110004000f0044400c0,0x110100d01101115000f01110044509c0,0x3103101020022120101111f00d001100,0x2022212011110000,0x300060004000600060006000600070006)
def vzk233 : Nat → List W → Nat := vbu (vbm 15) vzq233
def vzt233 : vcs := vby 16 9 4 vzq233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo233 : vdb 32767 16829 vzt233 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u233 : V 32767 16829 [15,240,1092,3840,4369,8738] 9 := vQ8 15938 72057594037927935 34905131040 39268268129 [(28927,8),(32752,8),(28398,6),(22793,5),(22928,5),(31488,5)] (vc9 vzk233 vzo233) (by decide +kernel) (bc (vb 0x40480880c610618820e24d28f30e u166 rfl) (bc (vb 0xc0480890c510a18b1cb20d24e28f30f34f u167 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2cf u232 rfl) (bc (vb 0xc0440890cc10d14f20c u169 rfl) (bc (vb 0xc0480890c510d14f1cc20c u169 rfl) (bc (vb 0xf04c08d0c910e14a20f24c2cd30f u11 rfl) vc)))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u234 : V 2047 1932 [7,56,146,448,585] 7 := vQ 115 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u235 : V 2047 1653 [7,56,292,448,585] 7 := vQ 394 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u236 : V 2047 1966 [7,56,292,448,585] 6 := vQ 81 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u237 : V 2047 1612 [7,56,146,448,585] 6 := vQ 435 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq238 : vaq := (0x20000400008000100002000040000800010000200004000080001,0x412a055c15a180280c06808241d55a802b034060a8e80345ece0301c0,0x22001c000180000c000002009400002803000000e00044006000180,0x120014800808008000200820095428001010000a040020444c010100,0x12a014814a180080802800201c0088009034020202003446800101c0,0x4440400000000000000404440000000002028200000888000000,0xccc000000,0xa000180002800030000a000180002000050000c00014000300005)
def vzk238 : Nat → List W → Nat := vbu (vbm 18) vzq238
def vzt238 : vcs := vby 19 12 4 vzq238
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo238 : vdb 262143 204444 vzt238 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u238 : V 262143 204444 [15,240,3840,8738,34952,61440,69905] 10 := vQ8 57699 0xffffffffffffffffffff 2233928386592 2512078383266 [(198519,8),(253392,8),(250077,8),(227079,8),(200157,7),(225399,7),(218448,6)] (vc9 vzk238 vzo238) (by decide +kernel) (bc (vb 0xc51061471891ca20b251292412 u234 rfl) (bc (vb 0x50470880c910b14c18d1cf2102512922d2412 u235 rfl) (bc (vb 0x50470880c510814818d1cf210251292 u235 rfl) (bc (vb 0xcd10e14f1891ca20b251292412 u234 rfl) (bc (vb 0x430840c51071481891cb20c251292412 u236 rfl) (bc (vb 0xc510614718d1ce20f251292 u237 rfl) (bc (vb 0x120510870c510f14d18b1c9212291311 u0 rfl) vc))))))) (by decide +kernel)
lemma u239 : V 2047 202 [15,34,240,273,580] 6 := vQ 1845 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u240 : V 2047 201 [15,34,240,273,580] 6 := vQ 1846 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u241 : V 2047 428 [7,56,73,448,658] 6 := vQ 1619 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u242 : V 32767 3241 [15,240,546,3840,4369,9284] 8 := vQ 29526 18014398509481983 545392672 562436193 [(32221,7),(32752,7),(32527,7),(28398,7),(23483,7)] (by decide +kernel) (bc (vb 0x40430840cc10b14918820b24e28d2cf30f34f u199 rfl) (bc (vb 0x50460870c810914a18b1cc20d24e28f2cd30e34f u239 rfl) (bc (vb 0x10914a18b1cc20d24e28f2cd30e34f u240 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2cf u241 rfl) (bc (vb 0xa04908c0c61481891ca20a24d28f u241 rfl) vc))))) (by decide +kernel)
lemma u243 : V 2047 173 [15,34,240,273,580] 5 := vQ 1874 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u244 : V 2047 430 [7,56,73,448,658] 5 := vQ 1617 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u245 : V 4095 423 [7,56,448,585,1170] 5 := vQ 3672 68719476735 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u246 : V 32767 3245 [15,240,546,3840,4369,9284] 8 := vQ 29522 72057594037927935 545392672 579479649 [(32752,7),(23483,7),(28927,6),(28398,6),(32221,6)] (by decide +kernel) (bc (vb 0x50460870c810914a18b1cc20d24e28f2cd30e34f u239 rfl) (bc (vb 0xa04908c0c61481891ca20a24d28f u241 rfl) (bc (vb 0x20d24e28f u243 rfl) (bc (vb 0x20430840c610714818a1cb20c24e28f2cf u244 rfl) (bc (vb 0x430840c51071481891cb20c24d28e2cf30f u245 rfl) vc))))) (by decide +kernel)
lemma u247 : V 32767 3289 [15,240,546,3840,4369,9284] 7 := vQ 29478 72057594037927935 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u248 : V 2047 301 [7,56,146,448,585] 5 := vQ 1746 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq249 : vaq := (0x1000010000100001000010000100001000010000100001,0x4f00f60c6e55d1064d0d40e6c606ea4bb0b60cee6d90555c0d,0x10010000e00d000000d00220000e000b000000e000050000d,0x20020006004400001010022c0022200b0b000e00110104404,0x200f00c000500000d000026c006000110100c220d00005000,0x400400c220501004101004442044002202204442400411001,0xf00020444111102440400e002044a0b000000002490411c01,0x6000060000600006000060000600007000070000600006)
def vzk249 : Nat → List W → Nat := vbu (vbm 19) vzq249
def vzt249 : vcs := vby 20 10 4 vzq249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo249 : vdb 524287 51929 vzt249 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u249 : V 524287 51929 [15,240,3840,8738,61440,69905,148548] 10 := vQ8 472358 0x3ffffffffffffffffffffff 142971416741920 160773033302113 [(524047,9),(524272,9),(462847,9),(520447,8),(515341,7),(397038,7),(375728,7),(372923,6)] (vc9 vzk249 vzo249) (by decide +kernel) (bc (vb 0x10914a18b1cc20d24e28f2d03113523933d1412453 u242 rfl) (bc (vb 0x50460870c810914a18b1cc20d24e28f2d03113523933d1412453 u246 rfl) (bc (vb 0x70460850c810b14a1891cc20b312351393412 u246 rfl) (bc (vb 0x20d24e28f2d03113523933d1412453 u247 rfl) (bc (vb 0x40430840d010f14d18c1cb2522912d3310413453 u199 rfl) (bc (vb 0x20430840ca10b14c18c1cc20c2522932d2453 u241 rfl) (bc (vb 0xe04d0900ca10914c18c1c92512932ce3503d1 u241 rfl) (bc (vb 0x840c510614818d1ce21025129330e u248 rfl) vc)))))))) (by decide +kernel)
lemma u250 : V 1023 669 [15,68,240,273,546] 6 := vQ 354 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u251 : V 31 21 [7,9,18] 3 := vQ 10 63 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u252 : V 16383 8605 [15,240,1092,3840,4369,8738] 9 := vQ 7778 562949953421311 8521760 9840802 [(15280,7),(15115,7),(12543,7),(12299,4)] (by decide +kernel) (bc (vb 0x50460880c910a14c18d1ce20a24c2ce30e u228 rfl) (bc (vb 0x840c910a14c18d1ce u228 rfl) (bc (vb 0x20d24e u250 rfl) (bc (vb 0x840cd10e u251 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u253 : V 16383 13102 [7,56,448,3584,4681,9362] 8 := vQ 3281 281474976710655 32 32 [(16376,8)] (by decide +kernel) (bc (vb 0xc0490860ca10714a18b20b24d28e30e u133 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u254 : V 2047 1638 [7,56,448,585,1170] 7 := vQ 409 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u255 : V 32767 29100 [15,240,3840,4369,8738,17476] 8 := vQ 3667 72057594037927935 32 32 [(24029,8)] (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28f30f u254 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u256 : V 32767 29084 [15,240,3840,4369,8738,17476] 8 := vQ 3683 72057594037927935 32 32 [(15291,8)] (by decide +kernel) (bc (vb 0xc0440880c910c14c18a1c920c24d28e u133 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u257 : V 32767 31388 [15,240,3840,4369,8738,17476] 7 := vQ 1379 18014398509481983 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u258 : V 2047 1646 [7,56,448,585,1170] 6 := vQ 401 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u259 : V 2047 1838 [7,56,448,585,1170] 5 := vQ 209 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq260 : vaq := (0x1000010000100001000010000100001,0x5cd40600e25dd405cdc03930b59d05604e0,0xd00000e000d0000d000030000005000e0,0x10140200220d00010100090000900020420,0x1c1004004211140101c00900b09d0040440,0x4444000000444401c1c0111011110100000,0x4cc0044440202024040400000,0x6000040000600006000070000700004)
def vzk260 : Nat → List W → Nat := vbu (vbm 19) vzq260
def vzt260 : vcs := vby 20 7 3 vzq260
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo260 : vdb 524287 465564 vzt260 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u260 : V 524287 465564 [15,240,3840,61440,69905,139810,279620] 10 := vQ8 58723 0x3ffffffffffffffffffffff 585610922974906400 658807819382167649 [(384477,9),(244667,9),(524047,9),(520447,9),(524272,9),(462847,8),(381149,7),(244656,7),(331229,6),(397038,6)] (vc9 vzk260 vzo260) (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28f2d0311353390 u253 rfl) (bc (vb 0x904a08c0c51061481891ca20a24d28e2d0311352 u253 rfl) (bc (vb 0x10914a18b1cc20d24e28f2d03113523933d1412453 u255 rfl) (bc (vb 0x20d24e28f2d03113523933d1412453 u256 rfl) (bc (vb 0x904b08a0cc14720d24f28e2d03113533923d1413 u256 rfl) (bc (vb 0x311352393 u257 rfl) (bc (vb 0x430840c510714818d1cf210251293 u258 rfl) (bc (vb 0x904a08c0c510614818d1ce2102512922d0311350 u258 rfl) (bc (vb 0x430840c51071481891cb20c251293413 u259 rfl) (bc (vb 0x20430840ca10b14c18c1cc20c2522932d2453 u259 rfl) vc)))))))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u261 : V 1023 750 [9,18,71,184,292] 7 := vQ 273 2097151 2080 2210 [(1014,5),(1005,5)] (by decide +kernel) (bc (vb 0x70480c61081481891ca u163 rfl) (bc (vb 0x80470860c61061481891ca u163 rfl) vc)) (by decide +kernel)
lemma u262 : V 127 67 [7,9,18,36] 4 := vQ 60 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u263 : V 127 70 [5,10,19,44] 4 := vQ 57 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u264 : V 127 71 [5,10,19,44] 4 := vQ 56 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u265 : V 1023 539 [21,42,67,140,304] 7 := vQ 484 33554431 8521760 9054370 [(1002,5),(981,5),(956,5),(883,5)] (by decide +kernel) (bc (vb 0x20440860c710814918a1ca u262 rfl) (bc (vb 0x450c710914818a1c920a u262 rfl) (bc (vb 0x30440850c610814918a u263 rfl) (bc (vb 0x850c610714918a20a u264 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u266 : V 255 102 [7,18,56,73,164] 6 := vQ 153 65535 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u267 : V 4095 1335 [56,146,448,519,1097,2340] 8 := vQ 2760 34359738367 32 33 [(3576,7)] (by decide +kernel) (bc (vb 0x40450860c710814918b1cc20b28c u266 rfl) vc) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u268 : V 255 76 [7,9,36,56,82] 6 := vQ 179 32767 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u269 : V 511 141 [9,36,56,71,146] 5 := vQ 370 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u270 : V 511 138 [12,42,48,67,149] 5 := vQ 373 262143 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u271 : V 4095 1125 [56,73,292,448,519,1170] 8 := vQ 2970 34359738367 545392672 579479713 [(3576,7),(4039,6),(4022,6),(3803,6),(3647,6)] (by decide +kernel) (bc (vb 0x40450860c710814918b1cc20b28c u268 rfl) (bc (vb 0xc710814918a1cb20c u269 rfl) (bc (vb 0x20430850c610814918a1cb20c24b28c u270 rfl) (bc (vb 0x20880c714718a1cb20c24b u270 rfl) (bc (vb 0x30c618a1cb20c u269 rfl) vc))))) (by decide +kernel)
lemma u272 : V 511 204 [9,18,36,71,184] 6 := vQ 307 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u273 : V 511 210 [3,21,42,76,176] 6 := vQ 301 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u274 : V 511 203 [3,21,42,76,176] 5 := vQ 308 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u275 : V 511 218 [3,21,42,76,176] 5 := vQ 293 1048575 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u276 : V 4095 1638 [7,73,146,292,568,1472] 8 := vQ 2457 68719476735 8521760 9054305 [(4088,7),(3803,7),(4022,6),(3949,6)] (by decide +kernel) (bc (vb 0x40450860c710814918a1cb20c u272 rfl) (bc (vb 0x840c510714818a1cb20c u273 rfl) (bc (vb 0x20430850c610814918a1cb20c24b28c u274 rfl) (bc (vb 0x430840c610714918a1cb20c24c28c u275 rfl) vc)))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u277 : V 2047 1574 [7,56,146,292,960,1097] 7 := vQ 473 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u278 : V 2047 1556 [7,56,146,292,960,1097] 7 := vQ 491 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u279 : V 1023 558 [7,56,73,146,292,960] 6 := vQ 465 33554431 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u280 : V 255 196 [7,18,36,120,137] 5 := vQ 59 32767 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u281 : V 255 198 [7,18,36,120,137] 5 := vQ 57 65535 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq282 : vaq := (0x200040008001000200040008001,0x7212e641a8298902ccc5999bbaa8cd,0x101222402028090000c0180002800d,0x32006400a80088004c408881380044,0x4202844108080000888111822280c0,0x2c005800b800888,0x10888000,0x800100020003000a00140030006)
def vzk282 : Nat → List W → Nat := vbu (vbm 14) vzq282
def vzt282 : vcs := vby 15 8 3 vzq282
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo282 : vdb 16383 12460 vzt282 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u282 : V 16383 12460 [15,240,546,1092,2184,7936,8465] 9 := vQ8 3923 281474976710655 142971416741920 156374986791009 [(15837,8),(15291,8),(14199,8),(7918,7),(14087,6),(15629,6),(14192,6),(15280,6)] (vc9 vzk282 vzo282) (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28e30e u277 rfl) (bc (vb 0x50460880c51061891ca20c24d28e2cd u277 rfl) (bc (vb 0xc51061471891ca20b24d28e30e u278 rfl) (bc (vb 0x20430840c610714818a1cb20c24d2cd u279 rfl) (bc (vb 0xc910a14b18d1ce u280 rfl) (bc (vb 0x430840c910b14c18d1ce u281 rfl) (bc (vb 0x50470860c910b14a18d1ce20b24d28d u280 rfl) (bc (vb 0x50460880c910a14c18d1ce20a24c2ce30e u281 rfl) vc)))))))) (by decide +kernel)
lemma u283 : V 16383 8303 [146,519,1080,2496,4169,8484] 7 := vQ 8080 562949953421311 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u284 : V 16383 93 [292,519,1080,2496,4169,8338] 6 := vQ 16290 35184372088831 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u285 : V 1023 559 [18,71,184,265,548] 4 := vQ 464 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u286 : V 1023 29 [36,71,184,265,530] 4 := vQ 994 16777215 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq287 : vaq := (0x10000200004000080001,0x3aba05730a2c0556c86ba9b0,0x20a00120004014080680900,0x2ba00200a080502482020b0,0x81000530820044408088110,0x102201020200001040410920,0x208804110000000000020880,0x60000c0000c000300006)
def vzk287 : Nat → List W → Nat := vbu (vbm 18) vzq287
def vzt287 : vcs := vby 19 5 3 vzq287
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo287 : vdb 262143 131517 vzt287 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u287 : V 262143 131517 [1092,4111,8432,20224,33041,66082,133256] 9 := vQ8 130626 0xffffffffffffffffffff 545392672 613558433 [(196061,8),(256944,7),(128887,7),(176349,5),(110711,5)] (vc9 vzk287 vzo287) (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28e2cf3103523d2 u283 rfl) (bc (vb 0x90500850cc11214818a1d121124f28e2d13503923d1412 u208 rfl) (bc (vb 0xc51061471891ca20b24d28e2cf310351391 u284 rfl) (bc (vb 0x430840c510714818d1ce210252 u285 rfl) (bc (vb 0xc510614718d1ce210251 u286 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u288 : V 8191 6246 [146,448,519,1080,2121,4388] 7 := vQ 1945 4398046511103 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u289 : V 1023 654 [56,71,137,274,548] 6 := vQ 369 33554431 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u290 : V 1023 276 [36,71,184,265,530] 5 := vQ 747 2097151 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u291 : V 127 102 [12,19,37,74] 4 := vQ 25 4095 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq292 : vaq := (0x40001000040001,0x7aa80c0307a0817d9d,0x82800030020000d00,0x12800401020080100d,0x208808020420002494,0x4220000004a0804111,0x10888,0x180003000180007)
def vzk292 : Nat → List W → Nat := vbu (vbm 17) vzq292
def vzt292 : vcs := vby 18 4 2 vzq292
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo292 : vdb 131071 82348 vzt292 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u292 : V 131071 82348 [1092,3840,4111,8432,16657,33314,67720] 9 := vQ8 48723 0x3fffffffffffffffff 545392672 613562529 [(97757,8),(125872,7),(61559,6),(88329,5),(92560,5)] (vc9 vzk292 vzo292) (by decide +kernel) (bc (vb 0x430840c51071481891cb20c24d28e2cf31134f u288 rfl) (bc (vb 0x50460880c910a14c18e1cf2102512d1351 u289 rfl) (bc (vb 0xc510614718d1ce20f250 u290 rfl) (bc (vb 0x440890cc10d14f19120c u291 rfl) (bc (vb 0x50480890cc10e14f1911ce20e2ce u291 rfl) vc))))) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u293 : V 2047 486 [7,56,73,146,960,1316] 6 := vQ 1561 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u294 : V 2047 397 [7,56,146,292,960,1097] 6 := vQ 1650 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u295 : V 2047 233 [15,34,68,496,529,1160] 5 := vQ 1814 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u296 : V 2047 237 [15,34,68,496,529,1160] 5 := vQ 1810 1073741823 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u297 : V 4095 431 [7,56,146,960,1097,2340] 5 := vQ 3664 34359738367 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u298 : V 4095 429 [7,56,146,960,1097,2340] 5 := vQ 3666 68719476735 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq299 : vaq := (0x1000100010001000100010001,0x6a0b12036cd05cc05a0a5aa05cc0,0xb000300d00440000a02a000c0,0x2020202044004c0020a1a000440,0x2a0100002c101c001a0048801c00,0x4808000048804880480800004880,0,0x4000300040003000300030003)
def vzk299 : Nat → List W → Nat := vbu (vbm 15) vzq299
def vzt299 : vcs := vby 16 7 3 vzq299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo299 : vdb 32767 3741 vzt299 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u299 : V 32767 3741 [15,240,546,1092,7936,8465,18568] 8 := vQ8 29026 72057594037927935 34905131040 37086701665 [(24302,7),(14199,7),(32752,6),(32527,6),(32221,6),(31675,6)] (vc9 vzk299 vzo299) (by decide +kernel) (bc (vb 0x20430840c610714818a1cb20c24d28f2cf u293 rfl) (bc (vb 0xc51061471891ca20b24d28e30e u294 rfl) (bc (vb 0x50460870c810914a18b1cc20d24e28f2cd30e34f u295 rfl) (bc (vb 0x10914a18b1cc20d24e28f2cd30e34f u296 rfl) (bc (vb 0x430840c51071481891cb20c24d28e2cf30f u297 rfl) (bc (vb 0x840c51061481891ca20c24d28e2cf34f u298 rfl) vc)))))) (by decide +kernel)
lemma u300 : V 8191 431 [56,146,519,1472,2121,4388] 6 := vQ 7760 4398046511103 0 0 [] (by decide +kernel) vc (by decide +kernel)
lemma u301 : V 2047 253 [15,34,68,496,529,1160] 5 := vQ 1794 268435455 0 0 [] (by decide +kernel) vc (by decide +kernel)
def vzq302 : vaq := (0x1000008000040000200001000008000040000200001,0x90ce4485502bb81121980900aa48653264241b012090aa0,0x4440051000b800018800000a000030040402012000220,0xc2008050011010201800002a006110240009002000a20,0xc24404400b800101100100a00061304024110100100a0,0x100e0480402220000000080088080502202000000080880,0x80880000000000000000000000404400000000000000000,0x50000180001800006000030000280000c0000600003)
def vzk302 : Nat → List W → Nat := vbu (vbm 20) vzq302
def vzt302 : vcs := vby 21 9 4 vzq302
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma vzo302 : vdb 1048575 59901 vzt302 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma u302 : V 1048575 59901 [15,3840,8738,17476,65776,192512,266513,559240] 10 := vQ8 988674 0xffffffffffffffffffffffff 2233928386592 2512078649441 [(982799,9),(489335,9),(593646,7),(1039824,7),(1031088,7),(1028283,7),(852223,6)] (vc9 vzk302 vzo302) (by decide +kernel) (bc (vb 0x10914a18b1cc20d24e28f2d03123533943d2453494 u299 rfl) (bc (vb 0xf04b0c710e14a18b1ca20d24d28f2ce313352391453 u299 rfl) (bc (vb 0x20430840ca10b14c18c1cc20c2512942d1414 u293 rfl) (bc (vb 0x50470880c910b14c18d1cf2102512922d33143923d4412454 u300 rfl) (bc (vb 0x50460880c910a14c18d1ce2102512922d33143513d3453494 u300 rfl) (bc (vb 0x50460880c510618d1ce2102512922d33143d4414454494 u300 rfl) (bc (vb 0x211253294 u301 rfl) vc))))))) (by decide +kernel)
set_option maxRecDepth 10000 in
lemma sol2015 : root 2015 := vav (Ms:=46892497643) (Ks:=11) (by decide +kernel) (vb 0x1206409e0cc10614d19f1d921f2522902e231c3523a23d242045a4994e461e65c6df75f7a2 u61 rfl)
set_option maxRecDepth 10000 in
lemma sol2031 : root 2031 := vav (Ms:=49073541165) (Ks:=10) (by decide +kernel) (vb 0x1e0640920c611915f18d1de21c2622902df31b3613d24646de7a2824 u17 rfl)
set_option maxRecDepth 10000 in
lemma sol2039 : root 2039 := vav (Ms:=42540625920) (Ks:=10) (by decide +kernel) (vb 0x130540950d810d14e18f1d221f2602a12e431935a39b3de4534944d55185d961a65b75f7a07e1824 u117 rfl)
set_option maxRecDepth 10000 in
lemma sol2043 : root 2043 := vav (Ms:=41876093415) (Ks:=10) (by decide +kernel) (vb 0x120640860cc10d15f1921d220f26129f2cf30e3603a43d24647a07e1 u13 rfl)
set_option maxRecDepth 10000 in
lemma sol2045 : root 2045 := vav (Ms:=50466061295) (Ks:=11) (by decide +kernel) (vb 0x1061471881c920a24c28d2ce30f3503923df4204614a24e47e1 u129 rfl)
set_option maxRecDepth 10000 in
lemma sol2046 : root 2046 := vav (Ms:=42530402343) (Ks:=10) (by decide +kernel) (vb 0xc610d14e18f1d221f2602a12e431935a39b3de45a65b75f7a07e1824 u117 rfl)
abbrev vgExt2047 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1116964193296]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol2047 : root 2047 := vah 2047 6 vgExt2047 (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 17452565520 then 1116964193296 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2542630490112,343606165504,7),(2862209826816,551366426624,7),(2818186414656,619012163648,7),(894108356608,69323620352,8),(3141461606400,2819184918528,9),(3140706816000,2543703195648,9),(400519594037,275960299569,9),(2590939024237,2200096999785,9),(2818265501741,612794409,10),(942438535168,895039733760,10)]) (by decide +kernel) (bc (vb 0x2504d0930ea1121581a71cf2153253a54534aa52a927 u18 rfl) (bc (vb 0x1e05909c0e411f1621aa1e522861e6de7a486492a9ea u34 rfl) (bc (vb 0xc04a0870ea12816519e1dc21924c61e6ea7689ea u18 rfl) (bc (vb 0xd05008f0e51281671991dc21b25229e3904656286a76e8768927 u180 rfl) (bc (vb 0x130550960d81251671a81ea21925b29c2de31f3613a23e46256a76e876a7a58278688ea u126 rfl) (bc (vb 0x130560950d81251681a71ea20d25028f2d231f3623a13e44534965585e57a882786a8e8928 u126 rfl) (bc (vb 0x430850c61131551971d821f2612a32e4325367 u252 rfl) (bc (vb 0x430840c610714918a1cc21f2612a22e43253673aa864 u233 rfl) (bc (vb 0x1004f08d0d211214d1901cd21c25b2992de3163553933d84284654aa52a56562569c7659ea u249 rfl) (bc (vb 0xd04f0900d21131551961d821925b29c2de31f3613a23e44254674a851f5625e46276a86df7627a4827868928 u260 rfl) vc)))))))))))
set_option maxRecDepth 10000 in
lemma sol3039 : root 3039 := vav (Ms:=29444126427) (Ks:=11) (by decide +kernel) (vb 0x1106309d0cb14d19f1d921f2512902e231c3513903d142045a4994e361d65c6df7227a0 u61 rfl)
set_option maxRecDepth 10000 in
lemma sol3055 : root 3055 := vav (Ms:=494260253) (Ks:=10) (by decide +kernel) (vb 0x1d0570910c511915318d1dd21c2562902d931b3553d141751b55d59c61d69c6dd u17 rfl)
set_option maxRecDepth 10000 in
lemma sol3063 : root 3063 := vav (Ms:=460175067) (Ks:=11) (by decide +kernel) (vb 0x1105709d0cb14d1931d92132512902d631c3513903d141445a4994d755d59c65d u61 rfl)
set_option maxRecDepth 10000 in
lemma sol3067 : root 3067 := vav (Ms:=6125015) (Ks:=10) (by decide +kernel) (vb 0x110570850cb10d1531911d120f25528d2cf30e3543973d14144d5517 u13 rfl)
set_option maxRecDepth 10000 in
lemma sol3069 : root 3069 := vav (Ms:=8255455) (Ks:=11) (by decide +kernel) (vb 0x1471881c920a24b28d2ce30f3503913d34144554964d7517 u129 rfl)
set_option maxRecDepth 10000 in
lemma sol3070 : root 3070 := vav (Ms:=391999511) (Ks:=10) (by decide +kernel) (vb 0xc510d14e18f1d12132542952d731935a39b3dd41949a4db51959a61b65b u117 rfl)
abbrev vgExt3071 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,558482096648,1134416758816]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3071 : root 3071 := vah 3071 6 vgExt3071 (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 8726282760 then 558482096648 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2405500452883,206426865681,7),(2405500530707,68987985937,8),(400519594037,275960299569,9),(2573759154013,2200096998745,9),(2325554352128,2269697736704,10),(2543006610903,335619409,10)]) (by decide +kernel) (bc (vb 0x50850ea12616519d1da21962666a72596a u18 rfl) (bc (vb 0x50850d110e14d1aa1e622525d29a2d930e35162a666725 u24 rfl) (bc (vb 0x430850c61131551971d821f2612a32e4325367 u231 rfl) (bc (vb 0x430840c510714918a1cb21f2612a22e33253673aa7a1 u233 rfl) (bc (vb 0xd04f0910d21131551971d821925b29d2de31f3613a33e442546a49f5235a55ea61f6a372576a8238a58ea u238 rfl) (bc (vb 0xc51071481891cb20d24e28f2d131935a39b3dd4254674aa65b725 u249 rfl) vc)))))))
set_option maxRecDepth 10000 in
lemma sol3551 : root 3551 := vav (Ms:=49085337600) (Ks:=10) (by decide +kernel) (vb 0x130560950d810d15018f1d221f2622a12e431935c39b3de4534965585d961e6de75f7a2864 u70 rfl)
set_option maxRecDepth 10000 in
lemma sol3567 : root 3567 := vav (Ms:=49085337600) (Ks:=10) (by decide +kernel) (vb 0x130560950d810d15018f1d221f2622a12e431935c39b3de4534965585d961e6de75f7a2864 u74 rfl)
abbrev vgExt3575 : List Nat := [1443109011519,2817498550208,2611340374016,1787763359744,67645734912,1090785345,2181570690,4363141380,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3575 : root 3575 := vah 3575 6 vgExt3575 (fun w : Nat => if w = 63 then 1443109011519 else if w = 4032 then 2817498550208 else if w = 258048 then 2611340374016 else if w = 1056964608 then 1787763359744 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(1512050053133,412384264201,9),(412572512271,274945318921,10),(1512084140047,1511895900169,10),(1374883794973,1099847532569,10),(1559823040556,612532264,10),(1560913825837,139125489705,11)]) (by decide +kernel) (bc (vb 0x430840cd10f1501931d521625929b2dc3263673a93e64a95265696266a96e69699a9 u84 rfl) (bc (vb 0x10d14e18f1d02132542952d631935a39b3dc4264674994da51b55c u89 rfl) (bc (vb 0x10d14e18f1d02132542952d631935a39b3dc4264674a94d951a55b61c66969c6e99699a9 u93 rfl) (bc (vb 0x430840c510d14f1901d12132552962d731935b39c3dd42746949951c55d5a769c6dd727 u98 rfl) (bc (vb 0xf0500920d21121951d621825b29c2de3213623a43e94274665245695e66a46e97668248698e69a9 u102 rfl) (bc (vb 0x430840c610d14f1901d22132552962d831935b39c3de41f4614a24e45265675a95dc69e6e17627a68278678e7 u113 rfl) vc)))))))
set_option maxRecDepth 10000 in
lemma sol3579 : root 3579 := vav (Ms:=48330365760) (Ks:=10) (by decide +kernel) (vb 0x704a0890cc10d15018f1d22132562952d831f3623a13e44614965165585df7a4864 u66 rfl)
set_option maxRecDepth 10000 in
lemma sol3581 : root 3581 := vav (Ms:=65514495808) (Ks:=11) (by decide +kernel) (vb 0x704a0890cb10c14d1901cf2112522932d63153573983df4224614a34e451f5615a25e37a1863 u61 rfl)
set_option maxRecDepth 10000 in
lemma sol3582 : root 3582 := vav (Ms:=221565773) (Ks:=10) (by decide +kernel) (vb 0x704a0890c71071491991dc21b2532962d53503d349951b55c61c u78 rfl)
abbrev vgExt3583 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,279241048324,567208379408,1134416758816]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3583 : root 3583 := vah 3583 6 vgExt3583 (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 4363141380 then 279241048324 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2542838796288,68786618368,7),(2542620692493,343597416457,7),(3411965643328,3300145498176,8),(2556579337024,2268816507200,8),(2556579337024,2543694414144,8),(1168243088237,8817001,10),(3415572929389,1100585535849,10)]) (by decide +kernel) (bc (vb 0x1004f08d0dc11b1591aa1e722531061c92a u34 rfl) (bc (vb 0x40430840ea1271651901cf20d32a3a73e5 u18 rfl) (bc (vb 0xc04a0870e912a1651a41e221f25e29c2d96de7647a986a8e592a u76 rfl) (bc (vb 0x2a0670a50ca1091471a21e121f25028f2cd32a3a73e57a5825 u8 rfl) (bc (vb 0x2a0670a50ca1091471a21e121f25028f2cd32a3a73e57a5825 u3 rfl) (bc (vb 0x704a0890cc10714c1891cc2132562952d83503d2425469496516558929 u216 rfl) (bc (vb 0x704a0890cc10714c1891cc20d25028f2d231f3623a13e44254694aa7a4824869929 u227 rfl) vc))))))))
set_option maxRecDepth 10000 in
lemma sol3807 : root 3807 := vav (Ms:=25082032151) (Ks:=10) (by decide +kernel) (vb 0x430c511915b19a1dd21f2612a02e334f3d141961b69d71f7a1823 u70 rfl)
set_option maxRecDepth 10000 in
lemma sol3823 : root 3823 := vav (Ms:=49085153325) (Ks:=10) (by decide +kernel) (vb 0x430840c611915b19c1de2132552962d831f3613a23e449b51955c5de61b u66 rfl)
set_option maxRecDepth 10000 in
lemma sol3831 : root 3831 := vav (Ms:=391999511) (Ks:=10) (by decide +kernel) (vb 0x430c511915b19a1dd2132552942d734f3d141949b4da51d59b61d u70 rfl)
set_option maxRecDepth 10000 in
lemma sol3835 : root 3835 := vav (Ms:=391999511) (Ks:=10) (by decide +kernel) (vb 0x430c511915b19a1dd2132552942d734f3d141949b4da51d59b61d u74 rfl)
set_option maxRecDepth 10000 in
lemma sol3837 : root 3837 := vav (Ms:=221565773) (Ks:=10) (by decide +kernel) (vb 0x430840c710914a18d1cf2102532952d631935b39c3d949951955c69c u78 rfl)
set_option maxRecDepth 10000 in
lemma sol3838 : root 3838 := vav (Ms:=66537652285) (Ks:=11) (by decide +kernel) (vb 0x430840c510615919b1dc21d25e2932d53163573983df4214624a34e451955b59c5dd61e6a36de7237a3823863 u61 rfl)
abbrev vgExt3839 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,139620524162,283604189704,567208379408,1134416758816]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3839 : root 3839 := vah 3839 6 vgExt3839 (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 2181570690 then 139620524162 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2542838743872,343664492864,7),(2542838796288,68786618368,7),(2611340173326,2199023296520,7),(3406982959141,3299608756257,8),(206275899399,206225547265,8),(2542842150925,2542688010249,8),(1168997878637,612632937,10),(3416327719789,1101189351785,10)]) (by decide +kernel) (bc (vb 0x904a0870ea12716519b1dc2192596ea927 u18 rfl) (bc (vb 0x1b05c0990cf11014d1aa1e722531b39c3d961c69c92a u34 rfl) (bc (vb 0x270440900ea11014f1a61ea20e3673909aa u29 rfl) (bc (vb 0x60430860e912a1651a41e121f25228f2cd3253a946a7a492a u76 rfl) (bc (vb 0x1905908d0db10d14f19a1d920e2652a631b35b61a u180 rfl) (bc (vb 0x2a0670a50e512516a1951d621325b29c2d94a752556a6256aa6e792a u3 rfl) (bc (vb 0x430840c610714918a1cc2132552962d831935b39c3de425469558 u216 rfl) (bc (vb 0x430840c610714918a1cc21925b29c2de31f3613a23e44254694aa6de u227 rfl) vc)))))))))
set_option maxRecDepth 10000 in
lemma sol3935 : root 3935 := vav (Ms:=25082032151) (Ks:=10) (by decide +kernel) (vb 0xc510d14e18f1d121f2602a12e331935a39b3dd41961a65b71f7a07e1823 u70 rfl)
set_option maxRecDepth 10000 in
lemma sol3951 : root 3951 := vav (Ms:=391999511) (Ks:=10) (by decide +kernel) (vb 0xc510d14e18f1d12132542952d731935a39b3dd41949a4db51959a61b65b u74 rfl)
set_option maxRecDepth 10000 in
lemma sol3959 : root 3959 := vav (Ms:=391999511) (Ks:=10) (by decide +kernel) (vb 0xc510d14e18f1d12132542952d731935a39b3dd41949a4db51959a61b65b u70 rfl)
set_option maxRecDepth 10000 in
lemma sol3963 : root 3963 := vav (Ms:=41886316992) (Ks:=10) (by decide +kernel) (vb 0x70480890cc10d14e18f1d22132542952d831f3603a13e44614a14e15185df7a07e1 u66 rfl)
set_option maxRecDepth 10000 in
lemma sol3965 : root 3965 := vav (Ms:=59070447040) (Ks:=11) (by decide +kernel) (vb 0x70480890cb10c14d18e1cf2112522932d43153573983df4204614a34e45175985e07a37e48248a4 u61 rfl)
set_option maxRecDepth 10000 in
lemma sol3966 : root 3966 := vav (Ms:=251720655) (Ks:=10) (by decide +kernel) (vb 0x1071481891ca20d24e28f2d031935a39b3dc u51 rfl)
abbrev vgExt3967 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,69810262081,141802094852,283604189704,567208379408,1134416758816]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol3967 : root 3967 := vah 3967 6 vgExt3967 (fun w : Nat => if w = 1090785345 then 69810262081 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(3367841562659,2199560126497,7),(2405181714439,137438961665,7),(2405299154944,68786593792,7),(3405422526499,3300145496097,8),(2412697907648,2268816482624,8),(3971784585216,1650350039040,9),(4055386517504,550637084672,10),(206275899399,206225547265,8),(618861262295,335619409,10)]) (by decide +kernel) (bc (vb 0x20860ea12516919a1d921e62966a76592a u29 rfl) (bc (vb 0xe04d08f0cd10e14f1aa1e522692a96a u34 rfl) (bc (vb 0xe04f08d0da11b1591aa1e622530e34f61a65b92a u34 rfl) (bc (vb 0x60860e912a1651a41e021f25e29a2d962566976a7a492a u76 rfl) (bc (vb 0x2a0660a50c81091471a01e121f24e28f2cd32a3663a57a17e1926 u8 rfl) (bc (vb 0x120640980d112315718d1df21324e2a02d43293683a53ea4124644984e45a35e37a97e98e8929 u181 rfl) (bc (vb 0x1104d08f0d211d15919b1de2172532952d83283653a63e942545a4944ea5255a85e661a65d69d92896aa2a u187 rfl) (bc (vb 0xd04d0990ce10d15a18f1d921b2652a630e39a61a u180 rfl) (bc (vb 0xc51071481891cb20d24e28f2d131935a39b3dd42546865b725 u210 rfl) vc))))))))))
set_option maxRecDepth 10000 in
lemma sol3999 : root 3999 := vav (Ms:=55630049280) (Ks:=10) (by decide +kernel) (vb 0xd04e0910d21131541971d821925a29d2de31f3603a33e441f46049f4e059f5e061f66071f760 u43 rfl)
set_option maxRecDepth 10000 in
lemma sol4015 : root 4015 := vav (Ms:=391999511) (Ks:=10) (by decide +kernel) (vb 0xc510d14e18f1d12132542952d731935a39b3dd41949a4db51959a61b65b u38 rfl)
set_option maxRecDepth 10000 in
lemma sol4023 : root 4023 := vav (Ms:=55630049280) (Ks:=10) (by decide +kernel) (vb 0xd04e0910d21131541971d821925a29d2de31f3603a33e441f46049f4e059f5e061f66071f760 u33 rfl)
set_option maxRecDepth 10000 in
lemma sol4027 : root 4027 := vav (Ms:=3994575) (Ks:=10) (by decide +kernel) (vb 0x1071481891ca20d24e28f2d03133543953d6 u28 rfl)
set_option maxRecDepth 10000 in
lemma sol4029 : root 4029 := vav (Ms:=25082033600) (Ks:=10) (by decide +kernel) (vb 0x70480890cb10d14e18f1d121925a29b2dd31f3603a13e342162166171f7a07e1 u17 rfl)
set_option maxRecDepth 10000 in
lemma sol4030 : root 4030 := vav (Ms:=29444124699) (Ks:=10) (by decide +kernel) (vb 0x840c510d14e1901d121925a29c2dd31f3603a23e341f6206636df7207a37e3863 u13 rfl)
abbrev vgExt4031 : List Nat := [63,4032,258048,16515072,1056964608,67645734912,70901047426,141802094852,283604189704,567208379408,1134416758816]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4031 : root 4031 := vah 4031 6 vgExt4031 (fun w : Nat => if w = 2181570690 then 70901047426 else if w = 4363141380 then 141802094852 else if w = 8726282760 then 283604189704 else if w = 17452565520 then 567208379408 else if w = 34905131040 then 1134416758816 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(3023663531584,824633984064,7),(3024082960384,275146604544,7),(3436594745344,2199627366400,7),(3475702284325,1238024323105,7),(3475702435840,138512826368,7),(3574100824064,2199560290304,7),(3405422669824,3368865112064,8),(3405422669824,3300145635328,8),(426493661184,413457743872,8),(2611561681741,67404105,10)]) (by decide +kernel) (bc (vb 0x704a08b0ea1271681931d621725329356a5a79a89ea u18 rfl) (bc (vb 0x130570960d911d15c1aa1e82275576dd9aa u34 rfl) (bc (vb 0x2905209e0ea10d1591a61cf21b32939245e62a6a976aa2a u29 rfl) (bc (vb 0x430860ea12616919f1e12247a982a8e6969a2a u18 rfl) (bc (vb 0x1f0640a10cd11214f1aa1e922631f3a446196a u34 rfl) (bc (vb 0xd0500920ea1271691991dc21e62a6e77699aaa2a u29 rfl) (bc (vb 0x2a0650a90cd10e1521991da21e25f2a02e432a36546962a6657697aa7e58e992aa2a u3 rfl) (bc (vb 0x2a0650a90cd10e1521991da21e25f2a02e432a36546962a6657697aa7e58e992aa2a u8 rfl) (bc (vb 0x2205009c0df10d1591a11cf21b2672a63223903dc61f6a26df7a1967 u180 rfl) (bc (vb 0x430840c710914a18d1cf2102532952d631935b39c3e642746a49952655961c6a6 u202 rfl) vc)))))))))))
abbrev vgExt4063 : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4063 : root 4063 := vah 4063 6 vgExt4063 (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2647847479424,2199023396864,7),(3578865405952,276018757632,7),(2634962527616,2336462284032,8),(3597404299264,2474236780544,8),(2691870798539,207232213065,9),(2704755750359,69793293649,10),(1382023196672,1375530393600,8),(390489878571,1610784809,10)]) (by decide +kernel) (bc (vb 0x2404c0920ea1261671a020e2e43647ea8e69679aa u29 rfl) (bc (vb 0x2704f08d0e911b1591aa1e121f3276276a97a98279aaa2a u34 rfl) (bc (vb 0xb0630910e612a1671881e020e24e2a12cf3613a37e682a8a79aa u76 rfl) (bc (vb 0x1106309d0e712a16918f1e121b24e2a02da3513a341d6676aa7297e38aa9a9a2a u76 rfl) (bc (vb 0x840c710814a18d1ce21025f2a02e23253663a73ea7a57e686592a9aa u181 rfl) (bc (vb 0xc51071481891cb20d24e28f2d131f3603a13e34254664a74ea7e18a5 u187 rfl) (bc (vb 0xd04e08f0df1201611991da21b2672a961f6606a1 u180 rfl) (bc (vb 0x840c610d14e1901d221f2602a22e431935a39c3de42546761a6de767927 u194 rfl) vc)))))))))
abbrev vgExt4079 : List Nat := [68719476799,137438957504,274878164992,549772328960,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4079 : root 4079 := vah 4079 6 vgExt4079 (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2542771671049,2199023288329,7),(2817651900425,2199023517705,7),(824753025024,824701100032,8),(2542805233675,2267742773257,8),(343714852871,343664500737,8),(2256834658357,1954807857,10)]) (by decide +kernel) (bc (vb 0x250650840ea11915c1a71cd2103253ea927 u29 rfl) (bc (vb 0x250440a50ea11c1591a81d62134aa56561c928 u29 rfl) (bc (vb 0xf04e08d0db11a1591951d42132672a830f49b4da519 u180 rfl) (bc (vb 0x405c0900e512a16719c1da20e2652992cd31036a3e761c6ea9aa u76 rfl) (bc (vb 0x30430db11915a18f1cd20e2652a731b35939a61a65b u180 rfl) (bc (vb 0x430850c611915b19d1de2132552972d831f3613a33e442a49951b59d5de u178 rfl) vc)))))))
abbrev vgExt4087 : List Nat := [68719476799,137438957504,274878164992,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4087 : root 4087 := vah 4087 6 vgExt4087 (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2611345442048,2199023322368,7),(3023742193664,274945277952,7),(2611345974656,2336462284032,8),(3024031932416,2474236780544,8),(824753025024,824701100032,8),(2680062522059,206158733385,9),(2680065717719,68719813969,10),(344057557019,268804121,10)]) (by decide +kernel) (bc (vb 0x2604908b0ea1151571a71cf2112a639142652a5aa96a u29 rfl) (bc (vb 0x2704f08d0e811b1591aa1d52133274a752861b9aa u34 rfl) (bc (vb 0xb0570910e612a1671881d420e24e2952cf3553974e652a5a79aa u76 rfl) (bc (vb 0x1105709d0e712a16818f1d521b24e2942da35139741d4e752a5a86686aa72a9aa9ea u76 rfl) (bc (vb 0xd04e08f0d31141551991da21b2672a8 u180 rfl) (bc (vb 0x840c710814a18d1ce2102532942d63253663a73ea4a54e656592a9aa u181 rfl) (bc (vb 0xc51071481891cb20d24e28f2d13133543953d74254664a74ea5275a792a96a u187 rfl) (bc (vb 0x840c510d14e1901d12132542962d731935a39c3dd4254674994da55d5a56dd725 u194 rfl) vc)))))))))
abbrev vgExt4091 : List Nat := [68719476799,137438957504,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4091 : root 4091 := vah 4091 6 vgExt4091 (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2611341447488,2199023518016,7),(2886301929792,2199090364736,7),(3023776280576,3023724355584,8),(3443490058688,2337535959360,8),(3443490058688,3437047587136,8),(2253797666867,1082597425,10)]) (by decide +kernel) (bc (vb 0x260490870ea10f14d1a71d52133263934a752a967 u29 rfl) (bc (vb 0x260470890ea10d14f1a81d921b3263a861b6aa u29 rfl) (bc (vb 0xe04d08f0ea1141531951e721a25929b2e830e4aa52a62a6676a79aa9ea u114 rfl) (bc (vb 0x2a0690a60cd11f14718f1e124e2a02e132a3693a67aa7ea826969a2a u8 rfl) (bc (vb 0x2a0690a60cd11f14718f1e124e2a02e132a3693a67aa7ea826969a2a u3 rfl) (bc (vb 0x850c610d14e1911d22132542972d831f3603a33e442a45f4a04ea59f5e07aa7ea8aa8ea u178 rfl) vc)))))))
abbrev vgExt4093 : List Nat := [68719476799,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4093 : root 4093 := vah 4093 6 vgExt4093 (fun w : Nat => if w = 63 then 68719476799 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2405181710726,68719485184,7),(2405181706565,206158430529,7),(2405181727370,2199023296520,7),(2405181744014,2336462250248,8),(2405181744014,2405181726984,8),(481040065422,343597424904,9),(2655374449216,2200105814080,9),(2316061301613,1073908073,10)]) (by decide +kernel) (bc (vb 0x250e610e14f1aa3653a6 u34 rfl) (bc (vb 0x250430a50ea1091471a61cf20d3253aa u18 rfl) (bc (vb 0xa0440900ea1251661881ea20e3503e592696a u29 rfl) (bc (vb 0x2a0650a60ca10a1501881e520e24e2a62cf36a3aa u8 rfl) (bc (vb 0x2a0650a60ca10a1501881e520e24e2a62cf36a3aa u3 rfl) (bc (vb 0x20430840c810914a18e1cf2102542952d63253663a73e74e7527566927 u161 rfl) (bc (vb 0x704a08c0cd1101521931d621825f2a22e43263673aa3d345f4a45665e4866 u170 rfl) (bc (vb 0x704a0890cc10714c1891cc20d25028f2d231f3623a13e442546a7a482486a92a u155 rfl) vc)))))))))
abbrev vgExt4094 : List Nat := [68719480768,137439211520,274894422016,550812778496,1167157362688,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4094 : root 4094 := vah 4094 6 vgExt4094 (fun w : Nat => if w = 4032 then 68719480768 else if w = 258048 then 137439211520 else if w = 16515072 then 274894422016 else if w = 1056964608 then 550812778496 else if w = 67645734912 then 1167157362688 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(2817649541705,618475290697,7),(2886301929477,137506062337,7),(2886335492103,2886285139969,8),(2405181731531,68719517769,8),(3543348168996,3298535016736,8),(2955088532041,2748779102281,8),(3922462769477,2200164106561,8),(2405181714887,2336462217537,8),(2405181744014,2267742773512,8),(1765969759020,1168835086632,9),(3443607498759,2337603067905,9),(2316816092013,1677724009,10)]) (by decide +kernel) (bc (vb 0x2504a0870ea12a1651a81dc2196286ea9ea u18 rfl) (bc (vb 0x2604f08d0e811b1591aa1cd22630f3a861b96a u34 rfl) (bc (vb 0xea10d14e18f1e621925a29b2e832a36a3aa62a6666aa9ea u114 rfl) (bc (vb 0x406a0aa11016618e1cd20a26528d2ce32a3503e696a u47 rfl) (bc (vb 0x2a0430860e510914c1a61cf2122692a12e43aa46482592696a u8 rfl) (bc (vb 0x280650a60ea11914718d1e821c2902ea3253e66e5928968 u114 rfl) (bc (vb 0x70650890c712a1491991e821b25f2a92e16256a57aa8259289ea u76 rfl) (bc (vb 0xc710814918d1ce20f2652a62ea u130 rfl) (bc (vb 0x40430d010f14e18a1c92662a52ea350926 u130 rfl) (bc (vb 0x280690a50de12414c19b1e125c2a22dc31c36539e6a86e97648288688e89299e9 u134 rfl) (bc (vb 0xcd10e14f1991da21b25f2a02e13263693aa6266696aa7a67e982a u141 rfl) (bc (vb 0x430840c610714918a1cc21925b29c2de31f3613a23e442546a6de u155 rfl) vc)))))))))))))
abbrev vgExt4095 : List Nat := [68719476799,137438957504,274878164992,549772328960,1100568592384,2266668990464,4399137296449,8798274592898,17596549185796,35193098371592,70386196743184,140772393486368]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma sol4095 : root 4095 := vah 4095 13 vgExt4095 (fun w : Nat => if w = 63 then 68719476799 else if w = 4032 then 137438957504 else if w = 258048 then 274878164992 else if w = 16515072 then 549772328960 else if w = 1056964608 then 1100568592384 else if w = 67645734912 then 2266668990464 else if w = 1090785345 then 4399137296449 else if w = 2181570690 then 8798274592898 else if w = 4363141380 then 17596549185796 else if w = 8726282760 then 35193098371592 else if w = 17452565520 then 70386196743184 else if w = 34905131040 then 140772393486368 else w) (by decide +kernel) (by decide +kernel) (by decide +kernel) (v4 (L:=[(427779296329761,281475513581601,7),(427779296329761,282575025209377,6),(106790469502464,35322079478784,6),(107846628802584,72567767433240,6),(107846628802584,37383395344408,6),(427022828574784,281749854750784,6),(427022828574784,285873023354944,6),(427022828574784,281474976843840,7),(427435154083840,281749863399424,6),(388196726734872,282574756773912,6),(146510478184448,4673461420032,6),(428913687789601,422213538807841,6),(428982407268416,422213538809920,6),(429394732777472,422213547458560,6),(149739739809954,8864812501024,6),(369642065364244,281543696188688,6),(370054387466260,18210661335056,6),(89610538450944,70918835535872,6),(176609065699840,35321819432960,6),(214457112330240,142937316917248,6),(158673271930916,17867064082464,6),(158948159127588,17660913909792,6),(306769196744704,286973675700224,6),(308069414207878,9002251452672,6),(308069414207878,26594437497088,7),(27625330311552,8933599084800,6),(322431935877120,5497558171648,7),(295493750763520,286147901399040,6),(22402549436736,4672924418368,6),(304839682707456,4672991526912,7),(77533827825664,70919573995520,6),(77533827825664,72568841437184,6),(323540960186368,286148974903296,6),(325661600252554,44117904064520,6),(325799039246346,281543696228360,6),(44392782013056,35321811083264,6),(44392782013056,8933532016640,6),(436781581479936,287247949766656,8),(431457382312064,422212465207296,7),(444242426069029,158330748141601,7),(425618978111524,2268346712096,7),(499780661018624,354593582350336,8),(499780661018624,495331070705664,7),(169640470929408,160803575701504,7),(317140385178250,206158471176,7),(325936478200458,325661600292872,7),(317552704659466,618475331592,7),(43165646098432,40957881909248,7),(318102608842761,1374389567497,7),(283193116983305,1649267703817,7),(54494749523980,53395100532744,7),(22883587084293,22333830201345,7),(23433425473541,22265177571329,8),(32160832581632,5772503162880,8),(26869315428742,26456998551808,8),(338649581408269,21990232588297,7),(429059716680297,140876001052777,8),(463719727796224,1100057313280,8),(435887641082083,4466766129249,8),(445646427541541,275482017825,8),(429055421712741,140807281576289,8),(307112794148869,1444249862145,8),(307112794148869,344738234369,8),(352049879320348,281681135142168,7),(284053030965281,281476050583585,7),(145204942377001,4398583545897,8),(316841499036224,35185982703680,8),(284818223042560,3300145659904,8),(141149805390506,137439127592,8),(11045280153646,10995720257576,9),(165181220981613,140738562099561,9),(164151183986688,145137212751872,9),(146373388537205,881069425,10)]) (by decide +kernel) (bc (vb 0x250650860f112b1701a91d921e625770931a2bbf1 u29 rfl) (bc (vb 0x2905909e0e51291b11eb230ab1bf1 u40 rfl) (bc (vb 0xb04a0a60dd11c1691af1ee24b6e6b6f u228 rfl) (bc (vb 0x50630af12216e1a51ea92fa6eb6f u228 rfl) (bc (vb 0x40620ae0c512316f1a51ea86392ea6f u228 rfl) (bc (vb 0x2704d0920e610714c1b11eb2302e79b1ab1bf1 u40 rfl) (bc (vb 0x2b04d0870f011214c1b11e72262eb4719709b1bf1 u40 rfl) (bc (vb 0x2604708c0f112b1701a71cd2122e63274669719abab0 u29 rfl) (bc (vb 0x2704d0920e81131581b11eb2303274674a75e8ab1bf1 u40 rfl) (bc (vb 0x2905c09d0e51251651b11ee22f6e9729929b71bb1 u40 rfl) (bc (vb 0x1204d0a70de1191691b01eb312627ab0 u228 rfl) (bc (vb 0x300640860eb11f1701b11ea2257a48f092ba70ab1 u40 rfl) (bc (vb 0x3006408c0eb11f1471b11ea2262f07a48f096ba70ab1 u40 rfl) (bc (vb 0x300640980eb11f1531b11ea2284b05e47a48eb9eba70ab1 u40 rfl) (bc (vb 0x60a50cc1081661b01ec2e6 u228 rfl) (bc (vb 0x250430850e610914b1b11ed22f2a592fb2fbb1 u40 rfl) (bc (vb 0x250450f112f16d1a81d72155255af9319ed u20 rfl) (bc (vb 0x1d0570af0db11516d1a91e851d6af72f9efa2d u228 rfl) (bc (vb 0xc04a0a60d81161681b01ee24c566b70 u228 rfl) (bc (vb 0x1e0640b00dd12316f1a91ea71e7648b0a30a6fbb0 u228 rfl) (bc (vb 0x1204f0a70c61271651b01ed392b30 u228 rfl) (bc (vb 0x60430a50d81151681b01ed5285e5b30 u228 rfl) (bc (vb 0x2b06d0b10d911b16919f1e122a62b6ad7b182ba2da6dab1b31 u115 rfl) (bc (vb 0x260490880f112d16c1a5926971aed u20 rfl) (bc (vb 0x2d0430890f11251661ac1c992d971aedb31 u18 rfl) (bc (vb 0x90480a60db11a1691ad1ec66c6a6a2c u228 rfl) (bc (vb 0x2905c0990e711014d1b11ee22b3293dc6e7ab1 u34 rfl) (bc (vb 0x2b06c0b10cd10e1671931d422832b36c4b14eb9ac9ecab1af1 u115 rfl) (bc (vb 0x704d0ab0c910f16d1a61e72263ab9abaad u228 rfl) (bc (vb 0x2704f08d0e911b1591b11ed22b3276276a99a9ab1 u34 rfl) (bc (vb 0x130570a80df12316a1ab1ef7a88a8 u228 rfl) (bc (vb 0x1f0630aa0d31171681ab1ef49f5a37aa8aa9ea u228 rfl) (bc (vb 0x2b06e0b10cd11016719f1e222a32b3ee7b186b9aea6eab1b71 u115 rfl) (bc (vb 0x2e04408a0f11251661ac1f123126e92e96eaee u20 rfl) (bc (vb 0x250840e710e1501b11ec22e3653e7af1b71 u40 rfl) (bc (vb 0x1004a0ae0ce10816c1a71e62503503ee96e9ae u228 rfl) (bc (vb 0xe0480ac0d010a16e1a71e624e3663ec96c9acaee u228 rfl) (bc (vb 0x310690a70f011e1521ac1da20e26b2992cd33136946763065e7679aca2caac u3 rfl) (bc (vb 0x2c07008e0d210814c1a01e42272662b12ec3704707f096c9b0af0 u167 rfl) (bc (vb 0x2b06d0b00eb13019f1e12242717ad82b8f0aad u174 rfl) (bc (vb 0x1e06909b0c612515b1a41ea2212702b169e7698298e5a2a u224 rfl) (bc (vb 0x3106a0a80eb11f1531b01e421826f2a32d74b15aa5e87ab8ab8f19f0a71ab0 u3 rfl) (bc (vb 0x180570930e813016f1ab1f122426329f2ea4987a88b08ef9eba71aafbb0 u122 rfl) (bc (vb 0x2c06d0b00ce10f1521a01e12242672aa36c3ad4707ec82d8f09aca6daf0b30 u133 rfl) (bc (vb 0x1006708e12516718a1e622626e2b13509679ae u224 rfl) (bc (vb 0x404a0900ee1251661a71f120a27128e2ec36eaf1 u122 rfl) (bc (vb 0x1006708e1251671961e821426e2b13504e55679279a8 u224 rfl) (bc (vb 0xd0500a70d911c16919f1e222a26b2ae6276e77a7869 u254 rfl) (bc (vb 0x40650840d012714d19c1e921926e2b13256276e59a9 u224 rfl) (bc (vb 0x250690a80e51191531a51dc2162714a95686e99e9 u174 rfl) (bc (vb 0x30440a50d511616819b1dc22926d2ae5255656a56e8 u254 rfl) (bc (vb 0x280670a50d310d1681951cf22526b2ad3273934a7528928 u133 rfl) (bc (vb 0xd04d0990e712516918f1d921b26b2ad3a76256a9927 u180 rfl) (bc (vb 0xd04e08f0eb12c16d1991da21b2672a962b66c6ad9aba2caadaed u180 rfl) (bc (vb 0x304908f0e512616718920e26d2ac34f3a5926967aed u180 rfl) (bc (vb 0x2e06d0ab12b16e1901cf20d27132d3ab3eeaaeb2e u174 rfl) (bc (vb 0x650840c610716618a1cc21f26a2a22e432b3703b17a58668ea92a96a u220 rfl) (bc (vb 0x1905c09e0cd1101521931d621826b2ae2f03293673a83f145949c55e5e96316f17719b19e9a2baaeb70bf1 u184 rfl) (bc (vb 0x860c710814c18d1ce21226b2ac2f03253663a73f14709b0 u183 rfl) (bc (vb 0xf04d0920d210f19b1d921e26d2ab2f03273653a93f14676276a97699279a9a2db30 u184 rfl) (bc (vb 0x70660890cc1071651891e521f26a2a12e432b3703b17a68248e696a u220 rfl) (bc (vb 0x2905909b0e512915b1a71cd20f26a29f2e132b36d3b16a57a98259279aba31ab1b31 u200 rfl) (bc (vb 0x250430a50ea12115f1a71cf20d26929b2d932d36b3b16256aa7a19279b1a2da6daadb31 u195 rfl) (bc (vb 0x30440850c910a14b1a51e622f2712b192f971 u261 rfl) (bc (vb 0x4608d0d211f1641a51e722a2713244647a4 u265 rfl) (bc (vb 0x440860cd1101521991dc21e2652ab2f03d2 u267 rfl) (bc (vb 0x704a08c0d911c15e19f1e22242662ae2f161f6e67718668f1b71 u271 rfl) (bc (vb 0xd0500920d911c15e19f1e22242692aa2f1 u276 rfl) (bc (vb 0xc0460920ca10a1501881d020e2702a62e73673d2470970 u267 rfl) (bc (vb 0x20430840c611a15b19c1de2202612a22e432a36c65b u282 rfl) (bc (vb 0x430840c610714918a1cc21f2612a22e43253663aa3eb42d470864 u287 rfl) (bc (vb 0xd04f0900d211915b19c1de21f2612a22e43273693ab3ed43046762b6ad6e776b7ad82786b8eda2baad u292 rfl) (bc (vb 0x430850c610714918b1cc2132552972d831935b39d3de4264694ab4f05175ab62b6ab72b76b96ba2b u302 rfl) vc))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vgAll : vci vd 14 := finish (bc sol2015 (bc sol2031 (bc sol2039 (bc sol2043 (bc sol2045 (bc sol2046 (bc sol2047 (bc sol3039 (bc sol3055 (bc sol3063 (bc sol3067 (bc sol3069 (bc sol3070 (bc sol3071 (bc sol3551 (bc sol3567 (bc sol3575 (bc sol3579 (bc sol3581 (bc sol3582 (bc sol3583 (bc sol3807 (bc sol3823 (bc sol3831 (bc sol3835 (bc sol3837 (bc sol3838 (bc sol3839 (bc sol3935 (bc sol3951 (bc sol3959 (bc sol3963 (bc sol3965 (bc sol3966 (bc sol3967 (bc sol3999 (bc sol4015 (bc sol4023 (bc sol4027 (bc sol4029 (bc sol4030 (bc sol4031 (bc sol4063 (bc sol4079 (bc sol4087 (bc sol4091 (bc sol4093 (bc sol4094 (bc sol4095 vc)))))))))))))))))))))))))))))))))))))))))))))))))
def ve8 : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and,[3,11]⟩,⟨.or,[7,2]⟩,⟨.or,[0,6]⟩,⟨.or,[4,8]⟩,⟨.and,[14,13]⟩,⟨.or,[8,11]⟩,⟨.or,[12,2]⟩,⟨.or,[18,14]⟩,⟨.or,[16,15]⟩,⟨.not,[20]⟩,⟨.or,[1,4]⟩,⟨.and,[21,19]⟩,⟨.or,[10,17]⟩,⟨.and,[22,24]⟩,⟨.or,[25,23]⟩],26⟩
end PEqualNP.Outside.V_meta_125265__k15_aux
theorem PEqualNP.Outside.V_meta_125265__k15 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1955048825 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1955048825 (6 * i.val + j.val)) C →
  15 ≤ C.size) := by
  refine ⟨⟨PEqualNP.Outside.V_meta_125265__k15_aux.ve8, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.V_meta_125265__k15_aux.ve8], by decide, by decide, by decide +kernel⟩, ?_⟩
  intro C hf rb hr
  exact PEqualNP.Outside.V_meta_125265__k15_aux.lower PEqualNP.Outside.V_meta_125265__k15_aux.vgAll C hf rb hr

