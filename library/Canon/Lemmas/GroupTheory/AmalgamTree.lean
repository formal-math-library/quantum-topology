import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.PushoutI

/-!
# The tree of cosets of an amalgamated product

Let a group `A` be the amalgam of two subgroups `S true`, `S false` along a subgroup `C`.  Two
cosets, one of each subgroup, are adjacent when they meet.  This graph is a tree: there is a rank
on the cosets which vanishes at `S true` only, separates adjacent cosets, and for which every
other coset has exactly one neighbour of smaller rank.

* `Monoid.PushoutI.tailLength`: the length of the normal word without a first letter in a factor.
* `Subgroup.inf_eq_of_amalgam`: the two subgroups meet in `C`.
* `Subgroup.exists_rank_of_amalgam`: the rank.
-/

open Monoid Monoid.PushoutI

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H]
  {φ : ∀ i, H →* G i} {d : NormalWord.Transversal φ}
  [DecidableEq ι] [∀ i, DecidableEq (G i)]

/-- The length of a normal word without its first letter in the factor `i`. -/
noncomputable def tailLength (i : ι) (w : NormalWord d) : ℕ :=
  (NormalWord.equivPair i w).tail.toList.length

/-- The tail does not see the action of its factor. -/
theorem tailLength_of_smul (i : ι) (g : G i) (w : NormalWord d) :
    tailLength i (of (φ := φ) i g • w) = tailLength i w := by
  rw [tailLength, tailLength, NormalWord.summand_smul_def, Equiv.apply_symm_apply]

/-- Without a first letter in the factor `i` the tail is the whole word. -/
theorem tailLength_of_fstIdx_ne {i : ι} {w : NormalWord d} (h : w.fstIdx ≠ some i) :
    tailLength i w = w.toList.length := by
  change (CoprodI.Word.equivPair i (CoprodI.of (φ i w.head) • w.toWord)).tail.toList.length = _
  rw [CoprodI.Word.equivPair_smul_same, CoprodI.Word.equivPair_eq_of_fstIdx_ne h]

/-- Every word is an element of the factor `i` times a word with no first letter there. -/
theorem exists_eq_of_smul (i : ι) (w : NormalWord d) :
    ∃ (g : G i) (w₀ : NormalWord d), w₀.fstIdx ≠ some i ∧ w = of (φ := φ) i g • w₀ := by
  have h : (⟨(NormalWord.equivPair i w).tail, 1,
      (NormalWord.equivPair i w).normalized⟩ : NormalWord d).fstIdx ≠ some i :=
    (NormalWord.equivPair i w).fstIdx_ne
  refine ⟨(NormalWord.equivPair i w).head, _, h, (NormalWord.equivPair i).injective ?_⟩
  rw [NormalWord.summand_smul_def, Equiv.apply_symm_apply]
  have e : (NormalWord.equivPair i
      (⟨(NormalWord.equivPair i w).tail, 1, (NormalWord.equivPair i w).normalized⟩ :
        NormalWord d)).toPair =
      ⟨1, (NormalWord.equivPair i w).tail, h⟩ := by
    change CoprodI.Word.equivPair i (CoprodI.of (φ i 1) • _) = _
    rw [map_one, map_one, one_smul, CoprodI.Word.equivPair_eq_of_fstIdx_ne h]
  have e₁ := congrArg CoprodI.Word.Pair.head e
  have e₂ := congrArg CoprodI.Word.Pair.tail e
  dsimp only at e₁ e₂
  generalize NormalWord.equivPair i
    (⟨(NormalWord.equivPair i w).tail, 1, (NormalWord.equivPair i w).normalized⟩ :
      NormalWord d) = q at e₁ e₂ ⊢
  generalize NormalWord.equivPair i w = p at e₁ e₂ ⊢
  obtain ⟨⟨qh, qt, _⟩, _⟩ := q
  obtain ⟨⟨ph, pt, _⟩, _⟩ := p
  cases e₁
  cases e₂
  congr 2
  exact (mul_one ph).symm

/-- A letter outside the amalgamated group in front of a word with no first letter in its
factor makes it longer by one. -/
theorem tailLength_of_smul_of_not_mem {i j : ι} (hij : j ≠ i) {g : G i} (hg : g ∉ (φ i).range)
    {w₀ : NormalWord d} (h : w₀.fstIdx ≠ some i) :
    tailLength j (of (φ := φ) i g • w₀) = w₀.toList.length + 1 := by
  rw [← NormalWord.cons_eq_smul g w₀ h hg, tailLength_of_fstIdx_ne]
  · simp
  · simp [CoprodI.Word.fstIdx, hij.symm]

/-- With two factors, the tail in the other factor of a word with no first letter in `i` is one
shorter. -/
theorem tailLength_other {i j : ι} (hι : ∀ k, k = i ∨ k = j) (hij : j ≠ i)
    {w₀ : NormalWord d} (h : w₀.fstIdx ≠ some i) :
    tailLength j w₀ = w₀.toList.length - 1 := by
  obtain ⟨g, w₁, hw₁, hw⟩ := exists_eq_of_smul j w₀
  rw [hw, tailLength_of_smul, tailLength_of_fstIdx_ne hw₁]
  by_cases hg : g ∈ (φ j).range
  · obtain ⟨x, rfl⟩ := hg
    rw [of_apply_eq_base, NormalWord.base_smul_def] at hw
    have hl : w₀.toList = w₁.toList := by rw [hw]
    rw [of_apply_eq_base, NormalWord.base_smul_def]
    change w₁.toList.length = w₁.toList.length - 1
    rcases hw₁l : w₁.toList with - | ⟨⟨k, a⟩, l⟩
    · simp
    · rcases hι k with rfl | rfl
      · exact absurd (by simp [CoprodI.Word.fstIdx, hl, hw₁l]) h
      · exact absurd (by simp [CoprodI.Word.fstIdx, hw₁l]) hw₁
  · rw [← NormalWord.cons_eq_smul g w₁ hw₁ hg]
    simp

end Monoid.PushoutI

namespace Subgroup

variable {A : Type*} [Group A] {C : Subgroup A} {S : Bool → Subgroup A} (hC : ∀ i, C ≤ S i)
  (Φ : PushoutI (fun i => inclusion (hC i)) →* A) (hΦ : ∀ i (x : S i), Φ (of i x) = x)
  (hbij : Function.Bijective Φ)

include hΦ hbij

/-- The two subgroups of an amalgam meet in the amalgamated subgroup. -/
theorem inf_eq_of_amalgam : S true ⊓ S false = C := by
  refine le_antisymm (fun x ⟨h₁, h₂⟩ => ?_) (le_inf (hC true) (hC false))
  have e : of (φ := fun i => inclusion (hC i)) true ⟨x, h₁⟩ = of false ⟨x, h₂⟩ :=
    hbij.1 (by rw [hΦ, hΦ])
  have hmem : of (φ := fun i => inclusion (hC i)) true ⟨x, h₁⟩ ∈
      (base fun i => inclusion (hC i)).range := by
    rw [← inf_of_range_eq_base_range (fun i => inclusion_injective _)
      (Bool.false_ne_true.symm : true ≠ false)]
    exact ⟨⟨_, rfl⟩, ⟨_, e.symm⟩⟩
  obtain ⟨c, hc⟩ := hmem
  have h := congrArg Φ hc
  rw [← of_apply_eq_base (fun i => inclusion (hC i)) true, hΦ, hΦ] at h
  exact (congrArg (· ∈ C) h).mp c.2

/-- **The coset graph of an amalgam is a tree.** -/
theorem exists_rank_of_amalgam :
    ∃ (r₁ : A ⧸ S true → ℕ) (r₂ : A ⧸ S false → ℕ),
      (∀ c, r₁ c = 0 ↔ c = ((1 : A) : A ⧸ S true)) ∧ (∀ c, r₂ c ≠ 0) ∧
        (∀ g : A, r₁ (g : A ⧸ S true) ≠ r₂ (g : A ⧸ S false)) ∧
        (∀ c, r₁ c ≠ 0 → ∃! c', (∃ g : A, (g : A ⧸ S true) = c ∧ (g : A ⧸ S false) = c') ∧
          r₂ c' < r₁ c) ∧
        ∀ c, ∃! c', (∃ g : A, (g : A ⧸ S false) = c ∧ (g : A ⧸ S true) = c') ∧
          r₁ c' < r₂ c := by
  classical
  obtain ⟨d⟩ := NormalWord.transversal_nonempty (fun i => inclusion (hC i))
    fun i => inclusion_injective _
  let e := MulEquiv.ofBijective Φ hbij
  let W : A → NormalWord d := fun g => e.symm g⁻¹ • NormalWord.empty
  have hW : ∀ (i : Bool) (g : A) (a : S i),
      W (g * a) = of (φ := fun i => inclusion (hC i)) i a⁻¹ • W g := by
    intro i g a
    have ha : e.symm ((a⁻¹ : S i) : A) = of (φ := fun i => inclusion (hC i)) i a⁻¹ :=
      e.symm_apply_eq.2 (hΦ i a⁻¹).symm
    simp only [W, mul_inv_rev, map_mul, mul_smul]
    rw [← ha, InvMemClass.coe_inv]
  let t : ∀ i, A ⧸ S i → ℕ := fun i => Quotient.lift (fun g => tailLength i (W g))
    fun g g' h => by
      replace h : g⁻¹ * g' ∈ S i := QuotientGroup.leftRel_apply.1 h
      change tailLength i (W g) = tailLength i (W g')
      conv_rhs => rw [← mul_inv_cancel_left g g']
      exact (congrArg (tailLength i) (hW i g ⟨_, h⟩)).trans (tailLength_of_smul _ _ _) |>.symm
  have ht : ∀ i (g : A), t i (g : A ⧸ S i) = tailLength i (W g) := fun _ _ => rfl
  -- a coset is represented by an element whose word has no first letter in the factor
  have hrep : ∀ i (c : A ⧸ S i), ∃ g : A, (g : A ⧸ S i) = c ∧ (W g).fstIdx ≠ some i := by
    intro i c
    induction c using QuotientGroup.induction_on with
    | _ g =>
      obtain ⟨a, w₀, hw₀, hw⟩ := exists_eq_of_smul i (W g)
      refine ⟨g * a, by simp, ?_⟩
      rwa [hW, hw, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  -- the two kinds of neighbours of a coset
  have hnb : ∀ i j, j ≠ i → ∀ g : A, (W g).fstIdx ≠ some i → ∀ a : S i,
      ((g * a : A) : A ⧸ S j) = (g : A ⧸ S j) ∧
          t j ((g * a : A) : A ⧸ S j) = t i (g : A ⧸ S i) - 1 ∨
        t j ((g * a : A) : A ⧸ S j) = t i (g : A ⧸ S i) + 1 := by
    intro i j hji g hg a
    have hι : ∀ k : Bool, k = i ∨ k = j := by
      revert hji
      cases i <;> cases j <;> simp
    rw [ht i, tailLength_of_fstIdx_ne hg]
    by_cases ha : (a : A) ∈ C
    · have e' : ((g * a : A) : A ⧸ S j) = (g : A ⧸ S j) := by
        rw [QuotientGroup.eq]
        simpa using inv_mem (hC j ha)
      refine Or.inl ⟨e', ?_⟩
      rw [e', ht, tailLength_other hι hji hg]
    · refine Or.inr ?_
      rw [ht, hW, tailLength_of_smul_of_not_mem hji ?_ hg]
      rintro ⟨c, hc⟩
      have hc' : (c : A) = (a : A)⁻¹ := congrArg Subtype.val hc
      exact ha (inv_mem_iff.1 (hc' ▸ c.2))
  have hlow : ∀ i j (f : ℕ → ℕ) (f' : ℕ → ℕ), j ≠ i → ∀ c : A ⧸ S i,
      f' (t i c - 1) < f (t i c) → f (t i c) < f' (t i c + 1) →
      ∃! c' : A ⧸ S j, (∃ g : A, (g : A ⧸ S i) = c ∧ (g : A ⧸ S j) = c') ∧
        f' (t j c') < f (t i c) := by
    intro i j f f' hji c hdown hup
    obtain ⟨g, rfl, hg⟩ := hrep i c
    refine ⟨(g : A ⧸ S j), ⟨⟨g, rfl, rfl⟩, ?_⟩, ?_⟩
    · rcases hnb i j hji g hg 1 with ⟨-, h⟩ | h
      · simp only [OneMemClass.coe_one, mul_one] at h
        rwa [h]
      · exfalso
        simp only [OneMemClass.coe_one, mul_one] at h
        have hι : ∀ k : Bool, k = i ∨ k = j := by
          revert hji
          cases i <;> cases j <;> simp
        rw [ht, ht, tailLength_other hι hji hg, tailLength_of_fstIdx_ne hg] at h
        omega
    · rintro c' ⟨⟨g', hg', rfl⟩, hlt⟩
      obtain ⟨a, rfl⟩ : ∃ a : S i, g' = g * a :=
        ⟨⟨g⁻¹ * g', QuotientGroup.eq.1 hg'.symm⟩, (mul_inv_cancel_left g g').symm⟩
      rcases hnb i j hji g hg a with ⟨h, -⟩ | h
      · exact h
      · rw [h] at hlt
        omega
  refine ⟨fun c => 2 * ((t true c + 1) / 2), fun c => 2 * (t false c / 2) + 1,
    fun c => ⟨fun h => ?_, ?_⟩, fun c h => by dsimp only at h; omega,
    fun g h => by dsimp only at h; omega, fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨g, rfl, hg⟩ := hrep true c
    dsimp only at h
    rw [ht, tailLength_of_fstIdx_ne hg] at h
    have hnil : (W g).toList = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hg' : e.symm g⁻¹ = base _ (W g).head := by
      have h1 : (W g).prod = e.symm g⁻¹ := by
        simp only [W, NormalWord.prod_smul, NormalWord.prod_empty, mul_one]
      rw [← h1, NormalWord.prod, CoprodI.Word.prod, hnil]
      simp
    rw [QuotientGroup.eq]
    have h2 := e.symm_apply_eq.1 hg'
    rw [MulEquiv.ofBijective_apply, ← of_apply_eq_base (fun i => inclusion (hC i)) true,
      hΦ] at h2
    simpa [h2] using hC true (W g).head.2
  · rintro rfl
    change 2 * ((t true ((1 : A) : A ⧸ S true) + 1) / 2) = 0
    have h : W 1 = NormalWord.empty := by simp [W]
    rw [ht, h, tailLength_of_fstIdx_ne (by simp [CoprodI.Word.fstIdx])]
    simp
  · exact hlow true false (fun k => 2 * ((k + 1) / 2)) (fun k => 2 * (k / 2) + 1)
      Bool.false_ne_true c (by dsimp only at hc; omega) (by omega)
  · exact hlow false true (fun k => 2 * (k / 2) + 1) (fun k => 2 * ((k + 1) / 2))
      Bool.false_ne_true.symm c (by omega) (by omega)

end Subgroup
