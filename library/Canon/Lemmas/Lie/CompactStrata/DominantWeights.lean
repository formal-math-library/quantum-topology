/-
Weights dominant for the roots integral at a point of the torus.
-/
import Canon.Lemmas.Lie.CompactStrata.Centralizer
import Canon.Lemmas.Lie.CompactStrata.Weights

/-!
# Dominant weights for the roots of a centraliser

The roots with integral values at a point `x` are those of the centraliser of the torus point of
`x`, and their reflections generate its Weyl group.  For a regular `u` a weight is dominant when
it is not negative at their coroots with positive value at `u`; every orbit contains such a
weight, and it is longer than the other dominant weights below it.

## Main results

* `LieStrata.IsCompactFrame.exists_isDominantAt`: a dominant weight in every orbit.
* `LieStrata.IsCompactFrame.weightNorm_lt_of_isDominantAt`: the highest one is the longest.
-/

open Module LieAlgebra

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {τ : L →ₛₗ[starRingEnd ℂ] L}

variable (b) in
/-- The nonzero weights of `L` whose roots are integral at `x`: the roots of the centraliser. -/
def integralRoots (x : ι → ℝ) : Set (ι → ℤ) :=
  {β | β ≠ 0 ∧ b.weightSpace β ≠ ⊥ ∧ ∃ k : ℤ, rootForm b β x = k}

omit [DecidableEq ι] [IsKilling ℂ L] in
/-- The form of a root of the centraliser is a root. -/
theorem rootForm_mem_rootForms_of_mem {x : ι → ℝ} {β : ι → ℤ} (hβ : β ∈ integralRoots b x) :
    rootForm b β ∈ rootForms b :=
  mem_rootForms.2 ⟨β, hβ.1, hβ.2.1, rfl⟩

variable (b) in
/-- The height of an element of the root lattice at `u`. -/
def rootHeight (u : ι → ℝ) : (ι → ℤ) →+ ℝ where
  toFun δ := rootForm b δ u
  map_zero' := by simp [rootForm_apply]
  map_add' δ β := by
    rw [← weightForm_rootWeight, rootWeight_add, weightForm_add, LinearMap.add_apply,
      weightForm_rootWeight, weightForm_rootWeight]

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The height is the value of the root. -/
theorem rootHeight_apply (u : ι → ℝ) (δ : ι → ℤ) : rootHeight b u δ = rootForm b δ u := rfl

omit [DecidableEq ι] [IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The roots of the centraliser are closed under sums that are roots. -/
theorem add_mem_integralRoots {x : ι → ℝ} {β γ : ι → ℤ} (hβ : β ∈ integralRoots b x)
    (hγ : γ ∈ integralRoots b x) :
    β + γ = 0 ∨ β + γ ∈ integralRoots b x ∨ b.weightSpace (β + γ) = ⊥ := by
  refine or_iff_not_imp_left.2 fun h0 => or_iff_not_imp_right.2 fun hne => ⟨h0, hne, ?_⟩
  obtain ⟨k, hk⟩ := hβ.2.2
  obtain ⟨l, hl⟩ := hγ.2.2
  refine ⟨k + l, ?_⟩
  have h := map_add (rootHeight b x) β γ
  rw [rootHeight_apply, rootHeight_apply, rootHeight_apply, hk, hl] at h
  rw [h, Int.cast_add]

namespace IsCompactFrame

variable (hF : IsCompactFrame G φ b τ)

/-- A weight is dominant at `x` for `u` when it is not negative at the coroots of the roots of
the centraliser that are positive at `u`. -/
def IsDominantAt (x u : ι → ℝ) (c : ι → ℤ) : Prop :=
  ∀ β ∈ integralRoots b x, 0 < rootForm b β u →
    0 ≤ weightForm c (hF.alcoveSystem.coroot (rootForm b β))

/-- A dominant weight pairs nonnegatively with the positive roots. -/
theorem form_nonneg_of_isDominantAt {x u : ι → ℝ} {c : ι → ℤ} (hc : hF.IsDominantAt x u c)
    {β : ι → ℤ} (hβ : β ∈ integralRoots b x) (hu : 0 < rootForm b β u) :
    0 ≤ hF.alcoveSystem.form (hF.weightVec c) (hF.weightVec (rootWeight b β)) := by
  have hmem : rootForm b β ∈ hF.alcoveSystem.roots := rootForm_mem_rootForms_of_mem hβ
  rw [hF.form_weightVec_rootWeight hmem]
  exact mul_nonneg (div_nonneg two_pos.le (hF.alcoveSystem.form_coroot_pos hmem).le) (hc β hβ hu)

omit [DecidableEq ι] [IsKilling ℂ L] in
include hF in
/-- The negative of a root of the centraliser is one. -/
theorem neg_mem_integralRoots {x : ι → ℝ} {β : ι → ℤ} (hβ : β ∈ integralRoots b x) :
    -β ∈ integralRoots b x := by
  obtain ⟨β', hβ'0, hne, he⟩ :=
    mem_rootForms.1 (hF.neg_mem_rootForms (rootForm_mem_rootForms_of_mem hβ))
  rw [← rootForm_neg] at he
  obtain rfl := rootForm_injective (b := b) he
  obtain ⟨k, hk⟩ := hβ.2.2
  exact ⟨hβ'0, hne, -k, by rw [rootForm_neg, LinearMap.neg_apply, hk, Int.cast_neg]⟩

/-- A dominant weight pairs nonpositively with the sums of negative roots. -/
theorem form_nonpos_of_mem_closure {x u : ι → ℝ} {c : ι → ℤ} (hc : hF.IsDominantAt x u c)
    {δ : ι → ℤ}
    (hδ : δ ∈ AddSubmonoid.closure {β | β ∈ integralRoots b x ∧ rootHeight b u β < 0}) :
    hF.alcoveSystem.form (hF.weightVec c) (hF.weightVec (rootWeight b δ)) ≤ 0 := by
  have hneg : ∀ δ, hF.weightVec (rootWeight b (-δ)) = -hF.weightVec (rootWeight b δ) := fun δ =>
    eq_neg_of_add_eq_zero_left (by
      rw [← weightVec_add, ← rootWeight_add, neg_add_cancel]
      exact (hF.eq_weightVec fun z => by simp [weightForm_apply, rootWeight]).symm)
  induction hδ using AddSubmonoid.closure_induction with
  | mem β hβ =>
    have h := hF.form_nonneg_of_isDominantAt hc (hF.neg_mem_integralRoots hβ.1)
      (by rw [rootForm_neg, LinearMap.neg_apply]; exact neg_pos.2 hβ.2)
    rw [hneg, map_neg] at h
    linarith
  | zero =>
    rw [show rootWeight b (0 : ι → ℤ) = 0 by funext j; simp [rootWeight],
      show hF.weightVec (0 : ι → ℤ) = 0 from
        (hF.eq_weightVec fun z => by simp [weightForm_apply]).symm, map_zero]
  | add δ δ' _ _ h h' =>
    rw [rootWeight_add, weightVec_add, map_add]
    linarith

/-- **The highest dominant weight is the longest.** -/
theorem weightNorm_lt_of_isDominantAt {x u : ι → ℝ} {c δ : ι → ℤ}
    (hc : hF.IsDominantAt x u (c + rootWeight b δ))
    (hδ : δ ∈ AddSubmonoid.closure {β | β ∈ integralRoots b x ∧ rootHeight b u β < 0})
    (h0 : δ ≠ 0) : hF.weightNorm (c + rootWeight b δ) < hF.weightNorm c :=
  hF.weightNorm_add_lt h0 (hF.form_nonpos_of_mem_closure hc hδ)

/-- A translate of a dominant weight by a positive root is longer. -/
theorem weightNorm_lt_add_rootWeight {x u : ι → ℝ} {c β : ι → ℤ} (hc : hF.IsDominantAt x u c)
    (hβ : β ∈ integralRoots b x) (hu : 0 < rootForm b β u) :
    hF.weightNorm c < hF.weightNorm (c + rootWeight b β) := by
  have h : c + rootWeight b β + rootWeight b (-β) = c := by
    rw [add_assoc, ← rootWeight_add, add_neg_cancel,
      show rootWeight b (0 : ι → ℤ) = 0 by funext j; simp [rootWeight], add_zero]
  have h1 := hF.weightNorm_lt_of_isDominantAt (x := x) (u := u) (c := c + rootWeight b β) (δ := -β)
    (by rwa [h]) (AddSubmonoid.subset_closure ⟨hF.neg_mem_integralRoots hβ, by
      rw [map_neg, rootHeight_apply]; exact neg_neg_of_pos hu⟩) (neg_ne_zero.2 hβ.1)
  rwa [h] at h1

/-- The reflection in a root of the centraliser is in its Weyl group. -/
theorem reflection_mem_stabilizerGroup {x : ι → ℝ} {β : ι → ℤ} (hβ : β ∈ integralRoots b x) :
    Module.reflection (hF.alcoveSystem.apply_coroot _ (rootForm_mem_rootForms_of_mem hβ)) ∈
      hF.alcoveSystem.stabilizerGroup x :=
  Subgroup.subset_closure ⟨_, rootForm_mem_rootForms_of_mem hβ, hβ.2.2, rfl⟩

/-- **Every orbit of the Weyl group of a centraliser contains a dominant weight.** -/
theorem exists_isDominantAt (x u : ι → ℝ) (c : ι → ℤ) :
    ∃ A ∈ hF.alcoveSystem.stabilizerGroup x, ∃ d : ι → ℤ,
      weightForm d = (weightForm c).comp A.toLinearMap ∧ hF.IsDominantAt x u d := by
  have hle := hF.alcoveSystem.stabilizerGroup_le x
  obtain ⟨A, hA, hmax⟩ := (hF.alcoveSystem.finite_weyl.subset hle).exists_maximalFor
    (fun A => weightForm c (A u)) _ ⟨1, (hF.alcoveSystem.stabilizerGroup x).one_mem⟩
  obtain ⟨d, hd⟩ := hF.exists_weight_comp (hle hA) c
  refine ⟨A, hA, d, hd, fun β hβ hu => not_lt.1 fun hneg => ?_⟩
  set γ := hF.alcoveSystem.coroot (rootForm b β) with hγ
  have hmem := Subgroup.mul_mem _ hA (hF.reflection_mem_stabilizerGroup hβ)
  rw [hd] at hneg
  have hval : weightForm c ((A * Module.reflection
      (hF.alcoveSystem.apply_coroot _ (rootForm_mem_rootForms_of_mem hβ))) u) =
      weightForm c (A u) - rootForm b β u * weightForm c (A γ) := by
    simp [Module.reflection_apply, hγ]
  have hlt : weightForm c (A u) < weightForm c ((A * Module.reflection
      (hF.alcoveSystem.apply_coroot _ (rootForm_mem_rootForms_of_mem hβ))) u) := by
    rw [hval]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply] at hneg
    nlinarith
  exact absurd (hmax hmem hlt.le) (not_le.2 hlt)

end IsCompactFrame

end LieStrata
