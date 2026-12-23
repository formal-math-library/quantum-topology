import Canon.Lemmas.CraneYetter.BasisIndependence
import Canon.Lemmas.LatticeConjectures.CraneYetter.SplitBasis
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Trace

/-!
# The dual vectors of the split basis

For the trace pairing the dual vector of a fusion followed by a splitting through the label `e`
is the reversed composite divided by the dimension of `e`.

## Main results

* `LatticeConjectures.Skein.Splittings.dualVector_couponBasis`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace LatticeConjectures.Skein.Splittings

variable {M : Type w} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C} (σ : Splittings B θ S)

/-- The trace of a vector of the split basis followed by a reversed one. -/
theorem endScalar_ribbonTrace_couponVector_comp (hC : IsPremodular ℂ θ)
    (hS : B.IsCoordinatesOf θ S) {a b c d : M} (i j : Σ e, T.V a b e × T.V c d e) :
    endScalar ℂ (ribbonTrace θ (σ.couponVector a b c d j ≫
      σ.couponVector c d a b ⟨i.1, i.2.2, i.2.1⟩)) = if j = i then (T.qdim i.1 : ℂ) else 0 := by
  obtain ⟨e, ψ, φ⟩ := i
  obtain ⟨e', χ, ω⟩ := j
  simp only [couponVector, Category.assoc]
  by_cases he : e' = e
  · subst he
    rw [reassoc_of% σ.split_fuse, ribbonTrace_comm, Category.assoc, σ.split_fuse]
    by_cases h1 : ω = φ <;> by_cases h2 : ψ = χ <;>
      simp only [h1, h2, ↓reduceIte, Category.comp_id, Limits.comp_zero, ribbonTrace_zero,
        endScalar_zero, ne_eq, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, and_true, and_false,
        not_false_eq_true, Ne.symm]
    exact ribbonScalarDim_eq_qdim hC hS e'
  · have hne : (⟨e', χ, ω⟩ : Σ e, T.V a b e × T.V c d e) ≠ ⟨e, ψ, φ⟩ :=
      fun h => he (congrArg Sigma.fst h)
    rw [if_neg hne, ← Category.assoc (σ.split _ _ _ _), σ.hom_eq_zero he (σ.split c d e' ω ≫ _),
      Limits.zero_comp, Limits.comp_zero, ribbonTrace_zero, endScalar_zero]

open CraneYetter.IsInvariantValue in
/-- **The dual vector of the split basis is the reversed vector over the middle dimension.** -/
theorem dualVector_couponBasis (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S)
    (hend : ∀ (X : C) [Simple X], Module.finrank ℂ (X ⟶ X) = 1)
    {a b c d : M} (i : Σ e, T.V a b e × T.V c d e) :
    dualVector ℂ θ (σ.couponBasis a b c d) i =
      (T.qdim i.1 : ℂ)⁻¹ • σ.couponVector c d a b ⟨i.1, i.2.2, i.2.1⟩ := by
  classical
  have := hC.1
  have hu : Function.Bijective (algebraMap ℂ (End (𝟙_ C))) :=
    IsTensor.unit_end (k := ℂ) (C := C)
  have hv : ∀ j, endScalar ℂ (ribbonTrace θ (σ.couponBasis a b c d j ≫
      ((T.qdim i.1 : ℂ)⁻¹ • σ.couponVector c d a b ⟨i.1, i.2.2, i.2.1⟩))) =
        if j = i then 1 else 0 := fun j => by
    rw [σ.couponBasis_apply, ← couponVector, Linear.comp_smul,
      CraneYetter.endScalar_ribbonTrace_smul hu, σ.endScalar_ribbonTrace_couponVector_comp hC hS]
    split_ifs
    · exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (T.qdim_pos _).ne')
    · exact mul_zero _
  have hex := CraneYetter.existsUnique_trace_comp_eq hC hend (σ.couponBasis a b c d) i
  exact CraneYetter.dite_existsUnique_choose_eq fun g =>
    ⟨fun hg => hex.unique (fun j => by convert hg j) fun j => by convert hv j,
      fun hg j => by subst hg; convert hv j⟩

end LatticeConjectures.Skein.Splittings
