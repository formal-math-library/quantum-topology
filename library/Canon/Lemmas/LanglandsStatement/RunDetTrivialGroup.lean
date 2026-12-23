import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ZeroModules

/-!
# Relative determinants of runs without sections

If the adjoint bundles of a chain have only the zero section, as for a group with no Lie algebra,
the relative determinant of every run is free on the element that is the identity of the determinant
of zero.

## Main definitions

* `LanglandsStatement.DetRatioTrivialGroup.runMultiple`: the multiples of this element.

## Main results

* `LanglandsStatement.DetRatioTrivialGroup.isRunPushed_runMultiple_iff`
* `LanglandsStatement.DetRatioTrivialGroup.isRunComposite_runMultiple_iff`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands TensorProduct

namespace LanglandsStatement.DetRatioTrivialGroup

open RelativeDet

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (B : ChainPoint.{u, w} X (hopfGroup k H))
  [∀ L n, Subsingleton (B.SectionsOn L n)]

/-- **The relative determinant of a run is the ring**: the multiples of the element that is the
identity of the determinant of zero. -/
def runMultiple (D : RootSet B.operation) : B.algebra ≃ₗ[B.algebra] B.RunDet D :=
  multiple B.algebra (B.graphsUnionIdeal D.labels) (B.agreeing D.agreesOff_before_after)

variable {B}

/-- A set with an invertible multiple spans. -/
theorem span_eq_top {D : RootSet B.operation} {S : Set (B.RunDet D)} {u v : B.algebra}
    (huv : v * u = 1) (hu : runMultiple B D u ∈ S) : Submodule.span B.algebra S = ⊤ := by
  refine top_unique fun ω _ => ?_
  obtain ⟨r, rfl⟩ := (runMultiple B D).surjective ω
  have h := (Submodule.span B.algebra S).smul_mem (r * v) (Submodule.subset_span hu)
  rwa [← map_smul, smul_eq_mul, mul_assoc, huv, mul_one] at h

/-- **Multiples over runs in succession compose to the product** alone. -/
theorem isRunComposite_runMultiple_iff {D₁ D₂ D₃ : RootSet B.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {x y z : B.algebra} :
    B.IsRunComposite h (runMultiple B D₁ x) (runMultiple B D₂ y) (runMultiple B D₃ z) ↔
      z = x * y := by
  let μ₁ := multiple B.algebra (B.graphsUnionIdeal D₃.labels) (B.agreeing h.agreesOff_before_middle)
  let μ₂ := multiple B.algebra (B.graphsUnionIdeal D₃.labels) (B.agreeing h.agreesOff_middle_after)
  constructor
  · rintro ⟨e₁, e₂, γ, h₁, h₂, h₃, h₄⟩
    refine (runMultiple B D₃).injective (h₄.trans ?_)
    exact (congrArg γ (congrArg₂ (· ⊗ₜ ·) (isExtensionOf_iff_multiple.1 h₁ x)
      (isExtensionOf_iff_multiple.1 h₂ y))).trans (isComposite_iff_multiple.1 h₃ x y)
  · rintro rfl
    refine ⟨(runMultiple B D₁).symm.trans μ₁, (runMultiple B D₂).symm.trans μ₂,
      (TensorProduct.congr μ₁.symm μ₂.symm).trans
        ((TensorProduct.lid _ _).trans (runMultiple B D₃)),
      isExtensionOf_iff_multiple.2 fun c => ?_, isExtensionOf_iff_multiple.2 fun c => ?_,
      isComposite_iff_multiple.2 fun c d => ?_, ?_⟩
    · exact congrArg μ₁ ((runMultiple B D₁).symm_apply_apply c)
    · exact congrArg μ₂ ((runMultiple B D₂).symm_apply_apply c)
    · exact congrArg (runMultiple B D₃) ((TensorProduct.lid_tmul _ _).trans
        (congrArg₂ (· * ·) (μ₁.symm_apply_apply c) (μ₂.symm_apply_apply d)))
    · exact congrArg (runMultiple B D₃) ((TensorProduct.lid_tmul _ _).trans
        (congrArg₂ (· * ·) ((μ₁.symm_apply_apply _).trans ((runMultiple B D₁).symm_apply_apply x))
          ((μ₂.symm_apply_apply _).trans ((runMultiple B D₂).symm_apply_apply y)))).symm

variable {B' : ChainPoint.{u, w} X (hopfGroup k H)} [∀ L n, Subsingleton (B'.SectionsOn L n)]

/-- **Maps of chains push a multiple to the multiple by the image of the scalar** alone. -/
theorem isRunPushed_runMultiple_iff (f : ChainPoint.Hom B B') {D : RootSet B.operation}
    {D' : RootSet B'.operation} (h : RootSet.IsComap f.operation D D') {x : B.algebra}
    {y : B'.algebra} :
    ChainPoint.IsRunPushed f h (runMultiple B D x) (runMultiple B' D' y) ↔ y = f.map.hom x :=
  isPushedBy_multiple_iff

end LanglandsStatement.DetRatioTrivialGroup

end
