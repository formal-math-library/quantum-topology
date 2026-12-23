import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Action
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Universal
import Canon.Lemmas.AlgebraicGroup.GeneralLinearSmooth
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnitLocusQuotientPerfect

/-!
# Framed families up to the change of frame

The points of a scheme of framed families form the smooth quasi-affine union of its parts, so every
stack under the points of its quotient by the invertible matrices is perfect.

See more: Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*, Corollary 3.22.

## Main results

* `LanglandsSpectral.FrameScheme.isPerfectArtinStack_quotient`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory InfinityCat DerivedGeometry DerivedGeometry.Prestack SSet
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG
open Module.GeneralLinearBasis (CoordRing)

namespace LanglandsSpectral.FrameScheme

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

/-- **The stack of framed families up to the change of frame is perfect.** -/
theorem isPerfectArtinStack_quotient (Q : FrameScheme C c m a)
    (hc : FDComod.IsComatrix (k := k) c) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) {W : DerivedGeometry.Prestack k}
    {η' : (ClassicalPrestack.quotient Q.action).animatedPoints ⟶ W.obj}
    (hη' : IsUniversalMapTo IsDerivedStack η') : IsPerfectArtinStack W :=
  have : Algebra.Smooth k (CoordRing k a) :=
    have := (Module.GeneralLinearBasis.isStandardSmoothOfRelativeDimension k a).isStandardSmooth
    inferInstance
  isPerfectArtinStack_quotient_unitLocus (CommAlgCat.of k Q.A) Q.f (Q.smooth_away hc hμ)
    (fun _ => Equiv.refl _) (fun _ _ => rfl) hη'

end LanglandsSpectral.FrameScheme

end
