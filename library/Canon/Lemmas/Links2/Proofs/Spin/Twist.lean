/-
The action of mod 2 classes on the spin structures of surfaces and curves: the one of the proofs and
the official one.
-/
import Canon.Lemmas.Links2.Proofs.Spin.SpinStructure
import Canon.Surface.SpinCohomologyAction

/-!
# The action of mod 2 classes on spin structures

A class of `H¹(F; ℤ/2)` is a homomorphism from the fundamental group of `F` to `{1, -1}`, and
`Canon.SpinStructure.twist` multiplies the homomorphism of a spin structure by its pullback.

* On surfaces this is the official action, the one of the torsor `Surface.spinTorsor`:
  `Published2.Links.Spin.spinStructureEquiv_twist`.
* On curves it is the official `Manifold.SpinStructureB.twist`:
  `Published2.Links.Spin.curveSpinStructureEquiv_twist`.

Both statements are about the bijections between the two notions of a spin structure.
-/

open scoped Manifold ContDiff
open Module Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Published2.Links.Spin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [ConnectedSpace S]

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two in
/-- **On a connected surface the two actions of mod 2 classes on spin structures agree**, for every
class and every spin structure. -/
theorem spinStructureEquiv_twist [Fact (finrank ℝ E = 2)] {v₀ : PuncturedTangentBundle I S}
    (σ : Canon.SpinStructure v₀) (α : FundamentalGroup S (proj v₀) →* ℤˣ) :
    spinStructureEquiv v₀ (σ.twist α) = α • spinStructureEquiv v₀ σ :=
  rfl

/-- **On a connected curve the two actions of mod 2 classes on spin structures agree**, for every
class and every spin structure. -/
theorem curveSpinStructureEquiv_twist [FiniteDimensional ℝ E] {o : Manifold.Orientation I S}
    (hd : finrank ℝ E = 1) (i : Fin (finrank ℝ E)) (p₀ : OrientedFrameBundle o)
    (σ : Canon.SpinStructure (Surface.frameVector o i p₀))
    (α : FundamentalGroup S (OrientedFrameBundle.proj p₀) →* ℤˣ) :
    curveSpinStructureEquiv hd i p₀ (σ.twist α) = (curveSpinStructureEquiv hd i p₀ σ).twist α := by
  refine Subtype.ext (MonoidHom.ext fun g => congrArg (σ.sign _ * α ·) ?_)
  obtain ⟨ℓ⟩ := g
  rfl

end Published2.Links.Spin
