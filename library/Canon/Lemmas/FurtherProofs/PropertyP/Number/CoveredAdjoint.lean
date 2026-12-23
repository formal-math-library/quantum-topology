/-
The formal adjoint of the deformation operator under maps which preserve the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap

/-!
# The formal adjoint on a covering

A map between framed manifolds which preserves the frames carries the formal adjoint of the
deformation operator of a connection to the one of its image.

## Main result

* `FurtherProofs.PropertyP.deformationAdjointAt_eq_of_mfderiv`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J ∞ X]
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : X) → TangentSpace J x} {Φ : X → M}

/-- The formal adjoint under a map which preserves the frame. -/
theorem deformationAdjointAt_eq_of_mfderiv (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn J E' ∞ e' univ) (hΦ : ContMDiff J I ∞ Φ)
    (h : ∀ i x, mfderiv J I Φ x (e' i x) = e i (Φ x)) (A : Fin 4 → M → ℍ[ℝ]) {w : M → FormSpace}
    {x : X} (hw : MDifferentiableAt I 𝓘(ℝ, FormSpace) w (Φ x)) :
    deformationAdjointAt he' (fun k x => A k (Φ x)) (fun x => w (Φ x)) x =
      deformationAdjointAt he A w (Φ x) := by
  have h1 : ∀ i j k, structureFunction he' i j k x = structureFunction he i j k (Φ x) :=
    structureFunction_eq_of_mfderiv he he' (hΦ x) (.of_forall fun x i => h i x)
  have h2 : ∀ k, frameDivergence he' k x = frameDivergence he k (Φ x) := fun k => by
    simp only [frameDivergence, h1]
  have h3 : deformationPotential he' (fun k x => A k (Φ x)) x =
      deformationPotential he A (Φ x) := by
    ext a i : 2
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [deformationPotential_apply_zero, h2]
    · simp only [deformationPotential_apply_succ, h1]
  simp only [deformationAdjointAt, h2, h3,
    frameDeriv_eq_of_mfderiv ((hΦ x).mdifferentiableAt (by simp)) (h _ x) hw]

end FurtherProofs.PropertyP
