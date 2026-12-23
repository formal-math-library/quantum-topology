/-
Planar maps to the cylinder over an infinite cyclic covering.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CyclicCover
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlanarMap
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame

/-!
# Lifts of planar maps

A map to the cylinder over a three-manifold lifts to the cylinder over the covering on which a map
to the circle has an angle, if the angle of the image is given.

## Main results

* `FurtherProofs.PropertyP.IsPlaneAt.lift`: the lift is planar if the map is.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {E : C(N, Circle)}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {s : ℍ[ℝ]} {B : Matrix (Fin 2) (Fin 2) ℝ}

/-- **Lifts of planar maps** to the covering on which a map to the circle has an angle. -/
theorem IsPlaneAt.lift {g₀ : M → ℝ × N} {η : M → ℝ} {g : M → ℝ × CyclicCover E} {p : M}
    (h : IsPlaneAt e (cylinderFrame f) s B g₀ p) (hη : ContinuousAt η p)
    (hg : ∀ᶠ p' in 𝓝 p, (g p').1 = (g₀ p').1 ∧ CyclicCover.proj (g p').2 = (g₀ p').2 ∧
      CyclicCover.height (g p').2 = η p') :
    IsPlaneAt e (cylinderFrame (CyclicCover.liftFrame E f)) s B g p := by
  have hg₀ := h.contMDiffAt.continuousAt
  have h1 : ContinuousAt g p := by
    have h2 : ContinuousAt (fun p => (g p).1) p :=
      (continuous_fst.continuousAt.comp hg₀).congr (hg.mono fun p' hp => hp.1.symm)
    have h3 : ContinuousAt (fun p => (g p).2) p := by
      refine CyclicCover.isClosedEmbedding_val.isInducing.continuousAt_iff.2 ?_
      exact ((continuous_snd.continuousAt.comp hg₀).prodMk hη).congr
        (hg.mono fun p' hp => Prod.ext hp.2.1.symm hp.2.2.symm)
    exact h2.prodMk h3
  have h2 : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (Prod.map id CyclicCover.proj : ℝ × CyclicCover E → ℝ × N) :=
    (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph.prodMap
      (CyclicCover.isLocalDiffeomorph_proj (𝓡 3) ∞)
  refine IsPlaneAt.of_comp_left (h2 (g p)) (fun i => ?_) h1
    (h.congr (hg.mono fun p' hp => Prod.ext hp.1 hp.2.1))
  exact mfderiv_prodMap_cylinderFrame (hasDerivAt_id _)
    (CyclicCover.contMDiff_proj.mdifferentiableAt (n := ∞) (by simp))
      (fun i => CyclicCover.mfderiv_proj_liftFrame i _) i

end FurtherProofs.PropertyP
