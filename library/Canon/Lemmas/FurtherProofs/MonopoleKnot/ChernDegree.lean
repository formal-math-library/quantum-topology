/-
Chern values as degrees.
-/
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.MonopoleFloer.SuturedHomology

/-!
# Chern values as degrees

The Chern value on a surface is a degree.
-/

open scoped Manifold ContDiff
open Set MonopoleFloer SeibergWitten

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {s : Manifold.VectorFieldClass (𝓡 3) Y} {θ : Y → ℂ} {a : ℤ}

/-- The value can be computed in any frame and with any smooth field of the class. -/
theorem hasChernValue_eq_degree {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (h : HasChernValue o s θ a)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : Y) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hs : Manifold.VectorFieldClass.mk u hu = s)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) :
    (a : ℝ) = 2 * IsTuraevClass.degree o he θ u := by
  obtain ⟨e', he', u', hu', ho', hs', hus', hθ, hθ1, hk⟩ := h
  have : LocallyConnectedSpace Y :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  borelize Y
  have e1 : IsTuraevClass.degree o he' θ u' = IsTuraevClass.degree o he θ u :=
    (integral_wedgeOne_halfChernForm_eq_of_homologous o he' ho' hθ hθ1 hus' hu'.2.1 hus hu.2.1
      (Quotient.exact (hs'.trans hs.symm))).trans
      (integral_wedgeOne_halfChernForm_eq_of_frames o he' ho' he ho hθ hθ1 hus hu.2.1)
  rw [hk, e1]

end FurtherProofs.MonopoleKnot
