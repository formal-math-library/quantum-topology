/-
A knot and its mirror image have the same rotated 3D index.
-/
import Canon.KnotResurgence.ThreeDIndex
import Canon.KnotResurgence.TriangulationDatum
import Canon.Lemmas.FurtherTheory.KnotTriangulations.Gluing
import Canon.Lemmas.Knot.TubeCone.Basic
import Canon.ThreeDIndex.NormalSurface

/-!
# The rotated index of the mirror image

The 3D index of an ideal triangulation is read off from its gluing, without regard to an
orientation of the space.  So a diffeomorphism of the 3-sphere that carries a knot to another one
carries the rotated index along, also when it reverses the orientation.

## Main results

* `Knot.Link.forall_isRotatedIndex_mapDiffeo_iff`: the rotated index of the image of a knot.
-/

noncomputable section

open FurtherTheory.TriangulationSigns TuraevViro
open scoped Manifold ContDiff

namespace TuraevViro.GluedTetrahedra

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {T : GluedTetrahedra M}

/-- The loop with the same steps in the triangulation carried along a homeomorphism. -/
def CuspLoop.toMapGlued (L : T.CuspLoop) (h : M ≃ₜ M') : (mapGlued T h).CuspLoop where
  n := L.n
  step := L.step
  ideal_step := L.ideal_step
  tet_step_succ := L.tet_step_succ
  vertex_step_succ := L.vertex_step_succ

/-- A simple curve of a loop is carried to a simple curve of the same loop. -/
theorem CuspLoop.IsSimpleRealization.toMapGlued {L : T.CuspLoop} {x : M} {γ : Path x x}
    (hγ : L.IsSimpleRealization γ) (h : M ≃ₜ M') :
    (L.toMapGlued h).IsSimpleRealization (γ.map h.continuous) := by
  obtain ⟨hinj, a, b, hab⟩ := hγ
  exact ⟨fun s hs t ht hst => hinj hs ht (h.injective hst), a, b, fun i s => congrArg h (hab i s)⟩

/-- Efficiency is a property of the gluing. -/
theorem IsOneEfficient.mapGlued (hT : T.IsOneEfficient) (h : M ≃ₜ M') :
    (mapGlued T h).IsOneEfficient := fun S =>
  hT ⟨S.tri, S.quad, S.admissible, S.matching⟩

/-- The rotated index is read off from the gluing. -/
theorem isRotatedIndex_of_mapGlued {L : T.CuspLoop} {x : M} {γ : Path x x}
    (hγ : L.IsSimpleRealization γ) {h : M ≃ₜ M'} {I : LaurentSeries ℤ}
    (hI : (mapGlued T h).IsRotatedIndex (L.toMapGlued h) I) : T.IsRotatedIndex L I :=
  ⟨⟨⟨x, γ, hγ⟩, hI.1.2⟩, hI.2⟩

end TuraevViro.GluedTetrahedra

namespace Knot

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- A diffeomorphism of the 3-sphere restricts to the exteriors of a tube and of its image. -/
def Tube.exteriorMapDiffeo (N : Tube K) : ↥N.exterior ≃ₜ ↥(N.mapDiffeo Φ).exterior :=
  (Φ.toHomeomorph.image N.exterior).trans
    (Homeomorph.setCongr (N.exterior_map _ _ _ _ Φ.surjective).symm)

/-- A meridian loop of a knot is a meridian loop of its image. -/
theorem Tube.IsMeridianLoop.toMapGlued {N : Tube K} {T : GluedTetrahedra ↥N.exterior}
    {L : T.CuspLoop} (h : N.IsMeridianLoop T L) :
    (N.mapDiffeo Φ).IsMeridianLoop (mapGlued T (N.exteriorMapDiffeo Φ)) (L.toMapGlued _) := by
  obtain ⟨x, γ, hγ, hm⟩ := h
  refine ⟨_, _, hγ.toMapGlued _, hm.imp ?_ ?_⟩ <;>
    exact fun ⟨a, b, ha, hb, hs⟩ => ⟨a, b, ha, hb, fun s => congrArg Φ (hs s)⟩

/-- The series that is the rotated index of every efficient triangulation of the exteriors of the
image of a knot is that of every one of the exteriors of the knot. -/
theorem Link.forall_isRotatedIndex_of_mapDiffeo {I : LaurentSeries ℤ}
    (h : ∀ (N : Tube (K.mapDiffeo Φ)) (T : GluedTetrahedra ↥N.exterior) (L : T.CuspLoop),
      T.IsOneCusped → T.IsOneEfficient → N.IsMeridianLoop T L → T.IsRotatedIndex L I)
    (N : Tube K) (T : GluedTetrahedra ↥N.exterior) (L : T.CuspLoop) (hT : T.IsOneCusped)
    (hE : T.IsOneEfficient) (hL : N.IsMeridianLoop T L) : T.IsRotatedIndex L I :=
  have ⟨_, _, hγ, _⟩ := hL
  GluedTetrahedra.isRotatedIndex_of_mapGlued hγ
    (h (N.mapDiffeo Φ) _ _ hT (hE.mapGlued _) (hL.toMapGlued Φ))

/-- **A knot and its mirror image have the same rotated index.**  Let a diffeomorphism of the
3-sphere, which may reverse the orientation, carry one knot to another.  A series is the rotated
index, along the meridian, of all 1-efficient one-cusped triangulations of the exteriors of the one
exactly if it is that of all those of the exteriors of the other. -/
theorem Link.forall_isRotatedIndex_mapDiffeo_iff
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (I : LaurentSeries ℤ) :
    (∀ (N : Tube (K.mapDiffeo Φ)) (T : GluedTetrahedra ↥N.exterior) (L : T.CuspLoop),
      T.IsOneCusped → T.IsOneEfficient → N.IsMeridianLoop T L → T.IsRotatedIndex L I) ↔
    ∀ (N : Tube K) (T : GluedTetrahedra ↥N.exterior) (L : T.CuspLoop),
      T.IsOneCusped → T.IsOneEfficient → N.IsMeridianLoop T L → T.IsRotatedIndex L I := by
  refine ⟨forall_isRotatedIndex_of_mapDiffeo Φ, fun h => ?_⟩
  refine forall_isRotatedIndex_of_mapDiffeo Φ.symm ?_
  rwa [K.mapDiffeo_mapDiffeo_symm Φ]

end Knot

end
