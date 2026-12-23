/-
The polygon of the mirrored partner of the Conway knot and Piccirillo's knot.
-/
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ValidPartner
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.PolygonChain.RunDiagram
import Canon.Lemmas.Knot.SphereMirrorReflected

/-!
# A polygon for the mirror image of Piccirillo's knot

The polygon `Knot.CompanionChain.partnerPolygon` with integer vertices is a mirror image of
Piccirillo's knot: `Published3.Links.isPiccirilloKnot_iff_of_partnerPolygon`.
-/

open scoped Manifold
open Kirby.DualHandles Knot Knot.PolygonChain Knot.CompanionChain

namespace Published3.Links

/-- **The polygon of Piccirillo's knot.**  Let the smooth knot `P` round the corners of the polygon
`partnerPolygon`.  Then Piccirillo's knots are the knots isotopic, up to direction, to the mirror
image of `P`. -/
theorem isPiccirilloKnot_iff_of_partnerPolygon {P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hP : IsRoundedBy (realLink (stateLists 1 [partnerPolygon])) P)
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    IsPiccirilloKnot K ↔ K.IsotopicB P.toSphere.sphereMirror ∨
      K.IsotopicB P.toSphere.sphereMirror.reverse := by
  have hrun : ∀ S : List (List IntPoint), run [] (scaleState 1 S) = some S := fun S => by
    simp [scaleState, run]
  obtain ⟨o, M, hiso, hM⟩ := exists_isDiagramOfSphere_of_run_polygons
    (fun _ hs => PiccirilloPolygon.isDiagramOfPolygons_mirror hs) one_pos (steps := [])
    (e := partnerPolygon) (embedded_of_isValid (n := 1) rfl isValid_partnerPolygon)
    (hrun _) (List.IsRotated.refl _) hP
  have key : ∀ (Q : Diagram.PD) (o' : Q.Orientation), Q = piccirilloKnotDiagram →
      Q.IsDiagramOfSphere o' P.toSphere.sphereMirror →
        ∃ o'', piccirilloKnotDiagram.IsDiagramOfSphere o'' P.toSphere.sphereMirror := by
    rintro Q o' rfl h
    exact ⟨o', h⟩
  obtain ⟨o', h'⟩ := key piccirilloKnotDiagram.mirror.mirror
    ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ (Diagram.PD.mirror_mirror _) ⟨M.mirror, by
      rw [Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
      exact hiso.mapDiffeo _, hM.mirror⟩
  refine ⟨fun ⟨o₁, h₁⟩ => h₁.isotopicB_or_reverse h', ?_⟩
  rintro (h | h)
  · exact ⟨o', h'.of_isotopic h.symm⟩
  · exact ⟨⟨fun d => !o'.out d, fun d => by rw [o'.out_edge], fun d => by rw [o'.out_opp],
      fun k => !o'.loopDir k⟩, (h'.reverse fun _ => rfl).of_isotopic h.symm⟩

end Published3.Links
