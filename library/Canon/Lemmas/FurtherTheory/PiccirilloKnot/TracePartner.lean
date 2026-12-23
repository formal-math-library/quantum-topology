/-
Piccirillo's knot has the 0-trace of the Conway knot.
-/
import Canon.Kirby.ZeroTrace
import Canon.Knot.ConwayKnot
import Canon.Knot.PiccirilloKnot
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Kirby.DualHandles.Certificate
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ConwayMoves1
import Canon.Lemmas.Knot.CompanionChain.ConwayMoves2
import Canon.Lemmas.Knot.CompanionChain.Finish
import Canon.Lemmas.Knot.CompanionChain.FinishDrawing
import Canon.Lemmas.Knot.CompanionChain.First
import Canon.Lemmas.Knot.CompanionChain.Fourth
import Canon.Lemmas.Knot.CompanionChain.Partner
import Canon.Lemmas.Knot.CompanionChain.PartnerDrawing
import Canon.Lemmas.Knot.CompanionChain.Second
import Canon.Lemmas.Knot.CompanionChain.Slides
import Canon.Lemmas.Knot.CompanionChain.StartPair
import Canon.Lemmas.Knot.CompanionChain.Third
import Canon.Lemmas.Knot.CompanionChain.ValidFourth
import Canon.Lemmas.Knot.CompanionChain.ValidPartner
import Canon.Lemmas.Knot.CompanionChain.ValidStarts
import Canon.Lemmas.Knot.DiagramUnique
import Canon.Lemmas.Knot.PolygonChain.Drawing
import Canon.Lemmas.Knot.PolygonChain.Linking
import Canon.Lemmas.Knot.PolygonChain.RunDiagram
import Canon.Lemmas.Knot.SphereMirrorReflected
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.FurtherTheory.PiccirilloKnot.MirrorTrace

/-!
# Piccirillo's knot has the 0-trace of the Conway knot

The checked chain of slides leads from a polygon of the Conway knot to one of its companion, and
checked triangle moves carry the latter and the mirrored drawing of `Knot.piccirilloKnotDiagram`
to drawings of one code.  A knot with that diagram therefore has, with the orientations, the
0-trace of the mirror image of the Conway knot of `Knot.IsConwayKnot`, and without them that of
both mirror images.

## Main results

* `FurtherTheory.exists_isPiccirilloKnot_traces`: the trace partner.
-/

open scoped Manifold ContDiff
open Kirby.DualHandles Knot Knot.PolygonChain Knot.CompanionChain

namespace FurtherTheory

/-- No steps leave a state, scaled by `1`, as it is. -/
theorem scaleState_one_nil_run (S : List (List IntPoint)) : run [] (scaleState 1 S) = some S := by
  simp [scaleState, run]

/-- A code that an integer polygon draws is a diagram of the knots rounding a polygon to which
checked steps move the first. -/
theorem exists_isDiagramOfSphere_of_run_from {D : Diagram.PD} {m : ℕ}
    {u : Fin (m + 1) → PolygonChain.Point}
    {A B : Fin D.numCrossings → Fin (m + 1)} {ε : Fin D.numCrossings → ℤˣ}
    (hD : Diagram.IntPolygon.Draws D u A B ε) (h₀ : IsValid [List.ofFn u]) {steps : List Step}
    {l l' : List IntPoint} (hrun : run steps [List.ofFn u] = some [l]) (hrot : l.IsRotated l')
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsRoundedBy (realLink (stateLists 1 [l'])) K) :
    ∃ o, D.IsDiagramOfSphere o K.toSphere := by
  have hS := embedded_of_isValid (n := 1) rfl h₀
  obtain ⟨L, hL⟩ := exists_isRoundedBy hS
  have hK' : IsRoundedBy (realLink (stateLists 1 [l])) K := hK.of_isRotated fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hrot.symm.map _
  obtain ⟨o, hd⟩ := exists_isDiagramOfSphere_of_run_polygons
    (fun _ hs => hD.isDiagramOfPolygons hs) one_pos (steps := []) (e := List.ofFn u) hS
    (scaleState_one_nil_run _) (List.IsRotated.refl _) hL
  exact ⟨o,
    hd.of_isotopic (isotopicB_of_run (n := 1) (S := [List.ofFn u]) rfl hS hrun hL hK').toSphere⟩

/-- The two ends of the checked chain of slides are related. -/
theorem relatedStates_companionEnds : RelatedStates 3 firstStart finish := by
  have hc : 0 < chainScale := by decide
  have h1 := RelatedStates.of_isSlide first_slide rfl
    (spec_run_scale hc rfl (embedded_of_isValid rfl isValid_firstStart) first_run).2.1
    rfl isValid_secondStart
  have h2 := RelatedStates.of_isSlide second_slide rfl
    (spec_run_scale hc rfl (embedded_of_isValid rfl isValid_secondStart) second_run).2.1
    rfl isValid_thirdStart
  have h3 := RelatedStates.of_isSlide third_slide rfl
    (spec_run_scale hc rfl (embedded_of_isValid rfl isValid_thirdStart) third_run).2.1
    rfl isValid_fourthStart
  exact (((((h1.left_run_scale hc rfl (embedded_of_isValid rfl isValid_firstStart) first_run)
    |>.right_run_scale hc second_run).trans h2).right_run_scale hc third_run).trans h3
    |>.right_run_scale hc fourth_run).rotate_right rfl isRotated_finish

/-- A component of a link rounding a state rounds that component of the state. -/
theorem isRoundedBy_stateComponent {n : ℕ} {S : List (List IntPoint)}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hS : (realLink (stateLists n S)).Embedded)
    (hL : IsRoundedBy (realLink (stateLists n S)) L) (i : Fin n) :
    IsRoundedBy (realLink (stateLists 1 [S.getD i []])) (L.component i) := by
  have h := hL.sublink hS ⟨fun _ : Fin 1 => i, fun _ _ _ => Subsingleton.elim _ _⟩
  convert h using 1
  · funext j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl
  · rfl

/-- The two parallels at the start of the chain have linking number `0`. -/
theorem linkingNumber_startPair {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 4}
    (hS : (realLink (stateLists 4 firstStart)).Embedded)
    (hL : IsRoundedBy (realLink (stateLists 4 firstStart)) L) : L.linkingNumber 2 3 = 0 := by
  obtain ⟨r, hr, he⟩ := exists_realLink_eq_polyLink_scale (c := chainScale) (by decide)
  let g : Fin 2 ↪ Fin 4 := ⟨![2, 3], by decide⟩
  have hpair : polyLink 2 r (scaleState chainScale [firstStart.getD 2 [], firstStart.getD 3 []]) =
      fun j => polyLink 4 r (scaleState chainScale firstStart) (g j) := by
    funext j
    rw [← congrFun (he 2 _) j, ← congrFun (he 4 firstStart) (g j)]
    fin_cases j <;> rfl
  rw [he] at hS hL
  have hsub := hL.sublink hS g
  have hE : PolyLink.Embedded fun j => polyLink 4 r (scaleState chainScale firstStart) (g j) :=
    ⟨fun k => hS.three_le _, fun k => hS.nodup _,
      fun k l hkl => hS.disjoint _ _ (g.injective.ne hkl),
      fun e ⟨k, he⟩ e' ⟨l, he'⟩ => hS.inter e ⟨g k, he⟩ e' ⟨g l, he'⟩⟩
  rw [← hpair] at hsub hE
  obtain ⟨hlen, hE', hclass⟩ := spec_of_run (n := 2) hr rfl hE pair_run
  have h := linkingNumber_eq_crossingSum hr hlen hE' isGeneric_pairEnd (hclass _ hsub)
    (i := (0 : Fin 2)) (j := 1) (by decide)
  rw [Link.linkingNumber_sublink] at h
  exact h.trans crossingSum_pairEnd

/-- The knots rounding the end of the chain are the mirror images of Piccirillo's knot. -/
theorem isPiccirilloKnot_sphereMirror_companion
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsRoundedBy (realLink (stateLists 1 [finish.getD 1 []])) K) :
    IsPiccirilloKnot K.toSphere.sphereMirror := by
  have hemb : (realLink (stateLists 1 [finish.getD 1 []])).Embedded := by
    have hS := relatedStates_companionEnds.embedded_right
    have h : ∀ k : Fin 1, realLink (stateLists 1 [finish.getD 1 []]) k =
        realLink (stateLists (3 + 1) finish) 1 := fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rfl
    exact ⟨fun k => h k ▸ hS.three_le 1, fun k => h k ▸ hS.nodup 1,
      fun k l hkl => absurd (Subsingleton.elim k l) hkl, fun e ⟨k, he⟩ e' ⟨l, he'⟩ =>
        hS.inter e ⟨1, h k ▸ he⟩ e' ⟨1, h l ▸ he'⟩⟩
  have hM := embedded_of_isValid (n := 1) rfl isValid_partnerPolygon
  obtain ⟨P, hP⟩ := exists_isRoundedBy hM
  obtain ⟨oK, hKD⟩ := exists_isDiagramOfSphere_of_run_polygons
    (fun _ hs => FinishDrawing.draws.isDiagramOfPolygons hs) (by decide)
    (e := finish19.getD 0 []) hemb finish_run ⟨0, by decide +kernel⟩ hK
  obtain ⟨oP, hPD⟩ := exists_isDiagramOfSphere_of_run_polygons
    (fun _ hs => PartnerDrawing.draws.isDiagramOfPolygons hs) (by decide)
    (e := partner8.getD 0 []) hM partner_run ⟨0, by decide +kernel⟩ hP
  obtain ⟨o, M, hiso, hM'⟩ := exists_isDiagramOfSphere_of_run_polygons
    (fun _ hs => PiccirilloPolygon.isDiagramOfPolygons_mirror hs) one_pos (steps := [])
    (e := partnerPolygon) hM (scaleState_one_nil_run _) (List.IsRotated.refl _) hP
  have key : ∀ (Q : Diagram.PD) (o' : Q.Orientation) (L : Link (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1), Q = piccirilloKnotDiagram →
      Q.IsDiagramOfSphere o' L → IsPiccirilloKnot L := by
    rintro Q o' L rfl h
    exact ⟨o', h⟩
  have hm : ∀ L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      L.IsotopicB P.toSphere ∨ L.IsotopicB P.toSphere.reverse →
        IsPiccirilloKnot L.sphereMirror := by
    have hmir : ∀ (o' : piccirilloKnotDiagram.mirror.Orientation)
        (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        piccirilloKnotDiagram.mirror.IsDiagramOfSphere o' L →
          IsPiccirilloKnot L.sphereMirror := by
      rintro o' L ⟨N, hLN, hN⟩
      refine key piccirilloKnotDiagram.mirror.mirror
        ⟨o'.out, o'.out_edge, o'.out_opp, o'.loopDir⟩ _ (Diagram.PD.mirror_mirror _)
        ⟨N.mirror, ?_, hN.mirror⟩
      rw [Link.sphereMirror_eq_reflected, Braid.mirror_toSphere_eq_mapDiffeo]
      exact hLN.mapDiffeo _
    intro L hL
    rcases hL with h | h
    · exact hmir o L (Diagram.PD.IsDiagramOfSphere.of_isotopic ⟨M, hiso, hM'⟩ h.symm)
    · exact hmir ⟨fun d => !o.out d, fun d => by rw [o.out_edge], fun d => by rw [o.out_opp],
        fun k => !o.loopDir k⟩ L
        ((Diagram.PD.IsDiagramOfSphere.reverse ⟨M, hiso, hM'⟩ fun _ => rfl).of_isotopic h.symm)
  exact hm _ (hKD.isotopicB_or_reverse hPD)

/-- **Piccirillo's knot has the 0-trace of the Conway knot.**  A knot `K` with the diagram of
`Knot.piccirilloKnotDiagram` and a knot `C` of `Knot.IsConwayKnot` have 0-traces such that that of
`K` is orientation-preservingly diffeomorphic to that of the mirror image of `C`. -/
theorem exists_isPiccirilloKnot_traces :
    ∃ C K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      IsConwayKnot C ∧ IsPiccirilloKnot K ∧
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
        (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
        (W' : Type) (_ : TopologicalSpace W') (_ : ChartedSpace (EuclideanHalfSpace 4) W')
        (_ : IsManifold (𝓡∂ 4) ∞ W') (o' : Manifold.Orientation (𝓡∂ 4) W'),
        Kirby.IsZeroTrace K W o ∧ Kirby.IsZeroTrace C W' (-o') ∧
          Kirby.IsZeroTrace C.sphereMirror W' o' ∧ o.Diffeomorphic o' := by
  have hR := relatedStates_companionEnds
  obtain ⟨L, hL⟩ := exists_isRoundedBy hR.embedded_left
  obtain ⟨L', hL'⟩ := exists_isRoundedBy hR.embedded_right
  obtain ⟨W, W', i₁, i₂, i₃, i₄, i₅, i₆, o, o', ho, ho', F, hF⟩ :=
    exists_diffeomorphic_zeroTraces_of_isMeridians
      (f := ⟨![(1 : Fin 3), 2], by decide⟩) (k' := ![0, 1]) isMeridians_start isMeridians_finish
      (by decide) hR.embedded_left hR.embedded_right hL hL' (hR.related L L' hL hL')
      (linkingNumber_startPair hR.embedded_left hL)
  have hneg : -(-o) = o := Manifold.Orientation.ext fun x => neg_neg (o.toFun x)
  refine ⟨_, _, exists_isDiagramOfSphere_of_run_from ConwayStartPolygon.draws
      ConwayStartPolygon.isValid
      (append_run conway_run1 <| append_run conway_run2 <| append_run conway_run3 <|
        append_run conway_run4 <| append_run conway_run5 <| append_run conway_run6 <|
          append_run conway_run7 conway_run8) (l := conway8.getD 0 [])
      ⟨3, by decide +kernel⟩ (isRoundedBy_stateComponent hR.embedded_left hL _),
    isPiccirilloKnot_sphereMirror_companion (isRoundedBy_stateComponent hR.embedded_right hL' 1),
    W', i₂, i₄, i₆, -o', W, i₁, i₃, i₅, -o, isZeroTrace_sphereMirror ho'.isZeroTrace,
    by rw [hneg]; exact ho.isZeroTrace, isZeroTrace_sphereMirror ho.isZeroTrace, F.symm, ?_⟩
  exact Manifold.Orientation.preserves_neg_neg_iff.2 hF.diffeomorph_symm

end FurtherTheory
