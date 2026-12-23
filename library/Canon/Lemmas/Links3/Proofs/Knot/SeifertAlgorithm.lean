/-
The surface built over a projection is a surface of Seifert's algorithm.
-/
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.StandardForms.AlexanderBreadth.Proofs.Existence

/-!
# The surface of a framed projection is a surface of Seifert's algorithm

`Canon.LinkDiagram.ProjectionFrame.seifertSurface` is one surface, built from a projection of a
link with chosen windows at the crossings: a dome over every Seifert circle and a twisted band at
every crossing.  `StandardForms.AlexanderBreadth.IsSeifertAlgorithmSurface` says of any surface
that Seifert's algorithm builds it from an oriented code.  The first is of the second kind, for
every code of the projected diagram.

## Main results

* `isDiscBandPosition_seifertCarrier`: the domes and the bands are in the position of the
  algorithm.
* `isSeifertAlgorithmSurface_seifertCarrier`, `isSeifertAlgorithmSurface_seifertSurface`: they make
  a surface of Seifert's algorithm.
-/

open Set Diagram
open Diagram.PlaneDiagram (lift square)
open Canon.LinkDiagram (ProjectionFrame)
open Canon.SeifertBand (spacePoint width param)
open StandardForms.AlexanderBreadth
open scoped Manifold

namespace Published3.Links.SeifertAlgorithm

/-- Renumbering the crossings of a diagram keeps the number of its Seifert circles. -/
theorem numSeifertCircles_eq_of_isIso {C C' : Canon.LinkDiagram} (h : C.IsIso C') :
    C.numSeifertCircles = C'.numSeifertCircles := by
  obtain ⟨hfree, e, hpos, hedge⟩ := h
  refine congrArg₂ (· + ·) (Canon.numClassesUnder_congr (Equiv.prodCongr e (Equiv.refl (Fin 4)))
    hedge fun x => ?_) hfree
  obtain ⟨c, s⟩ := x
  simp [Canon.UnorientedDiagram.smoothPartner, hpos]

variable {n : ℕ} {L L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {P : PlaneDiagram n}
  {C : Canon.LinkDiagram} {D : PD} {o : D.Orientation}

/-- **Position.**  The domes and the bands over a projection of a link are the discs and the bands
of Seifert's algorithm, for every oriented code of the projected diagram, with the link at the
heights of the edges of the bands. -/
theorem isDiscBandPosition_seifertCarrier (hP : P.IsProjectionOf L)
    (F : ProjectionFrame C L.toPeriodOne) (hC : (D.toLinkDiagram o).IsIso C)
    (hL₀ : ∀ i t, L₀ i t = !₂[L i t 0, L i t 1, F.bottomHeight i (t / (2 * Real.pi))]) :
    IsDiscBandPosition D o P L₀ F.seifertCarrier := by
  obtain ⟨Δ, hΔ, hΔr, hΔz, hΔb⟩ := exists_discs F
  -- the Seifert circles of the code and those of the projection are equally many
  obtain ⟨Φ⟩ : Nonempty (D.Circle (D.seifertResolution o) ≃ F.SeifertCircle) := by
    refine Finite.card_eq.1 ?_
    rw [F.card_seifertCircle, ← numSeifertCircles_eq_of_isIso hC,
      PD.numSeifertCircles_toLinkDiagram, Nat.card_eq_fintype_card, PD.card_circle]
  -- the crossings of the plane diagram are the centres of the windows
  let φ : Fin C.numCrossings → ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun c p => !₂[(F.chart c p).1, (F.chart c p).2]
  let e : Fin C.numCrossings ≃ P.crossings :=
    (Equiv.Set.univ _).symm.trans (bijOn_centre hP F).equiv
  have he : ∀ x : P.crossings, (x : EuclideanSpace ℝ (Fin 2)) = φ (e.symm x) (0, 0) := fun x =>
    (congrArg Subtype.val (e.apply_symm_apply x)).symm
  have hsq : ∀ p ∈ square, p ∈ Canon.openSquare 3 := fun p hp =>
    Canon.mem_openSquare.2 ⟨(abs_le.2 hp.1).trans_lt (by norm_num),
      (abs_le.2 hp.2).trans_lt (by norm_num)⟩
  refine ⟨1, fun x => φ (e.symm x), fun _ => width, fun k => Δ (Φ k),
    fun x p => F.bandPoint (e.symm x) (param p), Or.inl rfl,
    fun x => he x ▸ exists_isWindow hP F (e.symm x), fun x y hxy => disjoint_left.2 ?_,
    fun p hp h => height_eq_zero_of_notMem F hL₀ hp fun c => ?_, fun k => hΔ _, fun k l hkl => ?_,
    fun k z => ⟨by rw [one_mul]; exact (hΔz _ z).1, (hΔz _ z).2⟩, ?_, fun x => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hpq⟩
    exact disjoint_left.1 (F.disjoint_window _ _ fun h => hxy (e.symm.injective h))
      ⟨p, hsq p hp, rfl⟩ ⟨q, hsq q hq, pair_injective hpq⟩
  · simpa only [e.symm_apply_apply] using h (e c)
  · change Disjoint (range (Δ (Φ k))) (range (Δ (Φ l)))
    rw [hΔr, hΔr]
    exact F.disjoint_dome fun h => hkl (Φ.injective h)
  · have hcircles : (⋃ k, Δ (Φ k) '' {z | ‖(z : ℂ)‖ = 1}) =
        (fun q => lift q 0) '' ((fun x : ℝ × ℝ => (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2))) ''
          ⋃ k, range (F.loop k)) := by
      simp only [hΔb]
      rw [Φ.surjective.iUnion_comp fun k => (fun x => spacePoint x 0) '' range (F.loop k),
        ← image_iUnion, image_image]
      exact image_congr fun x _ => (vertProj_spacePoint x 0).2.symm
    rw [hcircles, iUnion_range_loop_eq hP F, e.symm.surjective.iUnion_comp fun c => φ c '' square,
      e.symm.surjective.iUnion_comp fun c => smoothingArcs (φ c) width]
  · obtain ⟨hc, hi, hz, h₁, h₂, -⟩ := band_spec F (e.symm x)
    exact ⟨hc, hi, fun p hp => ⟨(hz p hp).1, by rw [one_mul]; exact (hz p hp).2.1, (hz p hp).2.2⟩,
      h₁, h₂, band_sides F hL₀ (e.symm x)⟩
  · rw [ProjectionFrame.seifertCarrier, union_comm, ← Φ.surjective.iUnion_comp,
      ← e.symm.surjective.iUnion_comp]
    exact congrArg₂ (· ∪ ·) (iUnion_congr fun k => (hΔr _).symm)
      (iUnion_congr fun x => (band_spec F (e.symm x)).2.2.2.2.2.symm)

/-- **The domes and the bands are a surface of Seifert's algorithm.**  Let the diagram `C` be the
projection of a link, with chosen windows, and in one piece.  The domes and the bands over it are a
surface that Seifert's algorithm builds for the link at the heights of the edges of the bands, from
every oriented code whose translation is `C` up to a renumbering of the crossings. -/
theorem isSeifertAlgorithmSurface_seifertCarrier {M : Canon.Link} (F : ProjectionFrame C M)
    (hconn : C.toUnorientedDiagram.IsConnected) (hC : (D.toLinkDiagram o).IsIso C) :
    IsSeifertAlgorithmSurface D o (Knot.Link.ofPeriodOne F.bottomLink (Equiv.refl _))
      F.seifertCarrier := by
  obtain ⟨n, L, rfl⟩ : ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
      L.toPeriodOne = M := ⟨_, _, Knot.Link.toPeriodOne_ofPeriodOne M⟩
  have hproj : C.IsProjectionOf L.toPeriodOne := ⟨F.isGeneric, F.strand, F.isVia⟩
  obtain ⟨P, hP, hD⟩ := PD.isProjectionOf_toLinkDiagram_iff.1 (hproj.of_isIso hC.symm)
  obtain ⟨L₀, -, hP₀, hone, hL₀⟩ := exists_bottomPlaneLink hP F
  obtain ⟨ν, hν⟩ : ∃ ν, Knot.IsSeifertMatrix.IsOrientedSurface L₀ F.seifertCarrier ν := by
    have key : ∀ M : Canon.Link, M = L₀.toPeriodOne → ∀ S : Canon.SeifertSurface M,
        ∃ ν, Knot.IsSeifertMatrix.IsOrientedSurface L₀ S.carrier ν := by
      rintro _ rfl S
      exact Knot.exists_isOrientedSurface_seifertSurface S
    exact key _ hone.symm (F.seifertSurface hconn)
  suffices h : IsSeifertAlgorithmSurface D o L₀ F.seifertCarrier by
    rw [← hone]
    exact (Knot.Link.ofPeriodOne_toPeriodOne L₀).symm ▸ h
  exact ⟨⟨ν, hν.2⟩, id, L₀, P, .refl _, fun _ _ => rfl, hP₀, hD,
    (image_id F.seifertCarrier).symm ▸ isDiscBandPosition_seifertCarrier hP F hC hL₀⟩

/-- **The surface of a framed projection is one of Seifert's algorithm**, for every oriented code
whose translation is the projected diagram up to a renumbering of the crossings. -/
theorem isSeifertAlgorithmSurface_seifertSurface {M : Canon.Link} (F : ProjectionFrame C M)
    (hconn : C.toUnorientedDiagram.IsConnected) (hC : (D.toLinkDiagram o).IsIso C) :
    IsSeifertAlgorithmSurface D o (Knot.Link.ofPeriodOne F.bottomLink (Equiv.refl _))
      (F.seifertSurface hconn).carrier :=
  isSeifertAlgorithmSurface_seifertCarrier F hconn hC

end Published3.Links.SeifertAlgorithm
