/-
Closed isotopies of the plane with the marks of their frames.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Isotopy
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Proofs.Isotopy
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.Moved
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Marks.OtherFrame

/-!
# The marks of closed isotopies of the plane

An isotopy of the plane between two frames of a movie of tangles, closed by the mirror image of one
frame, moves the marks of the closed frames with the plane, and so it makes their matching.

## Main results

* `FurtherTheorems.TangleCobordism.exists_markedIsotopy`: isotopies of the plane.
* `FurtherTheorems.TangleCobordism.exists_markedRest`: the marks of a frame while the tangle rests.
-/

open Set Diagram KhovanovRozansky FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {K' : Knot.Frame Y}
  {E : Knot.LinkCobordism K.link K'.link} {ι ι' : Type*} [Finite ι] [Finite ι']
  {M : PlacedMarks (framePlacement K) ι} {M' : PlacedMarks (framePlacement K') ι'}
  {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}
  {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

/-- The matching of marks that are moved with the plane is made by an isotopy of the plane. -/
theorem IsMovedBy.exists_isMadeBy (h : IsMovedBy K K' E H)
    (hl : ∀ l, 0 < M.linkMarking.loopMarks l) (hl' : ∀ l, 0 < M'.linkMarking.loopMarks l)
    (hτ : ∀ x x', x' ∈ τ x ↔ planePoint K' (M'.mark (M'.linkIndex x')) =
      H (planePoint K (M.mark (M.linkIndex x))))
    (h₁ : ∀ x, ∃ x', x' ∈ τ x) (h₂ : ∀ x', ∃ x, x' ∈ τ x) :
    ∃ s : Knot.MovieStep X Y, s.kind = .isotopy ∧ s.IsRealizedBy K K' E ∧
      (ofMarks τ).IsMadeBy s := by
  obtain ⟨Φ, e, ψ, hp, hE, hD, hH⟩ := h
  have hsl : ∀ t i, IsCircleReparam (slide (ψ i) t) := fun t i =>
    isCircleReparam_slide (hp.isCircleReparam i) t
  choose i m hm using fun x => exists_circlePoint_eq (M.mark (M.linkIndex x))
  have hpt : ∀ x, planePoint K (M.mark (M.linkIndex x)) = K.diagram (i x) (m x) := fun x => by
    rw [← hm, planePoint_circlePoint]
  have hdart : ∀ x, circlePoint (i x) (m x) ∉ range (dartPoint K) := fun x ⟨d, hd⟩ =>
    M.ne_dart _ d ((hm x).symm.trans hd.symm)
  refine ⟨hp.step, rfl, hp.isIsotopyStep hE hD, isMadeBy_of_isTrace (hp.isTrace hE)
    (fun t ht => hp.exists_isProjectionOf_family (hD t ht)) hp.tracksFamily rfl hl hl' (i := i)
    (w := fun x t => Function.invFun (slide (ψ (i x)) t) (m x))
    ⟨fun x => (continuous_invFun_slide (hp.isCircleReparam _) _).continuousOn, fun x => ?_,
      fun x x' => ?_, fun t ht x j θ h3 => ?_, fun t ht x y h3 => ?_⟩ h₁ h₂⟩
  · have h3 := (hsl 0 (i x)).apply_invFun (m x)
    rw [slide_zero] at h3
    rw [h3, hm]
  · have h3 := (hsl 1 (i x)).apply_invFun (m x)
    rw [slide_one] at h3
    have h4 : planePoint K' (circlePoint (e (i x)) (Function.invFun (slide (ψ (i x)) 1) (m x))) =
        H (planePoint K (M.mark (M.linkIndex x))) := by
      rw [planePoint_circlePoint, hp.diagram_eq, h3, hH, hpt]
    rw [hτ, ← h4]
    exact ⟨fun h5 => (eq_of_planePoint_eq K' (fun ⟨d, hd⟩ => M'.ne_dart _ d hd.symm) h5).symm,
      fun h5 => h5 ▸ rfl⟩
  · rw [hp.family_apply, hp.family_apply, (hsl t _).apply_invFun, hp.vertProj_eq_iff t ht,
      ← planePoint_circlePoint, ← planePoint_circlePoint] at h3
    have h4 := circlePoint_eq_iff.1 (eq_of_planePoint_eq K (hdart x) h3)
    rw [← (hsl t (i x)).apply_invFun (m x)] at h4
    exact (sameParam_reparam_iff (hsl t)).1 h4
  · have h4 := (sameParam_reparam_iff (hsl t)).2 (circlePoint_eq_iff.1 h3)
    rw [(hsl t _).apply_invFun, (hsl t _).apply_invFun, ← circlePoint_eq_iff, hm, hm] at h4
    exact M.linkIndex.injective (M.injective h4)

variable {a b k l : ℕ} {ε : Fin a ⊕ Fin b → Bool} {F G G' : Frame ε} {T₁ : TangleB k l}
  {S : TangleCobordism F.tangle T₁} {u v : Fin G.numArcs ≃ Fin F.numArcs}
  {u' v' : Fin G'.numArcs ≃ Fin F.numArcs} {he : EndsAgree F.tangle G.tangle u v}
  {he' : EndsAgree F.tangle G'.tangle u' v'} {r t : ℝ}
  {R : G.diagram.Mark → G'.diagram.Mark → Prop}
  {E : Knot.LinkCobordism (closedFrame he).link (closedFrame he').link}
  {M : PlacedMarks (framePlacement (closedFrame he)) ι}
  {M' : PlacedMarks (framePlacement (closedFrame he')) ι'}
  {c : ClosureDatum F.diagram G.diagram M.linkMarking}

/-- **The closed isotopy of the plane**, with marks. -/
theorem exists_markedIsotopy {c' : ClosureDatum F.diagram G'.diagram M'.linkMarking}
    (hM : IsClosedMarks M c) (hM' : IsClosedMarks M' c')
    (hE : IsClosedPart F.tangle S.carrier r t E) (hrt : r < t)
    (hr : ∀ᶠ τ in nhds r, S.HasLevel G.tangle τ) (ht : ∀ᶠ τ in nhds t, S.HasLevel G'.tangle τ)
    (h : IsPlaneIsotopy S.carrier G G' r t R) :
    ∃ (hR : IsMarkMatching R) (s : Knot.MovieStep _ _), s.kind = .isotopy ∧
      s.IsRealizedBy (closedFrame he) (closedFrame he') E ∧
      (ofMarks (c.matchMarks c' hR)).IsMadeBy s := by
  obtain ⟨g, hfix, hR, hg⟩ := exists_isMovedBy (h₀ := hasRays F.isPlaced.1) (hab := he)
    (hab' := he') (hF := hasRays G.isPlaced.1) (hG := hasRays G'.isPlaced.1) hrt hr ht h hE
    (RunsLike.refl _) (RunsLike.refl _)
  obtain ⟨-, -, -, -, -, -, -, -, h1, h2⟩ := h
  obtain ⟨hw, hh, -⟩ := hr.self_of_nhds
  rw [show G.rectangle = F.rectangle by rw [Frame.rectangle, hw, hh]; rfl] at hfix
  have hR' := isMarkMatching_of_moved hM hM' hfix hR g.injective
  exact ⟨hR', hg.exists_isMadeBy hM.loopMarks_pos hM'.loopMarks_pos
    (fun x x' => mem_matchMarks_iff_of_moved hM hM' hfix hR hR' h1)
    (exists_mem_matchMarks hR' h1) (exists_mem_matchMarks' hR' h2)⟩

/-- Every mark is matched with itself. -/
theorem isMarkMatching_eq (D : MarkedCode ε) : IsMarkMatching (Eq : D.Mark → D.Mark → Prop) :=
  ⟨fun _ _ _ h h' => h.symm.trans h', fun _ _ _ h h' => h.trans h'.symm, fun _ => rfl⟩

/-- **Where a closed tangle rests**, with the marks of one frame on both projections. -/
theorem exists_markedRest {K : Knot.Frame X} {K' : Knot.Frame Y}
    {E : Knot.LinkCobordism K.link K'.link} {M : PlacedMarks (framePlacement K) ι}
    {M' : PlacedMarks (framePlacement K') ι'} {c : ClosureDatum F.diagram G.diagram M.linkMarking}
    {c' : ClosureDatum F.diagram G.diagram M'.linkMarking} (hM : IsClosedMarks M c)
    (hM' : IsClosedMarks M' c') (h : IsMovedBy K K' E id) :
    ∃ s : Knot.MovieStep X Y, s.kind = .isotopy ∧ s.IsRealizedBy K K' E ∧
      (ofMarks (c.matchMarks c' (isMarkMatching_eq _))).IsMadeBy s := by
  refine h.exists_isMadeBy hM.loopMarks_pos hM'.loopMarks_pos (fun x x' => ?_)
    (exists_mem_matchMarks _ fun y => ⟨y, rfl⟩) (exists_mem_matchMarks' _ fun y => ⟨y, rfl⟩)
  have h1 := mem_matchMarks_iff_of_moved hM hM' (R := Eq) (g := id) (fun _ _ => rfl)
    (fun y y' => ⟨fun h1 => h1 ▸ rfl, fun h1 => (hM.proj_place_injective h1).symm⟩)
    (isMarkMatching_eq _) (fun y => ⟨y, rfl⟩) (x := x) (x' := x')
  rw [h1, id, ContinuousLinearEquiv.apply_symm_apply, id]

end FurtherTheorems.TangleCobordism
