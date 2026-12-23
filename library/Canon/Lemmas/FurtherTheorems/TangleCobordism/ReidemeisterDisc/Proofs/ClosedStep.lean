import Canon.BarNatan.MovieMap.Proofs.Consequences
import Canon.Bridge.Proofs.KhovanovRozansky.DrawnStep
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Assembly.Proofs.ClosedStep
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Proofs.Reidemeister
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ReidemeisterDisc.Proofs.Class
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ReidemeisterDisc.Proofs.InnerMarks
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ReidemeisterDisc.Slide

/-!
# A Reidemeister step and the matching of the marks outside its disc

The marks of two links outside the disc of a Reidemeister step are matched by their places.  Seen
through the relabellings of a dressed move, this matching is made by the move; so the maps assigned
to it have the class of the cobordism of the step.

## Main results

* `FurtherTheorems.TangleCobordism.IsReidemeisterStepIn.isClosedStep`.
-/

noncomputable section

open CategoryTheory KhovanovRozansky Diagram Set
open Canon.Bridge.KhovanovRozansky
open Canon.LinkHomology (DressedStep)
open Canon.LinkHomology.KhovanovRozansky (DiagramMatching)

namespace FurtherTheorems.TangleCobordism

variable {X Y : Σ P : Diagram.PD, P.Orientation} {K : Knot.Frame X} {K' : Knot.Frame Y}
  {E : Knot.LinkCobordism K.link K'.link} {s : Knot.MovieStep X Y}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {ι ι' : Type*} [Finite ι] [Finite ι']
  {M : PlacedMarks (framePlacement K) ι} {M' : PlacedMarks (framePlacement K') ι'}
  {τ : M.linkMarking.MarkVar ≃. M'.linkMarking.MarkVar}

/-- The matching of the marks outside the disc of a Reidemeister step, seen through the inverse
relabellings of a dressed move with the class of the cobordism, is made by this move. -/
theorem IsReidemeisterStepIn.exists_isMadeBy_dress (hs : IsReidemeisterStepIn K K' E s c r)
    (hk : s.kind = .reidemeister)
    (h : MarksAgreeOff M M' τ (Metric.closedBall c r) (Metric.ball c r))
    (hm : ∀ l, 0 < M.linkMarking.loopMarks l) (hm' : ∀ l, 0 < M'.linkMarking.loopMarks l) :
    ∃ μ : DressedStep (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2),
      μ.step.codeKind = s.kind ∧
      (∀ {n : ℕ} (hn : 0 < n) ρ₀ χ ρ₁,
        Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.pre) ρ₀ →
        Canon.LinkHomology.KhovanovRozansky.IsStepMap n μ.step χ →
        Canon.LinkHomology.KhovanovRozansky.IsStepMap n (.relabel μ.post) ρ₁ →
        frameClass hn K K' E = ρ₀.toProjHom ≫ χ.toProjHom ≫ ρ₁.toProjHom) ∧
      ∀ {m : LinkMarking X} {m' : LinkMarking Y} {h₁ h₂ σ t α h₃ h₄ h₅},
        ofMarks τ = discMatching m m' σ t α →
        (DiagramMatching.dress μ.pre.inverse μ.post.inverse
          (⟨toLinkMarking X.2 m, toLinkMarking Y.2 m', h₁, h₂, σ, t, α, h₃, h₄, h₅⟩ :
            DiagramMatching (X.1.toLinkDiagram X.2) (Y.1.toLinkDiagram Y.2))).IsMadeBy μ.step := by
  have hM := hs.markedLinksAgreeOff h
  have hL := hs.isMadeBy hk h hm hm'
  obtain ⟨Φ, e, D, t₀, htr, hD, -, -, -, hfix, hmove, htracks⟩ := hs
  obtain ⟨μ, V, V', r', T, hV, hV', hw, hμ, hrr, hcurve, hT, hdrawn⟩ :=
    htr.exists_dressedStep hk hD hfix hmove htracks
  refine ⟨μ, hμ.1, fun hn ρ₀ χ ρ₁ hρ₀ hχ hρ₁ =>
    Canon.LinkHomology.KhovanovRozansky.cobordismClass_eq_of_matched_sweptOut hn
      (Knot.LinkCobordism.isIsotopicRelBoundary_toSlab (.refl E)) hV hV' hw hχ hρ₀ hρ₁,
    fun {m m' h₁ h₂ σ t α h₃ h₄ h₅} ht => ?_⟩
  have hB : ∀ z ∈ Metric.ball c r, coordPairL z ∈ Canon.openRoundDisc (coordPairL c) r' :=
    fun z hz => hrr ((Canon.CurveFamily.mem_roundDisc_iff
      (dist_nonneg.trans (Metric.mem_ball.1 hz).le)).2 (Metric.ball_subset_closedBall hz))
  have hin : ∀ w, (ofMarks τ).marks w = none →
      IsAloneOver K (ofMarks τ).marking (Metric.ball c r) w :=
    fun w hw => hM.isAloneOver h.notMem hw
  have hin' : ∀ w, (ofMarks τ).marks.symm w = none →
      IsAloneOver K' (ofMarks τ).marking' (Metric.ball c r) w :=
    fun w hw => hM.symm.isAloneOver h.notMem' hw
  have hslide : ∀ d d', (ofMarks τ).marks ((ofMarks τ).marking.markAt (X.1.opp d)) = none →
      (coordPairL (K.dartPoint (X.1.edge (X.1.opp d))), coordPairL (K'.dartPoint d')) ∈ T →
      Y.2.out d' = X.2.out (X.1.edge (X.1.opp d)) →
      Y.1.isOver d' = X.1.isOver (X.1.edge (X.1.opp d)) →
      (ofMarks τ).marking'.markAt d' ∈ (ofMarks τ).marks ((ofMarks τ).marking.markAt d) := by
    intro d d' hn hd ho hover
    rcases hT with rfl | ⟨i, j, k, a, b, a', b', a'', b'', x, y, z, x', y', z', hS, rfl⟩
    · exact hd.elim
    · refine hM.markAt_mem_of_slidesTriangle h.notMem h.notMem' hD htr.2.2.1 hS hn ?_ ho hover
      simpa only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq,
        coordPairL_injective.eq_iff] using hd
  rw [ht] at hL hin hin' hslide
  refine isMadeBy_dress_inverse_of_isDrawnOver hV hV' hμ hk hdrawn e hcurve hL rfl
    (exists_edgeInside_of_marks_eq_none hV hB hin)
    (exists_edgeInside_of_marks_symm_eq_none hV' hB hin') fun x y hw hxy hp hy u l hu hl => ?_
  obtain rfl := MvPolynomial.X_injective ((markAt_slotDart m x).symm.trans hu)
  obtain rfl := MvPolynomial.X_injective ((markAt_slotDart m' y).symm.trans hl)
  have he := (X.1.slotDart_toLinkDiagram_edge X.2 ((X.1.toLinkDiagram X.2).opposite x)).trans
    (congrArg X.1.edge (X.1.slotDart_opposite X.2 x))
  refine mem_markMatching.1 (hslide (X.1.slotDart X.2 x) (Y.1.slotDart Y.2 y) ?_ ?_ ?_ ?_)
  · exact markMatching_eq_none.2 (hw _ ((markAt_slotDart m _).trans
      (congrArg (fun d => MvPolynomial.X ((internalMarkEquiv X.2 m).symm (m.markAt d)))
        (X.1.slotDart_opposite X.2 x))))
  · rw [← he, ← K.crossingPoint_toDrawing, ← K'.crossingPoint_toDrawing]
    exact hxy
  · refine (Y.1.out_slotDart Y.2 y).trans (Eq.trans ?_ ((congrArg X.2.out he).symm.trans
      (X.1.out_slotDart X.2 _)).symm)
    exact congrArg₂ (fun (b : Bool) (k : Fin 4) => ![false, b, true, !b] k) hp hy
  · refine (Y.1.isOver_slotDart Y.2 y).trans (Eq.trans ?_ ((congrArg X.1.isOver he).symm.trans
      (X.1.isOver_slotDart X.2 _)).symm)
    exact congrArg (fun k : Fin 4 => decide (k = 1 ∨ k = 3)) hy

/-- The matching of the marks outside the disc of a Reidemeister step belongs to its cobordism. -/
theorem IsReidemeisterStepIn.isClosedStep {n : ℕ} (hn : 0 < n)
    (hs : IsReidemeisterStepIn K K' E s c r) (hk : s.kind = .reidemeister)
    (h : MarksAgreeOff M M' τ (Metric.closedBall c r) (Metric.ball c r))
    (hm : ∀ l, 0 < M.linkMarking.loopMarks l) (hm' : ∀ l, 0 < M'.linkMarking.loopMarks l) :
    IsClosedStep hn (ofMarks τ) .reidemeister E := by
  obtain ⟨μ, hμ, hf, hd⟩ := hs.exists_isMadeBy_dress hk h hm hm'
  have hL := hs.isMadeBy hk h hm hm'
  have hE : s.IsRealizedBy K K' E := by
    unfold Knot.MovieStep.IsRealizedBy
    rw [hk]
    exact isReidemeisterStep_iff.2 ⟨c, r, hs⟩
  exact ⟨⟨hL.1, hL.2.1, fun r r' h => ⟨(hL.2.2.1 r r' h).1, (hL.2.2.1 r r' h).2.1⟩, hL.2.2.2.1,
    hL.2.2.2.2.1⟩, hk ▸ hL.2.2.2.2.2.2.2,
    hk ▸ exists_isLocallyAssignedMap_of_isMadeBy_dress hn hL hμ (.inr hk) hd,
    fun _ hg => hasClass_of_isMadeBy_dress hn hL hμ (hf hn) hd (hk ▸ hg),
    hE.eulerCharacteristic_eq.trans (congrArg Knot.MoveKind.degree hk)⟩

end FurtherTheorems.TangleCobordism
