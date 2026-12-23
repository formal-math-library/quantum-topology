/-
The weight of a decomposition as an integral on the lines.
-/
import Canon.Lemmas.Jacobi.Ring.BaseSeries
import Canon.Lemmas.Jacobi.Ring.Pattern.LapCells
import Canon.Lemmas.Jacobi.Ring.SumCoordinates
import Canon.Lemmas.Jacobi.Ring.SumDecomposition

/-!
# The coordinates of a decomposition

Seen through a decomposition a configuration is a configuration of each piece and one of the
diagram of one line.  The decomposition gives a pattern, every piece a cluster at its first leg,
and laps, and its weight with the pieces on the lines of the laps of a thin ring is the integral of
the form of the pattern on the lines over the configurations that it allows.

## Main definitions

* `Jacobi.ThinRing.Decomposition.coordinates`
* `Jacobi.ThinRing.Decomposition.pattern`, `Jacobi.ThinRing.Decomposition.legColour`
* `Jacobi.ThinRing.Decomposition.lineSet`

## Main results

* `Jacobi.ThinRing.Decomposition.lineDensity_pattern`
* `Jacobi.ThinRing.Decomposition.weight_eq_setIntegral`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.ThinRing

open Strands TangleDiagram Diagram Invariance
open Convergence (Config configBasis)

namespace Decomposition

variable {n t s : ℕ} (δ : Decomposition n t s)

/-- The half-edges of the parts. -/
def halfEdgeIndex : LineHalfEdge δ.pieces ⊕ HalfEdge (Fin δ.verts) (Fin δ.legs) ≃
    HalfEdge (Fin t) (Fin s) :=
  (sumEquiv (pieceLine δ.pieces).V (Fin δ.verts) (pieceLine δ.pieces).L (Fin δ.legs)).trans
    (halfEdgeEquiv δ.vertexEquiv δ.legEquiv)

/-- The names of the vertices. -/
def vertexIndex : ((pieceLine δ.pieces).V ⊕ Fin δ.verts) ⊕ ((pieceLine δ.pieces).L ⊕ Fin δ.legs) →
    Fin t ⊕ Fin s :=
  Sum.map δ.vertexEquiv δ.legEquiv

/-- The coordinates of the pieces. -/
def piecesPart : Config t s →L[ℝ] (LineHalfEdge δ.pieces → ℝ) :=
  (ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
      (δ.halfEdgeIndex (Sum.inl a))).comp configVec.toContinuousLinearMap

/-- The configuration of the diagram of one line. -/
def linePart : Config t s →L[ℝ] Config δ.verts δ.legs :=
  configVec.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.pi fun a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
      (δ.halfEdgeIndex (Sum.inr a))).comp configVec.toContinuousLinearMap)

/-- The configurations as those of the parts. -/
def coordinates : Config t s ≃ᵐ
    ListPoint (fun P : Piece n => Strands.Coord P.t (P.s + 1)) δ.pieces × Config δ.verts δ.legs :=
  ((configVec.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) δ.halfEdgeIndex.symm)).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ)).trans
    (MeasurableEquiv.prodCongr (listSplit δ.pieces) configVec.symm.toHomeomorph.toMeasurableEquiv)

theorem coordinates_apply (z : Config t s) :
    δ.coordinates z = (listSplit δ.pieces (δ.piecesPart z), δ.linePart z) := by
  have key : ∀ b, MeasurableEquiv.piCongrLeft (fun _ => ℝ) δ.halfEdgeIndex.symm (configVec z) b =
      configVec z (δ.halfEdgeIndex b) := fun b => by
    conv_lhs => rw [← δ.halfEdgeIndex.symm_apply_apply b]
    exact Equiv.piCongrLeft_apply_apply (fun _ => ℝ) _ _ _
  exact congrArg₂ Prod.mk (congrArg (listSplit δ.pieces) (funext fun a => key _))
    (congrArg configVec.symm (funext fun a => key _))

/-- The coordinates keep the volume. -/
theorem measurePreserving_coordinates : MeasurePreserving δ.coordinates :=
  ((measurePreserving_configVec.trans
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) δ.halfEdgeIndex.symm)).trans
      (measurePreserving_sumPiEquivProdPi fun _ => volume)).trans
    ((measurePreserving_listSplit δ.pieces).prod
      (MeasurePreserving.symm (configVec (t := δ.verts) (s := δ.legs)).toHomeomorph.toMeasurableEquiv
        measurePreserving_configVec))

theorem piecesPart_configBasis (b : LineHalfEdge δ.pieces ⊕ HalfEdge (Fin δ.verts) (Fin δ.legs)) :
    δ.piecesPart (configBasis (δ.halfEdgeIndex b)) =
      Sum.elim (fun a => Pi.single a 1) (fun _ => 0) b := by
  funext k
  show configVec (configBasis (δ.halfEdgeIndex b)) (δ.halfEdgeIndex (Sum.inl k)) = _
  rw [configVec_configBasis]
  rcases b with b | b <;> simp [Pi.single_apply]

theorem linePart_configBasis (b : LineHalfEdge δ.pieces ⊕ HalfEdge (Fin δ.verts) (Fin δ.legs)) :
    δ.linePart (configBasis (δ.halfEdgeIndex b)) =
      Sum.elim (fun _ => 0) (fun a => configBasis a) b := by
  refine configVec.injective (funext fun k => ?_)
  rw [linePart, ContinuousLinearMap.comp_apply]
  refine (congrFun (configVec.apply_symm_apply _) k).trans ?_
  show configVec (configBasis (δ.halfEdgeIndex b)) (δ.halfEdgeIndex (Sum.inr k)) = _
  rw [configVec_configBasis]
  rcases b with b | b <;> simp [configVec_configBasis, Pi.single_apply]

theorem linePart_fst (z : Config t s) (l : Fin δ.legs) :
    (δ.linePart z).1 l = z.1 (δ.legEquiv (Sum.inr l)) := rfl

/-! ### The pattern -/

/-- The first leg of the part of a leg. -/
def rootLeg (l : Fin s) : Fin s :=
  δ.legEquiv (Sum.elim (fun x => Sum.inl (pieceRoot δ.pieces (Sum.inr x))) Sum.inr
    (δ.legEquiv.symm l))

/-- The strand of a leg. -/
def legColour (l : Fin s) : Fin n :=
  Sum.elim (pieceColour δ.pieces) δ.colour (δ.legEquiv.symm l)

/-- A piece is a cluster at its first leg, the other vertices are alone. -/
def pattern : Pattern t s n where
  anchor := Sum.elim
    (fun i => Sum.elim (fun v => Sum.inr (δ.legEquiv (Sum.inl (pieceRoot δ.pieces (Sum.inl v)))))
      (fun _ => Sum.inl i) (δ.vertexEquiv.symm i))
    fun l => Sum.inr (δ.rootLeg l)
  lap l := ⟨n + (δ.legColour l : ℕ) - (δ.legColour (δ.rootLeg l) : ℕ), by
    have := (δ.legColour l).isLt
    omega⟩

theorem anchor_pieces (v : (pieceLine δ.pieces).V ⊕ (pieceLine δ.pieces).L) :
    δ.pattern.anchor (δ.vertexIndex (Sum.map Sum.inl Sum.inl v)) =
      Sum.inr (δ.legEquiv (Sum.inl (pieceRoot δ.pieces v))) := by
  rcases v with v | l
  · show Sum.elim (fun v => (Sum.inr (δ.legEquiv (Sum.inl (pieceRoot δ.pieces (Sum.inl v)))) :
      Fin t ⊕ Fin s)) (fun _ => Sum.inl (δ.vertexEquiv (Sum.inl v)))
        (δ.vertexEquiv.symm (δ.vertexEquiv (Sum.inl v))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · show Sum.inr (δ.legEquiv (Sum.elim (fun x => Sum.inl (pieceRoot δ.pieces (Sum.inr x))) Sum.inr
      (δ.legEquiv.symm (δ.legEquiv (Sum.inl l))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem anchor_rest (v : Fin δ.verts ⊕ Fin δ.legs) :
    δ.pattern.anchor (δ.vertexIndex (Sum.map Sum.inr Sum.inr v)) =
      δ.vertexIndex (Sum.map Sum.inr Sum.inr v) := by
  rcases v with v | l
  · show Sum.elim (fun v => (Sum.inr (δ.legEquiv (Sum.inl (pieceRoot δ.pieces (Sum.inl v)))) :
      Fin t ⊕ Fin s)) (fun _ => Sum.inl (δ.vertexEquiv (Sum.inr v)))
        (δ.vertexEquiv.symm (δ.vertexEquiv (Sum.inr v))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  · show Sum.inr (δ.legEquiv (Sum.elim (fun x => Sum.inl (pieceRoot δ.pieces (Sum.inr x))) Sum.inr
      (δ.legEquiv.symm (δ.legEquiv (Sum.inr l))))) = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem vertexIndex_injective : Function.Injective δ.vertexIndex :=
  δ.vertexEquiv.injective.sumMap δ.legEquiv.injective

theorem exists_vertexIndex_eq (w : Fin t ⊕ Fin s) :
    (∃ v, w = δ.vertexIndex (Sum.map Sum.inl Sum.inl v)) ∨
      ∃ v, w = δ.vertexIndex (Sum.map Sum.inr Sum.inr v) := by
  rcases w with i | l
  · obtain ⟨v | v, rfl⟩ := δ.vertexEquiv.surjective i
    exacts [Or.inl ⟨Sum.inl v, rfl⟩, Or.inr ⟨Sum.inl v, rfl⟩]
  · obtain ⟨v | v, rfl⟩ := δ.legEquiv.surjective l
    exacts [Or.inl ⟨Sum.inr v, rfl⟩, Or.inr ⟨Sum.inr v, rfl⟩]

theorem idem_pattern (v : Fin t ⊕ Fin s) :
    δ.pattern.anchor (δ.pattern.anchor v) = δ.pattern.anchor v := by
  obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := δ.exists_vertexIndex_eq v
  · rw [δ.anchor_pieces]
    refine (δ.anchor_pieces (Sum.inr (pieceRoot δ.pieces v))).trans ?_
    rw [(pieceIndex_pieceRoot δ.pieces v).2]
  · rw [δ.anchor_rest, δ.anchor_rest]

theorem lap_self_pattern (l : Fin s) (h : δ.pattern.anchor (Sum.inr l) = Sum.inr l) :
    δ.pattern.winding l = 0 := by
  have e : δ.rootLeg l = l := Sum.inr_injective h
  simp [Pattern.winding, pattern, e]

end Decomposition

namespace Decomposition

variable {R : RingData} {t s : ℕ} (δ : Decomposition R.laps t s)

/-- The laps of a decomposition fit its pattern. -/
theorem fits_pattern : δ.pattern.Fits δ.legColour := fun l a hla => by
  obtain rfl : δ.rootLeg l = a := Sum.inr_injective hla
  have := (δ.legColour (δ.rootLeg l)).isLt
  simp only [Pattern.winding, pattern]
  omega

/-- The vertices of pieces are not lone. -/
theorem not_isLone_pieces (v : (pieceLine δ.pieces).V ⊕ (pieceLine δ.pieces).L) :
    ¬δ.pattern.IsLone (δ.vertexIndex (Sum.map Sum.inl Sum.inl v)) := fun h => by
  obtain ⟨w, hne, hw⟩ := exists_ne_pieceIndex_eq δ.pieces v
  refine hne (Sum.inl_injective.sumMap Sum.inl_injective (δ.vertexIndex_injective (h _ ?_)))
  rw [δ.anchor_pieces, δ.anchor_pieces, (pieceRoot_eq_iff δ.pieces).2 hw]

/-- The vertices of the diagram of one line are lone. -/
theorem isLone_rest (v : Fin δ.verts ⊕ Fin δ.legs) :
    δ.pattern.IsLone (δ.vertexIndex (Sum.map Sum.inr Sum.inr v)) := fun w hw => by
  rw [δ.anchor_rest] at hw
  obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := δ.exists_vertexIndex_eq w
  · rw [δ.anchor_pieces] at hw
    rcases v with v | v
    · exact absurd hw Sum.inr_ne_inl
    · exact absurd (δ.legEquiv.injective (Sum.inr_injective hw)) Sum.inl_ne_inr
  · rwa [δ.anchor_rest] at hw

/-- The parameter of a leg of a piece is that of its first leg. -/
theorem anchorParam_pieces (z : Config t s) (l : (pieceLine δ.pieces).L) :
    δ.pattern.anchorParam z (δ.legEquiv (Sum.inl l)) =
      δ.piecesPart z (Sum.inr (pieceRoot δ.pieces (Sum.inr l))) :=
  (congrArg (Sum.elim (fun _ => 0) z.1) (δ.anchor_pieces (Sum.inr l))).trans rfl

/-- The offset of a leg of a piece is its height. -/
theorem offset_pieces (z : Config t s) (l : (pieceLine δ.pieces).L) :
    δ.pattern.offset z (δ.legEquiv (Sum.inl l)) = listHeight δ.pieces (δ.piecesPart z) l := by
  have h : δ.pattern.IsAnchor (Sum.inr (δ.legEquiv (Sum.inl l))) ↔
      l = pieceRoot δ.pieces (Sum.inr l) :=
    ⟨fun h => (Sum.inl_injective (δ.legEquiv.injective (Sum.inr_injective
      ((δ.anchor_pieces (Sum.inr l)).symm.trans h)))).symm,
      fun h => (δ.anchor_pieces (Sum.inr l)).trans (by rw [← h])⟩
  unfold Pattern.offset listHeight
  simp only [h]
  rfl

/-- The strand of a leg of a piece. -/
theorem legColour_pieces (l : (pieceLine δ.pieces).L) :
    δ.legColour (δ.legEquiv (Sum.inl l)) = pieceColour δ.pieces l :=
  (congrArg (Sum.elim (pieceColour δ.pieces) δ.colour)
    (δ.legEquiv.symm_apply_apply (Sum.inl l))).trans rfl

/-- The points of the vertices of the pieces. -/
theorem linePoint_pieces (z : Config t s)
    (v : (pieceLine δ.pieces).V ⊕ (pieceLine δ.pieces).L) :
    δ.pattern.linePoint δ.legColour z (δ.vertexIndex (Sum.map Sum.inl Sum.inl v)) =
      listMovingPoint (deriv R.base) (lapLine R) δ.pieces (δ.piecesPart z) v := by
  rw [Pattern.linePoint, if_neg (δ.not_isLone_pieces v)]
  rcases v with v | l
  · ext i
    rfl
  · show lapLine R (δ.legColour (δ.legEquiv (Sum.inl l)))
        (δ.pattern.anchorParam z (δ.legEquiv (Sum.inl l))) +
      δ.pattern.offset z (δ.legEquiv (Sum.inl l)) •
        deriv R.base (δ.pattern.anchorParam z (δ.legEquiv (Sum.inl l))) = _
    rw [δ.anchorParam_pieces, δ.legColour_pieces, δ.offset_pieces]
    rfl

/-- The points of the vertices of the diagram of one line. -/
theorem linePoint_rest (z : Config t s) (v : Fin δ.verts ⊕ Fin δ.legs) :
    δ.pattern.linePoint δ.legColour z (δ.vertexIndex (Sum.map Sum.inr Sum.inr v)) =
      Diagram.knotPosition R.base (δ.linePart z) v := by
  rw [Pattern.linePoint, if_pos (δ.isLone_rest v)]
  rcases v with v | l
  · ext i
    rfl
  · rfl

theorem differentiable_lines :
    Differentiable ℝ (deriv R.base) ∧ ∀ i, Differentiable ℝ (lapLine R i) :=
  ⟨(contDiff_infty_iff_deriv.1 R.base_smooth).2.differentiable (by simp),
    fun i => (contDiff_lapLine R i).differentiable (by simp)⟩

/-- **The form on the lines is the product of the forms of the parts.** -/
theorem lineDensity_pattern {D : Diagram (Fin t) (Fin s)} (h : δ.assembled = D) (z : Config t s) :
    δ.pattern.lineDensity δ.legColour D z =
      (∏ i, movingDensity (deriv R.base) (lapLine R) (δ.pieces.get i).col 0 (δ.pieces.get i).graph
        ((δ.coordinates z).1 i)) *
      δ.rest.knotConfigurationDensity δ.rest.edgeTails R.base (δ.coordinates z).2 := by
  obtain ⟨hT, hA⟩ := differentiable_lines (R := R)
  set p := δ.pattern.linePoint δ.legColour
  have hp : ∀ w, HasFDerivAt (fun y => p y w)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Space) w).comp (fderiv ℝ p z)) z := fun w =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Space) w).hasFDerivAt.comp z
      (Pattern.differentiable_linePoint z).hasFDerivAt
  have hd1 : ∀ x v, fderiv ℝ p z x (δ.vertexIndex (Sum.map Sum.inl Sum.inl v)) =
      fderiv ℝ (listMovingPoint (deriv R.base) (lapLine R) δ.pieces) (δ.piecesPart z)
        (δ.piecesPart x) v := fun x v => by
    have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Space) v).hasFDerivAt.comp
      (δ.piecesPart z) (differentiable_listMovingPoint hT hA δ.pieces (δ.piecesPart z)).hasFDerivAt
        ).comp z δ.piecesPart.hasFDerivAt
    exact DFunLike.congr_fun ((hp _).unique (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => δ.linePoint_pieces y v))) x
  have hd2 : ∀ x v, fderiv ℝ p z x (δ.vertexIndex (Sum.map Sum.inr Sum.inr v)) =
      Convergence.velocity R.base (δ.linePart z) v (δ.linePart x) := fun x v => by
    have h1 := (Convergence.hasFDerivAt_knotPosition R.base_smooth (δ.linePart z) v).comp z
      δ.linePart.hasFDerivAt
    exact DFunLike.congr_fun ((hp _).unique (h1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => δ.linePoint_rest y v))) x
  set Φ := sumEquiv (pieceLine δ.pieces).V (Fin δ.verts) (pieceLine δ.pieces).L (Fin δ.legs)
  set G := (pieceLine δ.pieces).graph.sum δ.rest
  set T := ((listTails δ.pieces).disjSum δ.rest.edgeTails).map Φ.toEmbedding
  set e := halfEdgeEquiv δ.vertexEquiv δ.legEquiv
  have hTmap : ∀ {G' : Diagram ((pieceLine δ.pieces).V ⊕ Fin δ.verts)
      ((pieceLine δ.pieces).L ⊕ Fin δ.legs)} {T'}, G'.IsEdgeDirection T' →
      (G'.map e).IsEdgeDirection (T'.map e.toEmbedding) := fun hT' a => by
    obtain ⟨a, rfl⟩ := e.surjective a
    simpa [Diagram.map_pair_apply] using hT' a
  have hTdir : G.IsEdgeDirection T := isEdgeDirection_sum (isEdgeDirection_listTails δ.pieces)
    (isEdgeDirection_edgeTails δ.rest)
  have hD : D = G.map e := h.symm
  rw [Pattern.lineDensity, δ.coordinates_apply, hD,
    directionFormValue_tails _ (isEdgeDirection_edgeTails _) (hTmap hTdir),
    ← edgeForm_eq_directionFormValue,
    edgeForm_map (φ := δ.vertexIndex) (vertexOf_halfEdgeEquiv δ.vertexEquiv δ.legEquiv)]
  refine (edgeForm_sum (isEdgeDirection_listTails δ.pieces) _ _ fun k v => ?_).trans
    (congrArg₂ (· * ·) ?_ ?_)
  · exact (hd1 _ v).trans (by
      rw [show δ.piecesPart (configBasis (e (Φ (Sum.inr k)))) = 0 from
        δ.piecesPart_configBasis (Sum.inr k), map_zero]
      rfl)
  · refine (congrArg₂ (edgeForm (pieceLine δ.pieces).graph (listTails δ.pieces))
      (funext (δ.linePoint_pieces z)) (funext fun k => funext fun v => ?_)).trans
      (edgeForm_pieceLine hT hA δ.pieces (δ.piecesPart z))
    exact (hd1 _ v).trans (by
      rw [show δ.piecesPart (configBasis (e (Φ (Sum.inl k)))) = Pi.single k 1 from
        δ.piecesPart_configBasis (Sum.inl k)])
  · rw [edgeForm_eq_directionFormValue, Diagram.knotConfigurationDensity]
    refine congrArg₂ (δ.rest.directionFormValue δ.rest.edgeTails)
      (funext (δ.linePoint_rest z)) (funext fun k => funext fun v => ?_)
    exact (hd2 _ v).trans (by
      rw [show δ.linePart (configBasis (e (Φ (Sum.inr k)))) = configBasis k from
        δ.linePart_configBasis (Sum.inr k), Convergence.velocity_configBasis])

/-- The configurations that a decomposition allows. -/
def lineSet : Set (Config t s) :=
  {z | ((δ.coordinates z).1 ∈ orderedSet (fun P => movingPieceParameter P) δ.pieces 0 (2 * Real.pi) ∧
    ∀ i, (δ.coordinates z).1 i ∈ movingDomain (δ.pieces.get i).col 0 (Ioo 0 (2 * Real.pi))) ∧
    ((δ.coordinates z).2 ∈ δ.rest.knotConfigurationDomain R.base ∧
      (δ.coordinates z).2 ∈ increasingSet δ.verts δ.legs) ∧
    δ.coordinates z ∈ placedSet (fun P => movingPieceParameter P) δ.pieces
      (δ.rest.toTangleDiagram δ.linked) (fun y => y.1) (List.finRange R.laps) δ.colour δ.legEquiv}

/-- **The weight is the integral of the form on the lines.** -/
theorem weight_eq_setIntegral {D : Diagram (Fin t) (Fin s)} (h : δ.assembled = D) :
    δ.weight (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi))) (fun P => movingPieceParameter P) 0 (2 * Real.pi)
        (fun _ _ y => y.1) (baseDensity R.base) increasingSet (List.finRange R.laps) =
      ∫ z in δ.lineSet, δ.pattern.lineDensity δ.legColour D z := by
  classical
  set I := {x : ListPoint (fun P : Piece R.laps => Strands.Coord P.t (P.s + 1)) δ.pieces |
    ∀ i, x i ∈ movingDomain (δ.pieces.get i).col 0 (Ioo 0 (2 * Real.pi))}
  set U := δ.rest.knotConfigurationDomain R.base
  set φ := fun w : ListPoint (fun P : Piece R.laps => Strands.Coord P.t (P.s + 1)) δ.pieces ×
      Config δ.verts δ.legs => (∏ i, movingDensity (deriv R.base) (lapLine R) (δ.pieces.get i).col 0
      (δ.pieces.get i).graph (w.1 i)) * δ.rest.knotConfigurationDensity δ.rest.edgeTails R.base w.2
  have hI : MeasurableSet I := by
    simp only [I, ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      measurable_pi_apply i (measurableSet_movingDomain _ _ measurableSet_Ioo)
  have hU : MeasurableSet U :=
    Universality.measurableSet_domain δ.rest R.base_smooth.continuous
  have hind : (fun w : ListPoint (fun P : Piece R.laps => Strands.Coord P.t (P.s + 1)) δ.pieces ×
      Config δ.verts δ.legs => (∏ i, movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi)) (δ.pieces.get i) (w.1 i)) *
        baseDensity R.base _ _ δ.rest w.2) = (I ×ˢ U).indicator φ := funext fun w => by
    by_cases hw : w ∈ I ×ˢ U
    · rw [indicator_of_mem hw, baseDensity, indicator_of_mem hw.2]
      exact congrArg (· * _) (Finset.prod_congr rfl fun i _ => indicator_of_mem (hw.1 i) _)
    · rw [indicator_of_notMem hw]
      simp only [mem_prod, not_and_or, I, mem_ofPred_eq, not_forall] at hw
      rcases hw with ⟨i, hi⟩ | hw
      · exact mul_eq_zero_of_left
          (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)) _
      · exact mul_eq_zero_of_right _ (indicator_of_notMem hw _)
  unfold weight placedWeight
  rw [hind, setIntegral_indicator (hI.prod hU)]
  rw [← δ.measurePreserving_coordinates.setIntegral_preimage_emb δ.coordinates.measurableEmbedding]
  refine congrArg₂ (fun (S : Set (Config t s)) f => ∫ z in S, f z) ?_
    (funext fun z => (δ.lineDensity_pattern h z).symm)
  ext z
  simp only [lineSet, I, U, mem_preimage, mem_inter_iff, mem_prod, mem_ofPred_eq]
  tauto

end Decomposition

end Jacobi.ThinRing

end
