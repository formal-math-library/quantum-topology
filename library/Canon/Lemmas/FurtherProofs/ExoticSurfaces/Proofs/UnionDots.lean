/-
Dots on the parts of a union of records, acting on products of chains.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Beside
import Canon.Lemmas.BarNatan.Union.ProductNatural
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RecordChains

/-!
# Dots on products of chains

The labelled states of an integral chain of a record are, up to signs, its coefficients on the
enhanced states.  So a dot at a marked point moves the loop through the point into the set of an
enhanced state, and a dot on one factor of a product of chains, at a union of two records, is a dot
on the product.

## Main results

* `FurtherProofs.ExoticSurfaces.recordChains_eq_pointDot_iff`: dots on enhanced states.
* `FurtherProofs.ExoticSurfaces.recordChains_pairing_leftPoint`,
  `recordChains_pairing_rightPoint`: dots on the factors of a product.
* `FurtherProofs.ExoticSurfaces.pointComponent_leftPoint`, `pointComponent_rightPoint`: the
  components of the points.
-/

noncomputable section

open CategoryTheory BarNatan Lasagna
open BarNatan.OrientedTangleDiagram (layerStateEquiv stateBasis)
open Canon.LinkHomology (KhovanovLabel MarkedPoint markedCircle pointComponent pointDot)
open Canon.UnorientedVirtualTangleDiagram (closedCircleEquiv closedCircleEquiv_circleOf)
open TopologicalFour.BallSurfaces

namespace FurtherProofs.ExoticSurfaces

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}
  {X : DrawnRecord}

/-! ### Dots on enhanced states -/

variable (X) in
/-- The loop of a smoothing of a record through a marked point of its code. -/
def pointLoop (s : X.diagram.State)
    (p : MarkedPoint X.frame.drawnDiagram.diagram.toUnorientedDiagram) :
    (X.diagram.smoothing s).Loop :=
  (codeCircle X s).symm (markedCircle p (X.diagram.stateSet s))

variable {p : MarkedPoint X.frame.drawnDiagram.diagram.toUnorientedDiagram}

open scoped Classical in
/-- A dot at a point moves the label `1` of the loop through the point to `x`. -/
theorem pointDot_recordChains_apply (r : ℤ) (a : (X.diagram.chainsOver ℤ (so X.diagram)).X r)
    (s : X.diagram.LayerState r)
    (x : X.frame.drawnDiagram.diagram.Circle (X.diagram.stateSet s.1) → KhovanovLabel) :
    pointDot ℤ X.frame.drawnDiagram.diagram p (recordChains so X r a) ⟨X.diagram.stateSet s.1, x⟩ =
      (-1) ^ (X.diagram.stateSet s.1).card.choose 2 *
        if pointLoop X s.1 p ∈ (stateLabelling _).symm (x ∘ codeCircle X s.1) then
          (stateBasis ℤ (so X.diagram) r).repr a
            ⟨s, ((stateLabelling _).symm (x ∘ codeCircle X s.1)).erase (pointLoop X s.1 p)⟩
        else 0 := by
  have hmem : pointLoop X s.1 p ∈ (stateLabelling _).symm (x ∘ codeCircle X s.1) ↔
      x (markedCircle p (X.diagram.stateSet s.1)) = .x := by
    simp [stateLabelling, pointLoop]
  have herase : (stateLabelling _).symm (Function.update x
      (markedCircle p (X.diagram.stateSet s.1)) .one ∘ codeCircle X s.1) =
      ((stateLabelling _).symm (x ∘ codeCircle X s.1)).erase (pointLoop X s.1 p) := by
    ext l
    by_cases hl : l = pointLoop X s.1 p
    · subst hl
      simp [stateLabelling, pointLoop]
    · have hl' : codeCircle X s.1 l ≠ markedCircle p (X.diagram.stateSet s.1) := fun e =>
        hl ((codeCircle X s.1).eq_symm_apply.2 e)
      simp [stateLabelling, hl, hl']
  refine (Canon.LinkHomology.pointDot_apply ℤ _ p _ _ x).trans ?_
  rw [mul_ite, mul_zero]
  refine ite_congr (propext hmem.symm) (fun _ => ?_) fun _ => rfl
  rw [← herase]
  exact recordChains_apply r a s _

open scoped Classical in
/-- **Two integral chains differ by a dot at a point** exactly when the coefficients of the one are
those of the other with the loop through the point removed. -/
theorem recordChains_eq_pointDot_iff {r : ℤ} {a a' : (X.diagram.chainsOver ℤ (so X.diagram)).X r} :
    recordChains so X r a' =
        pointDot ℤ X.frame.drawnDiagram.diagram p (recordChains so X r a) ↔
      ∀ e : X.diagram.EnhancedLayer r, (stateBasis ℤ (so X.diagram) r).repr a' e =
        if pointLoop X e.1.1 p ∈ e.2 then
          (stateBasis ℤ (so X.diagram) r).repr a ⟨e.1, e.2.erase (pointLoop X e.1.1 p)⟩ else 0 := by
  constructor
  · rintro h ⟨s, S⟩
    have e := (recordChains_apply r a' s (stateLabelling _ S ∘ (codeCircle X s.1).symm)).symm.trans
      ((congrFun h _).trans (pointDot_recordChains_apply r a s _))
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Equiv.symm_apply_apply] at e
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) e
  · intro h
    funext g
    by_cases hg : g.homologicalDegree = r
    · obtain ⟨B, x⟩ := g
      obtain ⟨i, hi⟩ := (X.diagram.columnEquiv (so X.diagram) r).surjective ⟨B, hg⟩
      obtain rfl : X.diagram.stateSet (layerStateEquiv (so X.diagram) r i).1 = B :=
        congrArg Subtype.val hi
      exact (recordChains_apply r a' _ x).trans
        ((congrArg (_ * ·) (h _)).trans (pointDot_recordChains_apply r a _ x).symm)
    · refine (recordChains_mem r a' _ hg).trans (Eq.trans ?_
        (Canon.LinkHomology.pointDot_apply ℤ _ p _ g.state g.label).symm)
      split_ifs
      · exact Eq.symm (recordChains_mem r a _ (by exact hg))
      · rfl

/-- The loop through a slot runs through its dart. -/
theorem pointLoop_inl (s : X.diagram.State)
    (x : Fin X.frame.drawnDiagram.diagram.numCrossings × Fin 4) :
    pointLoop X s (.inl x) = X.diagram.seamLoop s (X.diagram.placeSeam (.inl x)) := by
  have hD := X.frame.toDrawing.isPlanar_ofLinkDiagram
  refine (codeCircle X s).symm_apply_eq.2
    ((closedCircleEquiv hD (X.diagram.stateSet s)).eq_symm_apply.2 ?_)
  refine (closedCircleEquiv_circleOf hD _ (.inl x)).trans ?_
  refine (congrArg (X.diagram.placeCircle X.frame.toDrawing.isPlanar_ofLinkDiagram s)
    (X.diagram.seamPlace_placeSeam (.inl x))).symm.trans ?_
  exact (X.diagram.loopCircle_seamLoop _ s _).symm

/-- A loop without crossings is a loop of every smoothing. -/
theorem pointLoop_inr (s : X.diagram.State) (l : Fin X.frame.drawnDiagram.diagram.numFreeCircles) :
    pointLoop X s (.inr l) = .inl l :=
  (codeCircle X s).symm_apply_eq.2
    ((closedCircleEquiv X.frame.toDrawing.isPlanar_ofLinkDiagram _).eq_symm_apply.2
      (closedCircleEquiv_circleOf X.frame.toDrawing.isPlanar_ofLinkDiagram _ (.inr l)))

/-! ### Points of a union -/

section CodeUnion

variable {A B C : Σ P : Diagram.PD, P.Orientation} (u : Knot.CodeUnion A B C)

/-- The slots of the first code keep their darts in a union. -/
theorem slotDart_inl (c : A.1.Crossing) (i : Fin 4) :
    C.1.slotDart C.2 (u.crossing (.inl c), i) = u.dart (.inl (A.1.slotDart A.2 (c, i))) := by
  refine Prod.ext rfl ?_
  simp [Diagram.PD.slotDart, Diagram.PD.underInPos, Diagram.PD.oddOver, u.isOver_inl, u.out_inl]

/-- The slots of the second code keep their darts in a union. -/
theorem slotDart_inr (c : B.1.Crossing) (i : Fin 4) :
    C.1.slotDart C.2 (u.crossing (.inr c), i) = u.dart (.inr (B.1.slotDart B.2 (c, i))) := by
  refine Prod.ext rfl ?_
  simp [Diagram.PD.slotDart, Diagram.PD.underInPos, Diagram.PD.oddOver, u.isOver_inr, u.out_inr]

end CodeUnion

variable {Y Z : DrawnRecord} {W : OrientedTangleDiagram []}

/-- A marked point of the first record, in a union. -/
def leftPoint (u : X.diagram.Union Y.diagram W) :
    MarkedPoint X.frame.drawnDiagram.diagram.toUnorientedDiagram →
      MarkedPoint (W.toCode.1.toLinkDiagram W.toCode.2).toUnorientedDiagram :=
  Sum.map (fun d => (u.crossing (.inl d.1), d.2)) fun l => u.loop (.inl l)

/-- A marked point of the second record, in a union. -/
def rightPoint (u : X.diagram.Union Y.diagram W) :
    MarkedPoint Y.frame.drawnDiagram.diagram.toUnorientedDiagram →
      MarkedPoint (W.toCode.1.toLinkDiagram W.toCode.2).toUnorientedDiagram :=
  Sum.map (fun d => (u.crossing (.inr d.1), d.2)) fun l => u.loop (.inr l)

section beside

variable (u : X.diagram.Union Y.diagram W) (h : X.IsLeftOf Y)

/-- A point of the first record lies on its component there. -/
theorem pointComponent_leftPoint (r) :
    pointComponent (X.beside Y u h).frame.drawnDiagram (leftPoint u r) =
      Fin.castAdd Y.frame.n (pointComponent X.frame.drawnDiagram r) := by
  rcases r with ⟨c, i⟩ | l
  · exact (congrArg (Knot.Frame.besideComp u.toCodeUnion X.frame Y.frame)
      (slotDart_inl u.toCodeUnion c _)).trans
        (Knot.Frame.besideComp_inl u.toCodeUnion X.frame Y.frame c _)
  · exact Knot.Frame.beside_loop_inl u.toCodeUnion X.frame Y.frame h.apart l

/-- A point of the second record lies on its component there. -/
theorem pointComponent_rightPoint (r) :
    pointComponent (X.beside Y u h).frame.drawnDiagram (rightPoint u r) =
      Fin.natAdd X.frame.n (pointComponent Y.frame.drawnDiagram r) := by
  rcases r with ⟨c, i⟩ | l
  · exact (congrArg (Knot.Frame.besideComp u.toCodeUnion X.frame Y.frame)
      (slotDart_inr u.toCodeUnion c _)).trans
        (Knot.Frame.besideComp_inr u.toCodeUnion X.frame Y.frame c _)
  · exact Knot.Frame.beside_loop_inr u.toCodeUnion X.frame Y.frame h.apart l

end beside

/-! ### Dots on products -/

variable {u : X.diagram.Union Y.diagram Z.diagram}

/-- The loop of a union through a point of the first record is the loop of that record. -/
theorem pointLoop_leftPoint (s : X.diagram.State) (t : Y.diagram.State) :
    pointLoop Z (u.state s t) (leftPoint u p) = u.loopEquiv s t (.inl (pointLoop X s p)) := by
  rcases p with ⟨c, i⟩ | l
  · refine (pointLoop_inl _ (u.crossing (.inl c), i)).trans
      (Eq.trans ?_ (congrArg (fun l => u.loopEquiv s t (.inl l)) (pointLoop_inl s (c, i)).symm))
    refine congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext ?_)
    have e : Z.diagram.placeSeam (.inl (u.crossing (.inl c), i)) = .inl (.inr
        ⟨u.crossing (.inl c), (X.diagram.toCode.1.slotDart X.diagram.toCode.2 (c, i)).2⟩) :=
      congrArg (fun d : Fin Z.diagram.numCrossings × ZMod 4 => (Sum.inl (Sum.inr ⟨d.1, d.2⟩) :
        ArcDiagram.SubstEnd (Fin Z.diagram.numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
          (fun _ i => i.elim0))) (slotDart_inl u.toCodeUnion c i)
    refine (congrArg (Quotient.mk _) e).trans ?_
    exact (u.splitting.mk_eq_curveEquiv_iff _ _ (Sum.inl (Sum.inl (Sum.inr ⟨c, _⟩)))
      (Sum.inl _)).2 (Sum.LiftRel.inl rfl)
  · exact (pointLoop_inr _ _).trans
      (congrArg (fun l => u.loopEquiv s t (.inl l)) (pointLoop_inr s l).symm)

theorem mem_loops_inl {s : X.diagram.State} {t : Y.diagram.State}
    {S : Finset (X.diagram.smoothing s).Loop} {T : Finset (Y.diagram.smoothing t).Loop}
    {l : (X.diagram.smoothing s).Loop} : u.loopEquiv s t (.inl l) ∈ u.loops S T ↔ l ∈ S :=
  (Finset.mem_map' _).trans Finset.inl_mem_disjSum

open scoped Classical in
theorem erase_loops_inl {s : X.diagram.State} {t : Y.diagram.State}
    {S : Finset (X.diagram.smoothing s).Loop} {T : Finset (Y.diagram.smoothing t).Loop}
    {l : (X.diagram.smoothing s).Loop} :
    (u.loops S T).erase (u.loopEquiv s t (.inl l)) = u.loops (S.erase l) T := by
  ext k
  obtain ⟨k | k, rfl⟩ := (u.loopEquiv s t).surjective k
  · simp [mem_loops_inl]
  · simp [OrientedTangleDiagram.Union.loops]

variable {q r n : ℤ} {hn : q + r = n}

/-- **A dot on the first factor** of a product of chains is a dot on the product. -/
theorem recordChains_pairing_leftPoint {a a' : (X.diagram.chainsOver ℤ (so X.diagram)).X q}
    (ha : recordChains so X q a' = pointDot ℤ _ p (recordChains so X q a))
    (b : (Y.diagram.chainsOver ℤ (so Y.diagram)).X r) :
    recordChains so Z n (u.pairing ℤ _ _ _ q r n hn a' b) =
      pointDot ℤ _ (leftPoint u p) (recordChains so Z n (u.pairing ℤ _ _ _ q r n hn a b)) := by
  classical
  rw [recordChains_eq_pointDot_iff] at ha
  refine recordChains_eq_pointDot_iff.2 fun e => ?_
  obtain ⟨⟨⟨⟨q', r'⟩, hn'⟩, ⟨s, S⟩, ⟨t, T⟩⟩, rfl⟩ := (u.bijective_pairIndex n).2 e
  have hl : pointLoop Z (u.state s.1 t.1) (leftPoint u p) ∈ u.loops S T ↔
      pointLoop X s.1 p ∈ S := by rw [pointLoop_leftPoint]; exact mem_loops_inl
  have he : (u.loops S T).erase (pointLoop Z (u.state s.1 t.1) (leftPoint u p)) =
      u.loops (S.erase (pointLoop X s.1 p)) T := by rw [pointLoop_leftPoint]; exact erase_loops_inl
  by_cases hq : q = q'
  · subst hq
    obtain rfl : r = r' := by simp only at hn'; omega
    refine (u.repr_pairing ℤ _ _ _ q r n hn a' b ⟨s, S⟩ ⟨t, T⟩).trans ?_
    rw [ha]
    by_cases hp : pointLoop X s.1 p ∈ S
    · refine Eq.trans ?_ (if_pos (hl.2 hp)).symm
      rw [if_pos hp]
      refine (u.repr_pairing ℤ _ _ (so Z.diagram) q r n hn a b ⟨s, S.erase _⟩
        ⟨t, T⟩).symm.trans ?_
      exact congrArg (fun V => (stateBasis ℤ _ n).repr (u.pairing ℤ _ _ _ q r n hn a b)
        ⟨(u.pairIndex q r n hn ⟨s, S⟩ ⟨t, T⟩).1, V⟩) he.symm
    · refine Eq.trans ?_ (if_neg (mt hl.1 hp)).symm
      rw [if_neg hp, zero_mul, mul_zero]
  · refine (u.repr_pairing_of_ne ℤ _ _ _ q r n hn q' r' hn' hq a' b ⟨s, S⟩ ⟨t, T⟩).trans
      (Eq.symm ((ite_congr rfl (fun _ => ?_) fun _ => rfl).trans (ite_self 0)))
    refine (congrArg (fun V => (stateBasis ℤ _ n).repr (u.pairing ℤ _ _ _ q r n hn a b)
      ⟨(u.pairIndex q' r' n hn' ⟨s, S⟩ ⟨t, T⟩).1, V⟩) he).trans ?_
    exact u.repr_pairing_of_ne ℤ _ _ _ q r n hn q' r' hn' hq a b ⟨s, S.erase _⟩ ⟨t, T⟩

/-- **A dot on the second factor** of a product of chains is a dot on the product. -/
theorem recordChains_pairing_rightPoint
    {p : MarkedPoint Y.frame.drawnDiagram.diagram.toUnorientedDiagram}
    (a : (X.diagram.chainsOver ℤ (so X.diagram)).X q)
    {b b' : (Y.diagram.chainsOver ℤ (so Y.diagram)).X r}
    (hb : recordChains so Y r b' = pointDot ℤ _ p (recordChains so Y r b)) :
    recordChains so Z n (u.pairing ℤ _ _ _ q r n hn a b') =
      pointDot ℤ _ (rightPoint u p) (recordChains so Z n (u.pairing ℤ _ _ _ q r n hn a b)) := by
  have hn' : r + q = n := (add_comm r q).trans hn
  have hs : ∀ y, recordChains so Z n (u.pairing ℤ _ _ _ q r n hn a y) = ((q * r).negOnePow : ℤ) •
      recordChains so Z n (u.swap.pairing ℤ (so _) (so _) _ r q n hn' y a) := fun y =>
    (congrArg (recordChains so Z n) ((u.pairing_swap ℤ _ _ _ q r n hn hn' a y).trans
      (Int.cast_smul_eq_zsmul ℤ _ _))).trans (map_zsmul _ _ _)
  refine (hs b').trans (Eq.trans ?_ (congrArg (pointDot ℤ _ (rightPoint u p)) (hs b)).symm)
  exact (congrArg (_ • ·) (recordChains_pairing_leftPoint (u := u.swap) hb a)).trans
    (map_zsmul _ _ _).symm

end FurtherProofs.ExoticSurfaces

end
