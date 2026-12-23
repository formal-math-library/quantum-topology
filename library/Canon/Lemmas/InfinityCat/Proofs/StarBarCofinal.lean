import Canon.InfinityCat.NDelta
import Canon.Lemmas.InfinityCat.Proofs.SmallFinalCofinal
import Canon.Lemmas.InfinityCat.Proofs.StarBar
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small

/-!
# The star diagram has contractible categories of structured arrows

Let `w` be a labelled semi-inert map at the position `0` over `b`.  An arrow from `w` to a star
is an assignment of points of the star over the given points of the target, which takes the
image of `w` to the ends of the segments and does not lower labels.  Adding a greatest element
to the ordinal, outside all cuts that do not come from the image, is natural and maps both to
the identity and to the shortest star with all other points at the centres.  So the stars are
cofinal among the labelled maps of the initial part over `b`, which have position `0` when `b`
has position `1` and is not null (compare Lurie, *Higher algebra*, proof of Theorem 4.5.2.1).

## Main results

* `InfinityCat.LabelledSemiInert.isWeakEquivalence_nerve_structuredArrow_starBar`
* `InfinityCat.LabelledSemiInert.isCofinal_nerveMap_starBar`
-/

universe w

open CategoryTheory Simplicial Opposite Limits

namespace InfinityCat.LabelledSemiInert

variable {σ : ComposableArrows FinPtd.{w} 1} {b : LabelledSemiInert σ} {k l : ℕ}

/-- Adding a greatest element: an end stays the end, every other cut stays where it was. -/
def starLift (image : Bool) : StarPoint b k → StarPoint b (k + 1) :=
  Sum.elim Sum.inl fun x ↦ Sum.inr (x.1, if image then Fin.last (k + 1) else x.2.castSucc)

/-- A cut that does not come from the image stays outside the new element. -/
theorem starLift_starCut (a : {a : Fin (σ.obj 0).card // fromZero b a ≠ none}) (c : Fin (k + 2)) :
    starLift false (starCut a c) = starCut a c.castSucc := by
  induction c using Fin.cases with
  | zero => rfl
  | succ i => exact (starCut_succ a i.castSucc).symm

/-- Lifting commutes with moves of points that do not come from the image. -/
theorem starMap_extendTop_starLift (f : Fin (l + 1) →o Fin (k + 1)) (p : StarPoint b k) :
    starMap (BipointedFin.extendTop f) (starLift false p) = starLift false (starMap f p) := by
  rcases p with t | ⟨a, i⟩
  · rfl
  · change starMap _ (starLift false (starCut a i.succ)) =
      starLift false (starMap f (starCut a i.succ))
    rw [starLift_starCut, starMap_starCut, starMap_starCut, starLift_starCut]
    refine congrArg (starCut a) (BipointedFin.cut_ext fun j ↦ ?_)
    rw [BipointedFin.map'_le_castSucc_iff]
    induction j using Fin.lastCases with
    | last => simp [Fin.le_last]
    | cast j => simp [BipointedFin.map'_le_castSucc_iff]

/-- A lifted point restricts to the point. -/
theorem starMap_castSucc_starLift (p : StarPoint b k) :
    starMap ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ (starLift false p) = p := by
  rcases p with t | ⟨a, i⟩
  · rfl
  · change starMap _ (starLift false (starCut a i.succ)) = starCut a i.succ
    rw [starLift_starCut, starMap_starCut]
    refine congrArg (starCut a) (BipointedFin.cut_ext fun j ↦ ?_)
    rw [BipointedFin.map'_le_castSucc_iff]
    exact Fin.castSucc_le_castSucc_iff

/-- The new element is outside the lifted cuts. -/
theorem starMap_last_starLift (p : StarPoint b k) :
    starMap (OrderHom.const (Fin 1) (Fin.last (k + 1))) (starLift false p) =
      Sum.inl (starBase p) := by
  rcases p with t | ⟨a, i⟩
  · rfl
  · change starMap _ (starLift false (starCut a i.succ)) = Sum.inl (segmentBase a)
    rw [starLift_starCut, starMap_starCut, ← starCut_zero]
    refine congrArg (starCut a) (BipointedFin.cut_ext fun j ↦ ?_)
    rw [BipointedFin.map'_le_castSucc_iff, OrderHom.const_coe_coe, Function.const_apply]
    exact iff_of_true (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _)) (Fin.zero_le _)

/-- Lifting keeps the point of the target. -/
@[simp]
theorem starBase_starLift (image : Bool) (p : StarPoint b k) :
    starBase (starLift image p) = starBase p := by
  rcases p with t | ⟨a, i⟩ <;> rfl

/-- Lifting keeps the labels. -/
@[simp]
theorem starLabel_starLift (image : Bool) (p : StarPoint b k) :
    starLabel (starLift image p) = starLabel p := by
  rcases p with t | ⟨a, i⟩ <;> rfl

/-- Lifting takes ends to ends. -/
theorem map_starLift_starEnd (i : Fin (σ.obj 0).card) :
    (starEnd (b := b) k i).map (starLift true) = starEnd (k + 1) i := by
  by_cases h : fromZero b i ≠ none
  · simp only [starEnd, dif_pos h, ← Fin.succ_last, starCut_succ, Option.map_some]
    rfl
  · simp [starEnd, h]

section Arrows

variable {hb : SemiInertOver.lev b.base = 1}
  {w : CostructuredArrow (ObjectProperty.ι (IsInitialPart (σ := σ))) b}
  (h0 : w.left.obj.base.obj.left ≤ 0)

variable (w) in
/-- The point of the first set under a point of the position of `w`, which is `0`. -/
abbrev sourceToZero (h0 : w.left.obj.base.obj.left ≤ 0)
    (i : Fin (σ.obj w.left.obj.base.obj.left).card) :
    Option (Fin (σ.obj 0).card) :=
  σ.map (homOfLE h0) i

/-- The map over `b` on the image is the composite through the first set. -/
theorem bind_fromZero_sourceToZero (i : Fin (σ.obj w.left.obj.base.obj.left).card) :
    (sourceToZero w h0 i).bind (fromZero b) =
      (w.left.obj.base.obj.hom i).bind w.hom.toHom.hom.right := by
  have h := congrFun w.hom.toHom.hom.w i
  have e : σ.map (homOfLE h0) ≫
      σ.map (homOfLE (Fin.zero_le b.base.obj.left)) = σ.map w.hom.toHom.hom.left :=
    (σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _))
  refine Eq.trans ?_ ((congrArg (fun g : σ.obj w.left.obj.base.obj.left ⟶ σ.obj b.base.obj.left ↦
    (g ≫ b.base.obj.hom) i) e).trans h)
  exact (Option.bind_assoc _ _ _).symm

/-- A point comes from the image. -/
def InImage (w : CostructuredArrow (ObjectProperty.ι (IsInitialPart (σ := σ))) b)
    (z : Fin w.left.obj.base.obj.right.card) : Prop :=
  ∃ i, w.left.obj.base.obj.hom i = some z

/-- An assignment of points of the star as an arrow to it. -/
noncomputable def mkArrow (k : ℕ)
    (q : Fin w.left.obj.base.obj.right.card → Option (StarPoint b k))
    (himage : ∀ i z, w.left.obj.base.obj.hom i = some z →
      q z = (sourceToZero w h0 i).bind (starEnd k))
    (hbase : ∀ z, (q z).map starBase = w.hom.toHom.hom.right z)
    (hlabel : ∀ z p, q z = some p → w.left.obj.label z ≤ starLabel p) :
    StructuredArrow w (starBar hb) :=
  StructuredArrow.mk (Y := op ⦋k⦌) (CostructuredArrow.homMk
    (ObjectProperty.homMk
      { toHom := ObjectProperty.homMk
          { left := homOfLE h0
            right := fun z ↦ (q z).map (starEquiv b k)
            w := by
              funext i
              change (sourceToZero w h0 i).bind (starHom b k) =
                (w.left.obj.base.obj.hom i).bind fun z ↦ (q z).map (starEquiv b k)
              refine Eq.trans (Option.map_bind (g := starEquiv b k) (f := starEnd k)).symm ?_
              cases hi : w.left.obj.base.obj.hom i with
              | some z => exact congrArg (Option.map _) (himage i z hi).symm
              | none =>
                have h : ((sourceToZero w h0 i).bind (starEnd (b := b) k)).map starBase = none := by
                  rw [Option.map_bind]
                  refine Eq.trans ?_ ((bind_fromZero_sourceToZero h0 i).trans
                    (congrArg (Option.bind · _) hi))
                  exact congrArg _ (funext map_starBase_starEnd)
                rw [Option.map_eq_none_iff.1 h]
                rfl }
        label_le := fun z z' h ↦ by
          obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 h
          change _ ≤ starLabel ((starEquiv b k).symm _)
          rw [Equiv.symm_apply_apply]
          exact hlabel z p hp })
    (by
      refine LabelledSemiInert.hom_ext (ObjectProperty.hom_ext _
        (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun z ↦ ?_)))
      refine Eq.trans ?_ (hbase z)
      change ((q z).map (starEquiv b k)).bind _ = (q z).map starBase
      cases q z with
      | none => rfl
      | some p => exact congrArg (fun r ↦ some (starBase r)) (Equiv.symm_apply_apply _ p)))

/-- The points assigned by an arrow to a star. -/
noncomputable def assignment (A : StructuredArrow w (starBar hb))
    (z : Fin w.left.obj.base.obj.right.card) : Option (StarPoint b A.right.unop.len) :=
  (A.hom.left.hom.toHom.hom.right z).map (starEquiv b _).symm

/-- The arrow from its assignment. -/
theorem map_assignment (A : StructuredArrow w (starBar hb))
    (z : Fin w.left.obj.base.obj.right.card) :
    (assignment A z).map (starEquiv b _) = A.hom.left.hom.toHom.hom.right z := by
  refine (Option.map_map _ _ _).trans ?_
  rw [Equiv.self_comp_symm]
  exact Option.map_id_apply

/-- An arrow takes the image to the ends. -/
theorem assignment_of_eq (A : StructuredArrow w (starBar hb))
    {i : Fin (σ.obj w.left.obj.base.obj.left).card} {z : Fin w.left.obj.base.obj.right.card}
    (h : w.left.obj.base.obj.hom i = some z) :
    assignment A z = (sourceToZero w h0 i).bind (starEnd A.right.unop.len) := by
  refine Option.map_injective (starEquiv b A.right.unop.len).injective ((map_assignment A z).trans
    ((Option.map_bind (g := starEquiv b A.right.unop.len) (f := starEnd A.right.unop.len)).trans
      ?_).symm)
  have e := congrFun A.hom.left.hom.toHom.hom.w i
  exact e.trans (congrArg (Option.bind · A.hom.left.hom.toHom.hom.right) h)

/-- An arrow lies over `b`. -/
theorem map_starBase_assignment (A : StructuredArrow w (starBar hb))
    (z : Fin w.left.obj.base.obj.right.card) :
    (assignment A z).map starBase = w.hom.toHom.hom.right z := by
  refine Eq.trans ?_ (congrArg (fun g : w.left.obj ⟶ b ↦ g.toHom.hom.right z)
    (CostructuredArrow.w A.hom))
  change ((A.hom.left.hom.toHom.hom.right z).map _).map starBase =
    (A.hom.left.hom.toHom.hom.right z).bind _
  exact (Option.map_map _ _ _).trans Option.map_eq_bind

/-- An arrow lowers no label. -/
theorem label_le_assignment (A : StructuredArrow w (starBar hb))
    {z : Fin w.left.obj.base.obj.right.card} {p : StarPoint b A.right.unop.len}
    (h : assignment A z = some p) : w.left.obj.label z ≤ starLabel p := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  exact A.hom.left.hom.label_le z r hr

/-- A map of ordinals respecting the assignments is a map of arrows. -/
noncomputable def arrowHom {A B : StructuredArrow w (starBar hb)}
    (f : Fin (B.right.unop.len + 1) →o Fin (A.right.unop.len + 1))
    (h : ∀ z, (assignment A z).map (starMap f) = assignment B z) : A ⟶ B :=
  StructuredArrow.homMk (Quiver.Hom.op (SimplexCategory.Hom.mk f : B.right.unop ⟶ A.right.unop))
    (by
      refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (LabelledSemiInert.hom_ext
        (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun z ↦ ?_)))))
      refine Eq.trans ?_ ((congrArg (Option.map (starEquiv b B.right.unop.len)) (h z)).trans
        (map_assignment B z))
      change (A.hom.left.hom.toHom.hom.right z).bind
          (fun p ↦ some (starEquiv b _ (starMap f ((starEquiv b _).symm p)))) =
        (((A.hom.left.hom.toHom.hom.right z).map _).map _).map _
      exact ((Option.map_map _ _ _).trans
        ((Option.map_map _ _ _).trans Option.map_eq_bind)).symm)

/-- A map of arrows respects the assignments. -/
theorem hom_assignment {A B : StructuredArrow w (starBar hb)} (f : A ⟶ B)
    (z : Fin w.left.obj.base.obj.right.card) :
    (assignment A z).map (starMap f.right.unop.toOrderHom) = assignment B z := by
  refine Option.map_injective (starEquiv b B.right.unop.len).injective
    (Eq.trans ?_ (map_assignment B z).symm)
  refine Eq.trans ?_ (congrArg (fun g : w ⟶ (starBar hb).obj B.right ↦
    g.left.hom.toHom.hom.right z) (StructuredArrow.w f))
  change (((A.hom.left.hom.toHom.hom.right z).map _).map _).map _ =
    (A.hom.left.hom.toHom.hom.right z).bind
      (fun p ↦ some (starEquiv b _ (starMap f.right.unop.toOrderHom ((starEquiv b _).symm p))))
  exact (Option.map_map _ _ _).trans ((Option.map_map _ _ _).trans Option.map_eq_bind)

/-- A map of arrows is determined by the map of ordinals. -/
theorem starArrow_ext {A B : StructuredArrow w (starBar hb)} {f g : A ⟶ B}
    (h : ∀ i, f.right.unop.toOrderHom i = g.right.unop.toOrderHom i) : f = g :=
  StructuredArrow.ext _ _
    (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))))

open Classical in
/-- The assignment with one more greatest element. -/
noncomputable def topAssignment (A : StructuredArrow w (starBar hb))
    (z : Fin w.left.obj.base.obj.right.card) : Option (StarPoint b (A.right.unop.len + 1)) :=
  (assignment A z).map (starLift (decide (InImage w z)))

/-- The arrow with one more greatest element. -/
noncomputable def topArrow (A : StructuredArrow w (starBar hb)) :
    StructuredArrow w (starBar hb) :=
  mkArrow h0 (A.right.unop.len + 1) (topAssignment A)
    (fun i z h ↦ by
      classical
      have hz : InImage w z := ⟨i, h⟩
      rw [topAssignment, decide_eq_true hz, assignment_of_eq h0 A h, Option.map_bind]
      exact congrArg _ (funext map_starLift_starEnd))
    (fun z ↦ by
      rw [topAssignment, Option.map_map, ← map_starBase_assignment A z]
      exact congrArg (Option.map · _) (funext fun p ↦ starBase_starLift _ p))
    fun z p h ↦ by
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      exact (label_le_assignment A hr).trans (starLabel_starLift _ r).ge

/-- The assignment of an arrow made from one. -/
theorem assignment_mkArrow (k : ℕ) (q himage hbase hlabel)
    (z : Fin w.left.obj.base.obj.right.card) :
    assignment (mkArrow h0 (hb := hb) (w := w) k q himage hbase hlabel) z = q z := by
  change ((q z).map (starEquiv b k)).map (starEquiv b k).symm = q z
  rw [Option.map_map, Equiv.symm_comp_self, Option.map_id_apply]

/-- The assignment of the extended arrow. -/
theorem assignment_topArrow (A : StructuredArrow w (starBar hb))
    (z : Fin w.left.obj.base.obj.right.card) :
    assignment (topArrow h0 A) z = topAssignment A z :=
  assignment_mkArrow h0 _ _ _ _ _ z

include h0

/-- Adding a greatest element commutes with maps of arrows. -/
theorem map_topAssignment {A B : StructuredArrow w (starBar hb)} (f : A ⟶ B)
    (z : Fin w.left.obj.base.obj.right.card) :
    (topAssignment A z).map (starMap (BipointedFin.extendTop f.right.unop.toOrderHom)) =
      topAssignment B z := by
  classical
  by_cases hz : InImage w z
  · obtain ⟨i, h⟩ := hz
    have hz : InImage w z := ⟨i, h⟩
    simp only [topAssignment, decide_eq_true hz, assignment_of_eq h0 _ h, Option.map_bind]
    refine congrArg _ (funext fun a ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, map_starLift_starEnd,
      map_starLift_starEnd, map_starMap_starEnd]
  · simp only [topAssignment, decide_eq_false hz, ← hom_assignment f z, Option.map_map]
    exact congrArg (Option.map · _) (funext fun p ↦ starMap_extendTop_starLift _ p)

/-- Adding a greatest element is a functor. -/
noncomputable def topFunctor :
    StructuredArrow w (starBar hb) ⥤ StructuredArrow w (starBar hb) where
  obj := topArrow h0
  map {A B} f := arrowHom (A := topArrow h0 A) (B := topArrow h0 B)
    (BipointedFin.extendTop f.right.unop.toOrderHom) fun z ↦
      (congrArg (Option.map _) (assignment_topArrow h0 A z)).trans
        ((map_topAssignment h0 f z).trans (assignment_topArrow h0 B z).symm)
  map_id A := starArrow_ext fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact BipointedFin.extendTop_last _
    | cast i => exact BipointedFin.extendTop_castSucc _ i
  map_comp {A B C} f g := starArrow_ext fun i ↦ by
    induction i using Fin.lastCases with
    | last =>
      exact (BipointedFin.extendTop_last _).trans
        ((congrArg (BipointedFin.extendTop f.right.unop.toOrderHom)
          (BipointedFin.extendTop_last _)).trans (BipointedFin.extendTop_last _)).symm
    | cast i =>
      exact (BipointedFin.extendTop_castSucc _ i).trans
        ((congrArg (BipointedFin.extendTop f.right.unop.toOrderHom)
          (BipointedFin.extendTop_castSucc _ i)).trans (BipointedFin.extendTop_castSucc _ _)).symm

/-- An extended assignment restricts to the assignment. -/
theorem map_castSucc_topAssignment (A : StructuredArrow w (starBar hb))
    (z : Fin w.left.obj.base.obj.right.card) :
    (topAssignment A z).map (starMap ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩) =
      assignment A z := by
  classical
  by_cases hz : InImage w z
  · obtain ⟨i, h⟩ := hz
    have hz : InImage w z := ⟨i, h⟩
    simp only [topAssignment, decide_eq_true hz, assignment_of_eq h0 _ h, Option.map_bind]
    refine congrArg _ (funext fun a ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, map_starLift_starEnd, map_starMap_starEnd]
  · simp only [topAssignment, decide_eq_false hz, Option.map_map]
    refine Eq.trans (congrArg (Option.map · _) (funext fun p ↦ ?_)) Option.map_id_apply
    exact starMap_castSucc_starLift p

/-- Forgetting the greatest element. -/
noncomputable def topFunctorToId : topFunctor h0 (hb := hb) ⟶ 𝟭 _ where
  app A := arrowHom (A := topArrow h0 A) (B := A)
    ⟨Fin.castSucc, Fin.strictMono_castSucc.monotone⟩ fun z ↦
      (congrArg (Option.map _) (assignment_topArrow h0 A z)).trans
        (map_castSucc_topAssignment h0 A z)
  naturality _ _ _ := starArrow_ext fun i ↦ BipointedFin.extendTop_castSucc _ i

open Classical in
/-- The shortest star: the image at the ends, every other point at a centre. -/
noncomputable def pointAssignment
    (w : CostructuredArrow (ObjectProperty.ι (IsInitialPart (σ := σ))) b)
    (h0 : w.left.obj.base.obj.left ≤ 0)
    (z : Fin w.left.obj.base.obj.right.card) : Option (StarPoint b 0) :=
  if h : InImage w z then (sourceToZero w h0 (Classical.choose h)).bind (starEnd 0)
  else (w.hom.toHom.hom.right z).map Sum.inl

/-- On the image the shortest star has the ends. -/
theorem pointAssignment_of_eq {i : Fin (σ.obj w.left.obj.base.obj.left).card}
    {z : Fin w.left.obj.base.obj.right.card} (h : w.left.obj.base.obj.hom i = some z) :
    pointAssignment w h0 z = (sourceToZero w h0 i).bind (starEnd 0) := by
  have hz : InImage w z := ⟨i, h⟩
  have e : Classical.choose hz = i := w.left.obj.base.property _ _
    ((Classical.choose_spec hz).trans h.symm) (by simp [Classical.choose_spec hz])
  rw [pointAssignment, dif_pos hz, e]

variable (w hb) in
/-- The arrow to the shortest star. -/
noncomputable def pointArrow : StructuredArrow w (starBar hb) :=
  mkArrow h0 0 (pointAssignment w h0) (fun i z h ↦ pointAssignment_of_eq h0 h)
    (fun z ↦ by
      by_cases hz : InImage w z
      · obtain ⟨i, h⟩ := hz
        rw [pointAssignment_of_eq h0 h, Option.map_bind]
        exact (congrArg _ (funext map_starBase_starEnd)).trans
          ((bind_fromZero_sourceToZero h0 i).trans (congrArg (Option.bind · _) h))
      · rw [pointAssignment, dif_neg hz, Option.map_map]
        exact Option.map_id_apply)
    fun z p h ↦ by
      by_cases hz : InImage w z
      · obtain ⟨i, hi⟩ := hz
        exact (w.left.obj.label_eq_of_mem_image i z hi).le.trans
          (h0.trans (Fin.zero_le _))
      · rw [pointAssignment, dif_neg hz] at h
        obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h
        exact Fin.le_last _

/-- The greatest element restricts an extended assignment to the shortest star. -/
theorem map_last_topAssignment (A : StructuredArrow w (starBar hb))
    (z : Fin w.left.obj.base.obj.right.card) :
    (topAssignment A z).map (starMap (OrderHom.const (Fin 1) (Fin.last _))) =
      pointAssignment w h0 z := by
  classical
  by_cases hz : InImage w z
  · obtain ⟨i, h⟩ := hz
    have hz : InImage w z := ⟨i, h⟩
    simp only [topAssignment, decide_eq_true hz, assignment_of_eq h0 _ h, Option.map_bind,
      pointAssignment_of_eq h0 h]
    refine congrArg _ (funext fun a ↦ ?_)
    rw [Function.comp_apply, Function.comp_apply, map_starLift_starEnd, map_starMap_starEnd]
  · rw [topAssignment, decide_eq_false hz, pointAssignment, dif_neg hz,
      ← map_starBase_assignment A z, Option.map_map, Option.map_map]
    exact congrArg (Option.map · _) (funext fun p ↦ starMap_last_starLift p)

/-- The greatest element, as a map to the shortest star. -/
noncomputable def topFunctorToPoint :
    topFunctor h0 (hb := hb) ⟶ (Functor.const _).obj (pointArrow hb w h0) where
  app A := arrowHom (A := topArrow h0 A) (B := pointArrow hb w h0)
    (OrderHom.const (Fin 1) (Fin.last _)) fun z ↦
      (congrArg (Option.map _) (assignment_topArrow h0 A z)).trans
        ((map_last_topAssignment h0 A z).trans (assignment_mkArrow h0 _ _ _ _ _ z).symm)
  naturality _ _ _ := starArrow_ext fun _ ↦ BipointedFin.extendTop_last _

end Arrows

/-- Over a map at the position `1` which is not null the initial part has position `0`. -/
theorem left_le_zero (hb : SemiInertOver.lev b.base = 1) (hn : ¬ SemiInertOver.IsNull b.base)
    (w : CostructuredArrow (ObjectProperty.ι (IsInitialPart (σ := σ))) b) :
    w.left.obj.base.obj.left ≤ 0 := by
  rcases w.left.property with h | h
  · exact h.le
  refine Fin.le_zero_iff.2 (by_contra fun h1 ↦ hn fun j ↦ ?_)
  have he : w.left.obj.base.obj.left = b.base.obj.left :=
    (Fin.eq_one_of_ne_zero _ h1).trans hb.symm
  have e : σ.map (eqToHom he.symm) ≫ σ.map w.hom.toHom.hom.left = 𝟙 _ := by
    rw [← σ.map_comp, ← σ.map_id]
    exact congrArg σ.map (Subsingleton.elim _ _)
  refine ((congrArg (fun g : σ.obj b.base.obj.left ⟶ σ.obj b.base.obj.left ↦
    (g ≫ b.base.obj.hom) j) e).trans (congrFun (Category.id_comp _) j)).symm.trans ?_
  refine (Option.bind_assoc _ _ _).trans ?_
  have hz : ∀ i, (σ.map w.hom.toHom.hom.left ≫ b.base.obj.hom) i = none := fun i ↦
    (congrFun w.hom.toHom.hom.w i).trans (congrArg (Option.bind · _) (h i))
  rw [Option.bind_eq_none_iff]
  exact fun i _ ↦ hz i

/-- The categories of structured arrows to the stars have weakly contractible nerves. -/
theorem isWeakEquivalence_nerve_structuredArrow_starBar (hb : SemiInertOver.lev b.base = 1)
    (hn : ¬ SemiInertOver.IsNull b.base)
    (w : CostructuredArrow (ObjectProperty.ι (IsInitialPart (σ := σ))) b) :
    Canon.IsWeakEquivalence (terminal.from (nerve (StructuredArrow w (starBar hb)))) :=
  have h0 := left_le_zero hb hn w
  Canon.isWeakEquivalence_terminalFrom_nerve_of_natTrans (topFunctor h0) (pointArrow hb w h0)
    (topFunctorToId h0) (topFunctorToPoint h0)

/-- The labelled maps over a chain form a small set. -/
instance {n : ℕ} (τ : ComposableArrows FinPtd.{w} n) : Small.{0} (LabelledSemiInert τ) :=
  small_of_injective (β := Σ i : Fin (n + 1), Σ t : ℕ,
      (Fin (τ.obj i).card → Option (Fin t)) × (Fin t → Fin (n + 1)))
    (f := fun a ↦ ⟨a.base.obj.left, a.base.obj.right.card, a.base.obj.hom, a.label⟩) (by
      rintro ⟨⟨⟨i, ⟨t⟩, g⟩, _⟩, l, _, _⟩ ⟨⟨⟨i', ⟨t'⟩, g'⟩, _⟩, l', _, _⟩ h
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [heq_eq_eq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [heq_eq_eq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)

/-- The labelled maps of the initial part form a small set. -/
instance : Small.{0} (ObjectProperty.FullSubcategory (IsInitialPart (σ := σ))) :=
  small_of_injective (f := fun a ↦ a.obj) fun _ _ h ↦ ObjectProperty.FullSubcategory.ext h

/-- The length of an object of the lifted simplex category. -/
def deltaLength : (DeltaN.{w} 1)ᵒᵖ ⥤ SimplexCategoryᵒᵖ where
  obj X := op (X.unop.shape 0)
  map f := (f.unop 0).op

/-- The stars are cofinal among the labelled maps of the initial part over `b`: colimits
over those are bar constructions. -/
theorem isCofinal_nerveMap_starBar (hb : SemiInertOver.lev b.base = 1)
    (hn : ¬ SemiInertOver.IsNull b.base) :
    IsCofinal (nerveMap (deltaLength.{w} ⋙ starBar hb)) := by
  let G : SimplexCategoryᵒᵖ ⥤ (DeltaN.{w} 1)ᵒᵖ :=
    { obj := fun a ↦ op (DeltaN.of fun _ ↦ a.unop)
      map := fun f ↦ (show DeltaN.of (fun _ ↦ _) ⟶ DeltaN.of (fun _ ↦ _) from
        fun _ ↦ f.unop).op }
  have hobj : ∀ X : (DeltaN.{w} 1)ᵒᵖ, G.obj (deltaLength.obj X) = X := fun X ↦
    unop_injective (ULift.ext _ _ (funext fun i ↦ by obtain rfl := Subsingleton.elim i 0; rfl))
  have hFG : deltaLength ⋙ G = 𝟭 _ := by
    refine CategoryTheory.Functor.hext hobj fun X Y f ↦ ?_
    obtain ⟨a, rfl⟩ : ∃ a, X = G.obj a := ⟨deltaLength.obj X, (hobj X).symm⟩
    obtain ⟨c, rfl⟩ : ∃ c, Y = G.obj c := ⟨deltaLength.obj Y, (hobj Y).symm⟩
    refine heq_of_eq (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    obtain rfl := Subsingleton.elim i 0
    rfl
  exact isCofinal_nerveMap_of_structuredArrow deltaLength G hFG rfl (starBar hb)
    (isWeakEquivalence_nerve_structuredArrow_starBar hb hn)

end InfinityCat.LabelledSemiInert
