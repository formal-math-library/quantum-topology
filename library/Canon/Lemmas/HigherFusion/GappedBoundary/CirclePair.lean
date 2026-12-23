import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.LoopingSlice

/-!
# Two circles side by side

The bounding circle and a copy of the non-bounding one moved by `1` along the coordinate `x` are
disjoint, so they form a pair of framed bordisms.  With the paths of empty bordisms from the ends
to the empty manifold it is an object over `⟨2⟩` of the bordisms of dimensions one to three; the
cell under its image along a map of `Γ` is the union of the circles over each fibre.

## Main definitions

* `HigherFusion.shiftedNonBoundingCircle`: the non-bounding circle moved by `1` along `x`.
* `HigherFusion.circlePair`, `HigherFusion.circlePairLoop`: the pair, as a bordism and as an
  object of `HigherFusion.framedBordLoop` over `⟨2⟩`.

## Main results

* `HigherFusion.toCell_map_framedBordLoop`: the cell under the image of an object is the union of
  its entries over the fibres.
* `HigherFusion.map_fold_circlePair`: the fold of the pair is the disjoint union of the circles.
-/

open CategoryTheory Simplicial Opposite Bundle MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion

universe u

/-! ### Tuples with empty ends -/

variable {m : ℕ}

/-- A tuple of bordisms of the level `(1, 0, 0)` has empty ends: no entry has a point over the
first or over the last interval. -/
def HasEmptyTupleEnds (p : (((PBordFrGamma 3 3).obj m).obj (op arrowLevel)) _⦋0⦌) : Prop :=
  ∀ j : Fin 2, ((((PBordFrGamma 3 3).obj m).map (endHom j).op).app (op ⦋0⦌) p).1.2 = fun _ => ∅

/-- The edge of tuples of empty bordisms over the intervals `I` moved to the unit intervals. -/
def emptyTupleEdge (m : ℕ) (I : ∀ i : Fin 3, IntSimplex (endIndex i).len 0) :
    ((((framedBordThree.{u}).obj m).curry _⦋0⦌).obj (op (zeroIndex 2))) _⦋1⦌ :=
  ULift.up (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 m (K := op endIndex) (L := op ⦋1⦌)
    fun i => ((I i).spatial fun _ => (0 : Fin 1)).contract ![0, 1])

/-- The path of tuples of empty bordisms from the intervals `I` to the unit intervals. -/
def emptyTuplePath (m : ℕ) (I : ∀ i : Fin 3, IntSimplex (endIndex i).len 0) :
    Δ[1] ⟶ (((framedBordThree.{u}).obj m).curry _⦋0⦌).obj (op (zeroIndex 2)) :=
  SSet.yonedaEquiv.symm (emptyTupleEdge m I)

/-- The path starts at the empty tuple over the intervals `I`. -/
theorem intervalVertex_zero_emptyTuplePath (m : ℕ)
    (I : ∀ i : Fin 3, IntSimplex (endIndex i).len 0) :
    intervalVertex 0 ≫ emptyTuplePath.{u} m I =
      SSet.const (ULift.up (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 m (K := op endIndex) (L := op ⦋0⦌)
        I)) := by
  rw [emptyTuplePath, intervalVertex_zero_comp_yonedaEquiv_symm]
  refine congrArg SSet.const (congrArg ULift.up (Subtype.ext (Prod.ext (funext fun i => ?_)
    (funext fun _ => Set.preimage_empty))))
  show (((I i).spatial fun _ => (0 : Fin 1)).contract ![0, 1]).spatial
    (SimplexCategory.δ (1 : Fin 2)).toOrderHom = I i
  rw [IntSimplex.contract_spatial, ← IntSimplex.spatial_comp]
  refine (IntSimplex.contract_eq_self ?_ _).trans ?_
  · intro j
    obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
    rfl
  · exact (congrArg (fun f => (I i).spatial f) (funext fun _ =>
      @Subsingleton.elim (Fin 1) inferInstance _ _ :
      _ = (id : Fin 1 → Fin 1))).trans
      (IntSimplex.spatial_id _)

/-- The path ends at the base of the looping over `⟨m⟩`. -/
theorem intervalVertex_one_emptyTuplePath (m : ℕ)
    (I : ∀ i : Fin 3, IntSimplex (endIndex i).len 0) :
    intervalVertex 1 ≫ emptyTuplePath.{u} m I =
      (((framedBordThree.{u}).obj m).objPoint
        (gammaBase framedBordThree.{u} emptyBordBase m)).app (op (zeroIndex 2)) := by
  rw [emptyTuplePath, intervalVertex_one_comp_yonedaEquiv_symm]
  refine congrArg SSet.const (congrArg ULift.up (Subtype.ext (Prod.ext (funext fun i => ?_)
    (funext fun β => ?_))))
  · show (((I i).spatial fun _ => (0 : Fin 1)).contract ![0, 1]).spatial
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom = _
    rw [IntSimplex.contract_spatial]
    refine (IntSimplex.contract_eq_unit ?_ _).trans ?_
    · intro j
      obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
      rfl
    · refine IntSimplex.ext (funext fun _ => funext fun _ => ?_)
        (funext fun _ => funext fun _ => ?_)
      · rfl
      · rfl
  · refine Set.preimage_empty.trans (Eq.symm (Set.eq_empty_iff_forall_notMem.2 ?_))
    rintro z ⟨hz, -⟩
    obtain ⟨β', hβ'⟩ := Set.mem_iUnion.1 hz
    exact β'.elim0

/-- The end `j` of a tuple with empty ends is the start of the path from its intervals. -/
theorem map_endHom_eq_emptyTuple {p : (((PBordFrGamma 3 3).obj m).obj (op arrowLevel)) _⦋0⦌}
    (h : HasEmptyTupleEnds p) (j : Fin 2) :
    ((((framedBordThree.{u}).obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app
        (op (zeroIndex 2))).app (op ⦋0⦌) (ULift.up p) =
      ULift.up (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 m (K := op endIndex) (L := op ⦋0⦌)
        ((((PBordFrGamma 3 3).obj m).map (endHom j).op).app (op ⦋0⦌) p).1.1) :=
  congrArg ULift.up (Subtype.ext (Prod.ext rfl (h j)))

/-- The object over `⟨m⟩` of the bordisms of dimensions one to three on a tuple with empty
ends. -/
def tupleLoopOfEmptyEnds (p : (((PBordFrGamma 3 3).obj m).obj (op arrowLevel)) _⦋0⦌)
    (h : HasEmptyTupleEnds p) : ((framedBordLoop.{u}).obj m).Obj :=
  SSet.yonedaEquiv
    (hoPullback.mk (SSet.const (ULift.up p)) (𝟙 Δ[0])
      (pathSpace.ofHom (lift
        (emptyTuplePath.{u} m
          ((((PBordFrGamma 3 3).obj m).map (endHom 0).op).app (op ⦋0⦌) p).1.1)
        (emptyTuplePath.{u} m
          ((((PBordFrGamma 3 3).obj m).map (endHom 1).op).app (op ⦋0⦌) p).1.1)))
      (Eq.symm ((pathSpace.ofHom_ev _ 0).trans ((comp_lift _ _ _).trans
        ((congrArg₂ lift
          ((intervalVertex_zero_emptyTuplePath m _).trans
            (congrArg SSet.const (map_endHom_eq_emptyTuple h 0).symm))
          ((intervalVertex_zero_emptyTuplePath m _).trans
            (congrArg SSet.const (map_endHom_eq_emptyTuple h 1).symm))).trans
          ((congrArg₂ lift (SSet.const_comp _ _).symm (SSet.const_comp _ _).symm).trans
            (comp_lift _ _ _).symm)))))
      (Eq.symm ((pathSpace.ofHom_ev _ 1).trans ((comp_lift _ _ _).trans
        ((congrArg₂ lift (intervalVertex_one_emptyTuplePath m _)
          (intervalVertex_one_emptyTuplePath m _)).trans (Category.id_comp _).symm)))))

/-- The cell under it is the tuple. -/
theorem toCell_tupleLoopOfEmptyEnds (p : (((PBordFrGamma 3 3).obj m).obj (op arrowLevel)) _⦋0⦌)
    (h : HasEmptyTupleEnds p) :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj m)
        (gammaBase framedBordThree.{u} emptyBordBase m) (zeroIndex 2)).app (op ⦋0⦌)
        (tupleLoopOfEmptyEnds p h) = ULift.up p := by
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (hoPullback.mk_fst _ _ _ _ _))).trans (SSet.yonedaEquiv_const _))

/-- **The product is disjoint union**: the cell under the image of an object along a map of `Γ`
has as its entries the unions of the entries over the fibres. -/
theorem toCell_map_framedBordLoop {m' : ℕ} (f : @Quiver.Hom SegalGamma _ m m')
    (x : ((framedBordLoop.{u}).obj m).Obj) :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj m')
        (gammaBase framedBordThree.{u} emptyBordBase m') (zeroIndex 2)).app (op ⦋0⦌)
        (objMap ((framedBordLoop.{u}).map f) x) =
      (((framedBordThree.{u}).map f).app (op arrowLevel)).app (op ⦋0⦌)
        ((iteratedLooping.toCell 1 ((framedBordThree.{u}).obj m)
          (gammaBase framedBordThree.{u} emptyBordBase m) (zeroIndex 2)).app (op ⦋0⦌) x) :=
  congrArg (fun t => t.app (op ⦋0⦌) x)
    (congrArg (fun t => t.app (op (zeroIndex 2)))
      (iteratedLoopingMap_comp_cells 1 ((framedBordThree.{u}).map f)
        (objMap_map_gammaBase framedBordThree.{u} emptyBordBase f)))

/-! ### The moved circle -/

/-- The height of the annulus moved by `1` along `x`. -/
def circleHeightMoved (q : ℝ × ℝ) : ℝ :=
  circleHeight (q.1 - 1, q.2)

/-- The point of the annulus under a point of the moved one. -/
def moveBack (x : HigherBord.Total 1 3 0) : HigherBord.Total 1 3 0 :=
  (fun _ => x.1 0 - 1, x.2)

/-- The derivative of the moved height. -/
theorem fderiv_circleHeightMoved (q v : ℝ × ℝ) :
    fderiv ℝ circleHeightMoved q v = fderiv ℝ circleHeight (q.1 - 1, q.2) v :=
  congrArg (fun D : ℝ × ℝ →L[ℝ] ℝ => D v)
    ((congrArg (fderiv ℝ · q) (funext fun p : ℝ × ℝ => congrArg circleHeight
      (Prod.ext rfl (sub_zero p.2).symm : (p.1 - 1, p.2) = p - ((1, 0) : ℝ × ℝ)))).trans
      ((fderiv_comp_sub (f := circleHeight) ((1, 0) : ℝ × ℝ)).trans
        (congrArg (fderiv ℝ circleHeight) (Prod.ext rfl (sub_zero q.2)))))

/-- A point of the moved annulus lies over one of the annulus. -/
theorem moveBack_mem {x : HigherBord.Total 1 3 0}
    (hx : x ∈ planarGraph circleIntervals circleHeightMoved) :
    moveBack x ∈ planarGraph circleIntervals circleHeight :=
  hx

/-- On the moved annulus `x` is within `1/4` of `1` and `t₀` within `1/4` of `1/2`. -/
theorem bounds_of_mem_shifted {x : HigherBord.Total 1 3 0}
    (hx : x ∈ planarGraph circleIntervals circleHeightMoved) :
    |x.1 0 - 1| < 1 / 4 ∧ 1 / 4 < x.2.1 0 ∧ x.2.1 0 < 3 / 4 :=
  abs_lt_of_circleHeight_lt_one (q := (x.1 0 - 1, x.2.1 0))
    ((show circleHeight (x.1 0 - 1, x.2.1 0) = x.2.1 1 from hx.1).trans_lt
      (mem_boxFamily_circleIntervals hx.2).2.1.2)

/-- The moved annulus is a bordism. -/
theorem isGraphBordism_shifted : IsGraphBordism circleIntervals circleHeightMoved := by
  refine ⟨contDiff_circleHeight.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd),
    ⟨2, fun x hx => ?_⟩, fun j x hx h1 h2 => ?_, fun j x hx _ _ => ?_⟩
  · have h := abs_lt.1 (bounds_of_mem_shifted hx).1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨-, ha, hb⟩ := bounds_of_mem_shifted hx
    exfalso
    fin_cases j
    · exact absurd (show x.2.1 0 ≤ 1 / 4 from h2) (by linarith)
    · exact absurd (show 3 / 4 ≤ x.2.1 0 from h1) (by linarith)
  · obtain ⟨v, hv⟩ := exists_fderiv_circleHeight_ne_zero (q := (x.1 0 - 1, x.2.1 0)) (by
      rw [show circleHeight (x.1 0 - 1, x.2.1 0) = x.2.1 1 from hx.1]
      linarith [(mem_boxFamily_circleIntervals hx.2).2.1.1])
    exact ⟨v, (fderiv_circleHeightMoved (x.1 0, x.2.1 0) v).symm ▸ hv⟩

/-- The point under a point of the moved annulus depends continuously on it. -/
theorem continuous_moveBack : Continuous moveBack := by
  unfold moveBack HigherBord.Total
  fun_prop

/-- The Lie framing is continuous on the moved annulus. -/
theorem continuous_shiftedLieForm :
    Continuous fun p :
        planarGraph circleIntervals circleHeightMoved × ((Fin 1 → ℝ) × (Fin 3 → ℝ)) =>
      lieForm (p.1.1.1 0 - 1, p.1.1.2.1 0) p.2 := by
  have hv : Continuous fun p :
      planarGraph circleIntervals circleHeightMoved × ((Fin 1 → ℝ) × (Fin 3 → ℝ)) =>
      ((⟨moveBack p.1.1, moveBack_mem p.1.2⟩, p.2) :
        planarGraph circleIntervals circleHeight × ((Fin 1 → ℝ) × (Fin 3 → ℝ))) :=
    ((continuous_moveBack.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
      continuous_snd
  simpa only [Function.comp_def, moveBack] using continuous_lieForm.comp hv

/-- The non-bounding circle moved by `1` along `x`, as a family over the point. -/
def shiftedNonBoundingSimplex : StrSimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 1 3 3 (fun i => (arrowLevel i).len) 0 :=
  planarStrSimplex circleIntervals circleHeightMoved isGraphBordism_shifted
    (fun x => lieForm (x.1.1 0 - 1, x.1.2.1 0))
    (fun x _ hu h => eq_zero_of_lieForm (moveBack_mem x.2)
      ((fderiv_circleHeightMoved (x.1.1 0, x.1.2.1 0) _).symm.trans hu) h)
    continuous_shiftedLieForm

/-- The non-bounding circle moved by `1` along `x`. -/
def shiftedNonBoundingCircle : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌ :=
  ⟨(circleIntervals, fun _ => shiftedNonBoundingSimplex.graphInf),
    ⟨1, fun _ => ⟨shiftedNonBoundingSimplex, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-! ### The pair -/

/-- A point of the bounding circle has height `x` below `1/4`. -/
theorem bounds_of_mem_boundingCircle {z} (hz : z ∈ boundingCircle.1.2 0) :
    |z.1.1.1 0| < 1 / 4 ∧ 1 / 4 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 3 / 4 := by
  obtain ⟨x, u, hx, -, rfl⟩ := (mem_graphInf_planarStrSimplex _ _ _ _ z).1 hz
  exact abs_lt_of_circleHeight_lt_one (q := (x.1 0, x.2.1 0))
    (hx.1 ▸ (mem_boxFamily_circleIntervals hx.2).2.1.2)

/-- A point of the moved circle has height `x` within `1/4` of `1`. -/
theorem bounds_of_mem_shiftedCircle {z} (hz : z ∈ shiftedNonBoundingCircle.1.2 0) :
    |z.1.1.1 0 - 1| < 1 / 4 ∧ 1 / 4 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 3 / 4 := by
  obtain ⟨x, u, hx, -, rfl⟩ := (mem_graphInf_planarStrSimplex _ _ _ _ z).1 hz
  exact bounds_of_mem_shifted hx

/-- The two circles have no point in common. -/
theorem disjoint_support_circles :
    Disjoint (GraphInf.support _ _ (boundingCircle.1.2 0))
      (GraphInf.support _ _ (shiftedNonBoundingCircle.1.2 0)) := by
  refine Set.disjoint_left.2 ?_
  rintro y ⟨z, hz, rfl⟩ ⟨z', hz', hy⟩
  have h := abs_lt.1 (bounds_of_mem_boundingCircle hz).1
  have h' := abs_lt.1 (bounds_of_mem_shiftedCircle hz').1
  have e : z'.1.1.1 0 = z.1.1.1 0 := congrArg (fun t => t.1 0) hy
  linarith

/-- The bounding circle and the moved non-bounding one, as a pair of disjoint bordisms. -/
def circlePair : (((PBordFrGamma 3 3).obj (2 : ℕ)).obj (op arrowLevel)) _⦋0⦌ :=
  ⟨(circleIntervals, ![boundingCircle.1.2 0, shiftedNonBoundingCircle.1.2 0]),
    ⟨1, Fin.forall_fin_two.2 ⟨⟨boundingCircleSimplex, rfl, rfl⟩,
      ⟨shiftedNonBoundingSimplex, rfl, rfl⟩⟩⟩,
    fun β β' h => by
      fin_cases β <;> fin_cases β'
      · exact absurd rfl h
      · exact disjoint_support_circles
      · exact disjoint_support_circles.symm
      · exact absurd rfl h⟩

/-- The pair starts and ends at the empty manifold. -/
theorem hasEmptyTupleEnds_circlePair : HasEmptyTupleEnds circlePair := by
  intro j
  funext β
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro z ⟨hz, hbox⟩
  obtain ⟨h1, h2⟩ : 1 / 4 < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 3 / 4 := by
    obtain rfl | rfl : β = (0 : Fin 2) ∨ β = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨β, rfl⟩
    · exact (bounds_of_mem_boundingCircle hz).2
    · exact (bounds_of_mem_shiftedCircle hz).2
  have h := hbox 0
  obtain rfl | rfl : j = (0 : Fin 2) ∨ j = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨j, rfl⟩
  · exact absurd (show z.1.1.2.1 0 < 1 / 4 from h.2) (by linarith)
  · exact absurd (show 3 / 4 < z.1.1.2.1 0 from h.1) (by linarith)

/-- The two circles as an object over `⟨2⟩` of the bordisms of dimensions one to three. -/
def circlePairLoop : ((framedBordLoop.{u}).obj (2 : ℕ)).Obj :=
  tupleLoopOfEmptyEnds circlePair hasEmptyTupleEnds_circlePair

/-- Its first entry is the bounding circle. -/
theorem map_segalMorphism_zero_circlePair :
    (((PBordFrGamma 3 3).map (SegalGamma.segalMorphism 2 0)).app (op arrowLevel)).app (op ⦋0⦌)
      circlePair = boundingCircle := by
  refine Subtype.ext (Prod.ext (by exact rfl) (funext fun β => Set.ext fun z => ?_))
  obtain rfl : β = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  refine Set.mem_iUnion₂.trans ⟨?_, fun h => ⟨(0 : Fin 2), rfl, h⟩⟩
  rintro ⟨i, hi, h⟩
  obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i, rfl⟩
  · exact h
  · exact absurd hi (by decide)

/-- Its second entry is the moved non-bounding circle. -/
theorem map_segalMorphism_one_circlePair :
    (((PBordFrGamma 3 3).map (SegalGamma.segalMorphism 2 1)).app (op arrowLevel)).app (op ⦋0⦌)
      circlePair = shiftedNonBoundingCircle := by
  refine Subtype.ext (Prod.ext (by exact rfl) (funext fun β => Set.ext fun z => ?_))
  obtain rfl : β = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
  refine Set.mem_iUnion₂.trans ⟨?_, fun h => ⟨(1 : Fin 2), rfl, h⟩⟩
  rintro ⟨i, hi, h⟩
  obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i, rfl⟩
  · exact absurd hi (by decide)
  · exact h

/-- The fold of the pair is the disjoint union of the two circles. -/
theorem map_fold_circlePair :
    ((((PBordFrGamma 3 3).map SegalGamma.fold).app (op arrowLevel)).app (op ⦋0⦌)
      circlePair).1.2 0 = boundingCircle.1.2 0 ∪ shiftedNonBoundingCircle.1.2 0 := by
  refine Set.ext fun z => Set.mem_iUnion₂.trans ⟨?_, ?_⟩
  · rintro ⟨i, -, h⟩
    obtain rfl | rfl : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := Fin.exists_fin_two.1 ⟨i, rfl⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨(0 : Fin 2), rfl, h⟩
    · exact ⟨(1 : Fin 2), rfl, h⟩

/-- The moved circle has the point `(x, t₀) = (9/8, 1/2)` over the middle of the other two
directions, so the union differs from the bounding circle. -/
theorem map_fold_circlePair_ne :
    (((PBordFrGamma 3 3).map SegalGamma.fold).app (op arrowLevel)).app (op ⦋0⦌) circlePair ≠
      boundingCircle := by
  intro h
  let x : HigherBord.Total 1 3 0 := (fun _ => 9 / 8, ![1 / 2, 1 / 2, 1 / 2], ExtSimplex.vertex 0)
  have hx : x ∈ planarGraph circleIntervals circleHeightMoved := by
    refine ⟨show 64 * ((9 / 8 - 1 : ℝ) ^ 2 + (1 / 2 - 1 / 2 : ℝ) ^ 2) - 1 / 2 = 1 / 2 by norm_num,
      fun i => ?_⟩
    fin_cases i <;>
      exact ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  have hz : ((x.toInf, (extendZero 1 (0 : Fin 1 → ℝ), (0 : Fin 3 → ℝ))),
      (⟨PUnit.unit, lieForm (x.1 0 - 1, x.2.1 0) 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))))) ∈ shiftedNonBoundingCircle.1.2 0 :=
    (mem_graphInf_planarStrSimplex _ _ _ _ _).2 ⟨x, 0, hx, map_zero _, rfl⟩
  have hu : ((((PBordFrGamma 3 3).map SegalGamma.fold).app (op arrowLevel)).app (op ⦋0⦌)
      circlePair).1.2 0 = boundingCircle.1.2 0 := by rw [h]
  have hz' := (hu.symm.trans map_fold_circlePair).symm.subset (Or.inr hz)
  have h' := bounds_of_mem_boundingCircle hz' 
  have h9 := abs_lt.1 h'.1
  exact absurd h9.2 (by norm_num [x, HigherBord.Total.toInf, extendZero])

/-- The cell under the image of the pair along the fold is the disjoint union of the circles. -/
theorem toCell_fold_circlePairLoop :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
        (objMap ((framedBordLoop.{u}).map SegalGamma.fold) circlePairLoop) =
      ULift.up ((((PBordFrGamma 3 3).map SegalGamma.fold).app (op arrowLevel)).app (op ⦋0⦌)
        circlePair) :=
  (toCell_map_framedBordLoop _ _).trans
    (congrArg _ (toCell_tupleLoopOfEmptyEnds circlePair hasEmptyTupleEnds_circlePair))

/-- The cell under the first projection of the pair is the bounding circle. -/
theorem toCell_segalMorphism_zero_circlePairLoop :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
        (objMap ((framedBordLoop.{u}).map (SegalGamma.segalMorphism 2 0)) circlePairLoop) =
      ULift.up boundingCircle :=
  ((toCell_map_framedBordLoop _ _).trans
    (congrArg _ (toCell_tupleLoopOfEmptyEnds circlePair hasEmptyTupleEnds_circlePair))).trans
    (congrArg ULift.up map_segalMorphism_zero_circlePair)

end HigherFusion

end
