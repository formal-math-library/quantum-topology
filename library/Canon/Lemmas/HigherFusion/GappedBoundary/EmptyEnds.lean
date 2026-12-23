import Canon.HigherFusion.GappedBoundary.Truncation
import Canon.Lemmas.Bordism.Higher.CircleLoop

/-!
# Framed bordisms with empty ends as loops at the empty manifold

A vertex of the level `(1, 0, 0)` of the 3-framed bordisms whose two ends in the first direction
have no points is an endomorphism of the empty manifold: moving the intervals of an end linearly,
by a smooth transition, to the unit intervals is a path of empty bordisms from that end to the
empty manifold with unit intervals.  With these two paths it is an object of
`HigherFusion.framedBordLoop`.

## Main definitions

* `HigherFusion.emptyEndPath I`: the path of empty bordisms from intervals `I` to unit intervals.
* `HigherFusion.loopOfEmptyEnds p h`: the object of the looping on a vertex `p` with empty ends.
-/

open CategoryTheory Simplicial Opposite Bundle MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion

universe u

/-- The multi-index `(0, 0, 0)` of the ends of a vertex of the level `(1, 0, 0)`. -/
abbrev endIndex : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋0⦌, zeroIndex 2)

/-- The edge of empty bordisms over the intervals `I` moved to the unit intervals. -/
def emptyEndEdge (I : ∀ i : Fin 3, IntSimplex (endIndex i).len 0) :
    ((((framedBordThree.{u}).obj (1 : ℕ)).curry _⦋0⦌).obj (op (zeroIndex 2))) _⦋1⦌ :=
  ULift.up (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 1 (K := op endIndex) (L := op ⦋1⦌)
    fun i => ((I i).spatial fun _ => (0 : Fin 1)).contract ![0, 1])

/-- The path of empty bordisms from the intervals `I` to the unit intervals. -/
def emptyEndPath (I : ∀ i : Fin 3, IntSimplex (endIndex i).len 0) :
    Δ[1] ⟶ (((framedBordThree.{u}).obj (1 : ℕ)).curry _⦋0⦌).obj (op (zeroIndex 2)) :=
  SSet.yonedaEquiv.symm (emptyEndEdge I)

/-- The empty bordism over the intervals `I`, the start of the path. -/
def emptyEndVertex (I : ∀ i : Fin 3, IntSimplex (endIndex i).len 0) :
    ((((framedBordThree.{u}).obj (1 : ℕ)).curry _⦋0⦌).obj (op (zeroIndex 2))) _⦋0⦌ :=
  ULift.up (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 1 (K := op endIndex) (L := op ⦋0⦌) I)

/-- The first vertex of the path is the empty bordism over the given intervals. -/
theorem intervalVertex_zero_emptyEndPath (I : ∀ i : Fin 3, IntSimplex (endIndex i).len 0) :
    intervalVertex 0 ≫ emptyEndPath.{u} I = SSet.const (emptyEndVertex I) := by
  rw [emptyEndPath, intervalVertex_zero_comp_yonedaEquiv_symm]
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

/-- The last vertex of the path is the empty manifold with unit intervals, the base of the
looping. -/
theorem intervalVertex_one_emptyEndPath (I : ∀ i : Fin 3, IntSimplex (endIndex i).len 0) :
    intervalVertex 1 ≫ emptyEndPath.{u} I =
      (((framedBordThree.{u}).obj (1 : ℕ)).objPoint
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ))).app (op (zeroIndex 2)) := by
  rw [emptyEndPath, intervalVertex_one_comp_yonedaEquiv_symm]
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

/-- The multi-index `(1, 0, 0)` of the 1-morphisms from the empty manifold to itself. -/
abbrev arrowLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, zeroIndex 2)

/-- The operators that select the end `j` of a vertex of the level `(1, 0, 0)`. -/
abbrev endHom (j : Fin 2) : endIndex ⟶ arrowLevel :=
  (consFunctor 2).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 (zeroIndex 2))

/-- A vertex of the level `(1, 0, 0)` of the 3-framed bordisms has empty ends: the boxes over
its first and over its last interval in the first direction contain no point of it. -/
def HasEmptyEnds (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌) : Prop :=
  ∀ j : Fin 2, ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom j).op).app (op ⦋0⦌) p).1.2 =
    fun _ => ∅

/-- The end `j` of a vertex with empty ends is the start of the path from its intervals. -/
theorem map_endHom_eq_emptyEndVertex
    {p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌} (h : HasEmptyEnds p)
    (j : Fin 2) :
    ((((framedBordThree.{u}).obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app
        (op (zeroIndex 2))).app (op ⦋0⦌) (ULift.up p) =
      emptyEndVertex
        ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom j).op).app (op ⦋0⦌) p).1.1 :=
  congrArg ULift.up (Subtype.ext (Prod.ext rfl (h j)))

/-- The object of the 2-category of bordisms of dimensions one to three on a vertex with empty
ends: the vertex, with the paths of empty bordisms from its ends to the empty manifold. -/
def loopOfEmptyEnds (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌)
    (h : HasEmptyEnds p) : ((framedBordLoop.{u}).obj (1 : ℕ)).Obj :=
  SSet.yonedaEquiv
    (hoPullback.mk (SSet.const (ULift.up p)) (𝟙 Δ[0])
      (pathSpace.ofHom (lift
        (emptyEndPath.{u}
          ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom 0).op).app (op ⦋0⦌) p).1.1)
        (emptyEndPath.{u}
          ((((PBordFrGamma 3 3).obj (1 : ℕ)).map (endHom 1).op).app (op ⦋0⦌) p).1.1)))
      (Eq.symm ((pathSpace.ofHom_ev _ 0).trans ((comp_lift _ _ _).trans
        ((congrArg₂ lift
          ((intervalVertex_zero_emptyEndPath _).trans
            (congrArg SSet.const (map_endHom_eq_emptyEndVertex h 0).symm))
          ((intervalVertex_zero_emptyEndPath _).trans
            (congrArg SSet.const (map_endHom_eq_emptyEndVertex h 1).symm))).trans
          ((congrArg₂ lift (SSet.const_comp _ _).symm (SSet.const_comp _ _).symm).trans
            (comp_lift _ _ _).symm)))))
      (Eq.symm ((pathSpace.ofHom_ev _ 1).trans ((comp_lift _ _ _).trans
        ((congrArg₂ lift (intervalVertex_one_emptyEndPath _)
          (intervalVertex_one_emptyEndPath _)).trans (Category.id_comp _).symm)))))

/-- The cell under the object on a vertex is the vertex. -/
theorem toCell_loopOfEmptyEnds (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op arrowLevel)) _⦋0⦌)
    (h : HasEmptyEnds p) :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) (zeroIndex 2)).app (op ⦋0⦌)
        (loopOfEmptyEnds p h) = ULift.up p := by
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (hoPullback.mk_fst _ _ _ _ _))).trans (SSet.yonedaEquiv_const _))

end HigherFusion

end
