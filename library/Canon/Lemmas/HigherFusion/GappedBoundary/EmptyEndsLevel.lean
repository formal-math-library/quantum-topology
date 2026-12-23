import Canon.Lemmas.HigherFusion.GappedBoundary.EmptyEnds

/-!
# Cells with empty ends in the bordisms of dimensions one to three

A vertex of a level `(1, k₀, k₁)` of the 3-framed bordisms whose two ends in the first direction
have no points is a cell of multi-index `(k₀, k₁)` of `HigherFusion.framedBordLoop`: the paths
from its ends to the empty manifold move their intervals linearly to the unit intervals.  For
`k = (0, 0)` these are the objects `HigherFusion.loopOfEmptyEnds`.

## Main definitions

* `HigherFusion.HasEmptyEndsAt p`: the vertex `p` has empty ends in the first direction.
* `HigherFusion.loopCellOfEmptyEnds p h`: the cell of the looping on such a vertex.
-/

open CategoryTheory Simplicial Opposite Bundle MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace HigherFusion

universe u

variable {k : Fin 2 → SimplexCategory}

/-- The edge of empty bordisms over the intervals `I` moved to the unit intervals. -/
def emptyFaceEdge (I : ∀ i : Fin 3, IntSimplex (((consFunctor 2).obj (⦋0⦌, k)) i).len 0) :
    ((((framedBordThree.{u}).obj (1 : ℕ)).curry _⦋0⦌).obj (op k)) _⦋1⦌ :=
  ULift.up (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 1 (K := op ((consFunctor 2).obj (⦋0⦌, k)))
    (L := op ⦋1⦌) fun i => ((I i).spatial fun _ => (0 : Fin 1)).contract ![0, 1])

/-- The path of empty bordisms from the intervals `I` to the unit intervals. -/
def emptyFacePath (I : ∀ i : Fin 3, IntSimplex (((consFunctor 2).obj (⦋0⦌, k)) i).len 0) :
    Δ[1] ⟶ (((framedBordThree.{u}).obj (1 : ℕ)).curry _⦋0⦌).obj (op k) :=
  SSet.yonedaEquiv.symm (emptyFaceEdge I)

/-- The empty bordism over the intervals `I`, the start of the path. -/
def emptyFaceVertex (I : ∀ i : Fin 3, IntSimplex (((consFunctor 2).obj (⦋0⦌, k)) i).len 0) :
    ((((framedBordThree.{u}).obj (1 : ℕ)).curry _⦋0⦌).obj (op k)) _⦋0⦌ :=
  ULift.up (PBordStrGamma.emptySimplex (EuclideanSpace ℝ (Fin 3))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 3))) 3 1 (K := op ((consFunctor 2).obj (⦋0⦌, k)))
    (L := op ⦋0⦌) I)

/-- The first vertex of the path is the empty bordism over the given intervals. -/
theorem intervalVertex_zero_emptyFacePath
    (I : ∀ i : Fin 3, IntSimplex (((consFunctor 2).obj (⦋0⦌, k)) i).len 0) :
    intervalVertex 0 ≫ emptyFacePath.{u} I = SSet.const (emptyFaceVertex I) := by
  rw [emptyFacePath, intervalVertex_zero_comp_yonedaEquiv_symm]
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
theorem intervalVertex_one_emptyFacePath
    (I : ∀ i : Fin 3, IntSimplex (((consFunctor 2).obj (⦋0⦌, k)) i).len 0) :
    intervalVertex 1 ≫ emptyFacePath.{u} I =
      (((framedBordThree.{u}).obj (1 : ℕ)).objPoint
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ))).app (op k) := by
  rw [emptyFacePath, intervalVertex_one_comp_yonedaEquiv_symm]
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

/-- The end `j` in the first direction of a vertex of the level `(1, k₀, k₁)`. -/
def faceAt (j : Fin 2)
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, k)))) _⦋0⦌) :
    (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋0⦌, k)))) _⦋0⦌ :=
  (((PBordFrGamma 3 3).obj (1 : ℕ)).map
    ((consFunctor 2).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 k) :
      (⦋0⦌, k) ⟶ (⦋1⦌, k))).op).app (op ⦋0⦌) p

/-- A vertex of the level `(1, k₀, k₁)` has empty ends in the first direction: its two faces
there contain no point of it. -/
def HasEmptyEndsAt
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, k)))) _⦋0⦌) : Prop :=
  ∀ j : Fin 2, (faceAt j p).1.2 = fun _ => ∅

/-- The face `j` of a vertex with empty ends is the start of the path from its intervals. -/
theorem map_const_eq_emptyFaceVertex
    {p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, k)))) _⦋0⦌}
    (h : HasEmptyEndsAt p) (j : Fin 2) :
    ((((framedBordThree.{u}).obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app
        (op k)).app (op ⦋0⦌) (ULift.up p) = emptyFaceVertex (faceAt j p).1.1 :=
  congrArg ULift.up (Subtype.ext (Prod.ext rfl (h j)))

/-- The cell of the 2-category of bordisms of dimensions one to three on a vertex with empty
ends in the first direction: the vertex, with the paths of empty bordisms from its ends to the
empty manifold. -/
def loopCellOfEmptyEnds
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, k)))) _⦋0⦌)
    (h : HasEmptyEndsAt p) : (((framedBordLoop.{u}).obj (1 : ℕ)).obj (op k)) _⦋0⦌ :=
  SSet.yonedaEquiv
    (hoPullback.mk (SSet.const (ULift.up p)) (𝟙 Δ[0])
      (pathSpace.ofHom (lift (emptyFacePath.{u} (faceAt 0 p).1.1)
        (emptyFacePath.{u} (faceAt 1 p).1.1)))
      (Eq.symm ((pathSpace.ofHom_ev _ 0).trans ((comp_lift _ _ _).trans
        ((congrArg₂ lift
          ((intervalVertex_zero_emptyFacePath _).trans
            (congrArg SSet.const (map_const_eq_emptyFaceVertex h 0).symm))
          ((intervalVertex_zero_emptyFacePath _).trans
            (congrArg SSet.const (map_const_eq_emptyFaceVertex h 1).symm))).trans
          ((congrArg₂ lift (SSet.const_comp _ _).symm (SSet.const_comp _ _).symm).trans
            (comp_lift _ _ _).symm)))))
      (Eq.symm ((pathSpace.ofHom_ev _ 1).trans ((comp_lift _ _ _).trans
        ((congrArg₂ lift (intervalVertex_one_emptyFacePath _)
          (intervalVertex_one_emptyFacePath _)).trans (Category.id_comp _).symm)))))

/-- The cell under the cell on a vertex is the vertex. -/
theorem toCell_loopCellOfEmptyEnds
    (p : (((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op ((consFunctor 2).obj (⦋1⦌, k)))) _⦋0⦌)
    (h : HasEmptyEndsAt p) :
    (iteratedLooping.toCell 1 ((framedBordThree.{u}).obj (1 : ℕ))
        (gammaBase framedBordThree.{u} emptyBordBase (1 : ℕ)) k).app (op ⦋0⦌)
        (loopCellOfEmptyEnds p h) = ULift.up p :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
      (hoPullback.mk_fst _ _ _ _ _))).trans (SSet.yonedaEquiv_const _))

end HigherFusion

end
