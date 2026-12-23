import Canon.Lemmas.HigherFusion.Condensation.EnvelopeObjects
import Canon.Lemmas.HigherFusion.Condensation.Proofs.CompositeCondensation

/-!
# The pieces of the walking chains of bimodules

The walking chain at `(m, 0, …, 0)` has the condensations of `X_j` onto `Y_j`, with arrows `f_j` and
`g_j`, and the arrows `ν_ij` from `Y_i` to `Y_j`.

## Main definitions

* `HigherFusion.Condensation.chainX`, `HigherFusion.Condensation.chainY`: the objects.
* `HigherFusion.Condensation.chainCondensation`: the condensations.
* `HigherFusion.Condensation.chainProjection`, `HigherFusion.Condensation.chainInclusion`: the
  arrows `f_j` and `g_j`.
* `HigherFusion.Condensation.chainEdge`: the arrows `ν_ij`.

## Main results

* `HigherFusion.Condensation.arrowComp_chainEdge`: the composite of `ν₀₁` and `ν₁₂` is `ν₀₂`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} (k : Fin (n + 1) → SimplexCategory)

/-- The copies of the walking condensation in the walking chains. -/
noncomputable def chainCopies (n : ℕ) :
    vertexPoints.{u} n ⋙ tensorLeft (condensationPresentation (n + 1)) ⟶ walkingChains.{u} n :=
  (pushout.inr (vertexFacesι.{u} n)
    (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1))) :
      _ ⟶ bimoduleShape.{u} n) ≫ walkingChainsUnit.{u} n

/-- The copy at `j` of the generators of the walking condensation in the walking chain at `k`. -/
noncomputable def chainCondensation (j : ((vertexPoints.{u} n).obj k).Obj) :
    condensationPresentation.{u} (n + 1) ⟶ (walkingChains.{u} n).obj k :=
  lift (𝟙 _) (constantAt j _) ≫ (chainCopies n).app k

/-- The object `X_j` of the walking chain at `k`. -/
noncomputable def chainX (j : ((vertexPoints.{u} n).obj k).Obj) :
    ((walkingChains.{u} n).obj k).Obj :=
  objMap ((bimoduleShapeX n ≫ walkingChainsUnit.{u} n).app k) j

/-- The object `Y_j` of the walking chain at `k`. -/
noncomputable def chainY (j : ((vertexPoints.{u} n).obj k).Obj) :
    ((walkingChains.{u} n).obj k).Obj :=
  objMap ((bimoduleShapeY n ≫ walkingChainsUnit.{u} n).app k) j

/-- The condensation at `j` starts at `X_j`. -/
theorem objMap_chainCondensation_X (j : ((vertexPoints.{u} n).obj k).Obj) :
    objMap (chainCondensation k j) (condensationPresentationX (n + 1)) = chainX k j :=
  congrArg (objMap ((walkingChainsUnit.{u} n).app k)) (objMap_copies_X k j)

/-- The condensation at `j` ends at `Y_j`. -/
theorem objMap_chainCondensation_Y (j : ((vertexPoints.{u} n).obj k).Obj) :
    objMap (chainCondensation k j) (condensationPresentationY (n + 1)) = chainY k j :=
  congrArg (objMap ((walkingChainsUnit.{u} n).app k)) (objMap_copies_Y k j)

variable {k} {k' : Fin (n + 1) → SimplexCategory} (φ : k ⟶ k')

/-- A map of multi-indices carries the objects `X_j` to each other. -/
theorem objMap_chainX (j : ((vertexPoints.{u} n).obj k).Obj) :
    objMap ((walkingChains.{u} n).map φ) (chainX k j) =
      chainX k' (objMap ((vertexPoints.{u} n).map φ) j) :=
  (congrArg (fun t => objMap t j)
    ((bimoduleShapeX n ≫ walkingChainsUnit.{u} n).naturality φ)).symm

/-- A map of multi-indices carries the objects `Y_j` to each other. -/
theorem objMap_chainY (j : ((vertexPoints.{u} n).obj k).Obj) :
    objMap ((walkingChains.{u} n).map φ) (chainY k j) =
      chainY k' (objMap ((vertexPoints.{u} n).map φ) j) :=
  (congrArg (fun t => objMap t j)
    ((bimoduleShapeY n ≫ walkingChainsUnit.{u} n).naturality φ)).symm

/-- A map of multi-indices carries the condensations to each other. -/
theorem chainCondensation_map (j : ((vertexPoints.{u} n).obj k).Obj) :
    chainCondensation k j ≫ (walkingChains.{u} n).map φ =
      chainCondensation k' (objMap ((vertexPoints.{u} n).map φ) j) := by
  rw [chainCondensation, chainCondensation, Category.assoc, ← (chainCopies.{u} n).naturality,
    ← Category.assoc]
  refine congrArg (· ≫ (chainCopies.{u} n).app k') ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp
  · simp only [Functor.comp_map, curriedTensor_obj_map, Category.assoc, whiskerLeft_snd,
      lift_snd_assoc, lift_snd]
    exact toObj_comp j ((vertexPoints.{u} n).map φ)

/-- The cells in the walking chains. -/
noncomputable def chainCells (n : ℕ) : representableFunctor.{u} (n + 1) ⟶ walkingChains.{u} n :=
  (pushout.inl (vertexFacesι.{u} n)
    (vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1))) :
      _ ⟶ bimoduleShape.{u} n) ≫ walkingChainsUnit.{u} n

/-- The vertices of the cell are the objects `Y_j`. -/
theorem objMap_chainCells (v : zeroIndex (n + 1) ⟶ k) :
    objMap ((chainCells.{u} n).app k) ⟨v⟩ = chainY k ⟨(v 0).toOrderHom 0⟩ := by
  let q : ((vertexFaces.{u} n).obj k).Obj := ⟨⟨v⟩, fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩
  have h := congrArg (fun t => objMap (t.app k) q) (pushout.condition (f := vertexFacesι.{u} n)
    (g := vertexFacesCollapse n ≫ pointsAt n (condensationPresentationY (n + 1))))
  exact congrArg (objMap ((walkingChainsUnit.{u} n).app k)) h

/-- The action on classes of arrows depends only on the map. -/
theorem arrowMap_congr {X Y : NUpleSimplicialSpace.{u} (n + 1)} {f g : X ⟶ Y} (h : f = g)
    {a b : X.Obj} {a' b' : Y.Obj} (ha : objMap f a = a') (hb : objMap f b = b')
    (ha' : objMap g a = a') (hb' : objMap g b = b') :
    arrowMap f ha hb = arrowMap g ha' hb' := by
  subst h
  rfl

variable (k) in
/-- The arrow `f_j : X_j ⟶ Y_j` of the walking chain. -/
noncomputable def chainProjection (j : ((vertexPoints.{u} n).obj k).Obj) :
    ArrowClass ((walkingChains.{u} n).obj k) (chainX k j) (chainY k j) :=
  projectionClass (chainCondensation k j) (objMap_chainCondensation_X k j)
    (objMap_chainCondensation_Y k j)

variable (k) in
/-- The arrow `g_j : Y_j ⟶ X_j` of the walking chain. -/
noncomputable def chainInclusion (j : ((vertexPoints.{u} n).obj k).Obj) :
    ArrowClass ((walkingChains.{u} n).obj k) (chainY k j) (chainX k j) :=
  inclusionClass (chainCondensation k j) (objMap_chainCondensation_X k j)
    (objMap_chainCondensation_Y k j)

/-- A map of multi-indices carries the arrow `f_j` to the corresponding one. -/
theorem arrowMap_chainProjection (j : ((vertexPoints.{u} n).obj k).Obj) :
    arrowMap ((walkingChains.{u} n).map φ) (objMap_chainX φ j) (objMap_chainY φ j)
        (chainProjection k j) =
      chainProjection k' (objMap ((vertexPoints.{u} n).map φ) j) := by
  unfold chainProjection projectionClass
  rw [← arrowMap_comp (chainCondensation k j) ((walkingChains.{u} n).map φ)]
  · rw [arrowMap_congr (chainCondensation_map φ j)]
  all_goals rw [chainCondensation_map φ j]
  exacts [objMap_chainCondensation_X k' _, objMap_chainCondensation_Y k' _]

/-- A map of multi-indices carries the arrow `g_j` to the corresponding one. -/
theorem arrowMap_chainInclusion (j : ((vertexPoints.{u} n).obj k).Obj) :
    arrowMap ((walkingChains.{u} n).map φ) (objMap_chainY φ j) (objMap_chainX φ j)
        (chainInclusion k j) =
      chainInclusion k' (objMap ((vertexPoints.{u} n).map φ) j) := by
  unfold chainInclusion inclusionClass
  rw [← arrowMap_comp (chainCondensation k j) ((walkingChains.{u} n).map φ)]
  · rw [arrowMap_congr (chainCondensation_map φ j)]
  all_goals rw [chainCondensation_map φ j]
  exacts [objMap_chainCondensation_Y k' _, objMap_chainCondensation_X k' _]

section Edges

variable {m m' : ℕ}

/-- The edge `α` of the cell in the walking chain at `(m, 0, …, 0)`. -/
noncomputable def chainEdgePoint (α : ⦋1⦌ ⟶ ⦋m⦌) :
    (((walkingChains.{u} n).obj (firstIndex n ⦋m⦌)).obj (op (firstIndex n ⦋1⦌))) _⦋0⦌ :=
  (((chainCells.{u} n).app (firstIndex n ⦋m⦌)).app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌)
    ⟨firstHom n α⟩

/-- The ends of the edge `α` of the cell. -/
theorem map_firstVertex_chainEdgePoint (α : ⦋1⦌ ⟶ ⦋m⦌) (v : Fin 2) {i : Fin (m + 1)}
    (hi : α.toOrderHom v = i) :
    (((walkingChains.{u} n).obj (firstIndex n ⦋m⦌)).map (firstVertex n (a := ⦋1⦌) v).op).app
        (op ⦋0⦌) (chainEdgePoint α) = chainY (firstIndex n ⦋m⦌) ⟨i⟩ := by
  subst hi
  refine (congrArg (fun t => t.app (op ⦋0⦌) ⟨firstHom n α⟩)
    (((chainCells.{u} n).app (firstIndex n ⦋m⦌)).naturality
      (firstVertex n (a := ⦋1⦌) v).op)).symm.trans ?_
  refine Eq.trans ?_ (objMap_chainCells (firstVertex n (a := ⦋m⦌) (α.toOrderHom v)))
  exact congrArg (fun w => objMap ((chainCells.{u} n).app (firstIndex n ⦋m⦌)) ⟨w⟩)
    (firstVertex_comp_firstHom n α v)

/-- The class of the arrow `ν_ij : Y_i ⟶ Y_j` of the walking chain at `(m, 0, …, 0)`. -/
noncomputable def chainEdge (α : ⦋1⦌ ⟶ ⦋m⦌) {i j : Fin (m + 1)} (hi : α.toOrderHom 0 = i)
    (hj : α.toOrderHom 1 = j) :
    ArrowClass ((walkingChains.{u} n).obj (firstIndex n ⦋m⦌)) (chainY _ ⟨i⟩) (chainY _ ⟨j⟩) :=
  edgeClass (chainEdgePoint α) (map_firstVertex_chainEdgePoint α 0 hi)
    (map_firstVertex_chainEdgePoint α 1 hj)

/-- Two edges compose as in `⦋1⦌ ⟶ ⦋m⦌`. -/
theorem firstHom_comp {a b c : SimplexCategory} (α : a ⟶ b) (β : b ⟶ c) :
    firstHom n α ≫ firstHom n β = firstHom n (α ≫ β) := by
  refine ((consFunctor n).map_comp _ _).symm.trans (congrArg (consFunctor n).map ?_)
  exact Prod.ext rfl (Category.comp_id _)

/-- The edges of the cell correspond under a map of multi-indices. -/
theorem map_chainEdgePoint (α : ⦋1⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋m'⦌) :
    (((walkingChains.{u} n).map (firstHom n β)).app _).app (op ⦋0⦌) (chainEdgePoint α) =
      chainEdgePoint (α ≫ β) := by
  refine (congrArg (fun t => (t.app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) ⟨firstHom n α⟩)
    ((chainCells.{u} n).naturality (firstHom n β))).symm.trans ?_
  exact congrArg (fun w => (((chainCells.{u} n).app (firstIndex n ⦋m'⦌)).app
    (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) ⟨w⟩) (firstHom_comp α β)

/-- The edges `ν_ij` correspond under a map of multi-indices. -/
theorem arrowMap_chainEdge (α : ⦋1⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋m'⦌) {γ : ⦋1⦌ ⟶ ⦋m'⦌} (hγ : α ≫ β = γ)
    {i j : Fin (m + 1)} (hi : α.toOrderHom 0 = i) (hj : α.toOrderHom 1 = j) {i' j' : Fin (m' + 1)}
    (hi' : γ.toOrderHom 0 = i') (hj' : γ.toOrderHom 1 = j')
    (h₀ : objMap ((walkingChains.{u} n).map (firstHom n β)) (chainY _ ⟨i⟩) = chainY _ ⟨i'⟩)
    (h₁ : objMap ((walkingChains.{u} n).map (firstHom n β)) (chainY _ ⟨j⟩) = chainY _ ⟨j'⟩) :
    arrowMap ((walkingChains.{u} n).map (firstHom n β)) h₀ h₁ (chainEdge α hi hj) =
      chainEdge γ hi' hj' := by
  subst hγ
  exact arrowMap_edgeClass _ _ _ _ (map_chainEdgePoint α β) _ _ _ _

/-- The point of the cell in the walking chain at `(2, 0, …, 0)`. -/
noncomputable def chainTriangle (n : ℕ) :
    (((walkingChains.{u} n).obj (firstIndex n ⦋2⦌)).obj (op (firstIndex n ⦋2⦌))) _⦋0⦌ :=
  (((chainCells.{u} n).app (firstIndex n ⦋2⦌)).app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) ⟨𝟙 _⟩

/-- The edges of the triangle. -/
theorem map_firstHom_chainTriangle (α : ⦋1⦌ ⟶ ⦋2⦌) :
    (((walkingChains.{u} n).obj (firstIndex n ⦋2⦌)).map (firstHom n α).op).app (op ⦋0⦌)
      (chainTriangle n) = chainEdgePoint α := by
  refine (congrArg (fun t => t.app (op ⦋0⦌) ⟨𝟙 _⟩)
    (((chainCells.{u} n).app (firstIndex n ⦋2⦌)).naturality (firstHom n α).op)).symm.trans ?_
  exact congrArg (fun w => (((chainCells.{u} n).app (firstIndex n ⦋2⦌)).app
    (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) ⟨w⟩) (Category.comp_id (firstHom n α))

/-- The vertices of the triangle. -/
theorem map_firstVertex_chainTriangle (v : Fin 3) :
    (((walkingChains.{u} n).obj (firstIndex n ⦋2⦌)).map (firstVertex n (a := ⦋2⦌) v).op).app
      (op ⦋0⦌) (chainTriangle n) = chainY (firstIndex n ⦋2⦌) ⟨v⟩ := by
  refine (congrArg (fun t => t.app (op ⦋0⦌) ⟨𝟙 _⟩)
    (((chainCells.{u} n).app (firstIndex n ⦋2⦌)).naturality
      (firstVertex n (a := ⦋2⦌) v).op)).symm.trans ?_
  refine Eq.trans ?_ (objMap_chainCells (firstVertex n (a := ⦋2⦌) v))
  exact congrArg (fun w => objMap ((chainCells.{u} n).app (firstIndex n ⦋2⦌)) ⟨w⟩)
    (Category.comp_id (firstVertex n (a := ⦋2⦌) v))

/-- The walking chains are Segal. -/
theorem isNFoldSegal_walkingChains (k : Fin (n + 1) → SimplexCategory) :
    IsNFoldSegal ((walkingChains.{u} n).obj k) :=
  (isFreeOn_walkingChainsUnit k).1.1

/-- **The edge `ν₀₂` is the composite of `ν₀₁` and `ν₁₂`.** -/
theorem arrowComp_chainEdge :
    arrowComp (isNFoldSegal_walkingChains.{u} (firstIndex n ⦋2⦌))
        (chainEdge (SimplexCategory.δ (2 : Fin 3)) (i := 0) (j := 1) rfl rfl)
        (chainEdge (SimplexCategory.δ (0 : Fin 3)) (i := 1) (j := 2) rfl rfl) =
      chainEdge (SimplexCategory.δ (1 : Fin 3)) (i := 0) (j := 2) rfl rfl := by
  refine (congrArg₂ (arrowComp _) ?_ ?_).trans ((arrowComp_edgeClass _ (chainTriangle n)
    (map_firstVertex_chainTriangle 0) (map_firstVertex_chainTriangle 1)
    (map_firstVertex_chainTriangle 2)).trans ?_)
  exacts [edgeClass_congr (map_firstHom_chainTriangle _).symm _ _ _ _,
    edgeClass_congr (map_firstHom_chainTriangle _).symm _ _ _ _,
    edgeClass_congr (map_firstHom_chainTriangle _) _ _ _ _]

end Edges

end HigherFusion.Condensation
