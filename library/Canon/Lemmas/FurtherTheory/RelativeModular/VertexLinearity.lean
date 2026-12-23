/-
Cut graphs are linear in the vectors at their vertices.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJInvariance

/-!
# Cut graphs and the vectors at their vertices

The morphism of a drawing is linear in the vector at one of its vertices, and so is the number of a
cut graph when the colour of the edge that is cut is simple.

## Main results

* `FurtherTheory.exists_linearMap_vertex`: the morphism of a layer with one vertex.
* `FurtherTheory.exists_linearMap_cutValue`: the number of a cut graph and its lower part.
* `FurtherTheory.exists_bilinear_cutValue`: the number of a cut graph with two lowest vertices.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace FurtherTheory

open PivotalCategoryB TensorCat ModifiedTrace

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C]

variable (k) in
/-- The morphism of a layer with one vertex is linear in the vector at the vertex. -/
theorem exists_linearMap_vertex (p q a b l : List (C × Bool))
    (ha : p ++ ([] ++ q) = a) (hb : p ++ (l ++ q) = b) :
    ∃ F : (𝟙_ C ⟶ rowObj (endRow id l)) →ₗ[k]
        ((denote (graphCoupons C)).obj (drawingRow (graphCoupons C) a) ⟶
          (denote (graphCoupons C)).obj (drawingRow (graphCoupons C) b)),
      ∀ x, (denote (graphCoupons C)).map
        (drawingLayer (graphCoupons C) p (.inl ⟨l, x⟩) q a b ha hb) = F x := by
  have h₁ : (denote (graphCoupons C)).obj (drawingRow (graphCoupons C) a) =
      rowObj (endRow id p ++ ([] ++ endRow id q)) := by
    subst ha
    exact congrArg rowObj List.map_append
  have h₂ : rowObj (endRow id p ++ (endRow id l ++ endRow id q)) =
      (denote (graphCoupons C)).obj (drawingRow (graphCoupons C) b) := by
    subst hb
    exact congrArg rowObj ((List.map_append.trans (congrArg _ List.map_append)).symm)
  refine ⟨
    { toFun := fun x => eqToHom h₁ ≫ ((rowAppend (endRow id p) ([] ++ endRow id q)).hom ≫
        rowObj (endRow id p) ◁ ((rowAppend [] (endRow id q)).hom ≫ x ▷ rowObj (endRow id q) ≫
          (rowAppend (endRow id l) (endRow id q)).inv) ≫
        (rowAppend (endRow id p) (endRow id l ++ endRow id q)).inv) ≫ eqToHom h₂
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }, fun x => value_map_toPath _ _⟩

/-- The number of a cut graph is linear in the morphism of the part below the cut. -/
theorem exists_linearMap_cutValue (d : C → k) {before after : List (C × Bool)} {edge : C × Bool}
    (hs : IsSimple k (signedEnd id edge))
    (U : drawingRow (graphCoupons C) (before ++ edge :: after) ⟶ drawingRow (graphCoupons C) []) :
    ∃ F : ((denote (graphCoupons C)).obj (drawingRow (graphCoupons C) []) ⟶
        (denote (graphCoupons C)).obj
          (drawingRow (graphCoupons C) (before ++ edge :: after))) →ₗ[k] k,
      ∀ L, MarkedDrawing.cutValue k d { before, edge, after, lower := L, upper := U } =
        F ((denote (graphCoupons C)).map L) := by
  let P : (drawingRow (graphCoupons C) [] ⟶
      drawingRow (graphCoupons C) (before ++ edge :: after)) → MarkedDrawing C := fun L =>
    { before, edge, after, lower := L, upper := U }
  let i : (denote (graphCoupons C)).obj (drawingRow (graphCoupons C) (before ++ edge :: after)) ≅
      rowObj (endRow id before) ⊗ (signedEnd id edge ⊗ rowObj (endRow id after)) :=
    eqToIso (congrArg rowObj List.map_append) ≪≫
    rowAppend (endRow id before) (endRow id (edge :: after)) ≪≫
    whiskerLeftIso _ (rowAppend [signedEnd id edge] (endRow id after))
  refine ⟨
    { toFun := fun z => d edge.1 * endScalar k (partialTracePlus pivotalNatIso
        (partialTraceMinus pivotalNatIso (i.inv ≫ ((denote (graphCoupons C)).map U ≫ z) ≫ i.hom)))
      map_add' := fun z z' => ?_
      map_smul' := fun c z => ?_ }, fun L => rfl⟩
  · rw [← mul_add, ← hs.endScalar_add]
    simp [partialTracePlus, partialTraceMinus]
  · rw [RingHom.id_apply, smul_eq_mul, mul_left_comm, ← hs.endScalar_smul c]
    simp [partialTracePlus, partialTraceMinus]

/-- The number of a cut graph with two vertices that lie below all other pieces is bilinear in the
vectors at these vertices. -/
theorem exists_bilinear_cutValue (d : C → k) {before after : List (C × Bool)} {edge : C × Bool}
    (hs : IsSimple k (signedEnd id edge)) (p₁ q₁ l₁ p₂ q₂ l₂ a b : List (C × Bool))
    (h₁ : p₁ ++ ([] ++ q₁) = []) (h₂ : p₁ ++ (l₁ ++ q₁) = a) (h₃ : p₂ ++ ([] ++ q₂) = a)
    (h₄ : p₂ ++ (l₂ ++ q₂) = b)
    (R : drawingRow (graphCoupons C) b ⟶ drawingRow (graphCoupons C) (before ++ edge :: after))
    (U : drawingRow (graphCoupons C) (before ++ edge :: after) ⟶ drawingRow (graphCoupons C) []) :
    ∃ F : (𝟙_ C ⟶ rowObj (endRow id l₁)) →ₗ[k] (𝟙_ C ⟶ rowObj (endRow id l₂)) →ₗ[k] k,
      ∀ x y, MarkedDrawing.cutValue k d
        { before, edge, after
          lower := drawingLayer (graphCoupons C) p₁ (.inl ⟨l₁, x⟩) q₁ [] a h₁ h₂ ≫
            drawingLayer (graphCoupons C) p₂ (.inl ⟨l₂, y⟩) q₂ a b h₃ h₄ ≫ R
          upper := U } = F x y := by
  obtain ⟨F₁, hF₁⟩ := exists_linearMap_vertex k p₁ q₁ [] a l₁ h₁ h₂
  obtain ⟨F₂, hF₂⟩ := exists_linearMap_vertex k p₂ q₂ a b l₂ h₃ h₄
  obtain ⟨G, hG⟩ := exists_linearMap_cutValue d hs U
  refine ⟨LinearMap.mk₂ k (fun x y => G (F₁ x ≫ F₂ y ≫ (denote (graphCoupons C)).map R))
    (by simp) (by simp) (by simp) (by simp), fun x y => ?_⟩
  rw [hG, Functor.map_comp, Functor.map_comp, hF₁, hF₂]
  rfl

end FurtherTheory
