/-
Strict 3-simplices as simplices over given objects.
-/
import Canon.Lemmas.CobordismLurie.HomotopyBicategory.SimplexFaces
import Canon.Lemmas.StatementNotions.HomotopyBicategory.SimplexSpaceMap
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.StrictSpans

/-!
# Strict 3-simplices over given objects

A 3-simplex of the first direction of a multi-simplicial space whose faces are strict triangles is,
by constant paths, a point of the space of 3-simplices over its four vertices. The faces of this
point are the composition witnesses of the triangles, also after a map.

## Main results

* `HigherCat.exists_tetrahedron`, `HigherCat.exists_objMap_triangleMap`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open Canon.MultiSimplicialSpace (faceMap Simplices)

namespace HigherCat

open NUpleSimplicialSpace

section Point

variable {n : ℕ} {W : NUpleSimplicialSpace.{u} n}

/-- The constant space on a point. -/
abbrev pointSpace (n : ℕ) : NUpleSimplicialSpace.{u} n :=
  (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]

/-- The object of the constant space on a point. -/
def pointObj (n : ℕ) : (pointSpace.{u} n).Obj :=
  SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))

/-- A map from the constant space on a point is known by its object. -/
theorem pointSpace_hom_ext {f g : pointSpace n ⟶ W}
    (h : objMap f (pointObj n) = objMap g (pointObj n)) : f = g := by
  have h₀ : f.app (op (zeroIndex n)) = g.app (op (zeroIndex n)) := SSet.yonedaEquiv.injective h
  ext k : 2
  have hf := f.naturality (toZero k.unop).op
  have hg := g.naturality (toZero k.unop).op
  refine ((Category.id_comp _).symm.trans hf).trans
    (Eq.trans ?_ ((Category.id_comp _).symm.trans hg).symm)
  rw [h₀]

/-- Every object is the image of a point. -/
theorem exists_pointSpace_hom (p : W.Obj) :
    ∃ f : pointSpace n ⟶ W, objMap f (pointObj n) = p := by
  refine ⟨⟨fun k => SSet.const ((W.map (toZero k.unop).op).app (op ⦋0⦌) p), fun k k' φ => ?_⟩, ?_⟩
  · have h : toZero k'.unop = φ.unop ≫ toZero k.unop := hom_zeroIndex_ext _ _
    refine (Category.id_comp _).trans ?_
    rw [h, op_comp, W.map_comp]
    exact (SSet.const_comp ((W.map (toZero k.unop).op).app (op ⦋0⦌) p) (W.map φ)).symm
  · have h : toZero (zeroIndex n) = 𝟙 _ := hom_zeroIndex_ext _ _
    refine (SSet.yonedaEquiv_const ((W.map (toZero (zeroIndex n)).op).app (op ⦋0⦌) p)).trans ?_
    rw [h, op_id, W.map_id]
    rfl

end Point

section Tetrahedron

open CobordismLurie CobordismLurie.LabelledSimplex CobordismLurie.IsSegalDiagram
open StatementNotions StatementNotions.DiagramMap BraidedDualizability.BrTensModel

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {x y z t : X.Obj}

/-- The face of a simplex, as a map from the point, when it comes from an object of `W`. -/
theorem pointSpace_comp_δ {N : ℕ} {σ : Simplices X (N + 1)} {W : NUpleSimplicialSpace.{u} n}
    {ι : W ⟶ (Canon.MultiSimplicialSpace.slice X).obj (op ⦋N⦌)} {s : W.Obj} {i : Fin (N + 2)}
    (h : objMap (faceMap X i) σ = objMap ι s) {p : pointSpace n ⟶ X.curry _⦋N + 1⦌}
    {q : pointSpace n ⟶ W} (hp : objMap p (pointObj n) = objMap ((sliceIso X).hom.app _) σ)
    (hq : objMap q (pointObj n) = s) :
    p ≫ X.curry.map (SimplexCategory.δ i).op = q ≫ ι ≫ (sliceIso X).hom.app (op ⦋N⦌) := by
  refine pointSpace_hom_ext ?_
  show objMap (X.curry.map (SimplexCategory.δ i).op) (objMap p (pointObj n)) =
    objMap ((sliceIso X).hom.app (op ⦋N⦌)) (objMap ι (objMap q (pointObj n)))
  rw [hp, hq, ← h]
  exact (congrArg (objMap · σ) ((sliceIso X).hom.naturality (SimplexCategory.δ i).op)).symm

/-- The vertices of a 3-simplex that lie on a strict triangle are the vertices of the triangle. -/
theorem pointSpace_comp_vertex {i : Fin 4} {p : pointSpace n ⟶ X.curry _⦋3⦌}
    {q : pointSpace n ⟶ triSpace x y z}
    (e : p ≫ X.curry.map (SimplexCategory.δ i).op =
      q ≫ triι x y z ≫ (sliceIso X).hom.app (op ⦋2⦌)) (j : Fin 3) :
    p ≫ X.curry.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ (i.succAbove j)).op =
      X.objPoint ((![x, y, z] : Fin 3 → X.Obj) j) := by
  have h : (triι x y z ≫ (sliceIso X).hom.app (op ⦋2⦌)) ≫ vertexTuple X 2 =
    toTerminal _ ≫ objTuple X ![x, y, z] := triι_sliceIso_vertices x y z
  have h' := congrArg (fun φ => q ≫ φ ≫ tuplePr (X.curry _⦋0⦌) j) h
  simp only [Category.assoc, tupleLift_pr] at h'
  have hc : SimplexCategory.const ⦋0⦌ ⦋3⦌ (i.succAbove j) =
      SimplexCategory.const ⦋0⦌ ⦋2⦌ j ≫ SimplexCategory.δ i := by
    rw [SimplexCategory.const_comp]
    rfl
  rw [hc, op_comp, Functor.map_comp, ← Category.assoc, e]
  simp only [Category.assoc]
  rw [h', ← Category.assoc, hom_const_point_ext (q ≫ toTerminal _) (𝟙 _), Category.id_comp]

/-- A strict triangle that is a face of a 3-simplex gives the face of the 3-simplex over its
vertices. -/
theorem objMap_simplexMap_lift {i : Fin 4} {v : Fin 4 → X.Obj} {p : pointSpace n ⟶ X.curry _⦋3⦌}
    (w : p ≫ vertexTuple X 3 = 𝟙 _ ≫ objTuple X v) {s : (triSpace x y z).Obj}
    {q : pointSpace n ⟶ triSpace x y z} (hq : objMap q (pointObj n) = s)
    (e : p ≫ X.curry.map (SimplexCategory.δ i).op =
      q ≫ triι x y z ≫ (sliceIso X).hom.app (op ⦋2⦌))
    (f : triple x y z ⟶ ⟨3, v⟩) (hf : f.1 = SimplexCategory.δ i) :
    objMap (simplexMap X f) (objMap (hoPullbackFunctor.lift w) (pointObj n)) =
      objMap (triTo x y z) s := by
  rw [← hq]
  refine congrArg (objMap · (pointObj n)) (hoPullbackFunctor.lift_comp_map w (X.curry.map f.1.op)
    (𝟙 _) _ (vertexTuple_comp X _) (objTuple_comp X f) q (triι_sliceIso_vertices x y z) ?_
    (hom_const_point_ext _ _))
  rw [hf]
  exact e

/-- A 3-simplex whose faces are strict triangles is a 3-simplex over its four vertices whose faces
are the composition witnesses of these triangles. -/
theorem exists_tetrahedron (σ : Simplices X 3) (s₃ : (triSpace x y z).Obj)
    (s₀ : (triSpace y z t).Obj) (s₁ : (triSpace x z t).Obj) (s₂ : (triSpace x y t).Obj)
    (h₃ : objMap (faceMap X 3) σ = objMap (triι x y z) s₃)
    (h₀ : objMap (faceMap X 0) σ = objMap (triι y z t) s₀)
    (h₁ : objMap (faceMap X 1) σ = objMap (triι x z t) s₁)
    (h₂ : objMap (faceMap X 2) σ = objMap (triι x y t) s₂) :
    ∃ U : (simplexSpace X ![x, y, z, t]).Obj,
      objMap (simplexMap X (face₀₁₂ x y z t).map) U = objMap (triTo x y z) s₃ ∧
      objMap (simplexMap X (face₁₂₃ x y z t).map) U = objMap (triTo y z t) s₀ ∧
      objMap (simplexMap X (face₀₂₃ x y z t).map) U = objMap (triTo x z t) s₁ ∧
      objMap (simplexMap X (face₀₁₃ x y z t).map) U = objMap (triTo x y t) s₂ := by
  obtain ⟨p, hp⟩ := exists_pointSpace_hom (objMap ((sliceIso X).hom.app (op ⦋3⦌)) σ)
  obtain ⟨q₃, hq₃⟩ := exists_pointSpace_hom s₃
  obtain ⟨q₀, hq₀⟩ := exists_pointSpace_hom s₀
  obtain ⟨q₁, hq₁⟩ := exists_pointSpace_hom s₁
  obtain ⟨q₂, hq₂⟩ := exists_pointSpace_hom s₂
  have e₃ := pointSpace_comp_δ h₃ hp hq₃
  have e₀ := pointSpace_comp_δ h₀ hp hq₀
  have e₁ := pointSpace_comp_δ h₁ hp hq₁
  have e₂ := pointSpace_comp_δ h₂ hp hq₂
  have w : p ≫ vertexTuple X 3 = 𝟙 _ ≫ objTuple X ![x, y, z, t] := by
    rw [comp_tupleLift, Category.id_comp]
    refine congrArg tupleLift (funext fun i => ?_)
    refine Fin.cases (pointSpace_comp_vertex e₃ 0) (fun j => ?_) i
    exact pointSpace_comp_vertex e₀ j
  exact ⟨objMap (hoPullbackFunctor.lift w) (pointObj n),
    objMap_simplexMap_lift w hq₃ e₃ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by fin_cases i <;> rfl))),
    objMap_simplexMap_lift w hq₀ e₀ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by fin_cases i <;> rfl))),
    objMap_simplexMap_lift w hq₁ e₁ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by fin_cases i <;> rfl))),
    objMap_simplexMap_lift w hq₂ e₂ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by fin_cases i <;> rfl)))⟩

/-- The composition witnesses of strict triangles, as 2-simplices over three objects. -/
noncomputable def triangleMap {Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y) (x y z : X.Obj) :
    triSpace x y z ⟶ simplexSpace Y (triple (objMap φ x) (objMap φ y) (objMap φ z)).vert :=
  triWitness φ x y z

/-- A strict 3-simplex maps to a 3-simplex over the images of its vertices whose faces are the
witnesses of its faces. -/
theorem exists_objMap_triangleMap {Y : NUpleSimplicialSpace.{u} (n + 1)} (φ : X ⟶ Y)
    (σ : Simplices X 3) (s₃ : (triSpace x y z).Obj) (s₀ : (triSpace y z t).Obj)
    (s₁ : (triSpace x z t).Obj) (s₂ : (triSpace x y t).Obj)
    (h₃ : objMap (faceMap X 3) σ = objMap (triι x y z) s₃)
    (h₀ : objMap (faceMap X 0) σ = objMap (triι y z t) s₀)
    (h₁ : objMap (faceMap X 1) σ = objMap (triι x z t) s₁)
    (h₂ : objMap (faceMap X 2) σ = objMap (triι x y t) s₂) :
    ∃ U : (simplexSpace Y (quadruple (objMap φ x) (objMap φ y) (objMap φ z) (objMap φ t)).vert).Obj,
      objMap (simplexMap Y (face₀₁₂ _ _ _ _).map) U = objMap (triangleMap φ x y z) s₃ ∧
      objMap (simplexMap Y (face₁₂₃ _ _ _ _).map) U = objMap (triangleMap φ y z t) s₀ ∧
      objMap (simplexMap Y (face₀₂₃ _ _ _ _).map) U = objMap (triangleMap φ x z t) s₁ ∧
      objMap (simplexMap Y (face₀₁₃ _ _ _ _).map) U = objMap (triangleMap φ x y t) s₂ := by
  obtain ⟨U, e₃, e₀, e₁, e₂⟩ := exists_tetrahedron σ s₃ s₀ s₁ s₂ h₃ h₀ h₁ h₂
  have key : ∀ {a b c : X.Obj} {s : (triSpace a b c).Obj} (e : triple a b c ⟶ quadruple x y z t)
      (e' : triple (objMap φ a) (objMap φ b) (objMap φ c) ⟶ quadruple _ _ _ _), e.1 = e'.1 →
      objMap (simplexMap X e) U = objMap (triTo a b c) s →
      objMap (simplexMap Y e') (objMap (simplexSpaceMap φ (image_quadruple (objMap φ) x y z t)) U) =
        objMap (triangleMap φ a b c) s := fun {a b c s} e e' he h =>
    (congrArg (objMap · U) (simplexMap_comp_simplexSpaceMap φ (image_triple (objMap φ) a b c)
      (image_quadruple (objMap φ) x y z t) e e' he)).symm.trans
        (congrArg (objMap (compSpaceMap φ a b c)) h)
  exact ⟨_, key _ _ rfl e₃, key _ _ rfl e₀, key _ _ rfl e₁, key _ _ rfl e₂⟩

end Tetrahedron

end HigherCat
