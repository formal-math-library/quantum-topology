import Canon.Lemmas.HigherFusion.GappedBoundary.BarTopCells
import Canon.Lemmas.HigherFusion.GappedBoundary.SuspendedCategory.Space

/-!
# A category read off the top of a 3-uple simplicial space

The 3-morphisms between some of the 2-morphisms of a 3-uple simplicial space may form a category
with strict composites.  The double suspension of a category `C` gives `C` back in this way.

## Main definitions and results

* `FurtherNotions.SuspendedMorphism.Reading`: a category read off the top of a 3-uple space.
* `FurtherNotions.SuspendedMorphism.Reading.isCompositeArrow_iff`: composites are composites.
* `FurtherNotions.SuspendedMorphism.reading`: the category read off its double suspension.
-/

namespace FurtherNotions.SuspendedMorphism

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation
open CartesianMonoidalCategory MonoidalCategory
open HigherFusion HigherFusion.SuspendedCategory

noncomputable section

section General

variable {Y : NUpleSimplicialSpace.{0} 3} {a b : Y.Obj} {f g : (oneHom Y a b).Obj}
  {θ θ' θ'' : (twoHom Y f g).Obj}

/-- A map of uple spaces commutes with reindexing. -/
theorem map_app_apply {m : ℕ} {W V : NUpleSimplicialSpace.{0} m} (φ : W ⟶ V)
    {K K' : (Fin m → SimplexCategory)ᵒᵖ} (ψ : K ⟶ K') (w : (W.obj K) _⦋0⦌) :
    (V.map ψ).app (op ⦋0⦌) ((φ.app K).app (op ⦋0⦌) w) =
      (φ.app K').app (op ⦋0⦌) ((W.map ψ).app (op ⦋0⦌) w) :=
  (congrArg (fun χ => χ.app (op ⦋0⦌) w) (φ.naturality ψ)).symm

/-- The top cell `c` runs from the 2-morphism `x` to the 2-morphism `y`. -/
def Runs (V : NUpleSimplicialSpace.{0} 1) (x y : V.Obj) (c : (V.curry _⦋1⦌).Obj) : Prop :=
  ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex 0))).app (op ⦋0⦌) c =
      (V.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) x ∧
    ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op (zeroIndex 0))).app (op ⦋0⦌) c =
      (V.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) y

/-- Maps keep the ends of cells. -/
theorem Runs.map {W V : NUpleSimplicialSpace.{0} 1} (φ : W ⟶ V) {x y : W.Obj}
    {c : (W.curry _⦋1⦌).Obj} (h : Runs W x y c) :
    Runs V (objMap φ x) (objMap φ y) (objMap ((curryMap φ).app (op ⦋1⦌)) c) := by
  exact ⟨((map_app_apply φ _ _).trans (congrArg _ h.1)).trans (map_app_apply φ _ x).symm,
    ((map_app_apply φ _ _).trans (congrArg _ h.2)).trans (map_app_apply φ _ y).symm⟩

/-- With constant paths the image of the element under an arrow has its ends at the images of its
source and target. -/
theorem face_map {n : ℕ} {W V : NUpleSimplicialSpace.{0} (n + 1)}
    (hW : ∀ m, HasConstantPaths (W.obj m)) (φ : W ⟶ V) {x y : W.Obj} (t : (W.homSpace x y).Obj) :
    objMap (V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow W x y) t)) =
      (V.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) (objMap φ x) ∧
    objMap (V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow W x y) t)) =
      (V.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) (objMap φ y) := by
  have h := face_homSpaceArrow W hW x y (op (zeroIndex n)) t
  exact ⟨((map_app_apply φ _ _).trans (congrArg _ h.1)).trans (map_app_apply φ _ x).symm,
    ((map_app_apply φ _ _).trans (congrArg _ h.2)).trans (map_app_apply φ _ y).symm⟩

/-- With constant paths the cell under a 3-morphism runs from the cell under its source to the cell
under its target. -/
theorem runs_cell (hY : ∀ m, HasConstantPaths (Y.obj m))
    (ξ : ((twoHom Y f g).homSpace θ θ').Obj) :
    Runs ((Y.curry _⦋1⦌).curry _⦋1⦌) (objMap (doubleArrowMap Y f g) θ)
      (objMap (doubleArrowMap Y f g) θ') (objMap (SplitBar.cell θ θ') ξ) :=
  face_map (hasConstantPaths_homSpace _ (hasConstantPaths_homSpace Y hY a b) f g)
    (doubleArrowMap Y f g) ξ

/-- A top cell over the space of 2-morphisms that runs from the cell of `θ` to the cell of `θ'` lies
under a 3-morphism. -/
theorem exists_cell_eq (hY : ∀ m, HasConstantPaths (Y.obj m))
    (d : ((twoHom Y f g).obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌)
    (h : Runs ((Y.curry _⦋1⦌).curry _⦋1⦌) (objMap (doubleArrowMap Y f g) θ)
      (objMap (doubleArrowMap Y f g) θ')
      (((doubleArrowMap Y f g).app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) d)) :
    ∃ ξ : ((twoHom Y f g).homSpace θ θ').Obj, objMap (SplitBar.cell θ θ') ξ =
      ((doubleArrowMap Y f g).app _).app (op ⦋0⦌) d := by
  obtain ⟨ξ, hξ⟩ := exists_lift_along (doubleArrowMap Y f g) (injective_doubleArrowMap_app hY f g)
    θ θ' (op (zeroIndex 0)) d h.1 h.2
  exact ⟨ξ, congrArg (objMap ((curryMap (doubleArrowMap Y f g)).app (op ⦋1⦌))) hξ⟩

/-- Three vertices of a triangle. -/
def HasVertices (V : NUpleSimplicialSpace.{0} 1) (x y z : V.Obj) (τ : (V.curry _⦋2⦌).Obj) : Prop :=
  ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app (op (zeroIndex 0))).app (op ⦋0⦌) τ =
      (V.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) x ∧
    ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app (op (zeroIndex 0))).app (op ⦋0⦌) τ =
      (V.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) y ∧
    ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app (op (zeroIndex 0))).app (op ⦋0⦌) τ =
      (V.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) z

/-- A triangle with three given vertices lies under a composition witness. -/
theorem exists_triangleMap_eq {W : NUpleSimplicialSpace.{0} 1} {x y z : W.Obj}
    {τ : (W.curry _⦋2⦌).Obj} (h : HasVertices W x y z τ) :
    ∃ t : (W.compSpace x y z).Obj, objMap (BarNonzero.triangleMap W x y z) t = τ := by
  have hc : ∀ u : W.Obj, ((W.objPoint u).app (op (zeroIndex 0))).app (op ⦋0⦌) pointVertex =
      (W.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) u := fun u =>
    SSet.yonedaEquiv_const (X := (W.curry _⦋0⦌).obj (op (zeroIndex 0)))
      ((W.map (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋0⦌) u)
  exact hoPullback.exists_fst_app_eq _ _ τ (Prod.ext (h.1.trans (hc x).symm)
    (Prod.ext (h.2.1.trans (hc y).symm) (h.2.2.trans (hc z).symm)))

/-- A category read off the top of a 3-uple simplicial space `Y` with constant paths: its objects
are 2-morphisms, its morphisms are all top cells between these, and its composable pairs are
triangles, which lie over every space of 2-morphisms that contains an object. -/
structure Reading (C : Type) [SmallCategory C] (Y : NUpleSimplicialSpace.{0} 3) where
  /-- The 2-morphism of an object. -/
  object : C → ((Y.curry _⦋1⦌).curry _⦋1⦌).Obj
  /-- The top cell of a morphism. -/
  morphism {A B : C} : (A ⟶ B) → (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj
  /-- The triangle of a composable pair. -/
  triangle {A B D : C} : (A ⟶ B) → (B ⟶ D) → (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌).Obj
  /-- The levels have only constant paths. -/
  constantPaths (m) : HasConstantPaths (Y.obj m)
  /-- Equivalent top cells are equal. -/
  eq_of_isEquivalentObj (u v) :
    IsEquivalentObj (((Y.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) u v → u = v
  /-- A morphism runs from its source to its target. -/
  runs {A B : C} (u : A ⟶ B) :
    Runs ((Y.curry _⦋1⦌).curry _⦋1⦌) (object A) (object B) (morphism u)
  /-- Every top cell between two objects is a morphism. -/
  exists_eq {A B : C} (c) : Runs ((Y.curry _⦋1⦌).curry _⦋1⦌) (object A) (object B) c →
    ∃ u : A ⟶ B, c = morphism u
  /-- A morphism is determined by its top cell. -/
  injective {A B : C} : Function.Injective (morphism : (A ⟶ B) → _)
  /-- The vertices of a triangle. -/
  vertices {A B D : C} (u : A ⟶ B) (v : B ⟶ D) :
    HasVertices ((Y.curry _⦋1⦌).curry _⦋1⦌) (object A) (object B) (object D) (triangle u v)
  /-- The first side of a triangle. -/
  first {A B D : C} (u : A ⟶ B) (v : B ⟶ D) :
    objMap (((Y.curry _⦋1⦌).curry _⦋1⦌).curry.δ 2) (triangle u v) = morphism u
  /-- The second side of a triangle. -/
  second {A B D : C} (u : A ⟶ B) (v : B ⟶ D) :
    objMap (((Y.curry _⦋1⦌).curry _⦋1⦌).curry.δ 0) (triangle u v) = morphism v
  /-- The third side of a triangle. -/
  composite {A B D : C} (u : A ⟶ B) (v : B ⟶ D) :
    objMap (((Y.curry _⦋1⦌).curry _⦋1⦌).curry.δ 1) (triangle u v) = morphism (u ≫ v)
  /-- A triangle is determined by its first two sides. -/
  eq_triangle {A B D : C} (u : A ⟶ B) (v : B ⟶ D) (τ) :
    objMap (((Y.curry _⦋1⦌).curry _⦋1⦌).curry.δ 2) τ = morphism u →
      objMap (((Y.curry _⦋1⦌).curry _⦋1⦌).curry.δ 0) τ = morphism v → τ = triangle u v
  /-- Every object is a 2-morphism between some 1-morphisms. -/
  exists_object (A : C) : ∃ (a b : Y.Obj) (f g : (oneHom Y a b).Obj) (θ : (twoHom Y f g).Obj),
    objMap (doubleArrowMap Y f g) θ = object A
  /-- All objects lie over a space of 2-morphisms that contains one. -/
  lift_object {a b : Y.Obj} {f g : (oneHom Y a b).Obj} (θ : (twoHom Y f g).Obj) (A B : C) :
    objMap (doubleArrowMap Y f g) θ = object A →
      ∃ θ' : (twoHom Y f g).Obj, objMap (doubleArrowMap Y f g) θ' = object B
  /-- All morphisms lie over a space of 2-morphisms that contains an object. -/
  lift_morphism {a b : Y.Obj} {f g : (oneHom Y a b).Obj} (θ : (twoHom Y f g).Obj) (A : C)
    {B D : C} (u : B ⟶ D) : objMap (doubleArrowMap Y f g) θ = object A →
      ∃ d : ((twoHom Y f g).obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) _⦋0⦌,
        ((doubleArrowMap Y f g).app _).app (op ⦋0⦌) d = morphism u
  /-- All triangles lie over a space of 2-morphisms that contains an object. -/
  lift_triangle {a b : Y.Obj} {f g : (oneHom Y a b).Obj} (θ : (twoHom Y f g).Obj) (A : C)
    {B D E : C} (u : B ⟶ D) (v : D ⟶ E) : objMap (doubleArrowMap Y f g) θ = object A →
      ∃ d : ((twoHom Y f g).obj (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) _⦋0⦌,
        ((doubleArrowMap Y f g).app _).app (op ⦋0⦌) d = triangle u v

/-- The vertices of an element under a triangle. -/
theorem hasVertices_of_map (hY : ∀ m, HasConstantPaths (Y.obj m))
    (d : ((twoHom Y f g).obj (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))) _⦋0⦌)
    (h : HasVertices ((Y.curry _⦋1⦌).curry _⦋1⦌) (objMap (doubleArrowMap Y f g) θ)
      (objMap (doubleArrowMap Y f g) θ') (objMap (doubleArrowMap Y f g) θ'')
      (((doubleArrowMap Y f g).app (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).app (op ⦋0⦌) d)) :
    HasVertices (twoHom Y f g) θ θ' θ'' d := by
  have inj := injective_doubleArrowMap_app hY f g (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))
  have nat := fun {K K'} => map_app_apply (doubleArrowMap Y f g) (K := K) (K' := K')
  exact ⟨inj (((nat _ d).symm.trans h.1).trans (nat _ θ)),
    inj (((nat _ d).symm.trans h.2.1).trans (nat _ θ')),
    inj (((nat _ d).symm.trans h.2.2).trans (nat _ θ''))⟩

/-- A map sends the sides of a composition witness to the sides of the image of its triangle. -/
theorem sides {n : ℕ} {W V : NUpleSimplicialSpace.{0} (n + 1)} (φ : W ⟶ V) (x y z : W.Obj)
    (t : (W.compSpace x y z).Obj) :
    let τ := objMap ((curryMap φ).app (op ⦋2⦌)) (objMap (BarNonzero.triangleMap W x y z) t)
    objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow W x y)
        (objMap (W.compFirst x y z) t)) = objMap (V.curry.δ 2) τ ∧
      objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow W y z)
          (objMap (W.compSecond x y z) t)) = objMap (V.curry.δ 0) τ ∧
        objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (homSpaceArrow W x z)
          (objMap (W.compComposite x y z) t)) = objMap (V.curry.δ 1) τ := by
  have nat : ∀ (j : Fin 3) (e : (W.curry _⦋2⦌).Obj),
      objMap ((curryMap φ).app (op ⦋1⦌)) (objMap (W.curry.δ j) e) =
        objMap (V.curry.δ j) (objMap ((curryMap φ).app (op ⦋2⦌)) e) := fun j e =>
    congrArg (fun ψ : W.curry _⦋2⦌ ⟶ V.curry _⦋1⦌ => objMap ψ e)
      ((curryMap φ).naturality (SimplexCategory.δ j).op)
  exact ⟨(congrArg _ (congrArg (fun ψ => objMap ψ t)
      (BarNonzero.compFirst_homSpaceArrow W x y z))).trans (nat 2 _),
    (congrArg _ (congrArg (fun ψ => objMap ψ t)
      (BarNonzero.compSecond_homSpaceArrow W x y z))).trans (nat 0 _),
    (congrArg _ (congrArg (fun ψ => objMap ψ t)
      (BarNonzero.compComposite_homSpaceArrow W x y z))).trans (nat 1 _)⟩

/-- The cells under the three sides of a composition witness are the sides of the triangle under
it. -/
theorem cell_sides (t : ((twoHom Y f g).compSpace θ θ' θ'').Obj) :
    let τ := ((doubleArrowMap Y f g).app (op ((consFunctor 0).obj (⦋2⦌, zeroIndex 0)))).app (op ⦋0⦌)
      (objMap (BarNonzero.triangleMap (twoHom Y f g) θ θ' θ'') t)
    objMap (SplitBar.cell θ θ') (objMap ((twoHom Y f g).compFirst θ θ' θ'') t) =
        objMap (((Y.curry _⦋1⦌).curry _⦋1⦌).curry.δ 2) τ ∧
      objMap (SplitBar.cell θ' θ'') (objMap ((twoHom Y f g).compSecond θ θ' θ'') t) =
          objMap (((Y.curry _⦋1⦌).curry _⦋1⦌).curry.δ 0) τ ∧
        objMap (SplitBar.cell θ θ'') (objMap ((twoHom Y f g).compComposite θ θ' θ'') t) =
          objMap (((Y.curry _⦋1⦌).curry _⦋1⦌).curry.δ 1) τ :=
  sides (doubleArrowMap Y f g) θ θ' θ'' t

variable {C : Type} [SmallCategory C] (R : Reading C Y)

/-- Composition of the 3-morphisms between objects is composition in the category. -/
theorem Reading.isCompositeArrow_iff {A B D : C} (hA : objMap (doubleArrowMap Y f g) θ = R.object A)
    (hB : objMap (doubleArrowMap Y f g) θ' = R.object B)
    (hD : objMap (doubleArrowMap Y f g) θ'' = R.object D)
    {s : ((twoHom Y f g).homSpace θ θ').Obj} {v : ((twoHom Y f g).homSpace θ' θ'').Obj}
    {w : ((twoHom Y f g).homSpace θ θ'').Obj} {u₁ : A ⟶ B} {u₂ : B ⟶ D} {u₃ : A ⟶ D}
    (hs : objMap (SplitBar.cell θ θ') s = R.morphism u₁)
    (hv : objMap (SplitBar.cell θ' θ'') v = R.morphism u₂)
    (hw : objMap (SplitBar.cell θ θ'') w = R.morphism u₃) :
    IsCompositeArrow (twoHom Y f g) s v w ↔ u₁ ≫ u₂ = u₃ := by
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    obtain ⟨f1, f2, f3⟩ := cell_sides t
    have e1 := R.eq_of_isEquivalentObj _ _ (isEquivalentObj_objMap (SplitBar.cell θ θ') h1)
    have e2 := R.eq_of_isEquivalentObj _ _ (isEquivalentObj_objMap (SplitBar.cell θ' θ'') h2)
    have e3 := R.eq_of_isEquivalentObj _ _ (isEquivalentObj_objMap (SplitBar.cell θ θ'') h3)
    have h := R.eq_triangle u₁ u₂ _ (f1.symm.trans (e1.trans hs)) (f2.symm.trans (e2.trans hv))
    refine R.injective ((R.composite u₁ u₂).symm.trans ?_)
    rw [← h]
    exact f3.symm.trans (e3.trans hw)
  · rintro rfl
    obtain ⟨d, hd⟩ := R.lift_triangle θ A u₁ u₂ hA
    obtain ⟨t, ht⟩ := exists_triangleMap_eq (hasVertices_of_map (θ := θ) (θ' := θ') (θ'' := θ'')
      R.constantPaths d (by rw [hA, hB, hD, hd]; exact R.vertices u₁ u₂))
    obtain ⟨f1, f2, f3⟩ := cell_sides t
    rw [ht] at f1 f2 f3
    have e1 := SplitBar.injective_cell R.constantPaths θ θ' (f1.trans (by rw [hd, R.first, hs]))
    have e2 := SplitBar.injective_cell R.constantPaths θ' θ'' (f2.trans (by rw [hd, R.second, hv]))
    have e3 := SplitBar.injective_cell R.constantPaths θ θ'' (f3.trans (by
      rw [hd, R.composite, hw]))
    exact ⟨t, e1 ▸ isEquivalentObj_self _ _, e2 ▸ isEquivalentObj_self _ _,
      e3 ▸ isEquivalentObj_self _ _⟩

/-- An object is determined by its degenerate image. -/
theorem injective_map_toZero {n : ℕ} (V : NUpleSimplicialSpace.{0} (n + 1)) : Function.Injective
    ((V.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌)) := by
  let r : zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋0⦌, zeroIndex n) :=
    Fin.cases (𝟙 ⦋0⦌) fun _ => 𝟙 ⦋0⦌
  have h : V.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op ≫ V.map r.op = 𝟙 _ := by
    rw [← V.map_comp, ← op_comp, hom_zeroIndex_ext (r ≫ toZero _) (𝟙 _)]
    exact V.map_id _
  exact Function.LeftInverse.injective (g := (V.map r.op).app (op ⦋0⦌)) fun x =>
    congrArg (fun ψ => ψ.app (op ⦋0⦌) x) h

end General

section Suspension

variable {C : Type} [SmallCategory C] (o : C)

/-- An edge under a 1-morphism has its ends at the two objects. -/
theorem eq_point {a b : (space C o).Obj} (f : (oneHom (space C o) a b).Obj) (j : Bool)
    (hf : objMap (homSpaceArrow (space C o) a b) f = edge o j) :
    a = point o false ∧ b = point o true := by
  have h := face_homSpaceArrow (space C o) (hasConstantPaths C o) a b (op (zeroIndex 2)) f
  constructor
  · refine injective_map_toZero (space C o) (h.1.symm.trans ((congrArg _ hf).trans ?_))
    refine map_eq_map_of_flat o _ _ (edge o j) (point o false) ?_ rfl
    exact OrderHom.ext _ _ (funext fun _ => rfl)
  · refine injective_map_toZero (space C o) (h.2.symm.trans ((congrArg _ hf).trans ?_))
    refine map_eq_map_of_flat o _ _ (edge o j) (point o true) ?_ rfl
    exact OrderHom.ext _ _ (funext fun _ => rfl)

/-- A 2-morphism over the cell of an object runs between the two 1-morphisms. -/
theorem eq_edge {a b : (space C o).Obj} {f g : (oneHom (space C o) a b).Obj}
    (θ : (twoHom (space C o) f g).Obj) (A : C)
    (hθ : objMap (doubleArrowMap (space C o) f g) θ = cell o A) :
    objMap (homSpaceArrow (space C o) a b) f = edge o false ∧
      objMap (homSpaceArrow (space C o) a b) g = edge o true := by
  have h := face_map (hasConstantPaths_homSpace (space C o) (hasConstantPaths C o) a b)
    (homSpaceArrow (space C o) a b) θ
  constructor
  · refine injective_map_toZero _ (h.1.symm.trans ((congrArg _ hθ).trans ?_))
    refine map_eq_map_of_flat_snd o _ _ (cell o A) (edge o false) ?_ ?_ rfl
    · exact OrderHom.ext _ _ (funext fun _ => rfl)
    · exact OrderHom.ext _ _ (funext fun _ => rfl)
  · refine injective_map_toZero _ (h.2.symm.trans ((congrArg _ hθ).trans ?_))
    refine map_eq_map_of_flat_snd o _ _ (cell o A) (edge o true) ?_ ?_ rfl
    · exact OrderHom.ext _ _ (funext fun _ => rfl)
    · exact OrderHom.ext _ _ (funext fun _ => rfl)

/-- Every element with the cuts of a cell lies over a space of 2-morphisms that contains an
object. -/
theorem exists_lift {a b : (space C o).Obj} {f g : (oneHom (space C o) a b).Obj}
    (θ : (twoHom (space C o) f g).Obj) (A : C)
    (hθ : objMap (doubleArrowMap (space C o) f g) θ = cell o A) (K : (Fin 1 → SimplexCategory)ᵒᵖ)
    (e : ((((space C o).curry _⦋1⦌).curry _⦋1⦌).obj K) _⦋0⦌) (he : e.1.1 = cut)
    (he' : e.1.2.1 = cut) :
    ∃ t : ((twoHom (space C o) f g).obj K) _⦋0⦌,
      ((doubleArrowMap (space C o) f g).app K).app (op ⦋0⦌) t = e := by
  obtain ⟨hf, hg⟩ := eq_edge o θ A hθ
  obtain ⟨rfl, rfl⟩ := eq_point o f false hf
  exact exists_twoArrow o f g hf hg K e he he'

/-- A top cell between the 2-morphisms of two objects is a morphism between them. -/
theorem exists_eq_of_runs {A B : C} (c : ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj)
    (h : Runs (((space C o).curry _⦋1⦌).curry _⦋1⦌) (cell o A) (cell o B) c) :
    ∃ u : A ⟶ B, c.1 = (cut, cut, ComposableArrows.mk₁ u) := by
  have hs : objMap ((curryMap (shapeMap o)).app (op ⦋1⦌)) c = objMap (shapeMap o) (cell o A) :=
    (h.map (shapeMap o)).1
  have hc := h.map (chainMap o)
  obtain ⟨⟨c₀, c₁, w⟩, hw⟩ := c
  obtain ⟨A', B', u, rfl⟩ := ComposableArrows.mk₁_surjective w
  obtain rfl : c₀ = cut := congrArg Prod.fst hs
  obtain rfl : c₁ = cut := congrArg Prod.snd hs
  obtain rfl : A' = A := congrArg (fun z : ComposableArrows C 0 => z.obj 0) hc.1
  obtain rfl : B' = B := congrArg (fun z : ComposableArrows C 0 => z.obj 0) hc.2
  exact ⟨u, rfl⟩

/-- A side of a triangle of the double suspension has the same cuts and the corresponding side of
the chain. -/
theorem side_eq (j : Fin 3) (w : ComposableArrows C 2)
    (τ : ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌).Obj) (hτ : τ.1 = (cut, cut, w)) :
    (objMap ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry.δ j) τ).1 =
      (cut, cut, (nerve C).map (SimplexCategory.δ j).op w) := by
  obtain ⟨τ, h⟩ := τ
  obtain rfl : τ = (cut, cut, w) := hτ
  exact norm_of_not_flat o (m := (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌,
    (consFunctor 0).obj (⦋1⦌, zeroIndex 0))))
    (x := (cut, cut, (nerve C).map (SimplexCategory.δ j).op w)) not_flat_cut not_flat_cut

/-- A morphism is determined by its chain. -/
theorem mk₁_injective {A B : C} {u v : A ⟶ B}
    (h : ComposableArrows.mk₁ u = ComposableArrows.mk₁ v) : u = v := by
  have e := CategoryTheory.Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact e.trans ((Category.id_comp _).trans (Category.comp_id v))

/-- The sides of the chain of a composable pair. -/
theorem sides_mk₂ {A B D : C} (u : A ⟶ B) (v : B ⟶ D) :
    (nerve C).map (SimplexCategory.δ (2 : Fin 3)).op (ComposableArrows.mk₂ u v) =
        ComposableArrows.mk₁ u ∧
      (nerve C).map (SimplexCategory.δ (0 : Fin 3)).op (ComposableArrows.mk₂ u v) =
          ComposableArrows.mk₁ v ∧
        (nerve C).map (SimplexCategory.δ (1 : Fin 3)).op (ComposableArrows.mk₂ u v) =
          ComposableArrows.mk₁ (u ≫ v) :=
  ⟨ComposableArrows.ext₁ rfl rfl ((Category.comp_id u).symm.trans (Category.id_comp _).symm),
    ComposableArrows.ext₁ rfl rfl ((Category.comp_id v).symm.trans (Category.id_comp _).symm),
    ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id (u ≫ v)).symm.trans (Category.id_comp _).symm)⟩

/-- A triangle of the double suspension with two given sides is that of a composable pair. -/
theorem eq_of_sides {A B D : C} (u : A ⟶ B) (v : B ⟶ D)
    (τ : ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌).Obj)
    (h : (objMap ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry.δ 2) τ).1 =
      (cut, cut, ComposableArrows.mk₁ u))
    (h' : (objMap ((((space C o).curry _⦋1⦌).curry _⦋1⦌).curry.δ 0) τ).1 =
      (cut, cut, ComposableArrows.mk₁ v)) : τ.1 = (cut, cut, ComposableArrows.mk₂ u v) := by
  have hs : objMap ((curryMap (shapeMap o)).app (op ⦋2⦌)) τ = (cut, cut) :=
    (congrArg (fun ψ => objMap ψ τ)
      ((curryMap (shapeMap o)).naturality (SimplexCategory.δ (2 : Fin 3)).op)).symm.trans
      (Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.1) h))
  obtain ⟨⟨c₀, c₁, w⟩, hw⟩ := τ
  obtain rfl : c₀ = cut := congrArg Prod.fst hs
  obtain rfl : c₁ = cut := congrArg Prod.snd hs
  have e := congrArg (fun z => z.2.2) ((side_eq o 2 w ⟨(cut, cut, w), hw⟩ rfl).symm.trans h)
  have e' := congrArg (fun z => z.2.2) ((side_eq o 0 w ⟨(cut, cut, w), hw⟩ rfl).symm.trans h')
  obtain ⟨A', B', D', u', v', rfl⟩ := ComposableArrows.mk₂_surjective w
  obtain rfl : A' = A := congrArg (fun z : ComposableArrows C 1 => z.obj 0) e
  obtain rfl : B' = B := congrArg (fun z : ComposableArrows C 1 => z.obj 1) e
  obtain rfl : D' = D := congrArg (fun z : ComposableArrows C 1 => z.obj 1) e'
  obtain rfl := mk₁_injective ((sides_mk₂ u' v').1.symm.trans e)
  obtain rfl := mk₁_injective ((sides_mk₂ u' v').2.1.symm.trans e')
  rfl

/-- The category `C` read off its double suspension. -/
def reading : Reading C (space C o) where
  object := cell o
  morphism u := ⟨(cut, cut, ComposableArrows.mk₁ u), norm_of_not_flat o not_flat_cut not_flat_cut⟩
  triangle u v :=
    ⟨(cut, cut, ComposableArrows.mk₂ u v), norm_of_not_flat o not_flat_cut not_flat_cut⟩
  constantPaths := hasConstantPaths C o
  eq_of_isEquivalentObj _ _ h := SuspendedCategory.eq_of_isEquivalentObj o h
  runs {A B} u :=
    ⟨map_eq_map o _ _ _ (cell o A) (Prod.ext rfl (Prod.ext rfl (ComposableArrows.ext₀ rfl))),
      map_eq_map o _ _ _ (cell o B) (Prod.ext rfl (Prod.ext rfl (ComposableArrows.ext₀ rfl)))⟩
  exists_eq c h := (exists_eq_of_runs o c h).imp fun _ hu => Subtype.ext hu
  injective h := mk₁_injective (congrArg (fun z => z.2.2) (congrArg Subtype.val h))
  vertices {A B D} u v :=
    ⟨map_eq_map o _ _ _ (cell o A) (Prod.ext rfl (Prod.ext rfl (ComposableArrows.ext₀ rfl))),
      map_eq_map o _ _ _ (cell o B) (Prod.ext rfl (Prod.ext rfl (ComposableArrows.ext₀ rfl))),
      map_eq_map o _ _ _ (cell o D) (Prod.ext rfl (Prod.ext rfl (ComposableArrows.ext₀ rfl)))⟩
  first u v := Subtype.ext ((side_eq o 2 _ _ rfl).trans
    (congrArg (fun z => (cut, cut, z)) (sides_mk₂ u v).1))
  second u v := Subtype.ext ((side_eq o 0 _ _ rfl).trans
    (congrArg (fun z => (cut, cut, z)) (sides_mk₂ u v).2.1))
  composite u v := Subtype.ext ((side_eq o 1 _ _ rfl).trans
    (congrArg (fun z => (cut, cut, z)) (sides_mk₂ u v).2.2))
  eq_triangle u v τ h h' :=
    Subtype.ext (eq_of_sides o u v τ (congrArg Subtype.val h) (congrArg Subtype.val h'))
  exists_object A := by
    obtain ⟨f, hf⟩ := exists_arrow o (op (zeroIndex 2)) (edge o false) rfl
    obtain ⟨g, hg⟩ := exists_arrow o (op (zeroIndex 2)) (edge o true) rfl
    obtain ⟨θ, hθ⟩ := exists_cellArrow o f g hf hg A
    exact ⟨_, _, f, g, θ, hθ⟩
  lift_object θ A B h := exists_lift o θ A h (op (zeroIndex 1)) (cell o B) rfl rfl
  lift_morphism θ A _ _ u h := exists_lift o θ A h _ _ rfl rfl
  lift_triangle θ A _ _ _ u v h := exists_lift o θ A h _ _ rfl rfl

end Suspension

end

end FurtherNotions.SuspendedMorphism
