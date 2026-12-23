import Canon.HigherCat.Adjoints
import Canon.HigherCat.Looping
import Canon.TensorCat.TC.Presentation
import Canon.Lemmas.HigherCat.BarCells
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.PathArrow

/-!
# The top cells of the threefold bar construction

In a 3-uple simplicial space whose levels with an index `0` are points the 3-morphisms between
any two 2-morphisms are the cells of the level `(1, 1, 1)`.  When these cells are labelled by a
monoid, composition adding the labels, composition of 3-morphisms is addition.  The threefold
bar construction of a commutative monoid is such a space.

## Main results

* `HigherFusion.BarNonzero.hasLabels_bar`: the bar construction has labelled cells.
* `HigherFusion.BarNonzero.HasLabels.bijective_cell`, `HasLabels.isCompositeArrow_iff`: a
  3-morphism is its label, and composition adds the labels.
-/

namespace HigherFusion.BarNonzero

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace TensorCat TensorCat.TCPresentation

noncomputable section

variable (A : Type) [AddCommMonoid A]

/-- The multi-index `(1, 1, l)`, as the iterated currying gives it. -/
abbrev cellShape (l : SimplexCategory) : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋1⦌, (consFunctor 0).obj (l, zeroIndex 0)))

/-- The label of a cell of the level `(1, 1, 1)` of the bar construction: its value on the
whole box. -/
def label (p : ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj) : A :=
  (show (barSet 3 A).obj (op (cellShape ⦋1⦌)) from p).1 (fun _ => 0) (fun _ => Fin.last _)

/-- The cube has one step in each direction. -/
theorem cellShape_len (i : Fin 3) : (cellShape ⦋1⦌ i).len = 1 := by
  fin_cases i <;> rfl

/-- The only cell of the cube. -/
def topCell : GridCell (cellShape ⦋1⦌) := fun i => ⟨0, by rw [cellShape_len]; exact Nat.zero_lt_one⟩

/-- A cell of the level `(1, 1, 1)` is its label. -/
theorem bijective_label : Function.Bijective (label A) := by
  let u : Unique (GridCell (cellShape ⦋1⦌)) :=
    { default := topCell
      uniq := fun c => funext fun i => Fin.ext (by
        have := (c i).2
        have := cellShape_len i
        show (c i : ℕ) = 0
        omega) }
  have h : label A = fun p => ((barSet.cellsEquiv A (cellShape ⦋1⦌)).trans
      (Equiv.funUnique _ A)) p := by
    funext p
    refine congrArg₂ (show (barSet 3 A).obj (op (cellShape ⦋1⦌)) from p).1 ?_ ?_ <;> funext i <;>
      fin_cases i <;> rfl
  rw [h]
  exact Equiv.bijective _

/-- The levels of the bar construction with an index `0` are points. -/
theorem subsingleton_level {m : Fin 3 → SimplexCategory} (i : Fin 3) (h : (m i).len = 0)
    (l : SimplexCategoryᵒᵖ) : Subsingleton (((bar 3 A).obj (op m)).obj l) :=
  ⟨fun a b => (barSet.eq_zero_of_len_eq_zero h a).trans (barSet.eq_zero_of_len_eq_zero h b).symm⟩

/-- The levels with an index `0` of a 3-uple simplicial space carry at most one simplex in each
dimension. -/
def IsPointBelowTop (X : NUpleSimplicialSpace.{0} 3) : Prop :=
  ∀ (m : Fin 3 → SimplexCategory) (i : Fin 3), (m i).len = 0 → ∀ l,
    Subsingleton ((X.obj (op m)).obj l)

variable {X : NUpleSimplicialSpace.{0} 3}

/-- Over a point of objects the arrows between two objects are all arrows. -/
theorem isIso_homSpaceArrow {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 1)) (x y : Y.Obj)
    (h : ∀ J l, Subsingleton (((Y.curry.obj (op ⦋0⦌)).obj J).obj l)) :
    IsIso (homSpaceArrow Y x y) := by
  have : ∀ J, IsIso ((homSpaceArrow Y x y).app J) := fun J =>
    hoPullback.isIso_fst_of_subsingleton (fun l => ⟨fun a b =>
      Prod.ext ((h J l).elim _ _) ((h J l).elim _ _)⟩) _ _
  exact NatIso.isIso_of_isIso_app _

/-- An isomorphism is bijective on objects. -/
theorem bijective_objMap {U W : NUpleSimplicialSpace.{0} 0} (φ : U ⟶ W) [IsIso φ] :
    Function.Bijective (objMap φ) :=
  ((asIso (φ.app (op (zeroIndex 0)))).app (op ⦋0⦌)).toEquiv.bijective

/-- Over points of objects and 1-morphisms the 2-morphisms are the level `(1, 1, ·)`. -/
theorem isIso_doubleArrowMap (hX : IsPointBelowTop X) {a b : X.Obj}
    (f g : (oneHom X a b).Obj) : IsIso (doubleArrowMap X f g) := by
  have h1 : IsIso (homSpaceArrow X a b) :=
    isIso_homSpaceArrow _ a b fun J l => hX _ 0 rfl l
  have h2 : IsIso ((curryMap (homSpaceArrow X a b)).app (op ⦋1⦌)) := by
    have : ∀ J, IsIso (((curryMap (homSpaceArrow X a b)).app (op ⦋1⦌)).app J) := fun J =>
      inferInstanceAs (IsIso ((homSpaceArrow X a b).app _))
    exact NatIso.isIso_of_isIso_app _
  have h3 : IsIso (homSpaceArrow (X.homSpace a b) f g) := by
    refine isIso_homSpaceArrow _ f g fun J l => ?_
    have hs := hX ((consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (⦋0⦌, J.unop))) 1 rfl l
    exact @Equiv.subsingleton _ _ ((asIso ((homSpaceArrow X a b).app
      (op ((consFunctor 1).obj (⦋0⦌, J.unop))))).app l).toEquiv hs
  unfold doubleArrowMap
  infer_instance

/-- The underlying cell of a 3-morphism. -/
abbrev cellMap {a b : X.Obj} {f g : (oneHom X a b).Obj} (θ θ' : (twoHom X f g).Obj) :
    (twoHom X f g).homSpace θ θ' ⟶ ((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌ :=
  homSpaceMap (doubleArrowMap X f g) θ θ' ≫ homSpaceArrow _ _ _

/-- The 3-morphisms are the cells of the level `(1, 1, 1)`. -/
theorem bijective_cellMap (hX : IsPointBelowTop X) {a b : X.Obj} {f g : (oneHom X a b).Obj}
    (θ θ' : (twoHom X f g).Obj) : Function.Bijective (objMap (cellMap θ θ')) := by
  have := isIso_doubleArrowMap hX f g
  have := isIso_homSpaceMap (doubleArrowMap X f g) θ θ'
  have : IsIso (homSpaceArrow ((X.curry _⦋1⦌).curry _⦋1⦌) (objMap (doubleArrowMap X f g) θ)
      (objMap (doubleArrowMap X f g) θ')) :=
    isIso_homSpaceArrow _ _ _ fun J l => hX _ 2 rfl l
  exact bijective_objMap (cellMap θ θ')

/-- A map of homotopy fibre products covers the map of the first factors. -/
theorem hoPullbackFunctor_map_app_fst {J : Type*} [Category J] {F G H F' G' H' : J ⥤ SSet.{0}}
    {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}
    (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') (j : J) :
    (hoPullbackFunctor.map a b c h₁ h₂).app j ≫ hoPullback.fst _ _ =
      hoPullback.fst _ _ ≫ a.app j := by
  dsimp only [hoPullbackFunctor.map]
  exact hoPullback.map_fst _ _ _ _ _

/-- The underlying triangle of a composition witness. -/
abbrev triangleMap {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 1)) (x y z : Y.Obj) :
    Y.compSpace x y z ⟶ Y.curry _⦋2⦌ where
  app K := hoPullback.fst _ _
  naturality K K' φ := by
    dsimp only [NUpleSimplicialSpace.compSpace, hoPullbackFunctor]
    exact hoPullback.map_fst _ _ _ _ _

/-- The first arrow of a witness is a face of its triangle. -/
theorem compFirst_homSpaceArrow {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 1)) (x y z : Y.Obj) :
    Y.compFirst x y z ≫ homSpaceArrow Y x y = triangleMap Y x y z ≫ Y.curry.δ 2 := by
  refine NatTrans.ext (funext fun K => ?_)
  exact hoPullbackFunctor_map_app_fst _ _ _ _ _ K

/-- The second arrow of a witness is a face of its triangle. -/
theorem compSecond_homSpaceArrow {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 1)) (x y z : Y.Obj) :
    Y.compSecond x y z ≫ homSpaceArrow Y y z = triangleMap Y x y z ≫ Y.curry.δ 0 := by
  refine NatTrans.ext (funext fun K => ?_)
  exact hoPullbackFunctor_map_app_fst _ _ _ _ _ K

/-- The composite of a witness is a face of its triangle. -/
theorem compComposite_homSpaceArrow {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 1))
    (x y z : Y.Obj) :
    Y.compComposite x y z ≫ homSpaceArrow Y x z = triangleMap Y x y z ≫ Y.curry.δ 1 := by
  refine NatTrans.ext (funext fun K => ?_)
  exact hoPullbackFunctor_map_app_fst _ _ _ _ _ K

/-- A map sends the sides of a witness to the faces of the image of its triangle. -/
theorem comp_faces {n : ℕ} {W V : NUpleSimplicialSpace.{0} (n + 1)} (φ : W ⟶ V) (x y z : W.Obj)
    (t : (W.compSpace x y z).Obj) :
    let τ := objMap (compSpaceMap φ x y z ≫ triangleMap _ _ _ _) t
    objMap (homSpaceMap φ x y ≫ homSpaceArrow _ _ _) (objMap (W.compFirst x y z) t) =
        objMap (V.curry.δ 2) τ ∧
      objMap (homSpaceMap φ y z ≫ homSpaceArrow _ _ _) (objMap (W.compSecond x y z) t) =
          objMap (V.curry.δ 0) τ ∧
        objMap (homSpaceMap φ x z ≫ homSpaceArrow _ _ _) (objMap (W.compComposite x y z) t) =
          objMap (V.curry.δ 1) τ := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun ψ => objMap ψ t) (show
      W.compFirst x y z ≫ homSpaceMap φ x y ≫ homSpaceArrow _ _ _ =
        (compSpaceMap φ x y z ≫ triangleMap _ _ _ _) ≫ V.curry.δ 2 by
      rw [Category.assoc, ← compFirst_homSpaceArrow, ← Category.assoc (compSpaceMap _ _ _ _),
        compSpaceMap_comp_compFirst, Category.assoc])
  · exact congrArg (fun ψ => objMap ψ t) (show
      W.compSecond x y z ≫ homSpaceMap φ y z ≫ homSpaceArrow _ _ _ =
        (compSpaceMap φ x y z ≫ triangleMap _ _ _ _) ≫ V.curry.δ 0 by
      rw [Category.assoc, ← compSecond_homSpaceArrow, ← Category.assoc (compSpaceMap _ _ _ _),
        compSpaceMap_comp_compSecond, Category.assoc])
  · exact congrArg (fun ψ => objMap ψ t) (show
      W.compComposite x y z ≫ homSpaceMap φ x z ≫ homSpaceArrow _ _ _ =
        (compSpaceMap φ x y z ≫ triangleMap _ _ _ _) ≫ V.curry.δ 1 by
      rw [Category.assoc, ← compComposite_homSpaceArrow, ← Category.assoc (compSpaceMap _ _ _ _),
        compSpaceMap_comp_compComposite, Category.assoc])

/-- Over a point of objects every triangle lies under a witness. -/
theorem exists_triangle_of_isIso {n : ℕ} {W V : NUpleSimplicialSpace.{0} (n + 1)} (φ : W ⟶ V)
    [IsIso φ] (hV : ∀ J l, Subsingleton (((V.curry.obj (op ⦋0⦌)).obj J).obj l)) (x y z : W.Obj)
    (τ : (V.curry _⦋2⦌).Obj) :
    ∃ t, objMap (compSpaceMap φ x y z ≫ triangleMap _ _ _ _) t = τ := by
  have h0 : ∀ J l, Subsingleton (((W.curry.obj (op ⦋0⦌)).obj J).obj l) := fun J l =>
    @Equiv.subsingleton _ _ ((asIso (φ.app (op ((consFunctor n).obj (⦋0⦌, J.unop))))).app
      l).toEquiv (hV J l)
  have h1 : IsIso (triangleMap W x y z) := by
    have : ∀ J, IsIso ((triangleMap W x y z).app J) := fun J =>
      hoPullback.isIso_fst_of_subsingleton (fun l => ⟨fun a b =>
        Prod.ext ((h0 J l).elim _ _) (Prod.ext ((h0 J l).elim _ _) ((h0 J l).elim _ _))⟩) _ _
    exact NatIso.isIso_of_isIso_app _
  have h2 : IsIso ((curryMap φ).app (op ⦋2⦌)) := by
    have : ∀ J, IsIso (((curryMap φ).app (op ⦋2⦌)).app J) := fun J =>
      inferInstanceAs (IsIso (φ.app _))
    exact NatIso.isIso_of_isIso_app _
  have h : compSpaceMap φ x y z ≫ triangleMap _ _ _ _ =
      triangleMap W x y z ≫ (curryMap φ).app (op ⦋2⦌) := by
    refine NatTrans.ext (funext fun K => ?_)
    exact hoPullbackFunctor_map_app_fst _ _ _ _ _ K
  rw [h]
  have : IsIso ((triangleMap W x y z ≫ (curryMap φ).app (op ⦋2⦌)).app (op (zeroIndex n))) :=
    inferInstance
  exact (((asIso ((triangleMap W x y z ≫ (curryMap φ).app (op ⦋2⦌)).app
    (op (zeroIndex n)))).app (op ⦋0⦌)).toEquiv.bijective).2 τ

/-- Equivalent cells of the top level of the bar construction are equal. -/
theorem eq_of_isEquivalentObj {u v : ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj}
    (h : IsEquivalentObj ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) u v) : u = v :=
  ((π₀DiscreteEquiv_mk _).symm.trans (congrArg (π₀DiscreteEquiv _) h)).trans
    (π₀DiscreteEquiv_mk _)

/-- The value at the middle vertex of the last direction cuts a triangle in its two sides. -/
theorem label_δ_one (τ : ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌).Obj) :
    label A (objMap ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry.δ 1) τ) =
      label A (objMap ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry.δ 2) τ) +
        label A (objMap ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry.δ 0) τ) := by
  let T := (show (barSet 3 A).obj (op (cellShape ⦋2⦌)) from τ)
  let lo : GridVertex (cellShape ⦋2⦌) := fun _ => 0
  let hi : GridVertex (cellShape ⦋2⦌) := fun _ => Fin.last _
  let y : Fin ((cellShape ⦋2⦌ 2).len + 1) := ⟨1, show 1 < 2 + 1 by omega⟩
  refine Eq.trans ?_ ((T.2.2 2 lo hi y (Fin.zero_le _) (Fin.le_last _)).trans ?_)
  · refine congrArg₂ T.1 ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  · refine congrArg₂ (· + ·) (congrArg₂ T.1 ?_ ?_) (congrArg₂ T.1 ?_ ?_) <;>
      funext i <;> fin_cases i <;> rfl

/-- Any two labels are the sides of a triangle. -/
theorem exists_triangle_label (c d : A) :
    ∃ τ : ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry _⦋2⦌).Obj,
      label A (objMap ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry.δ 2) τ) = c ∧
        label A (objMap ((((bar 3 A).curry _⦋1⦌).curry _⦋1⦌).curry.δ 0) τ) = d := by
  let w : GridCell (cellShape ⦋2⦌) → A := fun x => if (x 2 : ℕ) = 0 then c else d
  let T := (barSet.cellsEquiv A (cellShape ⦋2⦌)).symm w
  let c₀ : GridCell (cellShape ⦋2⦌) := fun i => ⟨0, by fin_cases i <;> decide⟩
  let c₁ : GridCell (cellShape ⦋2⦌) := Function.update c₀ 2 ⟨1, by decide⟩
  have h0 : T.1 c₀.low c₀.high = c := boxSum_low_high w c₀
  have h1 : T.1 c₁.low c₁.high = d := boxSum_low_high w c₁
  refine ⟨T, ?_, ?_⟩
  · refine Eq.trans ?_ h0
    refine congrArg₂ T.1 ?_ ?_ <;> funext i <;> fin_cases i <;> rfl
  · refine Eq.trans ?_ h1
    refine congrArg₂ T.1 ?_ ?_ <;> funext i <;> fin_cases i <;> rfl


variable {A}

/-- A 3-uple simplicial space whose levels with an index `0` are points and whose 3-cells are
labelled, bijectively on components, by a monoid, so that the labels of the sides of a triangle
add up to that of the composite. -/
structure HasLabels (X : NUpleSimplicialSpace.{0} 3)
    (L : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj → A) : Prop where
  /-- The levels with an index `0` are points. -/
  point : IsPointBelowTop X
  /-- A cell of the top level is its label. -/
  bijective : Function.Bijective L
  /-- Equivalent cells of the top level are equal. -/
  eq_of_equiv : ∀ u v, IsEquivalentObj (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌) u v → u = v
  /-- The labels of the two sides of a triangle add up to that of its composite. -/
  add : ∀ τ, L (objMap (((X.curry _⦋1⦌).curry _⦋1⦌).curry.δ 1) τ) =
    L (objMap (((X.curry _⦋1⦌).curry _⦋1⦌).curry.δ 2) τ) +
      L (objMap (((X.curry _⦋1⦌).curry _⦋1⦌).curry.δ 0) τ)
  /-- Every two labels are the sides of a triangle. -/
  triangle : ∀ c d : A, ∃ τ, L (objMap (((X.curry _⦋1⦌).curry _⦋1⦌).curry.δ 2) τ) = c ∧
    L (objMap (((X.curry _⦋1⦌).curry _⦋1⦌).curry.δ 0) τ) = d

/-- The labels of the bar construction. -/
theorem hasLabels_bar : HasLabels (bar 3 A) (label A) :=
  ⟨fun _ i h l => subsingleton_level A i h l, bijective_label A,
    fun _ _ h => eq_of_isEquivalentObj A h, label_δ_one A, exists_triangle_label A⟩

variable {L : (((X.curry _⦋1⦌).curry _⦋1⦌).curry _⦋1⦌).Obj → A}

/-- A 3-morphism is its label. -/
theorem HasLabels.bijective_cell (hL : HasLabels X L) {a b : X.Obj} {f g : (oneHom X a b).Obj}
    (θ θ' : (twoHom X f g).Obj) : Function.Bijective fun v => L (objMap (cellMap θ θ') v) :=
  hL.bijective.comp (bijective_cellMap hL.point θ θ')

/-- Composition of 3-morphisms adds the labels. -/
theorem HasLabels.isCompositeArrow_iff (hL : HasLabels X L) {a b : X.Obj}
    {f g : (oneHom X a b).Obj} {θ θ' θ'' : (twoHom X f g).Obj}
    (u : ((twoHom X f g).homSpace θ θ').Obj) (v : ((twoHom X f g).homSpace θ' θ'').Obj)
    (w : ((twoHom X f g).homSpace θ θ'').Obj) :
    IsCompositeArrow (twoHom X f g) u v w ↔
      L (objMap (cellMap θ θ') u) + L (objMap (cellMap θ' θ'') v) =
        L (objMap (cellMap θ θ'') w) := by
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    obtain ⟨f1, f2, f3⟩ := comp_faces (doubleArrowMap X f g) θ θ' θ'' t
    have e1 := hL.eq_of_equiv _ _ (isEquivalentObj_objMap (cellMap θ θ') h1)
    have e2 := hL.eq_of_equiv _ _ (isEquivalentObj_objMap (cellMap θ' θ'') h2)
    have e3 := hL.eq_of_equiv _ _ (isEquivalentObj_objMap (cellMap θ θ'') h3)
    rw [← e1, ← e2, ← e3, f1, f2, f3]
    exact (hL.add _).symm
  · intro h
    have := isIso_doubleArrowMap hL.point f g
    obtain ⟨τ, hu, hv⟩ := hL.triangle (L (objMap (cellMap θ θ') u))
      (L (objMap (cellMap θ' θ'') v))
    obtain ⟨t, rfl⟩ := exists_triangle_of_isIso (doubleArrowMap X f g)
      (fun J l => hL.point _ 2 rfl l) θ θ' θ'' τ
    obtain ⟨f1, f2, f3⟩ := comp_faces (doubleArrowMap X f g) θ θ' θ'' t
    have e1 := (hL.bijective_cell θ θ').1 ((congrArg L f1).trans hu)
    have e2 := (hL.bijective_cell θ' θ'').1 ((congrArg L f2).trans hv)
    have e3 := (hL.bijective_cell θ θ'').1 ((congrArg L f3).trans
      ((hL.add _).trans ((congrArg₂ (· + ·) hu hv).trans h)))
    exact ⟨t, e1 ▸ isEquivalentObj_self _ _, e2 ▸ isEquivalentObj_self _ _,
      e3 ▸ isEquivalentObj_self _ _⟩

end

end HigherFusion.BarNonzero
