/-
Double loops with degrees that add up have no super braiding.
-/
import Canon.HigherCat.GammaSmash
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.FurtherNotions.CircleModels.AdditiveComparisons
import Canon.Lemmas.FurtherNotions.CircleModels.StrictLoops

/-!
# Double loops with additive degrees

In a multiple simplicial space with one object and one arrow the double loops may have degrees, the
integers modulo `2`, that determine them and add up under both compositions. Two grids with the same
rows and columns but odd cells on different diagonals then show that the double loops are not the
labelled objects of a bicharacter in which two odd objects have a braiding with a sign.

* `FurtherNotions.CircleModels.LevelDegrees X`: additive degrees of the levels of `X`.
* `FurtherNotions.CircleModels.LevelDegrees.bicharacter_eq_zero`: the braiding has no sign.
-/

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace FurtherNotions.CircleModels

/-- The cells of an `a` by `b` grid. -/
abbrev cells (a b : SimplexCategory) : SegalGamma := (b.len * (a.len * 1) : ℕ)

/-- The composition of the cells of a grid in the second direction. -/
def cellsSecond (a : SimplexCategory) {b b' : SimplexCategory} (ψ : b' ⟶ b) :
    cells a b ⟶ cells a b' :=
  (SegalGamma.smashRight.obj ((a.len * 1 : ℕ) : SegalGamma)).map (SegalGamma.ofSimplex.map ψ.op)

/-- The composition of the cells of a grid in the first direction. -/
def cellsFirst {a a' : SimplexCategory} (φ : a' ⟶ a) (b : SimplexCategory) :
    cells a b ⟶ cells a' b :=
  (SegalGamma.smashRight.map ((SegalGamma.smashRight.obj (1 : ℕ)).map
    (SegalGamma.ofSimplex.map φ.op))).app (b.len : ℕ)

variable {n : ℕ}

/-- An isomorphism is bijective on the objects of homotopy categories. -/
theorem bijective_hoCat_map_obj {Z Z' : NUpleSimplicialSpace.{u} (n + 1)} {p : Z ⟶ Z'}
    (h : IsIso p) : Function.Bijective (hoCat.map p).obj := by
  refine Function.bijective_iff_has_inverse.2
    ⟨(hoCat.map (inv p)).obj, fun T => ?_, fun T => ?_⟩
  · rw [← Functor.comp_obj, ← hoCat.map_comp, IsIso.hom_inv_id, hoCat.map_id]
    rfl
  · rw [← Functor.comp_obj, ← hoCat.map_comp, IsIso.inv_hom_id, hoCat.map_id]
    rfl

/-- The objects of a commutative square of homotopy categories. -/
theorem hoCat_map_obj_congr {Z Z₁ Z₂ Z' : NUpleSimplicialSpace.{u} (n + 1)} {f : Z ⟶ Z₁}
    {g : Z₁ ⟶ Z'} {k : Z ⟶ Z₂} {l : Z₂ ⟶ Z'} (h : f ≫ g = k ≫ l) (T : hoCat Z) :
    (hoCat.map g).obj ((hoCat.map f).obj T) = (hoCat.map l).obj ((hoCat.map k).obj T) := by
  rw [← Functor.comp_obj, ← Functor.comp_obj, ← hoCat.map_comp, ← hoCat.map_comp, h]

/-- Additive degrees of the cells of a multiple simplicial space: an object of a level is the family
of the degrees of its cells, and composition adds them. -/
structure LevelDegrees (X : NUpleSimplicialSpace.{0} (n + 3)) where
  /-- The degrees of the cells of an object of a level. -/
  deg : ∀ a b, hoCat (level X a b) → Fin (cells a b) → ZMod 2
  bijective : ∀ a b, Function.Bijective (deg a b)
  first : ∀ {a a' : SimplexCategory} (φ : a' ⟶ a) (b : SimplexCategory)
    (T : hoCat (level X a b)), deg a' b ((hoCat.map (levelFirst X φ b)).obj T) =
      gammaPush (cellsFirst φ b).hom.toFun (deg a b T)
  second : ∀ (a : SimplexCategory) {b b' : SimplexCategory} (ψ : b' ⟶ b)
    (T : hoCat (level X a b)), deg a b' ((hoCat.map (levelSecond X a ψ)).obj T) =
      gammaPush (cellsSecond a ψ).hom.toFun (deg a b T)

namespace LevelDegrees

variable {X : NUpleSimplicialSpace.{0} (n + 3)} (D : LevelDegrees X) (x : X.Obj)

/-- The degree of a double loop. -/
def cell (T : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x))) : ZMod 2 :=
  D.deg ⦋1⦌ ⦋1⦌ ((hoCat.map (cellFst X x)).obj T) (0 : Fin 1)

/-- The degrees of a chain of double loops. -/
def column (a : SimplexCategory) (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)) :
    Fin (cells ⦋1⦌ a) → ZMod 2 :=
  D.deg ⦋1⦌ a ((hoCat.map (columnFst X x a)).obj T)

/-- The degrees of a grid of double loops. -/
def grid (a b : SimplexCategory) (T : hoCat (gridSpace X x a b)) : Fin (cells a b) → ZMod 2 :=
  D.deg a b ((hoCat.map (gridFst X x a b)).obj T)

/-- The degree of an edge of a chain is the sum of the degrees of the double loops that it
composes. -/
theorem cell_chainEdge {a : SimplexCategory} (f : ⦋1⦌ ⟶ a)
    (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)) :
    D.cell x ((hoCat.map (chainEdge (X.idHom x) f)).obj T) =
      gammaPush (k := 1) (cellsSecond ⦋1⦌ f).hom.toFun (D.column x a T) 0 := by
  unfold cell
  rw [hoCat_map_obj_congr (chainEdge_comp_cellFst X x f) T, D.second]
  rfl

/-- The degrees of a column of a grid are the sums of the degrees of the cells that it composes. -/
theorem column_gridColumn {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (T : hoCat (gridSpace X x a b)) :
    D.column x b ((hoCat.map (gridColumn X x f)).obj T) =
      gammaPush (cellsFirst f b).hom.toFun (D.grid x a b T) := by
  unfold column
  rw [hoCat_map_obj_congr (gridColumn_comp_columnFst X x f) T, D.first]
  rfl

/-- The degrees of the image of a grid are the sums of the degrees of the cells that are
composed. -/
theorem grid_gridMap {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b)
    (T : hoCat (gridSpace X x a b)) :
    D.grid x a' b' ((hoCat.map (gridMap X x φ ψ)).obj T) =
      gammaPush (cellsSecond a' ψ).hom.toFun
        (gammaPush (cellsFirst φ b).hom.toFun (D.grid x a b T)) := by
  unfold grid
  rw [hoCat_map_obj_congr (gridMap_comp_gridFst X x φ ψ) T, hoCat.map_comp, Functor.comp_obj,
    D.second, D.first]

/-- The degrees of a subchain of a chain of double loops are sums of the degrees of the chain. -/
theorem column_endChainsMap {a a' : SimplexCategory} (ψ : a' ⟶ a)
    (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) a)) :
    D.column x a' ((hoCat.map (endChainsMap (X.idHom x) ψ)).obj T) =
      gammaPush (cellsSecond ⦋1⦌ ψ).hom.toFun (D.column x a T) := by
  have h : endChainsMap (X.idHom x) ψ ≫ columnFst X x a' =
      columnFst X x a ≫ levelSecond X ⦋1⦌ ψ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ rowFst X x a')
      (endChainsMap_comp_chainsFst _ ψ)).trans ((Category.assoc _ _ _).trans
        ((congrArg (chainsFst _ a ≫ ·) (map_comp_rowFst X x ψ)).trans
          (Category.assoc _ _ _).symm)))
  unfold column
  rw [hoCat_map_obj_congr h T, D.second]

variable (h₀ : ∀ j, IsTerminal ((X.curry.obj (op ⦋0⦌)).obj j))
  (h₁ : ∀ a j, IsTerminal ((level X a ⦋0⦌).obj j))

include h₀ h₁

/-- A double loop is determined by its degree. -/
theorem cell_injective : Function.Injective (D.cell x) := fun T T' h =>
  (bijective_hoCat_map_obj (isIso_cellFst X x h₀ h₁)).1 ((D.bijective _ _).1
    (funext fun i : Fin 1 => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact h))

/-- A chain of double loops is determined by its degrees. -/
theorem column_injective (a : SimplexCategory) : Function.Injective (D.column x a) :=
  (D.bijective _ _).1.comp (bijective_hoCat_map_obj (isIso_columnFst X x h₀ h₁ a)).1

/-- The grids are the families of degrees of their cells. -/
theorem grid_bijective (a b : SimplexCategory) : Function.Bijective (D.grid x a b) :=
  (D.bijective _ _).comp (bijective_hoCat_map_obj (isIso_gridFst X x h₀ h₁ a b))

variable {x} {b : ZMod 2 →+ ZMod 2 →+ ZMod 2}

/-- Comparisons read an even double loop as an even object. -/
theorem deg_realize_of_eq_zero
    (C : EndComparisons (X.homSpace x x) (X.idHom x) (Labelled b))
    {T : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x))} (hT : D.cell x T = 0) :
    (C.realize.obj T).deg = 0 := by
  let S : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋0⦌) := hoCat.mk (idChain _ _ _)
  have hS : D.cell x
      ((hoCat.map (chainEdge (X.idHom x) (SimplexCategory.σ (0 : Fin 1)))).obj S) = 0 := by
    rw [D.cell_chainEdge]
    rfl
  rw [D.cell_injective x h₀ h₁ (hT.trans hS.symm)]
  exact (C.unitIso.hom.app S).2.symm

/-- Comparisons read a double loop as an object of the same degree. -/
theorem deg_realize (C : EndComparisons (X.homSpace x x) (X.idHom x) (Labelled b))
    (T : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x))) :
    (C.realize.obj T).deg = D.cell x T := by
  have key : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  obtain hT | hT := key (D.cell x T)
  · rw [hT, D.deg_realize_of_eq_zero h₀ h₁ C hT]
  · have := C.isEquivalence
    have e : (C.realize.obj (C.realize.objPreimage ⟨1⟩)).deg = 1 :=
      (C.realize.objObjPreimageIso ⟨1⟩).hom.2
    obtain hT' | hT' := key (D.cell x (C.realize.objPreimage ⟨1⟩))
    · exact absurd ((D.deg_realize_of_eq_zero h₀ h₁ C hT').symm.trans e) (by decide)
    · rw [D.cell_injective x h₀ h₁ (hT.trans hT'.symm), e, hT']

/-- Rows of two grids are equal if the sums of the degrees of their cells are. -/
theorem row_eq (T T' : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) (ψ ψ' : ⦋1⦌ ⟶ ⦋2⦌)
    (h : gammaPush (cellsSecond ⦋2⦌ ψ).hom.toFun
        (gammaPush (cellsFirst (𝟙 ⦋2⦌) ⦋2⦌).hom.toFun (D.grid x ⦋2⦌ ⦋2⦌ T)) =
      gammaPush (cellsSecond ⦋2⦌ ψ').hom.toFun
        (gammaPush (cellsFirst (𝟙 ⦋2⦌) ⦋2⦌).hom.toFun (D.grid x ⦋2⦌ ⦋2⦌ T'))) :
    (hoCat.map (gridMap X x (𝟙 ⦋2⦌) ψ)).obj T = (hoCat.map (gridMap X x (𝟙 ⦋2⦌) ψ')).obj T' :=
  (D.grid_bijective x h₀ h₁ ⦋2⦌ ⦋1⦌).1
    ((D.grid_gridMap x (𝟙 ⦋2⦌) ψ T).trans (h.trans (D.grid_gridMap x (𝟙 ⦋2⦌) ψ' T').symm))

/-- Columns of two grids are equal if the sums of the degrees of their cells are. -/
theorem column_eq (T T' : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) (φ φ' : ⦋1⦌ ⟶ ⦋2⦌)
    (h : gammaPush (cellsFirst φ ⦋2⦌).hom.toFun (D.grid x ⦋2⦌ ⦋2⦌ T) =
      gammaPush (cellsFirst φ' ⦋2⦌).hom.toFun (D.grid x ⦋2⦌ ⦋2⦌ T')) :
    (hoCat.map (gridColumn X x φ)).obj T = (hoCat.map (gridColumn X x φ')).obj T' :=
  D.column_injective x h₀ h₁ ⦋2⦌
    ((D.column_gridColumn x φ T).trans (h.trans (D.column_gridColumn x φ' T').symm))

/-- Comparisons compose an even double loop with any other one alike, on both sides. -/
theorem exists_label_tensorIso (C : EndComparisons (X.homSpace x x) (X.idHom x) (Labelled b)) :
    ∃ w : ZMod 2, ∀ S (d : ZMod 2), D.column x ⦋2⦌ S = (![0, d] : Fin 2 → ZMod 2) ∨
      D.column x ⦋2⦌ S = (![d, 0] : Fin 2 → ZMod 2) →
        Labelled.label (C.tensorIso.hom.app S) = w := by
  have : Subsingleton (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋0⦌)) :=
    ⟨fun _ _ => D.column_injective x h₀ h₁ ⦋0⦌ (funext fun i : Fin 0 => i.elim0)⟩
  obtain ⟨w, hw⟩ := exists_label_tensorIso_eq C
  have hsurj : Function.Surjective (D.column x ⦋1⦌) :=
    (D.bijective _ _).2.comp (bijective_hoCat_map_obj (isIso_columnFst X x h₀ h₁ ⦋1⦌)).2
  have k : ∀ (d : ZMod 2) (i : Fin 2), gammaPush (k := 2)
      (cellsSecond ⦋1⦌ (SimplexCategory.σ i)).hom.toFun (fun _ : Fin 1 => d) =
        (![![0, d], ![d, 0]] : Fin 2 → Fin 2 → ZMod 2) i := by decide
  refine ⟨w, fun S d hS => ?_⟩
  obtain ⟨T, hT⟩ := hsurj fun _ : Fin 1 => d
  obtain ⟨i, hi⟩ : ∃ i, D.column x ⦋2⦌ S = (![![0, d], ![d, 0]] : Fin 2 → Fin 2 → ZMod 2) i :=
    hS.elim (⟨0, ·⟩) (⟨1, ·⟩)
  obtain rfl : (hoCat.map (endChainsMap (X.idHom x) (SimplexCategory.σ i))).obj T = S :=
    D.column_injective x h₀ h₁ ⦋2⦌ ((D.column_endChainsMap x _ T).trans
      ((congrArg _ hT).trans ((k d i).trans hi.symm)))
  exact hw i T

include D in
/-- The braiding of two odd objects has no sign: the two by two grids with odd cells on one diagonal
and on the other have the same rows and columns, in the other order, so their interchange is
trivial. -/
theorem bicharacter_eq_zero (C : LoopComparisons X x (Labelled b)) : b 1 1 = 0 := by
  obtain ⟨T, hT⟩ := (D.grid_bijective x h₀ h₁ ⦋2⦌ ⦋2⦌).2 (![1, 0, 0, 1] : Fin 4 → ZMod 2)
  obtain ⟨T', hT'⟩ := (D.grid_bijective x h₀ h₁ ⦋2⦌ ⦋2⦌).2 (![0, 1, 1, 0] : Fin 4 → ZMod 2)
  obtain ⟨w, hw⟩ := D.exists_label_tensorIso h₀ h₁ C.toEndComparisons
  have r₀ : (gridRow 0).obj T = (gridRow 2).obj T' :=
    D.row_eq h₀ h₁ T T' _ _ (by rw [hT, hT']; decide)
  have r₁ : (gridRow 1).obj T = (gridRow 1).obj T' :=
    D.row_eq h₀ h₁ T T' _ _ (by rw [hT, hT']; decide)
  have r₂ : (gridRow 2).obj T = (gridRow 0).obj T' :=
    D.row_eq h₀ h₁ T T' _ _ (by rw [hT, hT']; decide)
  have c₁ := D.column_eq h₀ h₁ T T' (SimplexCategory.δ 1) (SimplexCategory.δ 1)
    (by rw [hT, hT']; decide)
  let ρ := eqToIso r₀
  let σ := eqToIso r₂
  let θ := eqToIso r₁
  have he (q : ⦋1⦌ ⟶ ⦋2⦌) : Labelled.label (C.exchange q ρ σ θ).hom =
      Labelled.label (C.tensorIso.app ((hoCat.map (gridColumn X x q)).obj T)).hom -
        Labelled.label (C.tensorIso.app ((hoCat.map (gridColumn X x q)).obj T')).hom := by
    rw [label_exchange]
    simp [ρ, σ, θ, eqToHom_map]
  have hc (i : Fin 3) (q : ⦋1⦌ ⟶ ⦋2⦌) : ((C.rowValue q).obj ((gridRow i).obj T)).deg =
      gammaPush (k := 1) (cellsSecond ⦋1⦌ (𝟙 ⦋1⦌)).hom.toFun
        (gammaPush (cellsFirst q ⦋1⦌).hom.toFun
          (gammaPush (cellsSecond ⦋2⦌ (SimplexCategory.δ i)).hom.toFun
            (gammaPush (cellsFirst (𝟙 ⦋2⦌) ⦋2⦌).hom.toFun ![1, 0, 0, 1]))) 0 := by
    refine (D.deg_realize h₀ h₁ C.toEndComparisons _).trans ((D.cell_chainEdge x _ _).trans ?_)
    rw [D.column_gridColumn, D.grid_gridMap, hT]
  have l₂ : Labelled.label (C.exchange (SimplexCategory.δ 2) ρ σ θ).hom = 0 :=
    (he _).trans (sub_eq_zero.2 ((hw _ 1 (by rw [D.column_gridColumn, hT]; decide)).trans
      (hw _ 1 (by rw [D.column_gridColumn, hT']; decide)).symm))
  have l₀ : Labelled.label (C.exchange (SimplexCategory.δ 0) ρ σ θ).hom = 0 :=
    (he _).trans (sub_eq_zero.2 ((hw _ 1 (by rw [D.column_gridColumn, hT]; decide)).trans
      (hw _ 1 (by rw [D.column_gridColumn, hT']; decide)).symm))
  have hb := bicharacter_eq_label_exchange C ρ σ θ ((hc 0 _).trans (by decide))
    ((hc 2 _).trans (by decide)) l₂ l₀
  have e₀ : ((C.rowValue (SimplexCategory.δ 1)).obj ((gridRow 0).obj T)).deg = 1 :=
    (hc 0 _).trans (by decide)
  have e₂ : ((C.rowValue (SimplexCategory.δ 1)).obj ((gridRow 2).obj T)).deg = 1 :=
    (hc 2 _).trans (by decide)
  rw [e₀, e₂] at hb
  exact hb.trans ((he _).trans (sub_eq_zero.2
    (congrArg (fun S => Labelled.label (C.tensorIso.app S).hom) c₁)))

end LevelDegrees

end FurtherNotions.CircleModels
