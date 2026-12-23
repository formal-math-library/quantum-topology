import Canon.HigherCat.NUple
import Canon.Lemmas.HigherCat.StrictSegalGlue

/-!
# The Eckmann–Hilton argument for bisimplicial sets

A bisimplicial set `D` whose rows `D_{•, b}` and columns `D_{a, •}` are strict Segal simplicial
sets with a single vertex carries two products on the set `D_{1, 1}`, one from each direction.
They have the same unit and satisfy the interchange law, because the elements of `D_{2, 2}` are
the grids of four elements of `D_{1, 1}` and can be composed first along the rows or first along
the columns. So the two products agree and are commutative.

## Main definitions and results

* `HigherCat.pairIndex a b`, `HigherCat.pairHom f g`: the multi-index `(a, b)` of length two and
  the morphism `(f, g)` between two such.
* `HigherCat.rowFunctor b`, `HigherCat.colFunctor a`: the functors `a ↦ (a, b)` and
  `b ↦ (a, b)`, which are the slice functors in the two directions.
* `HigherCat.map_inner_eq_of_swap`: in the rows, two 2-simplices with the same short edges in
  opposite orders have the same long edge.
-/

universe u

open CategoryTheory Simplicial Opposite SimplexCategory

namespace HigherCat

/-- The multi-index `(a, b)` of length two. -/
def pairIndex (a b : SimplexCategory) : Fin 2 → SimplexCategory :=
  Fin.cases a fun _ => b

/-- The morphism `(f, g)` of multi-indices of length two. -/
def pairHom {a a' b b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b') :
    pairIndex a b ⟶ pairIndex a' b' :=
  Fin.cases (motive := fun i => pairIndex a b i ⟶ pairIndex a' b' i) f fun _ => g

/-- The pair of two identities is the identity. -/
theorem pairHom_id (a b : SimplexCategory) : pairHom (𝟙 a) (𝟙 b) = 𝟙 (pairIndex a b) :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- Pairs of morphisms are composed entry by entry. -/
theorem pairHom_comp {a a' a'' b b' b'' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (f' : a' ⟶ a'') (g' : b' ⟶ b'') :
    pairHom f g ≫ pairHom f' g' = pairHom (f ≫ f') (g ≫ g') :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- The functor `a ↦ (a, b)` on multi-indices of length two. -/
def rowFunctor (b : SimplexCategory) : SimplexCategory ⥤ (Fin 2 → SimplexCategory) where
  obj a := pairIndex a b
  map f := pairHom f (𝟙 b)
  map_id a := pairHom_id a b
  map_comp f g := by rw [pairHom_comp, Category.comp_id]

/-- The functor `b ↦ (a, b)` on multi-indices of length two. -/
def colFunctor (a : SimplexCategory) : SimplexCategory ⥤ (Fin 2 → SimplexCategory) where
  obj b := pairIndex a b
  map g := pairHom (𝟙 a) g
  map_id b := pairHom_id a b
  map_comp f g := by rw [pairHom_comp, Category.comp_id]

/-- The slice functor in the first direction is the functor `a ↦ (a, b)`. -/
theorem sliceFunctor_zero_eq_rowFunctor (k : Fin 2 → SimplexCategory) :
    sliceFunctor 0 k = rowFunctor (k 1) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

/-- The slice functor in the second direction is the functor `b ↦ (a, b)`. -/
theorem sliceFunctor_one_eq_colFunctor (k : Fin 2 → SimplexCategory) :
    sliceFunctor 1 k = colFunctor (k 0) := by
  refine Functor.pi_ext _ _ fun i => ?_
  induction i using Fin.cases with
  | zero => rfl
  | succ j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rfl

section EckmannHilton

variable (D : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u)

/-- Restricting a bisimplex twice is restricting it along the pair of composites. -/
theorem map_pairHom_map_pairHom {a a' a'' b b' b'' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (f' : a' ⟶ a'') (g' : b' ⟶ b'') {h : a ⟶ a''} {k : b ⟶ b''} (hf : f ≫ f' = h)
    (hg : g ≫ g' = k) (x : D.obj (op (pairIndex a'' b''))) :
    D.map (pairHom f g).op (D.map (pairHom f' g').op x) = D.map (pairHom h k).op x := by
  subst hf hg
  rw [← pairHom_comp, op_comp, CategoryTheory.Functor.map_comp_apply]

/-- Restricting a bisimplex along a pair of identities does nothing. -/
theorem map_pairHom_id {a b : SimplexCategory} (x : D.obj (op (pairIndex a b))) :
    D.map (pairHom (𝟙 a) (𝟙 b)).op x = x := by
  rw [pairHom_id, op_id, CategoryTheory.Functor.map_id_apply]

variable {D}

/-- The front edge of the 2-simplex is its face opposite to the vertex `2`. -/
theorem subinterval_zero_one_eq_δ_two :
    subinterval (n := 1 + 1) 0 1 (by omega) = δ (2 : Fin 3) := by
  decide

/-- The back edge of the 2-simplex is its face opposite to the vertex `0`. -/
theorem subinterval_one_one_eq_δ_zero :
    subinterval (n := 1 + 1) 1 1 le_rfl = δ (0 : Fin 3) := by
  decide

/-- In a row that is strict Segal with a single vertex, a 2-simplex is determined by its two
short edges. -/
theorem row_ext {b : SimplexCategory} (hR : SSet.IsStrictSegal ((rowFunctor b).op ⋙ D : SSet.{u}))
    (hR0 : Subsingleton (D.obj (op (pairIndex ⦋0⦌ b))))
    {x x' : D.obj (op (pairIndex ⦋1 + 1⦌ b))}
    (hF : D.map (pairHom (δ (2 : Fin 3)) (𝟙 b)).op x = D.map (pairHom (δ (2 : Fin 3)) (𝟙 b)).op x')
    (hB : D.map (pairHom (δ (0 : Fin 3)) (𝟙 b)).op x =
      D.map (pairHom (δ (0 : Fin 3)) (𝟙 b)).op x') : x = x' := by
  rw [← subinterval_zero_one_eq_δ_two] at hF
  rw [← subinterval_one_one_eq_δ_zero] at hB
  exact (existsUnique_glue_of_strictSegal (X := (rowFunctor b).op ⋙ D)
    (@SSet.StrictSegal.ofIsStrictSegal _ hR) 1 1 _ _ (hR0.elim _ _)).unique ⟨rfl, rfl⟩
      ⟨hF.symm, hB.symm⟩

/-- In a column that is strict Segal with a single vertex, a 2-simplex is determined by its two
short edges. -/
theorem col_ext {a : SimplexCategory} (hC : SSet.IsStrictSegal ((colFunctor a).op ⋙ D : SSet.{u}))
    (hC0 : Subsingleton (D.obj (op (pairIndex a ⦋0⦌))))
    {x x' : D.obj (op (pairIndex a ⦋1 + 1⦌))}
    (hF : D.map (pairHom (𝟙 a) (δ (2 : Fin 3))).op x = D.map (pairHom (𝟙 a) (δ (2 : Fin 3))).op x')
    (hB : D.map (pairHom (𝟙 a) (δ (0 : Fin 3))).op x =
      D.map (pairHom (𝟙 a) (δ (0 : Fin 3))).op x') : x = x' := by
  rw [← subinterval_zero_one_eq_δ_two] at hF
  rw [← subinterval_one_one_eq_δ_zero] at hB
  exact (existsUnique_glue_of_strictSegal (X := (colFunctor a).op ⋙ D)
    (@SSet.StrictSegal.ofIsStrictSegal _ hC) 1 1 _ _ (hC0.elim _ _)).unique ⟨rfl, rfl⟩
      ⟨hF.symm, hB.symm⟩

/-- In a column that is strict Segal with a single vertex, any two edges are the short edges of
a 2-simplex. -/
theorem exists_col_glue {a : SimplexCategory}
    (hC : SSet.IsStrictSegal ((colFunctor a).op ⋙ D : SSet.{u}))
    (hC0 : Subsingleton (D.obj (op (pairIndex a ⦋0⦌))))
    (y z : D.obj (op (pairIndex a ⦋1⦌))) :
    ∃ x : D.obj (op (pairIndex a ⦋1 + 1⦌)),
      D.map (pairHom (𝟙 a) (δ (2 : Fin 3))).op x = y ∧
        D.map (pairHom (𝟙 a) (δ (0 : Fin 3))).op x = z := by
  have h := (existsUnique_glue_of_strictSegal (X := (colFunctor a).op ⋙ D)
    (@SSet.StrictSegal.ofIsStrictSegal _ hC) 1 1 y z (hC0.elim _ _)).exists
  rw [subinterval_zero_one_eq_δ_two, subinterval_one_one_eq_δ_zero] at h
  exact h

/-- **The Eckmann–Hilton argument.** Let `D` be a bisimplicial set whose rows and columns are
strict Segal simplicial sets with a single vertex. If two 2-simplices of the row `D_{•, 1}` have
the same short edges in opposite orders, then they have the same long edge: the product of the
row, a monoid structure on `D_{1, 1}`, is commutative. -/
theorem map_inner_eq_of_swap
    (hR : ∀ b, SSet.IsStrictSegal ((rowFunctor b).op ⋙ D : SSet.{u}))
    (hC : ∀ a, SSet.IsStrictSegal ((colFunctor a).op ⋙ D : SSet.{u}))
    (hR0 : ∀ b, Subsingleton (D.obj (op (pairIndex ⦋0⦌ b))))
    (hC0 : ∀ a, Subsingleton (D.obj (op (pairIndex a ⦋0⦌))))
    (s t : D.obj (op (pairIndex ⦋1 + 1⦌ ⦋1⦌)))
    (h₁ : D.map (pairHom (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).op s =
      D.map (pairHom (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op t)
    (h₂ : D.map (pairHom (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op s =
      D.map (pairHom (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).op t) :
    D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op s =
      D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op t := by
  -- the identities between faces and degeneracies of the 2-simplex
  have e21 : δ (2 : Fin 3) ≫ σ (1 : Fin 2) = 𝟙 (⦋1⦌ : SimplexCategory) := by decide
  have e11 : δ (1 : Fin 3) ≫ σ (1 : Fin 2) = 𝟙 (⦋1⦌ : SimplexCategory) := by decide
  have e01 : δ (0 : Fin 3) ≫ σ (1 : Fin 2) = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by decide
  have e00 : δ (0 : Fin 3) ≫ σ (0 : Fin 2) = 𝟙 (⦋1⦌ : SimplexCategory) := by decide
  have e10 : δ (1 : Fin 3) ≫ σ (0 : Fin 2) = 𝟙 (⦋1⦌ : SimplexCategory) := by decide
  have e20 : δ (2 : Fin 3) ≫ σ (0 : Fin 2) = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by decide
  have ec : ∀ j : Fin 2, SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ j =
      SimplexCategory.const ⦋1⦌ ⦋1⦌ j := by decide
  -- the unit: the edge of `D_{1, 1}` that is degenerate in both directions
  let w : D.obj (op (pairIndex ⦋0⦌ ⦋0⦌)) :=
    D.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1 + 1⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op s
  let e : D.obj (op (pairIndex ⦋1⦌ ⦋1⦌)) :=
    D.map (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op w
  have hH : ∀ (j : Fin 2) (x : D.obj (op (pairIndex ⦋1⦌ ⦋1⦌))),
      D.map (pairHom (SimplexCategory.const ⦋1⦌ ⦋1⦌ j) (𝟙 ⦋1⦌)).op x = e := fun j x => by
    rw [← map_pairHom_map_pairHom D (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋1⦌) (ec j) (Category.comp_id _) x,
      (hR0 ⦋1⦌).elim (D.map (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (𝟙 ⦋1⦌)).op x)
        (D.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).op w)]
    exact map_pairHom_map_pairHom D _ _ _ _ (Category.comp_id _) (Category.id_comp _) w
  have hV : ∀ (j : Fin 2) (x : D.obj (op (pairIndex ⦋1⦌ ⦋1⦌))),
      D.map (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋1⦌ j)).op x = e := fun j x => by
    rw [← map_pairHom_map_pairHom D (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋1⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) (Category.comp_id _) (ec j) x,
      (hC0 ⦋1⦌).elim (D.map (pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)).op x)
        (D.map (pairHom (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)).op w)]
    exact map_pairHom_map_pairHom D _ _ _ _ (Category.id_comp _) (Category.comp_id _) w
  -- faces of the edges that are degenerate in one direction
  have rowId : ∀ (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1 + 1⦌) (g : (⦋1 + 1⦌ : SimplexCategory) ⟶ ⦋1⦌)
      (x : D.obj (op (pairIndex ⦋1⦌ ⦋1⦌))), f ≫ g = 𝟙 _ →
        D.map (pairHom f (𝟙 ⦋1⦌)).op (D.map (pairHom g (𝟙 ⦋1⦌)).op x) = x := fun f g x h =>
    (map_pairHom_map_pairHom D _ _ _ _ h (Category.comp_id _) x).trans (map_pairHom_id D x)
  have rowE : ∀ (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1 + 1⦌) (g : (⦋1 + 1⦌ : SimplexCategory) ⟶ ⦋1⦌)
      (j : Fin 2) (x : D.obj (op (pairIndex ⦋1⦌ ⦋1⦌))), f ≫ g = SimplexCategory.const ⦋1⦌ ⦋1⦌ j →
        D.map (pairHom f (𝟙 ⦋1⦌)).op (D.map (pairHom g (𝟙 ⦋1⦌)).op x) = e := fun f g j x h =>
    (map_pairHom_map_pairHom D _ _ _ _ h (Category.comp_id _) x).trans (hH j x)
  have colId : ∀ (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1 + 1⦌) (g : (⦋1 + 1⦌ : SimplexCategory) ⟶ ⦋1⦌)
      (x : D.obj (op (pairIndex ⦋1⦌ ⦋1⦌))), f ≫ g = 𝟙 _ →
        D.map (pairHom (𝟙 ⦋1⦌) f).op (D.map (pairHom (𝟙 ⦋1⦌) g).op x) = x := fun f g x h =>
    (map_pairHom_map_pairHom D _ _ _ _ (Category.comp_id _) h x).trans (map_pairHom_id D x)
  have colE : ∀ (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋1 + 1⦌) (g : (⦋1 + 1⦌ : SimplexCategory) ⟶ ⦋1⦌)
      (j : Fin 2) (x : D.obj (op (pairIndex ⦋1⦌ ⦋1⦌))), f ≫ g = SimplexCategory.const ⦋1⦌ ⦋1⦌ j →
        D.map (pairHom (𝟙 ⦋1⦌) f).op (D.map (pairHom (𝟙 ⦋1⦌) g).op x) = e := fun f g j x h =>
    (map_pairHom_map_pairHom D _ _ _ _ (Category.comp_id _) h x).trans (hV j x)
  -- restricting a grid in the two directions, in either order
  have grid : ∀ (f g : (⦋1⦌ : SimplexCategory) ⟶ ⦋1 + 1⦌)
      (T : D.obj (op (pairIndex ⦋1 + 1⦌ ⦋1 + 1⦌))),
      D.map (pairHom (𝟙 ⦋1⦌) g).op (D.map (pairHom f (𝟙 ⦋1 + 1⦌)).op T) =
        D.map (pairHom f (𝟙 ⦋1⦌)).op (D.map (pairHom (𝟙 ⦋1 + 1⦌) g).op T) := fun f g T =>
    (map_pairHom_map_pairHom D _ _ _ _ (Category.id_comp f) (Category.comp_id g) T).trans
      (map_pairHom_map_pairHom D _ _ _ _ (Category.comp_id f) (Category.id_comp g) T).symm
  -- the grid with rows `(a, e)` and `(e, b)`
  obtain ⟨T, hT₁, hT₂⟩ := exists_col_glue (hC ⦋1 + 1⦌) (hC0 ⦋1 + 1⦌)
    (D.map (pairHom (σ (1 : Fin 2)) (𝟙 ⦋1⦌)).op (D.map (pairHom (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).op s))
    (D.map (pairHom (σ (0 : Fin 2)) (𝟙 ⦋1⦌)).op (D.map (pairHom (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op s))
  have hC₁ : D.map (pairHom (δ (2 : Fin 3)) (𝟙 ⦋1 + 1⦌)).op T =
      D.map (pairHom (𝟙 ⦋1⦌) (σ (1 : Fin 2))).op
        (D.map (pairHom (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).op s) := by
    refine col_ext (hC ⦋1⦌) (hC0 ⦋1⦌) ?_ ?_
    · rw [grid, hT₁, rowId _ _ _ e21, colId _ _ _ e21]
    · rw [grid, hT₂, rowE _ _ 0 _ e20, colE _ _ 1 _ e01]
  have hC₂ : D.map (pairHom (δ (0 : Fin 3)) (𝟙 ⦋1 + 1⦌)).op T =
      D.map (pairHom (𝟙 ⦋1⦌) (σ (0 : Fin 2))).op
        (D.map (pairHom (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op s) := by
    refine col_ext (hC ⦋1⦌) (hC0 ⦋1⦌) ?_ ?_
    · rw [grid, hT₁, rowE _ _ 1 _ e01, colE _ _ 0 _ e20]
    · rw [grid, hT₂, rowId _ _ _ e00, colId _ _ _ e00]
  have hs : D.map (pairHom (𝟙 ⦋1 + 1⦌) (δ (1 : Fin 3))).op T = s := by
    refine row_ext (hR ⦋1⦌) (hR0 ⦋1⦌) ?_ ?_
    · rw [← grid, hC₁, colId _ _ _ e11]
    · rw [← grid, hC₂, colId _ _ _ e10]
  -- the grid with rows `(e, a)` and `(b, e)`
  obtain ⟨T', hT'₁, hT'₂⟩ := exists_col_glue (hC ⦋1 + 1⦌) (hC0 ⦋1 + 1⦌)
    (D.map (pairHom (σ (0 : Fin 2)) (𝟙 ⦋1⦌)).op (D.map (pairHom (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).op s))
    (D.map (pairHom (σ (1 : Fin 2)) (𝟙 ⦋1⦌)).op (D.map (pairHom (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op s))
  have hC'₁ : D.map (pairHom (δ (2 : Fin 3)) (𝟙 ⦋1 + 1⦌)).op T' =
      D.map (pairHom (𝟙 ⦋1⦌) (σ (0 : Fin 2))).op
        (D.map (pairHom (δ (0 : Fin 3)) (𝟙 ⦋1⦌)).op s) := by
    refine col_ext (hC ⦋1⦌) (hC0 ⦋1⦌) ?_ ?_
    · rw [grid, hT'₁, rowE _ _ 0 _ e20, colE _ _ 0 _ e20]
    · rw [grid, hT'₂, rowId _ _ _ e21, colId _ _ _ e00]
  have hC'₂ : D.map (pairHom (δ (0 : Fin 3)) (𝟙 ⦋1 + 1⦌)).op T' =
      D.map (pairHom (𝟙 ⦋1⦌) (σ (1 : Fin 2))).op
        (D.map (pairHom (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).op s) := by
    refine col_ext (hC ⦋1⦌) (hC0 ⦋1⦌) ?_ ?_
    · rw [grid, hT'₁, rowId _ _ _ e00, colId _ _ _ e21]
    · rw [grid, hT'₂, rowE _ _ 1 _ e01, colE _ _ 1 _ e01]
  have ht : D.map (pairHom (𝟙 ⦋1 + 1⦌) (δ (1 : Fin 3))).op T' = t := by
    refine row_ext (hR ⦋1⦌) (hR0 ⦋1⦌) ?_ ?_
    · rw [← grid, hC'₁, colId _ _ _ e10]
      exact h₂
    · rw [← grid, hC'₂, colId _ _ _ e11]
      exact h₁
  -- the two grids have the same composite along the rows
  have hcol : D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1 + 1⦌)).op T =
      D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1 + 1⦌)).op T' := by
    refine col_ext (hC ⦋1⦌) (hC0 ⦋1⦌) ?_ ?_
    · rw [grid, grid, hT₁, hT'₁, rowId _ _ _ e11, rowId _ _ _ e10]
    · rw [grid, grid, hT₂, hT'₂, rowId _ _ _ e10, rowId _ _ _ e11]
  calc D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op s
      = D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op
          (D.map (pairHom (𝟙 ⦋1 + 1⦌) (δ (1 : Fin 3))).op T) := by rw [hs]
    _ = D.map (pairHom (𝟙 ⦋1⦌) (δ (1 : Fin 3))).op
          (D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1 + 1⦌)).op T) := (grid _ _ T).symm
    _ = D.map (pairHom (𝟙 ⦋1⦌) (δ (1 : Fin 3))).op
          (D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1 + 1⦌)).op T') := by rw [hcol]
    _ = D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op
          (D.map (pairHom (𝟙 ⦋1 + 1⦌) (δ (1 : Fin 3))).op T') := grid _ _ T'
    _ = D.map (pairHom (δ (1 : Fin 3)) (𝟙 ⦋1⦌)).op t := by rw [ht]

end EckmannHilton

end HigherCat
