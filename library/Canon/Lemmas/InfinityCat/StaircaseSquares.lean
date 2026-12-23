import Canon.AlgebraicTopology.SimplicialSet.UnitSquare
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Diagrams on the grid that live on one diagonal square

The grid `ℕ × ℕ` retracts onto the square `[k, k + 1] × [k, k + 1]`: every point goes to the
nearest one of the square.  A square composed with this retraction is itself on square `k` and
constant on all other diagonal squares.  Another retraction sends `(0, 0)` to one end of the interval and all other points to the other end.

## Main definitions

* `StaircaseSquares.collapse k`: the retraction onto square `k`.
* `StaircaseSquares.offOrigin`: the map to the interval that separates the origin.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

noncomputable section

namespace StaircaseSquares

/-- The nerve of the grid. -/
abbrev grid : SSet.{u} := nerve (ULift.{u} (ℕ × ℕ))

/-- The vertices of a simplex of the grid increase. -/
theorem monotone_obj {m : SimplexCategoryᵒᵖ} (σ : grid.{u}.obj m) {i j : Fin (m.unop.len + 1)}
    (h : i ≤ j) : (σ.obj i).down.1 ≤ (σ.obj j).down.1 ∧ (σ.obj i).down.2 ≤ (σ.obj j).down.2 :=
  leOfHom (σ.map (homOfLE h))

/-- The retraction of the grid onto the square `k`. -/
def collapse (k : ℕ) : grid.{u} ⟶ (Δ[1] : SSet.{u}) ⊗ Δ[1] where
  app m := ↾fun σ ↦
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun i := ⟨min ((σ.obj i).down.1 - k) 1, Nat.lt_succ_of_le (min_le_right _ _)⟩
        monotone' i j h := min_le_min (Nat.sub_le_sub_right (monotone_obj σ h).1 k) le_rfl }),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
      { toFun i := ⟨min ((σ.obj i).down.2 - k) 1, Nat.lt_succ_of_le (min_le_right _ _)⟩
        monotone' i j h := min_le_min (Nat.sub_le_sub_right (monotone_obj σ h).2 k) le_rfl }))
  naturality _ _ _ := rfl

/-- The map to the interval that sends `(0, 0)` to `0` and every other point to `1`. -/
def offOrigin : grid.{u} ⟶ (Δ[1] : SSet.{u}) where
  app m := ↾fun σ ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom
    { toFun i := ⟨min ((σ.obj i).down.1 + (σ.obj i).down.2) 1,
        Nat.lt_succ_of_le (min_le_right _ _)⟩
      monotone' i j h := min_le_min
        (Nat.add_le_add (monotone_obj σ h).1 (monotone_obj σ h).2) le_rfl })
  naturality _ _ _ := rfl

/-- A map of the square to the grid is the square `n` when the corner `(i, j)` goes to
`(n + i, n + j)`. -/
def IsSquareAt (n : ℕ) (φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ grid.{u}) : Prop :=
  ∀ (m : SimplexCategoryᵒᵖ) (s : ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj m) (i : Fin (m.unop.len + 1)),
    ((φ.app m s).obj i).down =
      (n + (SSet.stdSimplex.asOrderHom s.1 i).val, n + (SSet.stdSimplex.asOrderHom s.2 i).val)

variable {n k : ℕ} {φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ grid.{u}}

/-- The retraction fixes its square. -/
theorem comp_collapse_self (hφ : IsSquareAt k φ) : φ ≫ collapse k = 𝟙 _ := by
  ext m s
  · refine SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
    show min (((φ.app m s).obj i).down.1 - k) 1 = (SSet.stdSimplex.asOrderHom s.1 i).val
    rw [hφ m s i]
    have := (SSet.stdSimplex.asOrderHom s.1 i).isLt
    dsimp only
    omega
  · refine SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
    show min (((φ.app m s).obj i).down.2 - k) 1 = (SSet.stdSimplex.asOrderHom s.2 i).val
    rw [hφ m s i]
    have := (SSet.stdSimplex.asOrderHom s.2 i).isLt
    dsimp only
    omega

/-- The retraction sends the later squares to the last corner. -/
theorem comp_collapse_of_lt (hφ : IsSquareAt n φ) (h : k < n) :
    φ ≫ collapse k = SSet.const (unitSquareVertex 1 1) := by
  ext m s
  · refine SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
    show min (((φ.app m s).obj i).down.1 - k) 1 = 1
    rw [hφ m s i]
    dsimp only
    omega
  · refine SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
    show min (((φ.app m s).obj i).down.2 - k) 1 = 1
    rw [hφ m s i]
    dsimp only
    omega

/-- The retraction sends the earlier squares to the first corner. -/
theorem comp_collapse_of_gt (hφ : IsSquareAt n φ) (h : n < k) :
    φ ≫ collapse k = SSet.const (unitSquareVertex 0 0) := by
  ext m s
  · refine SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
    show min (((φ.app m s).obj i).down.1 - k) 1 = 0
    rw [hφ m s i]
    have := (SSet.stdSimplex.asOrderHom s.1 i).isLt
    dsimp only
    omega
  · refine SSet.stdSimplex.ext _ _ fun i ↦ Fin.ext ?_
    show min (((φ.app m s).obj i).down.2 - k) 1 = 0
    rw [hφ m s i]
    have := (SSet.stdSimplex.asOrderHom s.2 i).isLt
    dsimp only
    omega

/-- A vertex of the grid as the map `offOrigin` reads it. -/
theorem offOrigin_app_vertex (v : grid.{u} _⦋0⦌) :
    offOrigin.app (op ⦋0⦌) v = SSet.stdSimplex.obj₀Equiv.symm
      ⟨min ((v.obj 0).down.1 + (v.obj 0).down.2) 1, Nat.lt_succ_of_le (min_le_right _ _)⟩ :=
  SSet.stdSimplex.ext _ _ fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

end StaircaseSquares

end
