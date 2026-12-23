import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Fin.Basic

/-!
# A simplicial set with one vertex, one edge and two triangles

The simplicial set `twoCochains` of normalised `2`-cochains with values in `Bool` has as
`k`-simplices the functions on the triangles of the `k`-simplex that vanish on the degenerate
triangles. It has one vertex and one edge, and two `2`-simplices: a model of the
Eilenberg–MacLane space `K(ℤ/2, 2)` without its group structure. It serves as a test object
whose low levels are points while its level `2` is not.

## Main definitions and results

* `HigherCat.twoCochains`: the simplicial set.
* `HigherCat.subsingleton_twoCochains`: it has at most one simplex in degrees `0` and `1`.
* `HigherCat.twoCochains.zero_ne_top`: its two `2`-simplices are different.
* `HigherCat.subsingleton_nerve_codiscrete_obj`: the nerve of the codiscrete category on a type
  with at most one element has at most one simplex in every degree.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The normalised `2`-cochains of the `n`-simplex with values in `Bool`: the functions on the
monotone maps from `Fin 3` to `Fin (n + 1)`, the triangles of the `n`-simplex, that take the
value `false` on the maps that are not injective, the degenerate triangles. -/
abbrev TwoCochain (n : ℕ) : Type :=
  {c : (Fin 3 →o Fin (n + 1)) → Bool //
    ∀ σ : Fin 3 →o Fin (n + 1), ¬ Function.Injective σ → c σ = false}

/-- The simplicial set of normalised `2`-cochains with values in `Bool`: a `k`-simplex is a
normalised `2`-cochain of the `k`-simplex, and a monotone map acts by composition. -/
def twoCochains : SSet.{0} where
  obj m := TwoCochain m.unop.len
  map {m m'} f := ↾fun c => (⟨fun σ => c.1 (f.unop.toOrderHom.comp σ), fun σ hσ =>
    c.2 _ fun h => hσ (Function.Injective.of_comp h)⟩ : TwoCochain m'.unop.len)

/-- The cochain that vanishes on all triangles. -/
def twoCochains.zero (m : SimplexCategoryᵒᵖ) : twoCochains.obj m :=
  (⟨fun _ => false, fun _ _ => rfl⟩ : TwoCochain m.unop.len)

/-- The cochain of the `2`-simplex with the value `true` on the non-degenerate triangles. -/
def twoCochains.top : twoCochains _⦋2⦌ :=
  (⟨fun σ => decide (Function.Injective σ), fun _ hσ => decide_eq_false hσ⟩ : TwoCochain 2)

/-- The two cochains of the `2`-simplex are different. -/
theorem twoCochains.zero_ne_top : twoCochains.zero (op ⦋2⦌) ≠ twoCochains.top := by
  intro h
  have h' : false = decide (Function.Injective (OrderHom.id : Fin 3 →o Fin 3)) :=
    congrFun (congrArg (Subtype.val (p := fun c : (Fin 3 →o Fin 3) → Bool =>
      ∀ σ : Fin 3 →o Fin 3, ¬ Function.Injective σ → c σ = false)) h) OrderHom.id
  have h'' : Function.Injective (OrderHom.id : Fin 3 →o Fin 3) := fun _ _ e => e
  rw [decide_eq_true h''] at h'
  exact absurd h' (by decide)

/-- In degrees `0` and `1` there is only the cochain `0`: every triangle of a point or of an
interval is degenerate. -/
theorem subsingleton_twoCochains (k : ℕ) (hk : k < 2) : Subsingleton (twoCochains _⦋k⦌) := by
  refine ⟨fun (c c' : TwoCochain k) => Subtype.ext (funext fun σ => ?_)⟩
  have hσ : ¬ Function.Injective σ := fun h => by
    have := Fintype.card_le_of_injective σ h
    simp only [Fintype.card_fin] at this
    omega
  exact (c.2 σ hσ).trans (c'.2 σ hσ).symm

/-- The nerve of the codiscrete category on a type with at most one element has at most one
simplex in every degree. -/
theorem subsingleton_nerve_codiscrete_obj (S : Type) [Subsingleton S]
    (m : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (Codiscrete S)).obj m) := by
  induction m using Opposite.rec with | _ m
  induction m using SimplexCategory.rec with | _ n
  exact (Codiscrete.equivFun (X := S) (n := n)).subsingleton

/-- The nerve of the codiscrete category on a nonempty type has a simplex in every degree. -/
theorem nonempty_nerve_codiscrete_obj (S : Type) [Nonempty S] (m : SimplexCategoryᵒᵖ) :
    Nonempty ((nerve (Codiscrete S)).obj m) := by
  induction m using Opposite.rec with | _ m
  induction m using SimplexCategory.rec with | _ n
  exact ⟨(Codiscrete.equivFun (X := S) (n := n)).symm fun _ => Classical.arbitrary S⟩

end HigherCat
