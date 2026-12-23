/-
The boundaries of the k-morphisms of an n-fold Segal space and the morphisms with a given boundary.
-/
import Canon.CobordismLurie.HomotopyBicategory.Proofs.EdgeSurjective
import Canon.Lemmas.HigherCat.Proofs.HomSpaceCells

/-!
# The morphisms with a given boundary

For two objects `a` and `b` of an `(∞, n)`-category `X` the morphisms from `a` to `b` form an
`(∞, n - 1)`-category `X(a, b)`. Taking such categories of morphisms `k` times gives for every
boundary of a `k`-morphism the `(∞, n - k)`-category of the `k`-morphisms with that boundary. Its
1-morphisms are `(k + 1)`-morphisms of `X`, and every `(k + 1)`-morphism of `X` is one of them.

## Main definitions and results

* `HigherCat.CellBoundary k X`: the boundaries of `k`-morphisms.
* `HigherCat.cellSpace X s`: the `k`-morphisms with boundary `s`.
* `HigherCat.cellSpaceCells X s`, `HigherCat.underlyingCell X s f`: the 1-morphisms of
  `cellSpace X s`, and those between them, as `(k + 1)`-morphisms of `X` and those between them.
* `HigherCat.exists_underlyingCell_eq`: every `(k + 1)`-morphism of a complete n-fold Segal space is
  a 1-morphism of the homotopy 2-category of the `k`-morphisms with some boundary.
-/

universe u

open CategoryTheory Opposite CobordismLurie HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace RecursiveAdjoints

open Simplicial in
/-- Every `(k + 2)`-morphism of `X` is a `(k + 1)`-morphism of a space of arrows. -/
theorem exists_homSpaceCells_eq {N k : ℕ} {X : NUpleSimplicialSpace.{u} (N + 1)}
    (hX : IsCompleteNFoldSegal X) (x : levelPoint (X.cells (k + 2)) 1) :
    ∃ (a b : X.Obj) (g : levelPoint ((X.homSpace a b).cells (k + 1)) 1),
      mapPoint (homSpaceCells X a b k) g = x := by
  obtain ⟨f, rfl⟩ : ∃ f, mapPoint (eqToHom (cells_curry_one X k.succ_pos)) f = x :=
    ⟨mapPoint (eqToHom (cells_curry_one X k.succ_pos).symm) x, by
      rw [← mapPoint_comp, eqToHom_trans]
      rfl⟩
  let K := (cellIndexFunctor (k + 1) N).obj (⦋1⦌, ⦋0⦌)
  let ends := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  let p := (ends.app (op K)).app (op ⦋0⦌) f
  obtain ⟨a, ha⟩ := exists_objPoint_π₀_eq hX.1 K p.1
  obtain ⟨b, hb⟩ := exists_objPoint_π₀_eq hX.1 K p.2
  have kan : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K)) :=
    hX.2.1 ((consFunctor N).obj (⦋0⦌, K))
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op K)) := kanComplex_tensor _ _
  obtain ⟨g, hg⟩ := exists_hoPullback_point _ _ (show SSet.π₀.mk p =
    SSet.π₀.mk (((lift (X.objPoint a) (X.objPoint b)).app (op K)).app
      (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) from π₀_mk_prod_eq ha.symm hb.symm)
  exact ⟨a, b, g, congrArg (mapPoint (eqToHom (cells_curry_one X k.succ_pos))) hg⟩

variable {n : ℕ}

/-- The boundaries of `k`-morphisms of `X`: one for `k = 0`; for `k + 1` two objects `a` and `b` and
a boundary of `k`-morphisms in the space of arrows from `a` to `b`. -/
def CellBoundary : (k : ℕ) → NUpleSimplicialSpace.{u} (n + k) → Type u
  | 0, _ => PUnit
  | k + 1, X => Σ a b : X.Obj, CellBoundary k (X.homSpace a b)

/-- The space of the `k`-morphisms of `X` with a given boundary: `X` itself for `k = 0`, and a
space of arrows, taken `k` times, in general. -/
noncomputable def cellSpace : {k : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) →
    CellBoundary k X → NUpleSimplicialSpace.{u} n
  | 0, X, _ => X
  | _ + 1, X, s => cellSpace (X.homSpace s.1 s.2.1) s.2.2

/-- The `k`-morphisms with a given boundary of a complete fold Segal space form one. -/
theorem IsCompleteNFoldSegal.cellSpace : {k : ℕ} → {X : NUpleSimplicialSpace.{u} (n + k)} →
    IsCompleteNFoldSegal X → (s : CellBoundary k X) → IsCompleteNFoldSegal (cellSpace X s)
  | 0, _, h, _ => h
  | _ + 1, _, h, s => (isCompleteNFoldSegal_homSpace h s.1 s.2.1).cellSpace s.2.2

/-- The 1-morphisms of the space of the `k`-morphisms with boundary `s`, and those between them, as
`(k + 1)`-morphisms and `(k + 2)`-morphisms of `X`: the paths at their ends are forgotten. -/
noncomputable def cellSpaceCells : {k : ℕ} → (X : NUpleSimplicialSpace.{u} (n + 1 + k)) →
    (s : CellBoundary k X) → ((cellSpace X s).cells 1 ⟶ X.cells (k + 1))
  | 0, X, _ => 𝟙 (X.cells 1)
  | k + 1, X, s => cellSpaceCells (X.homSpace s.1 s.2.1) s.2.2 ≫ homSpaceCells X s.1 s.2.1 k

/-- A 1-morphism of the space of the `k`-morphisms with boundary `s` as a `(k + 1)`-morphism
of `X`. -/
noncomputable def underlyingCell {k : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1 + k))
    (s : CellBoundary k X) (f : OneMorphism (cellSpace X s)) : levelPoint (X.cells (k + 1)) 1 :=
  mapPoint (cellSpaceCells X s) f

/-- **Every `(k + 1)`-morphism is covered**: it is a 1-morphism of the homotopy 2-category of the
`k`-morphisms with some boundary. -/
theorem exists_underlyingCell_eq : {k : ℕ} → {X : NUpleSimplicialSpace.{u} (n + 2 + k)} →
    (hX : IsCompleteNFoldSegal X) → (x : levelPoint (X.cells (k + 1)) 1) →
    ∃ (s : CellBoundary k X) (a b : HomotopyBicategory (cellSpace X s) (hX.cellSpace s).1)
      (f : a ⟶ b), underlyingCell X s (HomotopyBicategory.edge f) = x
  | 0, _, hX, x =>
    let ⟨a, b, f, h⟩ := HomotopyBicategory.exists_edge_eq hX.1 x
    ⟨⟨⟩, a, b, f, h⟩
  | _ + 1, _, hX, x => by
    obtain ⟨a, b, g, rfl⟩ := exists_homSpaceCells_eq hX x
    obtain ⟨s, a', b', f, rfl⟩ :=
      exists_underlyingCell_eq (isCompleteNFoldSegal_homSpace hX a b) g
    exact ⟨⟨a, b, s⟩, a', b', f, rfl⟩

end HigherCat
