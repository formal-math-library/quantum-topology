import Canon.Lemmas.InfinityCat.PrLDuality.Mate
import Canon.Lemmas.InfinityCat.SpanDiagram.Shape
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Diagrams of correspondences for a functor to infinity-categories

Let `F` be a functor from a category `O` to simplicial sets.  A diagram on the intervals of a
simplex is admissible for `F` if the backward legs go to functors with terminal arrows to all
objects, as those with right adjoints have, and the forward legs carry these arrows to terminal
arrows, which is base change.  The admissible diagrams are the simplices of a simplicial set, the
correspondences along which `F` is pulled forward and pushed backward.

## Main definitions

* `InfinityCat.SpanShape.IsAdmissible F D`: admissible diagrams.
* `InfinityCat.spanDiagrams F`: the simplicial set of admissible diagrams.
* `InfinityCat.spanDiagramsOver F P`: those over a category `B` under `O`, with its maps `forget`
  and `proj`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

variable {O : Type (u + 1)} [Category.{u} O] (F : O ⥤ SSet.{u})

namespace SpanShape

/-- A diagram on intervals is admissible for `F` if along every backward leg `F` has terminal
arrows and every forward leg carries them to terminal arrows. -/
structure IsAdmissible {n : ℕ} (D : SpanShape.{u} n ⥤ O) : Prop where
  /-- The backward legs have terminal arrows. -/
  terminal : ∀ {x x' : SpanShape.{u} n} (h : x ≤ x'), x.last = x'.last →
    HasTerminalArrows (F.map (D.map (homOfLE h)))
  /-- The forward legs keep them. -/
  exchange : ∀ {x x' y y' : SpanShape.{u} n} (hx : x ≤ x') (hy : y ≤ y') (h : x ≤ y)
    (h' : x' ≤ y'), x.last = x'.last → y.last = y'.last → x.first = y.first →
    x'.first = y'.first → ∀ (c : (F.obj (D.obj x)) _⦋0⦌) (α : (F.obj (D.obj x')) _⦋1⦌),
      (F.obj (D.obj x')).δ 1 α = (F.map (D.map (homOfLE hx))).app _ c →
      IsTerminalArrow (F.map (D.map (homOfLE hx))) c α →
      IsTerminalArrow (F.map (D.map (homOfLE hy))) ((F.map (D.map (homOfLE h))).app _ c)
        ((F.map (D.map (homOfLE h'))).app _ α)

variable {F}

/-- The restriction of an admissible diagram along a simplex operator is admissible. -/
theorem IsAdmissible.restrict {m n : SimplexCategory} {D : SpanShape.{u} n.len ⥤ O}
    (hD : IsAdmissible F D) (θ : m ⟶ n) : IsAdmissible F (map θ ⋙ D) where
  terminal h e := hD.terminal ((map θ).map (homOfLE h)).le (congrArg θ.toOrderHom e)
  exchange hx hy h h' e₁ e₂ e₃ e₄ :=
    hD.exchange ((map θ).map (homOfLE hx)).le ((map θ).map (homOfLE hy)).le
      ((map θ).map (homOfLE h)).le ((map θ).map (homOfLE h')).le (congrArg θ.toOrderHom e₁)
      (congrArg θ.toOrderHom e₂) (congrArg θ.toOrderHom e₃) (congrArg θ.toOrderHom e₄)

end SpanShape

/-- The simplicial set of correspondences in `O` for `F`: an `n`-simplex is an admissible
diagram on the intervals of `{0, …, n}`. -/
def spanDiagrams : SSet.{u + 1} where
  obj n := {D : SpanShape.{u} n.unop.len ⥤ O // SpanShape.IsAdmissible F D}
  map θ := ↾fun D => ⟨SpanShape.map θ.unop ⋙ D.1, D.2.restrict θ.unop⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun D => Subtype.ext ?_
    change SpanShape.map (𝟙 n.unop) ⋙ D.1 = D.1
    rw [SpanShape.map_id, Functor.id_comp]
  map_comp {l m n} θ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun D => Subtype.ext ?_
    change SpanShape.map (ψ.unop ≫ θ.unop) ⋙ D.1 = _
    rw [SpanShape.map_comp]
    rfl

/-- The last end of an interval. -/
def SpanShape.lastFunctor (n : ℕ) : SpanShape.{u} n ⥤ Fin (n + 1) :=
  Monotone.functor (f := fun x : SpanShape.{u} n => x.last) fun _ _ h => h.2

variable {B : Type (u + 1)} [Category.{0} B] (P : O ⥤ B)

/-- The correspondences over a category `B`: an admissible diagram with a chain in `B` through
whose last ends it is read, so that the backward legs lie over identities. -/
def spanDiagramsOver : SSet.{u + 1} where
  obj n := {p : (spanDiagrams F).obj n × (nerve B).obj n //
    p.1.1 ⋙ P = SpanShape.lastFunctor n.unop.len ⋙ p.2}
  map {m n} θ := ↾fun p => ⟨((spanDiagrams F).map θ p.1.1, (nerve B).map θ p.1.2), by
    change SpanShape.map θ.unop ⋙ (p.1.1.1 ⋙ P) = _
    rw [p.2]
    rfl⟩
  map_id n := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom ((spanDiagrams F).map_id n) p.1.1
    · exact ConcreteCategory.congr_hom ((nerve B).map_id n) p.1.2
  map_comp {l m n} θ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom ((spanDiagrams F).map_comp θ ψ) p.1.1
    · exact ConcreteCategory.congr_hom ((nerve B).map_comp θ ψ) p.1.2

/-- The correspondences over `B` map to all correspondences. -/
def spanDiagramsOver.forget : spanDiagramsOver F P ⟶ spanDiagrams F where
  app _ := ↾fun p => p.1.1

/-- The correspondences over `B` lie over its nerve. -/
def spanDiagramsOver.proj : spanDiagramsOver F P ⟶ nerve B where
  app _ := ↾fun p => p.1.2

end InfinityCat
