/-
The maps at the three legs of a vertex from maps at the two ends of every band.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.TopWindows

/-!
# The maps at the ends of the bands

A map from the lanes at the tail of a band to one line and one from the lanes at its head give
at each dart a map from its window, and at each vertex a map from the three windows to the row
of the three legs. Every choice of junctions on the bands is read through these maps.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.endMap`: the map at a dart.
* `LatticeConjectures.Skein.ThickGraph.windowEnds`: the map at a vertex.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB RibbonGraphB RibbonDiagramB

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u w v

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ) {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {n : E → ℕ} (a : ∀ e, Fin (n e) → C × Bool) (up : E → Bool) (col : E → C)

/-- The map at a dart of maps at the two ends of its band. -/
def endMap (atTail : ∀ e, obj (listRow (List.ofFn (a e))) ⟶
      obj (FreeMonoidalCategory.of (col e, up e)))
    (atHead : ∀ e, obj (listRow (List.ofFn fun j => ((a e j.rev).1, !(a e j.rev).2))) ⟶
      obj (FreeMonoidalCategory.of (col e, !up e)))
    (d : D) : obj (listRow (G.endList a d)) ⟶ obj (FreeMonoidalCategory.of (G.legEnd up col d)) :=
  if h : G.isHead d = true then
    eqToHom (by simp [endList, h]) ≫ atHead (Γ.edge d) ≫ eqToHom (by simp [legEnd, h])
  else eqToHom (by simp [endList, h]) ≫ atTail (Γ.edge d) ≫ eqToHom (by simp [legEnd, h])

/-- The map at a vertex: from the three windows to the row of the three legs. -/
def windowEnds (f : ∀ d, obj (listRow (G.endList a d)) ⟶
      obj (FreeMonoidalCategory.of (G.legEnd up col d))) (v : V) :
    obj ((G.windowRow a v 0).tensor ((G.windowRow a v 1).tensor (G.windowRow a v 2))) ⟶
      obj (G.vertexRow up col v) :=
  f (Γ.rot (Γ.rot (G.base v))) ⊗ₘ (f (Γ.rot (G.base v)) ⊗ₘ f (G.base v))

end LatticeConjectures.Skein.ThickGraph
