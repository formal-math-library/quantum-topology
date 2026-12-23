/-
Walk rules on Young diagrams.
-/
import Canon.KazhdanWenzl.BoxRule
import Canon.Lemmas.KazhdanWenzl.BCD.WalkRule

/-!
# Walk rules on diagrams

* `TubaWenzl.WalkRule.IsBoxRule`: the vertices of the walk rule are the diagrams of a set `S`,
  two of them neighbours when they differ by one box.
-/

namespace TubaWenzl.WalkRule

universe w

variable {k : Type w} [Field k] {P : Param k}

/-- The vertices of the walk rule are, by the injective map `f`, the diagrams of `S`, the root
is the empty diagram and the neighbours are the diagrams one box away. -/
structure IsBoxRule (Γ : WalkRule P) (S : Set YoungDiagram) (f : Γ.V → YoungDiagram) : Prop where
  /-- Different vertices have different diagrams. -/
  injective : Function.Injective f
  /-- The diagrams of the vertices are those of `S`. -/
  range : Set.range f = S
  /-- The root is the empty diagram. -/
  root : f Γ.root = ⊥
  /-- Neighbours differ by one box. -/
  nbr : ∀ a b, b ∈ Γ.nbr a ↔ Adjacent (f a) (f b)

end TubaWenzl.WalkRule
