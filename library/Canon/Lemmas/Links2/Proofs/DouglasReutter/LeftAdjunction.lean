import Canon.Lemmas.DouglasReutter.Reorder.Swap.Mate
import Canon.Published2.PlanarPivotal.LeftAdjunction

/-!
# The left adjunction in a planar pivotal 2-category

The proof that the state sum does not depend on the order of the vertices uses that the chosen right
adjoint of a 1-morphism is its left adjoint as well.

* `coAdj_eq_leftAdj`: this adjunction is the official one.
-/

open CategoryTheory Bicategory

namespace Published2.Links.DouglasReutter

universe w v u

/-- **The left adjunction** of the proofs is the official one, for every 1-morphism of every planar
pivotal 2-category. -/
theorem coAdj_eq_leftAdj {B : Type u} [Bicategory.{w, v} B] (P : PlanarPivotal B) {a b : B}
    (f : a ⟶ b) : _root_.DouglasReutter.Reorder.coAdj P f = PlanarPivotal.leftAdj P f :=
  rfl

end Published2.Links.DouglasReutter
