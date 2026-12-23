import Canon.InfinityCat.NDelta
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Connected nerves

The nerve of a category with an object that has a morphism to every object is connected.  In
particular the nerve of the opposite of `Δⁿ`, the shape of the `n`-fold simplicial objects, is
connected, and its set of vertices is small.

## Main results

* `InfinityCat.isConnected_nerve_of_forall_hom`: the nerve of a category with an object that
  has a morphism to every object is connected.
* `InfinityCat.NDelta.isConnected`, `InfinityCat.NDelta.small_obj_zero`: the nerve of the
  opposite of `Δⁿ` is connected and has a small set of vertices.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The nerve of a category with an object that has a morphism to every object is
connected. -/
theorem isConnected_nerve_of_forall_hom {J : Type u} [Category.{0} J] (j₀ : J)
    (h : ∀ j : J, Nonempty (j₀ ⟶ j)) : (nerve J).IsConnected := by
  have key : ∀ x : (nerve J) _⦋0⦌, SSet.π₀.mk x = SSet.π₀.mk (nerveEquiv.symm j₀) := by
    intro x
    obtain ⟨j, rfl⟩ := nerveEquiv.symm.surjective x
    obtain ⟨f⟩ := h j
    exact (SSet.π₀.sound (nerve.edgeMk f)).symm
  have : (nerve J).IsPreconnected := ⟨fun a b => by
    induction a with
    | mk x =>
      induction b with
      | mk y => exact (key x).trans (key y).symm⟩
  have : (nerve J).Nonempty := Nonempty.intro (nerveEquiv.symm j₀)
  exact SSet.IsConnected.mk

/-- The nerve of the opposite of `Δⁿ` is connected: the object with `[0]` in each place is
terminal in `Δⁿ`. -/
instance NDelta.isConnected (n : ℕ) : (NDelta.{u} n).IsConnected :=
  isConnected_nerve_of_forall_hom (op (DeltaN.of.{u} fun _ : Fin n => ⦋0⦌)) fun X =>
    ⟨Quiver.Hom.op (fun k => SimplexCategory.const (X.unop.shape k) ⦋0⦌ 0 :
      X.unop ⟶ DeltaN.of.{u} fun _ : Fin n => ⦋0⦌)⟩

/-- The set of vertices of the nerve of the opposite of `Δⁿ` is small. -/
instance NDelta.small_obj_zero (n : ℕ) : Small.{0} ((NDelta.{u} n) _⦋0⦌) := by
  refine small_of_injective (β := Fin n → ℕ)
    (f := fun x k => ((nerveEquiv x).unop.shape k).len) fun x y hxy => ?_
  apply nerveEquiv.injective
  apply Opposite.unop_injective
  apply ULift.ext
  funext k
  exact SimplexCategory.ext (congrFun hxy k)

end InfinityCat
