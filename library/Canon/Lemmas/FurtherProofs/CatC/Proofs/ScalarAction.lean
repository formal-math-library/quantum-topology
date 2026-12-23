import Canon.Lemmas.FurtherProofs.CatC.Proofs.TwoVectHom
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The action of scalars on morphisms of 2-vector spaces

The scalars act on the morphisms out of the unit of a bicategory of 2-vector spaces, and this
action commutes with composition.

## Main results

* `FurtherProofs.CatC.IsTwoVect.smul_id`: on the endomorphisms of the unit it is the given one.
* `FurtherProofs.CatC.IsTwoVect.exists_linear_postcomp`: composition is linear.
-/

open CategoryTheory CategoryTheory.Limits Bicategory

universe w v u

namespace FurtherProofs.CatC.IsTwoVect

variable {B : Type u} [Bicategory.{w, v} B] {e : B} [Preadditive (e ⟶ e)] [Linear ℂ (e ⟶ e)]

/-- On the endomorphisms of the unit the action of scalars is the given one. -/
theorem smul_id (h : IsTwoVect e) (u : e ⟶ e) (z : ℂ) : z • 𝟙 u = scalar u z :=
  (scalar_eq_smul h.isSimpleBasis u z).symm

/-- Composition with a morphism is linear, for all linear structures with the action of scalars. -/
theorem exists_linear_postcomp (h : IsTwoVect e) {a b : B} [Preadditive (e ⟶ a)]
    [Linear ℂ (e ⟶ a)] [Preadditive (e ⟶ b)] [Linear ℂ (e ⟶ b)]
    (ha : ∀ (u : e ⟶ a) (z : ℂ), z • 𝟙 u = scalar u z)
    (hb : ∀ (u : e ⟶ b) (z : ℂ), z • 𝟙 u = scalar u z) (f : a ⟶ b) :
    ∃ _ : (postcomp e f).Additive, (postcomp e f).Linear ℂ := by
  have := h.isLeftAdjoint f
  have := h.hasFiniteCoproducts e a
  have := HasBinaryBiproducts.of_hasBinaryCoproducts (C := e ⟶ a)
  have := h.preservesFiniteColimits_postcomp f
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (postcomp e f)
  refine ⟨Functor.additive_of_preservesBinaryBiproducts _, (Functor.linear_iff ℂ _).2 fun u z => ?_⟩
  rw [ha]
  exact (scalar_whiskerRight u f z).trans (hb _ z).symm

end FurtherProofs.CatC.IsTwoVect
