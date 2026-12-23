/-
Invertible endofunctors of vector spaces as a bimodule category over themselves are trivial.
-/
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Invertible endofunctors of the regular bimodule category of vector spaces

A bimodule functor from the regular bimodule category of vector spaces to itself is the tensor
product with its value at the one-dimensional space, so dimensions are multiplied under
composition and an invertible one is isomorphic to the identity.

* `FusionFieldTheory.nonempty_iso_id_of_comp_iso_id`: the statement.
-/

namespace FusionFieldTheory

open CategoryTheory MonoidalCategory TensorCat
open TensorCat.FinTensorCat (vect)

universe w

variable {k : Type w} [Field k]

/-- A bimodule functor of `Vect` into itself with a right inverse is isomorphic to the identity. -/
theorem nonempty_iso_id_of_comp_iso_id
    {f g : FinBimodCat.regular (vect k) ⟶ FinBimodCat.regular (vect k)} (e : f ≫ g ≅ 𝟙 _) :
    Nonempty (f ≅ 𝟙 (FinBimodCat.regular (vect k))) := by
  let v : FGModuleCat.{w} k := f.toFunctor.obj (𝟙_ (vect k).carrier)
  let u : FGModuleCat.{w} k := g.toFunctor.obj (𝟙_ (vect k).carrier)
  let G : FGModuleCat.{w} k ⥤ FGModuleCat.{w} k := g.toFunctor
  let j₁ : G.obj (v ⊗ 𝟙_ (FGModuleCat.{w} k)) ≅ G.obj v := G.mapIso (ρ_ v)
  let j₂ : v ⊗ u ≅ G.obj (v ⊗ 𝟙_ (FGModuleCat.{w} k)) :=
    Functor.LeftLinear.μₗIso g.toFunctor (C := (vect k).carrier) v
      (show (FinBimodCat.regular (vect k)).carrier from 𝟙_ (vect k).carrier)
  let j₃ : G.obj v ≅ 𝟙_ (FGModuleCat.{w} k) := (evalUnit _).mapIso e
  have hdim : Module.finrank k (v ⊗ u : FGModuleCat.{w} k).obj =
      Module.finrank k (𝟙_ (FGModuleCat.{w} k)).obj :=
    (FGModuleCat.isoToLinearEquiv (j₂ ≪≫ j₁ ≪≫ j₃)).finrank_eq
  change Module.finrank k (TensorProduct k v.obj u.obj) = Module.finrank k k at hdim
  rw [Module.finrank_tensorProduct, Module.finrank_self] at hdim
  have hv : Module.finrank k v.obj = 1 := Nat.eq_one_of_mul_eq_one_right hdim
  have := isEquivalence_evalUnit_vect (FinBimodCat.regular (vect k))
  refine ⟨(evalUnit _).preimageIso ?_⟩
  exact (LinearEquiv.ofFinrankEq v.obj (𝟙_ (FGModuleCat.{w} k)).obj
    (hv.trans (Module.finrank_self k).symm)).toFGModuleCatIso

end FusionFieldTheory
