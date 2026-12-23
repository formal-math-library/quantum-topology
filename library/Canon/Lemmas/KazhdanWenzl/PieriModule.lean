import Canon.Lemmas.Algebra.SimpleFamily
import Canon.Lemmas.KazhdanWenzl.PieriMatrix
import Mathlib.LinearAlgebra.StdBasis

/-!
# The modules of the labels of a Pieri system

Let `P` be a Pieri system for an object `X`. The morphisms from the object `P.T m i` of a label
of level `m` to the `m`-th tensor power of `X` form a module over the endomorphism algebra of
the tensor power, by composition (`CategoryTheory.Preadditive.moduleEndRight`). These are the
simple modules of that algebra:

* `CategoryTheory.Linear.isScalarTower_end_hom`: the action of `End Z` on the morphisms
  `Y ⟶ Z` is compatible with the scalars.
* `P.action_bijective`: the endomorphism algebra of the tensor power is the product of the
  algebras of linear endomorphisms of the modules of the labels, through the action map
  `SimpleFamily.action`.
* `P.branching m j`, `P.branching_comp`: restricted to the endomorphisms `a ▷ X` of the
  tensor power of level `m + 1`, the module of a label `j` is the direct sum of the modules of
  the labels of level `m` joined to `j`.
-/

namespace CategoryTheory.Linear

universe v u

variable (k : Type*) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The action of the endomorphisms of `Z` on the morphisms from `Y` to `Z` by composition is
compatible with the scalars. -/
instance isScalarTower_end_hom (Y Z : C) : IsScalarTower k (End Z) (Y ⟶ Z) :=
  ⟨fun r a f => Linear.comp_smul _ _ _ f r a⟩

end CategoryTheory.Linear

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

namespace PieriSystem

variable {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}
  {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C} (P : PieriSystem k X I edge)

section Action

/-- An endomorphism of the tensor power is determined by its action on the modules of the
labels. -/
theorem action_injective (m : ℕ) :
    Function.Injective
      (SimpleFamily.action k (End (lpow X m)) fun i : I m => P.T m i ⟶ lpow X m) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha => ?_
  refine P.hom_ext_incl fun i p => ?_
  have h := congrArg (fun φ : ∀ i : I m, Module.End k (P.T m i ⟶ lpow X m) =>
    φ i (P.incl m i p)) ha
  rw [Limits.comp_zero]
  exact h

/-- Every family of linear endomorphisms of the modules of the labels is the action of an
endomorphism of the tensor power. -/
theorem action_surjective (m : ℕ) :
    Function.Surjective
      (SimpleFamily.action k (End (lpow X m)) fun i : I m => P.T m i ⟶ lpow X m) := by
  intro φ
  refine ⟨∑ i, ∑ p, P.proj m i p ≫ φ i (P.incl m i p), ?_⟩
  funext i
  refine (P.inclBasis m i).ext fun p => ?_
  rw [inclBasis_apply, SimpleFamily.action_apply]
  show P.incl m i p ≫ (∑ i, ∑ p, P.proj m i p ≫ φ i (P.incl m i p)) = _
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [Preadditive.comp_sum, Finset.sum_eq_single p]
    · rw [← Category.assoc, incl_proj_self, Category.id_comp]
    · intro q _ hq
      rw [← Category.assoc, P.incl_proj_of_ne (Ne.symm hq), Limits.zero_comp]
    · intro h
      exact absurd (Finset.mem_univ p) h
  · intro i' _ hi'
    rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [← Category.assoc, P.incl_proj_of_label_ne (Ne.symm hi'), Limits.zero_comp]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The endomorphism algebra of the `m`-th tensor power is the product of the algebras of
linear endomorphisms of the modules of the labels of level `m`. -/
theorem action_bijective (m : ℕ) :
    Function.Bijective
      (SimpleFamily.action k (End (lpow X m)) fun i : I m => P.T m i ⟶ lpow X m) :=
  ⟨P.action_injective m, P.action_surjective m⟩

end Action

section Branching

variable [MonoidalLinear k C] (m : ℕ) (j : I (m + 1))

open Classical in
/-- The morphism to the tensor power of level `m + 1` made of morphisms to the tensor power of
level `m` from the objects of the labels joined to `j`, as a linear map. -/
noncomputable def branchingHom :
    (∀ i : {i : I m // edge m i j}, (P.T m i.1 ⟶ lpow X m)) →ₗ[k]
      (P.T (m + 1) j ⟶ lpow X (m + 1)) where
  toFun f := (∑ i : {i : I m // edge m i j}, P.inclR i.1 j ≫ f i ▷ X :
    P.T (m + 1) j ⟶ lpow X m ⊗ X)
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, MonoidalPreadditive.add_whiskerRight, Preadditive.comp_add]
  map_smul' c f := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

open Classical in
/-- The module of a label `j` of level `m + 1` is the direct sum of the modules of the labels
of level `m` joined to `j`: the isomorphism that maps the inclusion along a path to a label
`i`, in the summand of `i`, to the inclusion along the path continued to `j`. -/
noncomputable def branching :
    (∀ i : {i : I m // edge m i j}, (P.T m i.1 ⟶ lpow X m)) ≃ₗ[k]
      (P.T (m + 1) j ⟶ lpow X (m + 1)) :=
  (Pi.basis fun i : {i : I m // edge m i j} => P.inclBasis m i.1).equiv
    (P.inclBasis (m + 1) j) (Equiv.refl _)

omit [MonoidalLinear k C] in
open Classical in
/-- The value of `branching` at an inclusion along a path. -/
theorem branching_single (i : {i : I m // edge m i j}) (p : P.Path m i.1) :
    P.branching m j (Pi.single i (P.incl m i.1 p)) = P.incl (m + 1) j ⟨i, p⟩ := by
  have h := (Pi.basis fun i : {i : I m // edge m i j} => P.inclBasis m i.1).equiv_apply
    ⟨i, p⟩ (P.inclBasis (m + 1) j) (Equiv.refl _)
  have h1 : (Pi.basis fun i : {i : I m // edge m i j} => P.inclBasis m i.1) ⟨i, p⟩ =
      Pi.single i (P.incl m i.1 p) := by
    rw [Pi.basis_apply, inclBasis_apply]
  exact (congrArg _ h1.symm).trans (h.trans (P.inclBasis_apply (m + 1) j ⟨i, p⟩))

open Classical in
/-- The value of `branching`. -/
theorem branching_apply (f : ∀ i : {i : I m // edge m i j}, (P.T m i.1 ⟶ lpow X m)) :
    P.branching m j f = (∑ i : {i : I m // edge m i j}, P.inclR i.1 j ≫ f i ▷ X :
      P.T (m + 1) j ⟶ lpow X m ⊗ X) := by
  have h : (P.branching m j).toLinearMap = P.branchingHom m j := by
    refine (Pi.basis fun i : {i : I m // edge m i j} => P.inclBasis m i.1).ext fun s => ?_
    obtain ⟨i, p⟩ := s
    rw [Pi.basis_apply, inclBasis_apply, LinearEquiv.coe_coe, branching_single]
    show _ = (∑ i' : {i : I m // edge m i j},
      P.inclR i'.1 j ≫ (Pi.single i (P.incl m i.1 p) : ∀ i : {i : I m // edge m i j},
        (P.T m i.1 ⟶ lpow X m)) i' ▷ X : P.T (m + 1) j ⟶ lpow X m ⊗ X)
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
      rfl
    · intro i' _ hi'
      rw [Pi.single_eq_of_ne hi', MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  exact congrFun (congrArg DFunLike.coe h) f

/-- The isomorphism `branching` is compatible with the actions of the endomorphisms of the
tensor power of level `m`: on the module of `j` they act through `a ▷ X`. -/
theorem branching_comp (f : ∀ i : {i : I m // edge m i j}, (P.T m i.1 ⟶ lpow X m))
    (a : lpow X m ⟶ lpow X m) :
    P.branching m j (fun i => f i ≫ a) =
      (P.branching m j f ≫ a ▷ X : P.T (m + 1) j ⟶ lpow X m ⊗ X) := by
  classical
  rw [branching_apply, branching_apply, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_whiskerRight, Category.assoc]

end Branching

end PieriSystem

end KazhdanWenzl
