/-
Isomorphisms of Morita contexts are isomorphisms of their second bimodules.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.Morita.ContextHomLaws
import Canon.Lemmas.Morita.FrobeniusDual
import Canon.Lemmas.Morita.Pairing

/-!
# Isomorphisms of Morita contexts

A Morita context `(M, N, ε, η)` between `A` and `B` is an adjoint equivalence with 1-cells `M` and
`N`, so that `N` determines the rest of it: the isomorphisms between two Morita contexts correspond
to the isomorphisms between their second bimodules.

## Main definitions

* `FurtherTheorems.FrobeniusTheories.secondIso a`: the isomorphism of the second bimodules given by the
  isomorphism `a` of Morita contexts.
* `FurtherTheorems.FrobeniusTheories.equivalenceContext e`: the Morita context of an adjoint
  equivalence.

## Main statements

* `FurtherTheorems.FrobeniusTheories.exists_secondIso_eq`,
  `FurtherTheorems.FrobeniusTheories.secondIso_injective`.
-/

universe u

open CategoryTheory Bicategory MulOpposite Morita Morita.Alg2 Morita.Bimodule

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- The isomorphism between the second bimodules of two isomorphic Morita contexts. -/
def secondIso {c c' : Context A B} (a : c ≅ c') : c.N ≅ c'.N where
  hom := a.hom.g
  inv := a.inv.g
  hom_inv_id := congrArg Context.Hom.g a.hom_inv_id
  inv_hom_id := congrArg Context.Hom.g a.inv_hom_id

/-- The adjunction of a Morita context. -/
def contextAdjunction (c : Context A B) : c.M ⊣ c.N :=
  adjunctionOfTriangles k c.unit.hom c.counit.hom c.left_triangle c.right_triangle

/-- The Morita context of an adjoint equivalence. -/
def equivalenceContext (e : A ≌ B) : Context A B where
  M := e.inv
  N := e.hom
  counit := e.unit.symm
  unit := e.counit.symm
  left_triangle := by
    have h := congrArg (fun i => i.inv ≫ (ρ_ e.inv).hom) e.right_triangle
    simpa [rightZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.iso] using h
  right_triangle := by
    have h := congrArg (fun i => i.inv ≫ (λ_ e.hom).hom) e.left_triangle
    simpa [leftZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.iso] using h

/-- Every isomorphism between the second bimodules of two Morita contexts comes from an isomorphism
of Morita contexts. -/
theorem exists_secondIso_eq {c c' : Context A B} (η : c.N ≅ c'.N) :
    ∃ a : c ≅ c', secondIso a = η := by
  let α : c'.M ≅ c.M := (conjugateIsoEquiv (contextAdjunction c) (contextAdjunction c')).symm η
  have hα : c.unit.hom ≫ c.M ◁ η.hom = c'.unit.hom ≫ α.hom ▷ c'.N := by
    have := (contextAdjunction c).unit_conjugateEquiv (contextAdjunction c') α.hom
    rwa [show Bicategory.conjugateEquiv (contextAdjunction c) (contextAdjunction c') α.hom =
      η.hom from Equiv.apply_symm_apply (Bicategory.conjugateEquiv _ _) η.hom] at this
  have h : c.unit.hom ≫ α.inv ▷ c.N ≫ c'.M ◁ η.hom = c'.unit.hom := by
    rw [← whisker_exchange, ← Category.assoc, hα, Category.assoc, ← comp_whiskerRight,
      Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  refine ⟨Context.isoMk α.symm η ?_ (Context.comp_counit_of_unit_comp α.inv η.hom h), Iso.ext rfl⟩
  rw [← cancel_epi c.unit.hom, Iso.hom_inv_id]
  have := congrArg (· ≫ c'.unit.inv) h
  simpa using this

/-- The pairing with values in `B` of a Morita context is non-degenerate in its first variable. -/
theorem eq_of_pairB_eq (c : Context A B) {x y : c.M.carrier}
    (h : ∀ n, c.pairB x n = c.pairB y n) : x = y := by
  have key : ∀ z : (c.N ≫ c.M).carrier,
      c.M.str.rsmul (op (c.counit.hom z)) x = c.M.str.rsmul (op (c.counit.hom z)) y := fun z => by
    induction z using Tensor.induction_on with
    | zero => simp
    | tmul n m =>
      rw [c.rsmul_counit, c.rsmul_counit]
      exact congrArg (fun b => c.M.str.lsmul b m) (h n)
    | add z w hz hw => simp only [map_add, op_add, LinearMap.add_apply, hz, hw]
  have h₁ := key (c.counit.inv (1 : A.carrier))
  simpa using h₁

/-- An isomorphism of Morita contexts is determined by its second component. -/
theorem secondIso_injective {c c' : Context A B} {a b : c ≅ c'} (h : secondIso a = secondIso b) :
    a = b := by
  have hg : a.hom.g = b.hom.g := congrArg Iso.hom h
  refine Iso.ext (Context.Hom.ext (hom₂_ext_apply fun m => eq_of_pairB_eq c' fun n' => ?_) hg)
  obtain ⟨n, rfl⟩ : ∃ n, (secondIso a).hom n = n' :=
    ⟨(secondIso a).inv n', inv_hom_apply (secondIso a) n'⟩
  refine (a.hom.unit_inv_apply m n).trans ((b.hom.unit_inv_apply m n).symm.trans ?_)
  rw [← hg]
  rfl

end FurtherTheorems.FrobeniusTheories
