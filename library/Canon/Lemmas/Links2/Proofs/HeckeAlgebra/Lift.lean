import Canon.Lemmas.Links2.Proofs.HeckeAlgebra.Basic
import Canon.Published2.HeckeTower.GeneratorUnit
import Canon.Published2.HeckeTower.Infinite
import Canon.Published2.HeckeTower.Presentation

/-!
# Homomorphisms out of the Hecke algebras

Elements of an algebra that satisfy the relations of the Hecke algebra give a homomorphism out of
`Canon.HeckeAlgebra a b n` and one out of the official algebra.  The conditions are the same, and
the isomorphism of the two algebras that keeps the generators carries one homomorphism to the other.
The inductive limits of the two towers of algebras are isomorphic in the same way.  If the parameter
`b` is invertible, the generators are invertible in both algebras.

## Main statements

* `Published2.Links.HeckeAlgebra.isHeckeFamily_iff`: the conditions on the elements.
* `Published2.Links.HeckeAlgebra.lift_algEquiv`: the homomorphisms agree.
* `Published2.Links.HeckeAlgebra.existsUnique_infiniteAlgebra_equiv`: the inductive limits.
* `Published2.Links.HeckeAlgebra.map_unitT`: the generators as invertible elements.
-/

namespace Published2.Links.HeckeAlgebra

open HeckeTower

variable {R : Type*} [CommRing R] {a b : R} {n : ℕ}

section Lift

variable {A : Type*} [Ring A] [Algebra R A] {f : Fin (n - 1) → A}

/-- The official conditions on the images of the generators are those of the proofs. -/
theorem isHeckeFamily_iff : IsHeckeFamily a b n f ↔
    (∀ i, f i * f i = a • f i + b • 1) ∧
      (∀ i j : Fin (n - 1), i.val + 1 < j.val → f i * f j = f j * f i) ∧
      ∀ i j : Fin (n - 1), i.val + 1 = j.val → f i * f j * f i = f j * f i * f j := by
  simp only [← Algebra.algebraMap_eq_smul_one]
  exact ⟨fun h => ⟨h.quadratic, h.comm, fun i j hij => h.braid i j hij.symm⟩,
    fun h => ⟨h.1, fun i j hij => h.2.2 i j hij.symm, h.2.1⟩⟩

/-- **The homomorphisms with given values on the generators agree** for all rings, parameters and
numbers of strands, through the isomorphism of the two Hecke algebras. -/
theorem lift_algEquiv (h : IsHeckeFamily a b n f) (quad comm braid) (x : Canon.HeckeAlgebra a b n) :
    lift h (algEquiv a b n x) = Canon.HeckeAlgebra.lift f quad comm braid x := by
  have key : (lift h).comp (algEquiv a b n).toAlgHom =
      Canon.HeckeAlgebra.lift f quad comm braid :=
    Canon.HeckeAlgebra.algHom_ext fun i => by
      change lift h (algEquiv a b n (Canon.HeckeAlgebra.T a b n i)) = _
      rw [algEquiv_T, Canon.HeckeAlgebra.lift_T]
      exact HeckeAlgebraB.lift_T a b f h.quadratic h.braid h.comm i
  exact DFunLike.congr_fun key x

end Lift

/-- **The generators as invertible elements agree** for every invertible parameter `b`. -/
theorem map_unitT [Invertible b] (hb : IsUnit b) (i : Fin (n - 1)) :
    Units.map (algEquiv a b n).toRingHom.toMonoidHom (Canon.HeckeAlgebra.unitT hb i) =
      generatorUnit a b i :=
  Units.ext (algEquiv_T i)

variable (a b) in
/-- **The inductive limits of the two towers are isomorphic**: exactly one isomorphism extends the
isomorphisms of the Hecke algebras that keep the generators. -/
theorem existsUnique_infiniteAlgebra_equiv :
    ∃! e : Canon.HeckeAlgebra.Limit a b ≃ₐ[R] InfiniteAlgebra R a b,
      ∀ n x, e (Canon.HeckeAlgebra.toLimit a b n x) =
        HeckeAlgebraB.toLimit a b n (algEquiv a b n x) :=
  ⟨limitEquiv a b, fun _ => limitEquiv_toLimit, fun _ he =>
    AlgEquiv.coe_toAlgHom_injective (DirectLimit.Algebra.hom_ext _ fun n => AlgHom.ext fun x =>
      (he n x).trans (limitEquiv_toLimit x).symm)⟩

end Published2.Links.HeckeAlgebra
