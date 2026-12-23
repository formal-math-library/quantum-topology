/-
A small model of a Hopf algebra of finite type.
-/
import Canon.Lemmas.Hopf.SubalgebraHopf
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.RingTheory.FiniteType

/-!
# Small models of Hopf algebras of finite type

A commutative Hopf algebra of finite type over a field `k`, in any universe, is isomorphic to one in
the universe of `k`. The coend of a fibre functor lives in the universe of the category, so this
makes it an affine group over `k` in the sense of the classification of reductive groups.

* `HopfAlgebra.exists_small_model`.
-/

universe u v

namespace HopfAlgebra

/-- A Hopf algebra of finite type has a model in the universe of the base. -/
theorem exists_small_model (k : Type u) [CommRing k] (A : Type v) [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] :
    ∃ (H : Type u) (_ : CommRing H) (_ : HopfAlgebra k H), Nonempty (H ≃ₐc[k] A) := by
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType k A)
  let H := MvPolynomial (Fin n) k ⧸ RingHom.ker p
  let e : A ≃ₐ[k] H := (Ideal.quotientKerAlgEquivOfSurjective hp).symm
  let hH : HopfAlgebra k H := ofAlgEquiv e
  exact ⟨H, inferInstance, hH, ⟨(BialgEquiv.ofAlgEquiv e
    (AlgHom.ext fun a => counit_ofAlgEquiv e a)
    (AlgHom.ext fun a => (comul_ofAlgEquiv e a).symm)).symm⟩⟩

end HopfAlgebra
