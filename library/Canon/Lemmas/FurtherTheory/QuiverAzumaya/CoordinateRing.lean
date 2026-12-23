/-
The coordinate ring of the quantised locus of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.FrobeniusLift
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.InvSubmonoid
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# The coordinate ring of the quantised locus

A family of matrices over a commutative algebra with invertible factors is a homomorphism from the
coordinate ring of the quantised locus, and it is determined by the family.  The ring is an
integrally closed domain of finite type.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] {d : Q.I₀ → ℕ}

/-- Homomorphisms that agree on the coordinate functions are equal. -/
theorem framed_algHom_ext {A : Type*} [Ring A] [Algebra ℂ A]
    {f g : FramedCoordinateRing ℂ Q d →ₐ[ℂ] A}
    (h : ∀ x i j, f (FramedCoordinateRing.gen ℂ Q d x i j) =
      g (FramedCoordinateRing.gen ℂ Q d x i j)) : f = g :=
  Localization.algHom_ext (A := MvPolynomial (Q.Entry d) ℂ)
    (Submonoid.powers (framedDeterminant ℂ Q d)) (MvPolynomial.algHom_ext fun _ => h _ _ _)

section Hom

variable {A : Type*} [CommRing A] [Algebra ℂ A] (M : Q.MatrixFamily d A)
  (hs : ∀ e, IsUnit (sourceFactor (1 : ℂ) M e)) (ht : ∀ e, IsUnit (targetFactor (1 : ℂ) M e))

/-- The homomorphism to a commutative algebra of a family of matrices with invertible factors. -/
def framedHom : FramedCoordinateRing ℂ Q d →ₐ[ℂ] A :=
  framedLift M (fun _ _ _ => Subalgebra.center_eq_top ℂ A ▸ trivial) hs ht

/-- Its values on the coordinate functions. -/
theorem framedHom_gen (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    framedHom M hs ht (FramedCoordinateRing.gen ℂ Q d x i j) = M x i j := by
  rw [framedHom, ← toFramed_gen, framedLift_toFramed, centralLift_gen]

end Hom

omit [Fintype Q.I₁] in
/-- There is a family of complex matrices whose factors are all one: the identity at the loops and
zero at the other arrows. -/
theorem exists_factors_eq_one :
    ∃ M : Q.MatrixFamily d ℂ, ∀ e, sourceFactor (1 : ℂ) M e = 1 ∧ targetFactor (1 : ℂ) M e = 1 := by
  let M : Q.MatrixFamily d ℂ := fun x => Matrix.of fun i j =>
    if Q.doubledSource x = Q.doubledTarget x ∧ (i : ℕ) = j then 1 else 0
  have hM : ∀ x i j, M x i j =
      if Q.doubledSource x = Q.doubledTarget x ∧ (i : ℕ) = j then 1 else 0 := fun _ _ _ => rfl
  have h0 : ∀ x, Q.doubledSource x ≠ Q.doubledTarget x → M x = 0 := fun x hx => by
    ext i j
    rw [hM, if_neg fun h => hx h.1, Matrix.zero_apply]
  refine ⟨M, fun e => ⟨?_, ?_⟩⟩
  · unfold sourceFactor
    split_ifs with he
    · exact Matrix.ext fun i j => (if_congr ((and_iff_right he).trans
        (Fin.ext_iff (a := i) (b := j)).symm) rfl rfl).trans Matrix.one_apply.symm
    · rw [h0 (.inl e) he]
      exact (congrArg (fun Z : Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) ℂ => 1 + (1 : ℂ) • Z)
        (Matrix.zero_mul _)).trans (by simp)
  · unfold targetFactor
    split_ifs with he
    · exact Matrix.ext fun i j => (if_congr ((and_iff_right he.symm).trans
        (Fin.ext_iff (a := i) (b := j)).symm) rfl rfl).trans Matrix.one_apply.symm
    · rw [h0 (.inl e) he]
      exact (congrArg (fun Z : Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) ℂ => 1 + (1 : ℂ) • Z)
        (Matrix.mul_zero _)).trans (by simp)

/-- The product of the determinants of the factors is not zero. -/
theorem framedDeterminant_ne_zero : framedDeterminant ℂ Q d ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_factors_eq_one (Q := Q) (d := d)
  let f := framedHom M (fun e => (hM e).1 ▸ isUnit_one) fun e => (hM e).2 ▸ isUnit_one
  have : Nontrivial (Localization.Away (framedDeterminant ℂ Q d)) := f.toRingHom.domain_nontrivial
  intro h
  have hu := IsLocalization.map_units (Localization.Away (framedDeterminant ℂ Q d))
    (⟨_, Submonoid.mem_powers _⟩ : Submonoid.powers (framedDeterminant ℂ Q d))
  simp [h] at hu

/-- The powers of the determinant are not zero divisors. -/
theorem powers_framedDeterminant_le :
    Submonoid.powers (framedDeterminant ℂ Q d) ≤ nonZeroDivisors (MvPolynomial (Q.Entry d) ℂ) :=
  powers_le_nonZeroDivisors_of_noZeroDivisors framedDeterminant_ne_zero

/-- The coordinate ring of the quantised locus is a domain. -/
instance isDomain_framedCoordinateRing : IsDomain (FramedCoordinateRing ℂ Q d) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.Away (framedDeterminant ℂ Q d))
    (powers_framedDeterminant_le (Q := Q) (d := d))

/-- The coordinate ring of the quantised locus is integrally closed. -/
instance isIntegrallyClosed_framedCoordinateRing :
    IsIntegrallyClosed (FramedCoordinateRing ℂ Q d) :=
  isIntegrallyClosed_of_isLocalization (Localization.Away (framedDeterminant ℂ Q d)) _
    (powers_framedDeterminant_le (Q := Q) (d := d))

/-- The coordinate ring of the quantised locus is of finite type. -/
instance finiteType_framedCoordinateRing :
    Algebra.FiniteType ℂ (FramedCoordinateRing ℂ Q d) :=
  have := IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (framedDeterminant ℂ Q d))
    (Localization.Away (framedDeterminant ℂ Q d))
  Algebra.FiniteType.trans (S := MvPolynomial (Q.Entry d) ℂ)
    (A := Localization.Away (framedDeterminant ℂ Q d)) inferInstance this

end FurtherTheory.QuiverAzumaya

end
