import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalConnection
import Canon.Lemmas.SatakeCategory.SmoothDifferentiallySimple
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Derivations of a smooth affine curve

A non-zero derivation of a Dedekind domain of finite type over a field of characteristic zero
carries some element out of all but finitely many maximal ideals, and a smooth domain which is not
a field has one.  So on a smooth affine curve a crystal of generic rank one, torsion free and
non-zero at the closed points, is a line bundle, with no choice of derivation.

## Main results

* `LanglandsTheory.finite_setOf_derivation_stable`
* `LanglandsTheory.CrystalPoint.invertible_modules_of_smooth`
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat Polynomial

noncomputable section

namespace LanglandsTheory

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- A derivation stabilising a maximal ideal of an algebra of finite type takes values in it. -/
theorem derivation_apply_mem [Algebra.FiniteType k A] (D : Derivation k A A) {p : Ideal A}
    [p.IsMaximal] (hp : ∀ t ∈ p, D t ∈ p) (a : A) : D a ∈ p := by
  let := Ideal.Quotient.field p
  have : Module.Finite k (A ⧸ p) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ p)
  let x : A ⧸ p := Ideal.Quotient.mk p a
  have hmk (P : k[X]) : Ideal.Quotient.mk p (aeval a P) = aeval x P :=
    (aeval_algHom_apply (Ideal.Quotient.mkₐ k p) a P).symm
  have hd : aeval x (derivative (minpoly k x)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k x).aeval_derivative_ne_zero (minpoly.aeval k x)
  have h := hp _ (Ideal.Quotient.eq_zero_iff_mem.1 ((hmk _).trans (minpoly.aeval k x)))
  rw [Derivation.map_aeval, smul_eq_mul, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, hmk] at h
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((mul_eq_zero.1 h).resolve_left hd)

/-- A non-zero derivation stabilises finitely many maximal ideals only. -/
theorem finite_setOf_derivation_stable [IsDedekindDomain A] [Algebra.FiniteType k A]
    {D : Derivation k A A} (hD : D ≠ 0) :
    (Set.ofPred fun p : MaximalSpectrum A => ∀ t ∈ p.asIdeal, D t ∈ p.asIdeal).Finite := by
  obtain ⟨a, ha⟩ : ∃ a, D a ≠ 0 := by
    by_contra! h
    exact hD (Derivation.ext h)
  have : Finite {J : Ideal A // J ∣ Ideal.span {D a}} :=
    (UniqueFactorizationMonoid.fintypeSubtypeDvd _ (by simpa using ha)).finite
  refine Set.Finite.subset
    (((Set.finite_coe_iff (s := Set.ofPred fun J => J ∣ Ideal.span {D a})).1 this).preimage
      (Function.Injective.injOn fun _ _ => MaximalSpectrum.ext)) fun p hp => ?_
  have := p.isMaximal
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 (derivation_apply_mem D hp a))

/-- A smooth domain which is not a field has a non-zero derivation. -/
theorem exists_derivation_ne_zero [Algebra.Smooth k A] [IsDomain A] (hA : ¬ IsField A) :
    ∃ D : Derivation k A A, D ≠ 0 := by
  by_contra! h
  obtain ⟨m, hm, hm'⟩ := Ring.not_isField_iff_exists_prime.1 hA
  exact hm'.ne_top (SatakeCategory.eq_top_of_derivation_mem m hm fun D a _ => by
    rw [h D]
    exact m.zero_mem)

namespace CrystalPoint

variable {X : ClassicalPrestack k} (F : (Prestack.QCoh X.deRham : SSet.{u + 1}) _⦋0⦌)
  {z : CrystalPoint X}

/-- **A crystal of rank one on a smooth affine curve is a line bundle.** -/
theorem invertible_modules_of_smooth (hc : IsConnectiveAt F z) [IsDedekindDomain z.alg]
    [Algebra.Smooth k z.alg] (hA : ¬ IsField z.alg)
    [Module.IsTorsionFree z.alg ((modules F).obj z).module]
    (hrank : ∀ m x : ((modules F).obj z).module, m ≠ 0 → ∃ c d : z.alg, c ≠ 0 ∧ c • x = d • m)
    (hclosed : ∀ p : Ideal z.alg, p.IsMaximal → ∃ (w : CrystalPoint X) (f : z ⟶ w),
      (∀ a ∈ p, f.alg.hom a = 0) ∧ Nontrivial ((modules F).obj w).module) :
    Module.Invertible z.alg ((modules F).obj z).module := by
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero (k := k) hA
  exact invertible_modules F hc hA D (finite_setOf_derivation_stable hD) hrank hclosed

end CrystalPoint

end LanglandsTheory

end
