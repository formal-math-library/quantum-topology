/-
Almost every prime lies in a maximal ideal of a finitely generated domain of characteristic zero.
-/
import Canon.Lemmas.GroupTheory.LinearResiduallyFinite
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.FinitePresentation

/-!
# Residue characteristics of finitely generated domains

* `GroupRing.exists_isMaximal_natCast_mem`: almost every prime lies in a maximal ideal of a
  finitely generated domain of characteristic zero, as the domain is flat over `ℤ` and so the map
  of spectra is open.
-/

/-- All but finitely many primes lie in a maximal ideal of a finitely generated domain of
characteristic zero. -/
theorem GroupRing.exists_isMaximal_natCast_mem (A : Type*) [CommRing A] [IsDomain A] [CharZero A]
    [Algebra ℤ A] [Algebra.FiniteType ℤ A] :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ m : Ideal A, m.IsMaximal ∧ (p : A) ∈ m := by
  obtain rfl : ‹Algebra ℤ A› = Ring.toIntAlgebra A := Subsingleton.elim _ _
  have : Algebra.FinitePresentation ℤ A := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Module.IsTorsionFree ℤ A := inferInstance
  have : Module.Flat ℤ A := inferInstance
  have hopen := (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
    (R := ℤ) (S := A)).isOpen_range
  obtain ⟨_, ⟨a, rfl⟩, hmem, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.1
    hopen _ ⟨⟨⊥, Ideal.isPrime_bot⟩, rfl⟩
  refine ⟨a.natAbs, fun h => ?_, fun p hp hpa => ?_⟩
  · rw [Int.natAbs_eq_zero] at h
    subst h
    exact hmem (Ideal.zero_mem _)
  have hP : (Ideal.span {(p : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)]
    exact Nat.prime_iff_prime_int.1 hp
  obtain ⟨P, hPp⟩ := hsub (show (⟨_, hP⟩ : PrimeSpectrum ℤ) ∈ PrimeSpectrum.basicOpen a from
    fun h => hpa (Int.natCast_dvd.1 (Ideal.mem_span_singleton.1 h)))
  obtain ⟨m, hm, hle⟩ := P.asIdeal.exists_le_maximal P.isPrime.ne_top
  refine ⟨m, hm, hle ?_⟩
  have h : (p : ℤ) ∈ (PrimeSpectrum.comap (algebraMap ℤ A) P).asIdeal := by
    rw [hPp]
    exact Ideal.mem_span_singleton_self _
  simpa using h
