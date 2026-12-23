/-
Lifting points along injective maps of affine algebras, off a hypersurface.
-/
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# A dominant map of affine varieties hits almost every point

Let `φ : A →ₐ[k] B` be an injective map of algebras of finite type over an algebraically closed
field `k`, with `B` a domain, and `b ≠ 0` in `B`.  By Chevalley's theorem the image of the basic
open of `b` is constructible, and it contains the generic point; so it contains a non-empty basic
open, and by the Nullstellensatz the points there lift to points where `b` does not vanish.

## Main results

* `PrimeSpectrum.exists_basicOpen_subset`: a constructible set with the generic point.
* `AlgHom.exists_forall_exists_comp_eq`: the lifting of points.
-/

open Topology

namespace PrimeSpectrum

/-- A constructible subset of the spectrum of a domain that contains the generic point contains
a non-empty basic open set. -/
theorem exists_basicOpen_subset {R : Type*} [CommRing R] [IsDomain R] {s : Set (PrimeSpectrum R)}
    (hs : IsConstructible s) (hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∈ s) :
    ∃ r : R, r ≠ 0 ∧ (basicOpen r : Set (PrimeSpectrum R)) ⊆ s := by
  obtain ⟨S, rfl⟩ := exists_constructibleSetData_iff.mpr hs
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion] at hbot
  obtain ⟨C, hC, hg, hf⟩ := hbot
  refine ⟨C.f, fun h => hf (by simp [h]), fun q hq => ?_⟩
  simp only [ConstructibleSetData.toSet, Set.mem_iUnion]
  refine ⟨C, hC, ?_, by simpa using hq⟩
  rw [mem_zeroLocus] at hg ⊢
  intro x hx
  have : x = 0 := by simpa using hg hx
  simp [this]

end PrimeSpectrum

namespace AlgHom

variable {k A B : Type*} [Field k] [IsAlgClosed k] [CommRing A] [CommRing B] [Algebra k A]
  [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]

/-- Along an injective map of affine algebras, the points of the source off a hypersurface lift
to points of the target off a given hypersurface. -/
theorem exists_forall_exists_comp_eq [IsDomain A] [IsDomain B] (φ : A →ₐ[k] B)
    (hφ : Function.Injective φ) {b : B} (hb : b ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ χ : A →ₐ[k] k, χ a ≠ 0 → ∃ ψ : B →ₐ[k] k, ψ.comp φ = χ ∧ ψ b ≠ 0 := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hfp : φ.toRingHom.FinitePresentation := by
    rw [← RingHom.FinitePresentation.of_finiteType]
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap k A) ?_
    rw [φ.toRingHom_eq_coe, φ.comp_algebraMap]
    exact RingHom.finiteType_algebraMap.mpr ‹_›
  obtain ⟨a, ha, hsub⟩ := PrimeSpectrum.exists_basicOpen_subset
    (PrimeSpectrum.isConstructible_comap_image hfp (PrimeSpectrum.isConstructible_basicOpen
      (f := b))) ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa using hb, PrimeSpectrum.ext (by
        ext x
        simp [map_eq_zero_iff φ hφ])⟩
  refine ⟨a, ha, fun χ hχ => ?_⟩
  obtain ⟨q, hqb, hq⟩ := hsub (show (⟨RingHom.ker χ, RingHom.ker_isPrime _⟩ : PrimeSpectrum A) ∈
    (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) by
      simpa [RingHom.mem_ker] using hχ)
  -- a maximal ideal above `q` that avoids `b`
  have hJ : IsJacobsonRing B :=
    isJacobsonRing_of_finiteType (A := k) (B := B)
  obtain ⟨m, hm, hqm, hbm⟩ : ∃ m : Ideal B, m.IsMaximal ∧ q.asIdeal ≤ m ∧ b ∉ m := by
    by_contra h
    push Not at h
    have : b ∈ q.asIdeal.jacobson := Ideal.mem_sInf.2 fun {m} hm => h m hm.2 hm.1
    rw [IsJacobsonRing.out inferInstance q.isPrime.isRadical] at this
    exact (PrimeSpectrum.mem_basicOpen _ _).1 hqb this
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  obtain ⟨e⟩ : Nonempty ((B ⧸ m) ≃ₐ[k] k) := by
    have : Module.Finite k (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
    exact ⟨(AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ m))
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm⟩
  refine ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ k m), AlgHom.ext fun x => ?_,
    fun h => hbm (Ideal.Quotient.eq_zero_iff_mem.1 (e.injective (by simpa using h)))⟩
  have hx : x - algebraMap k A (χ x) ∈ (PrimeSpectrum.comap φ.toRingHom q).asIdeal := by
    rw [hq]
    simp [RingHom.mem_ker]
  have := Ideal.Quotient.eq_zero_iff_mem.2 (hqm hx)
  simpa [sub_eq_zero] using congrArg e this

end AlgHom
