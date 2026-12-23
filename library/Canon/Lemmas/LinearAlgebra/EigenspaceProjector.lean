/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Polynomials projecting to a generalised eigenspace

A polynomial which is `1` to high order at an eigenvalue `c` of an endomorphism and is divisible by
a suitable polynomial not vanishing at `c` acts as the projection to the generalised eigenspace
of `c`.

## Main statements

* `Module.End.exists_projector_criterion`.
* `Polynomial.exists_dvd_and_dvd_sub_one`.
-/

open Polynomial

namespace Polynomial

/-- There is a multiple of `D` which is `1` to a given order at a point where `D` does not
vanish. -/
theorem exists_dvd_and_dvd_sub_one {K : Type*} [Field K] {D : K[X]} {c : K} (hD : D.eval c ≠ 0)
    (N : ℕ) : ∃ e : K[X], D ∣ e ∧ (X - C c) ^ N ∣ e - 1 := by
  obtain ⟨a, b, hab⟩ : IsCoprime ((X - C c) ^ N) D :=
    ((irreducible_X_sub_C c).coprime_iff_not_dvd.mpr fun h =>
      hD (dvd_iff_isRoot.mp h)).pow_left
  exact ⟨b * D, dvd_mul_left _ _, -a, by linear_combination hab⟩

end Polynomial

namespace Module.End

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- A vector killed by a polynomial not vanishing at `c` lies in the other generalised
eigenspaces. -/
theorem mem_iSup_ne_of_aeval_eq_zero [IsAlgClosed K] [FiniteDimensional K W] {f : End K W}
    {c : K} {Q : K[X]} (hQ : Q.eval c ≠ 0) {w : W} (hw : aeval f Q w = 0) :
    w ∈ ⨆ d ∈ {d | d ≠ c}, f.maxGenEigenspace d := by
  have hmap : ∀ d, ∀ u ∈ f.maxGenEigenspace d, aeval f Q u ∈ f.maxGenEigenspace d := fun d u hu =>
    mapsTo_maxGenEigenspace_of_comm (Algebra.commute_of_mem_adjoin_self
      (Polynomial.aeval_mem_adjoin_singleton K f)) d hu
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
    (show w ∈ f.maxGenEigenspace c ⊔ ⨆ d ∈ {d | d ≠ c}, f.maxGenEigenspace d by
      simp only [Set.mem_ofPred_eq]
      rw [← iSup_split_single f.maxGenEigenspace c, iSup_maxGenEigenspace_eq_top]
      trivial)
  suffices a = 0 by rwa [this, zero_add]
  have hb' : aeval f Q b ∈ ⨆ d ∈ {d | d ≠ c}, f.maxGenEigenspace d :=
    (iSup₂_le fun d hd u hu => le_biSup f.maxGenEigenspace hd (hmap d u hu) :
      (⨆ d ∈ {d | d ≠ c}, f.maxGenEigenspace d) ≤
        (⨆ d ∈ {d | d ≠ c}, f.maxGenEigenspace d).comap (aeval f Q)) hb
  rw [map_add, add_eq_zero_iff_eq_neg] at hw
  have h0 : aeval f Q a = 0 :=
    Submodule.disjoint_def.mp (f.independent_maxGenEigenspace c) _ (hmap c a ha)
      (hw ▸ neg_mem hb')
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace f c a).mp ha
  refine Submodule.disjoint_def.mp (disjoint_ker_aeval_of_isCoprime f
    (((irreducible_X_sub_C c).coprime_iff_not_dvd.mpr fun h =>
      hQ (dvd_iff_isRoot.mp h)).pow_left (m := k))) a ?_ (LinearMap.mem_ker.mpr h0)
  rw [LinearMap.mem_ker, map_pow, map_sub, aeval_X, aeval_C]
  exact hk

/-- **Polynomial projectors.** A multiple of a suitable polynomial which is `1` to high order at
`c` acts as the projection to the generalised eigenspace of `c`. -/
theorem exists_projector_criterion [IsAlgClosed K] [FiniteDimensional K W] (f : End K W) (c : K) :
    ∃ (N : ℕ) (Q : K[X]), Q.eval c ≠ 0 ∧ ∀ e : K[X], (X - C c) ^ N ∣ e - 1 → Q ∣ e → ∀ w,
      aeval f e w ∈ f.maxGenEigenspace c ∧
        w - aeval f e w ∈ ⨆ d ∈ {d | d ≠ c}, f.maxGenEigenspace d := by
  have hne : minpoly K f ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral f)
  obtain ⟨Q, hQ, hdvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly K f) hne c
  set a := rootMultiplicity c (minpoly K f)
  have hQc : Q.eval c ≠ 0 := fun h => hdvd (dvd_iff_isRoot.mpr h)
  have hkill : ∀ P : K[X], minpoly K f ∣ P → ∀ w, aeval f P w = 0 := by
    rintro _ ⟨r, rfl⟩ w
    rw [map_mul, minpoly.aeval, zero_mul, LinearMap.zero_apply]
  refine ⟨a, Q, hQc, fun e ⟨s, hs⟩ ⟨r, hr⟩ w => ⟨?_, ?_⟩⟩
  · refine (mem_maxGenEigenspace f c _).mpr ⟨a, ?_⟩
    have h := hkill ((X - C c) ^ a * e) ⟨r, by rw [hQ, hr]; ring⟩ w
    rwa [map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
  · refine mem_iSup_ne_of_aeval_eq_zero hQc ?_
    have h := hkill (Q * (1 - e)) ⟨-s, by rw [hQ]; linear_combination -Q * hs⟩ w
    rw [map_mul, map_sub, map_one] at h
    simpa using h

end Module.End
