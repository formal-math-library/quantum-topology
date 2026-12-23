/-
Rescaling the differentials of a complex.
-/
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Rescaling differentials

Two complexes with isomorphic terms are isomorphic when the morphisms between neighbouring terms
are multiples of the differential of one and the differential of the other vanishes only where
that one's does (`FoamCat.nonempty_iso_of_smul_d`).

## Main results

* `FoamCat.nonempty_iso_of_smul_d`: **the rescaling isomorphism**.
-/

open CategoryTheory HomologicalComplex Limits

noncomputable section

namespace FoamCat

/-- A sequence indexed by the integers with prescribed ratios. -/
theorem exists_int_seq_mul {G : Type*} [CommGroup G] (c : ℤ → G) :
    ∃ u : ℤ → G, ∀ p, u (p + 1) = u p * c p := by
  refine ⟨fun p => (∏ i ∈ Finset.range p.toNat, c i) *
    (∏ i ∈ Finset.range (-p).toNat, c (-(i : ℤ) - 1))⁻¹, fun p => ?_⟩
  rcases le_or_gt 0 p with hp | hp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    dsimp only
    rw [show ((n : ℤ) + 1).toNat = n + 1 by omega, show (-((n : ℤ) + 1)).toNat = 0 by omega,
      show (-(n : ℤ)).toNat = 0 by omega]
    simp [Finset.prod_range_succ]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = -(n : ℤ) - 1 := ⟨(-p - 1).toNat, by omega⟩
    dsimp only
    rw [show (-(n : ℤ) - 1 + 1).toNat = 0 by omega, show (-(n : ℤ) - 1).toNat = 0 by omega,
      show (-(-(n : ℤ) - 1 + 1)).toNat = n by omega,
      show (-(-(n : ℤ) - 1)).toNat = n + 1 by omega]
    simp [Finset.prod_range_succ]

variable {V : Type*} [Category V] [Preadditive V]

/-- **Rescaling**: complexes with isomorphic terms, with one-dimensional spaces of morphisms
between neighbours and differentials vanishing together, are isomorphic. -/
theorem nonempty_iso_of_smul_d {k : Type*} [Field k] [Linear k V]
    (C D : CochainComplex V ℤ) (η : ∀ p, C.X p ≅ D.X p)
    (hspan : ∀ p (f : D.X p ⟶ D.X (p + 1)), ∃ a : k, f = a • D.d p (p + 1))
    (hne : ∀ p, C.d p (p + 1) = 0 → D.d p (p + 1) = 0) :
    Nonempty (C ≅ D) := by
  have hc : ∀ p, ∃ c : kˣ, (η p).inv ≫ C.d p (p + 1) ≫ (η (p + 1)).hom =
      (c : k) • D.d p (p + 1) := by
    intro p
    obtain ⟨a, ha⟩ := hspan p ((η p).inv ≫ C.d p (p + 1) ≫ (η (p + 1)).hom)
    rcases eq_or_ne a 0 with rfl | h
    · refine ⟨1, ?_⟩
      rw [zero_smul] at ha
      have hC : C.d p (p + 1) = 0 := by
        simpa using (η p).hom ≫= ha =≫ (η (p + 1)).inv
      rw [ha, hne p hC, smul_zero]
    · exact ⟨Units.mk0 a h, ha⟩
  choose c hc using hc
  obtain ⟨u, hu⟩ := exists_int_seq_mul fun p => (c p)⁻¹
  refine ⟨Hom.isoOfComponents (fun p =>
    { hom := (u p : k) • (η p).hom
      inv := ((u p)⁻¹ : k) • (η p).inv
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }) ?_⟩
  rintro p _ (rfl : p + 1 = _)
  have e : C.d p (p + 1) ≫ (η (p + 1)).hom = (c p : k) • ((η p).hom ≫ D.d p (p + 1)) := by
    rw [← Linear.comp_smul, ← hc, Iso.hom_inv_id_assoc]
  simp only [Linear.smul_comp, Linear.comp_smul, e, smul_smul]
  rw [hu p, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]

end FoamCat
