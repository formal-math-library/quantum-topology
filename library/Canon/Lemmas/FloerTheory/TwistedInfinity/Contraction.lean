/-
Complexes that are exact at a character to the integers.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Algebra
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Complexes that are exact at a character

## Main results

* `FloerTheory.TwistedInfinity.exists_contraction`: exact finite complexes over the integers contract.
* `FloerTheory.TwistedInfinity.exists_smul_of_isExact_map`: the homology of a finite complex that is
  exact at a character to the integers is killed by an element with the value one.
-/

open Matrix FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- An exact finite complex over the integers contracts. -/
theorem exists_contraction {D : Matrix G G ℤ} (hD : D * D = 0) (h : IsExact D) :
    ∃ s, D * s + s * D = 1 := by
  set d := Matrix.toLin' D
  obtain ⟨s, hs⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  have hs' : ∀ y, d (s y) = (y : G → ℤ) := fun y => congrArg Subtype.val (LinearMap.congr_fun hs y)
  let z := LinearMap.id - s ∘ₗ d.rangeRestrict
  have hz : ∀ x, z x ∈ LinearMap.range d := fun x => by
    obtain ⟨w, hw⟩ := h (z x) (by simp [z, ← toLin'_apply, d, hs'])
    exact ⟨w, by simpa [d] using hw⟩
  let t := s ∘ₗ z.codRestrict _ hz
  refine ⟨LinearMap.toMatrix' t, Matrix.toLin'.injective (LinearMap.ext fun x => ?_)⟩
  have e : z.codRestrict _ hz (d x) = d.rangeRestrict x := Subtype.ext (by
    have e' : d.rangeRestrict (d x) = 0 := Subtype.ext (by simp [d, hD])
    simp [z, e'])
  simp only [map_add, toLin'_mul, toLin'_toMatrix', toLin'_one, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.id_coe, id_eq, t]
  rw [show Matrix.toLin' D = d from rfl, hs', e]
  simp [z]

variable {A : Type*} [CommRing A]

/-- If a complex is exact at a character to the integers, then some element with the value one kills
its homology. -/
theorem exists_smul_of_isExact_map (χ : A →+* ℤ) {D : Matrix G G A} (hD : D * D = 0)
    (h : IsExact (D.map χ)) :
    ∃ a, χ a = 1 ∧ ∀ z, D *ᵥ z = 0 → ∃ w, D *ᵥ w = a • z := by
  obtain ⟨s, hs⟩ := exists_contraction
    (show D.map χ * D.map χ = 0 by rw [← Matrix.map_mul, hD, Matrix.map_zero _ (map_zero χ)]) h
  let s' := s.map (Int.castRingHom A)
  set N := D * s' + s' * D with hN
  have hχ : χ N.det = 1 := by
    have e : s'.map χ = s := by ext i j; simp [s']
    rw [χ.map_det, RingHom.mapMatrix_apply, hN, Matrix.map_add _ (map_add χ), Matrix.map_mul,
      Matrix.map_mul, e, hs, det_one]
  have hc : D * N = N * D := by
    simp [hN, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hD]
    simp [Matrix.mul_assoc, hD]
  refine ⟨N.det * N.det, by simp [hχ], fun z hz => ⟨N.det • N.adjugate *ᵥ (s' *ᵥ z), ?_⟩⟩
  have h₁ : D *ᵥ (s' *ᵥ z) = N *ᵥ z := by
    simp [hN, add_mulVec, ← mulVec_mulVec, hz]
  have h₂ : N.det • (D * N.adjugate) = N.det • (N.adjugate * D) := by
    calc N.det • (D * N.adjugate) = N.adjugate * N * D * N.adjugate := by
          rw [adjugate_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = N.adjugate * D * (N * N.adjugate) := by
          simp only [Matrix.mul_assoc, ← hc]
      _ = N.det • (N.adjugate * D) := by
          rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  calc D *ᵥ (N.det • N.adjugate *ᵥ (s' *ᵥ z)) = (N.det • (D * N.adjugate)) *ᵥ (s' *ᵥ z) := by
        rw [smul_mulVec, mulVec_smul, mulVec_mulVec]
    _ = N.det • N.adjugate *ᵥ (N *ᵥ z) := by
        rw [h₂, smul_mulVec, ← mulVec_mulVec, h₁]
    _ = (N.det * N.det) • z := by
        rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, smul_smul]

end FloerTheory.TwistedInfinity
