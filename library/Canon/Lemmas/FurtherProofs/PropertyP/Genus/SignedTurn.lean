/-
Unit quaternions on space which are twisted under half translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignChange

/-!
# Signed turns

A function on space with values in the unit quaternions which is twisted under the half translations
of two coordinates is periodic in these coordinates.  If it is periodic up to a sign in the third
one, it is a gauge transformation of the torus up to this sign.

## Main definition

* `FurtherProofs.PropertyP.IsSignedTurn σ u`: the function `u` has the sign `σ`.

## Main results

* `FurtherProofs.PropertyP.IsSignedTurn.mul`, `FurtherProofs.PropertyP.IsSignedTurn.inv`:
  products and inverses.
* `FurtherProofs.PropertyP.exists_isSignedTurn`: both signs occur.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open Manifold.FlatTorus (torusPhase)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The function `u` on space has values in the unit quaternions, is twisted under the half
translations, and changes its sign under the third translation as `σ` says. -/
structure IsSignedTurn (σ : ℤˣ) (u : (Fin 3 → ℝ) → ℍ[ℝ]) : Prop where
  contDiff : ContDiff ℝ ∞ u
  norm_eq_one (x : Fin 3 → ℝ) : ‖u x‖ = 1
  add_halfShift (g : Fin 2 → ℤˣ) (x : Fin 3 → ℝ) :
    u (fun i => x i + halfShift g i) * pairTwist g = pairTwist g * u x
  add_single (x : Fin 3 → ℝ) : u (x + Pi.single 2 1) = (σ : ℤ) • u x

theorem pairTwist_ne_zero (g : Fin 2 → ℤˣ) : pairTwist g ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_pairTwist]; exact one_ne_zero)

namespace IsSignedTurn

variable {σ τ : ℤˣ} {u v : (Fin 3 → ℝ) → ℍ[ℝ]}

theorem ne_zero (h : IsSignedTurn σ u) (x : Fin 3 → ℝ) : u x ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [h.norm_eq_one]; exact one_ne_zero)

theorem add_halfShift_eq (h : IsSignedTurn σ u) (g : Fin 2 → ℤˣ) (x : Fin 3 → ℝ) :
    u (fun i => x i + halfShift g i) = pairTwist g * u x * (pairTwist g)⁻¹ := by
  rw [← h.add_halfShift, mul_inv_cancel_right₀ (pairTwist_ne_zero g)]

protected theorem one : IsSignedTurn 1 1 where
  contDiff := contDiff_const
  norm_eq_one _ := norm_one
  add_halfShift _ _ := (one_mul _).trans (mul_one _).symm
  add_single _ := (one_smul ℤ _).symm

/-- Products. -/
theorem mul (hu : IsSignedTurn σ u) (hv : IsSignedTurn τ v) :
    IsSignedTurn (σ * τ) fun x => u x * v x where
  contDiff := hu.contDiff.mul hv.contDiff
  norm_eq_one x := by rw [norm_mul, hu.norm_eq_one, hv.norm_eq_one, one_mul]
  add_halfShift g x := by
    rw [mul_assoc, hv.add_halfShift, ← mul_assoc, hu.add_halfShift, mul_assoc]
  add_single x := by rw [hu.add_single, hv.add_single, smul_mul_smul_comm, Units.val_mul]

/-- Inverses. -/
theorem inv (hu : IsSignedTurn σ u) : IsSignedTurn σ fun x => (u x)⁻¹ where
  contDiff := by
    have h : (fun x => (u x)⁻¹) = conjugation ∘ u :=
      funext fun x => (star_eq_inv_of_norm (hu.norm_eq_one x)).symm
    rw [h]
    exact conjugation.contDiff.comp hu.contDiff
  norm_eq_one x := by rw [norm_inv, hu.norm_eq_one, inv_one]
  add_halfShift g x := by
    rw [hu.add_halfShift_eq, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc, mul_assoc,
      inv_mul_cancel₀ (pairTwist_ne_zero g), mul_one]
  add_single x := by
    rw [hu.add_single]
    rcases Int.units_eq_one_or σ with h | h <;> simp [h]

/-- The periods. -/
theorem exists_add_single_eq (hu : IsSignedTurn σ u) (i : Fin 3) :
    ∃ τ : ℤˣ, (σ = 1 → τ = 1) ∧ ∀ x, u (x + Pi.single i 1) = (τ : ℤ) • u x := by
  have key : ∀ i : Fin 2, ∀ x, u (x + Pi.single i.castSucc 1) = u x := fun i x => by
    let g : Fin 2 → ℤˣ := Pi.mulSingle i (-1)
    have h1 := hu.add_halfShift_eq g fun j => x j + halfShift g j
    have h2 : (fun j => x j + halfShift g j + halfShift g j) = x + Pi.single i.castSucc 1 := by
      funext j
      fin_cases i <;> fin_cases j <;> simp [g, halfShift] <;> ring
    have h3 : pairTwist g * pairTwist g = -1 := by
      fin_cases i <;> simp [g, pairTwist, unitI_mul_self, unitJ_mul_self]
    have h4 : (pairTwist g)⁻¹ = -pairTwist g := inv_eq_of_mul_eq_one_right (by
      rw [mul_neg, h3, neg_neg])
    rw [h2, hu.add_halfShift_eq, h4] at h1
    rw [h1]
    calc _ = pairTwist g * pairTwist g * u x * (pairTwist g * pairTwist g) := by noncomm_ring
      _ = u x := by rw [h3]; noncomm_ring
  refine Fin.lastCases ⟨σ, id, hu.add_single⟩ (fun i => ⟨1, fun _ => rfl, fun x => ?_⟩) i
  rw [key, Units.val_one, one_smul]

end IsSignedTurn

/-- **Both signs occur.** -/
theorem exists_isSignedTurn :
    ∃ u : ℤˣ → (Fin 3 → ℝ) → ℍ[ℝ], u 1 = 1 ∧ ∀ σ, IsSignedTurn σ (u σ) := by
  let z (i : Fin 2) (y : HalfTorus) : ℂ := torusPhase (d := 3) (Pi.single i.castSucc 1) y
  have hz : ∀ i x, z i (HalfTorus.mk x) = Complex.exp (2 * Real.pi * Complex.I * x i.castSucc) :=
    fun i x => (Manifold.FlatTorus.torusPhase_proj _ _).trans (by
      congr 1
      fin_cases i <;> simp [Fin.sum_univ_three])
  have hzs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (z i) := fun i =>
    (Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
      (Manifold.FlatTorus.contDiff_torusPhase _)
  obtain ⟨n, hn, hnt, hn1⟩ := exists_isTwisted_pairTwist hzs (fun i y => by
    obtain ⟨x, rfl⟩ := y.exists_mk_eq
    rw [hz]
    exact Complex.exp_ne_zero _) fun g i y => by
      obtain ⟨x, rfl⟩ := y.exists_mk_eq
      rw [HalfTorus.smul_mk, hz, hz, Pi.add_apply, halfShift_castSucc]
      rcases Int.units_eq_one_or (g i) with h | h
      · simp [h]
      · have h1 : 2 * Real.pi * Complex.I * ((x i.castSucc + 1 / 2 : ℝ) : ℂ) =
            2 * Real.pi * Complex.I * x i.castSucc + Real.pi * Complex.I := by
          push_cast
          ring
        rw [h, if_neg (by decide), h1, Complex.exp_add, Complex.exp_pi_mul_I]
        simp
  have hu : IsSignedTurn (-1) fun x => turnTowards (n (HalfTorus.mk x)) (Real.pi * x 2) := by
    refine ⟨?_, fun x => norm_turnTowards (hn1 _).1 (hn1 _).2 _, fun g x => ?_, fun x => ?_⟩
    · have h1 : ContDiff ℝ ∞ fun x => n (HalfTorus.mk x) :=
        ((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).1 hn).comp
          (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff
      have h2 : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => Real.pi * x 2 :=
        contDiff_const.mul (contDiff_apply ℝ ℝ 2)
      exact (h2.cos.smul contDiff_const).add (h2.sin.smul h1)
    · have h1 : (fun i => x i + halfShift g i) 2 = x 2 := add_zero _
      have h2 : HalfTorus.mk (fun i => x i + halfShift g i) = g • HalfTorus.mk x :=
        (HalfTorus.smul_mk g x).symm
      have h3 := pairTwist_ne_zero g
      rw [h1, h2, hnt, turnTowards, turnTowards, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
        inv_mul_cancel_right₀ h3, mul_smul_comm, mul_smul_comm, one_mul, mul_one]
    · have h1 : HalfTorus.mk (x + Pi.single 2 1) = HalfTorus.mk x :=
        HalfTorus.mk_eq_iff.2 fun i => ⟨-(Pi.single 2 1 : Fin 3 → ℤ) i, by
          fin_cases i <;> simp⟩
      have h2 : Real.pi * (x + Pi.single 2 1 : Fin 3 → ℝ) 2 = Real.pi * x 2 + Real.pi := by
        simp [mul_add]
      rw [h1, h2, turnTowards, turnTowards, Real.cos_add_pi, Real.sin_add_pi]
      simp
  refine ⟨fun σ => if σ = 1 then 1 else fun x => turnTowards (n (HalfTorus.mk x)) (Real.pi * x 2),
    if_pos rfl, fun σ => ?_⟩
  rcases Int.units_eq_one_or σ with rfl | rfl
  exacts [.one, hu]

end FurtherProofs.PropertyP
