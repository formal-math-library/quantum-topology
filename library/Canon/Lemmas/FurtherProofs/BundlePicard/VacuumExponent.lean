/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.TransitionFactor
import Canon.Lemmas.FurtherProofs.BundlePicard.PoleWords

/-!
# The exponent of a vacuum at a point

The values of a linear form on a vacuum module at the words whose simple pole at a point cancels are
powers of one number.  Their exponent is given by the level and by the invariant form at a root
vector and its opposite.

## Main result

* `HopfAlgebra.CellDatum.VacuumModule.eq_of_value_poleWord`: **the exponent.**
-/

noncomputable section

open HopfAlgebra LieAlgebra.AffineLaurent TensorProduct Finset
open ClassicalLanglands.Picard (TwoChartCurve)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace LieAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The derivative of an exponential at the origin. -/
theorem hasDerivAt_expSum_smul (χ : Module.Dual ℂ V) {A : Module.End ℂ V} {u : V} {N : ℕ}
    (h : (A ^ N) u = 0) :
    HasDerivAt (fun a : ℂ => χ (expSum (a • A) u)) (χ (A u)) 0 := by
  have h1 (a : ℂ) : χ (expSum (a • A) u) =
      ∑ n ∈ range (N + 2), a ^ n * ((n.factorial : ℂ)⁻¹ * χ ((A ^ n) u)) := by
    rw [expSum_eq_sum (N := N + 2) (by rw [smul_pow, LinearMap.smul_apply,
      pow_apply_eq_zero_of_le h (by omega), smul_zero]), map_sum]
    exact sum_congr rfl fun n _ => by
      rw [smul_pow, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  simp only [h1]
  refine (HasDerivAt.fun_sum (u := range (N + 2)) fun n _ =>
    (hasDerivAt_pow n (0 : ℂ)).mul_const ((n.factorial : ℂ)⁻¹ * χ ((A ^ n) u))).congr_deriv ?_
  rw [sum_eq_single 1]
  · simp
  · intro n _ hn
    rcases n with _ | n
    · simp
    · simp [show n ≠ 0 by omega]
  · simp

/-- The factor of a vector at the word of three exponentials. -/
theorem eq_of_expSum_eq_zpow (χ : Module.Dual ℂ V) {A B : Module.End ℂ V} {v₀ : V}
    (hA : ∀ v, ∃ n, (A ^ n) v = 0) (hB : ∀ v, ∃ n, (B ^ n) v = 0) (hv : χ v₀ = 1) (h0 : B v₀ = 0)
    {c : ℂ} (h1 : B (A v₀) = c • v₀) {k : ℤ}
    (h : ∀ δ : ℂ, 1 - δ ≠ 0 → χ (expSum ((δ / (1 - δ)) • A) (expSum B (expSum ((-δ) • A) v₀))) =
      (1 - δ) ^ k) : c = k := by
  obtain ⟨M, hM⟩ := hA v₀
  have hS (a : ℂ) (v : V) : ∃ n, ((a • A) ^ n) v = 0 :=
    (hA v).imp fun n hn => by rw [smul_pow, LinearMap.smul_apply, hn, smul_zero]
  let u (n : ℕ) : V := expSum B ((A ^ n) v₀)
  have hu0 : u 0 = v₀ := by
    simp [u, expSum_eq_sum (N := 1) (a := B) (w := v₀) (by simpa using h0)]
  have hu1 : u 1 = A v₀ + c • v₀ := by
    have h2 : (B ^ 2) (A v₀) = 0 := by
      rw [pow_two, Module.End.mul_apply, h1, map_smul, h0, smul_zero]
    simp [u, expSum_eq_sum h2, sum_range_succ, h1]
  have h3 (δ : ℂ) : χ (expSum ((δ / (1 - δ)) • A) (expSum B (expSum ((-δ) • A) v₀))) =
      ∑ n ∈ range (M + 2), ((n.factorial : ℂ)⁻¹ * (-δ) ^ n) *
        χ (expSum ((δ / (1 - δ)) • A) (u n)) := by
    rw [expSum_eq_sum (N := M + 2) (a := (-δ) • A) (by
      rw [smul_pow, LinearMap.smul_apply, pow_apply_eq_zero_of_le hM (by omega), smul_zero])]
    refine (map_sum (χ ∘ₗ Module.End.locExp _ (hS _) ∘ₗ Module.End.locExp B hB) _ _).trans
      (sum_congr rfl fun n _ => ?_)
    rw [smul_pow, LinearMap.smul_apply, smul_smul, map_smul]
    rfl
  simp only [h3] at h
  have h4 : HasDerivAt (fun δ : ℂ => δ / (1 - δ)) 1 0 := by
    have := (hasDerivAt_id (0 : ℂ)).div ((hasDerivAt_id (0 : ℂ)).const_sub 1) (by simp)
    exact this.congr_deriv (by simp)
  have h5 (n : ℕ) :
      HasDerivAt (fun δ : ℂ => χ (expSum ((δ / (1 - δ)) • A) (u n))) (χ (A (u n))) 0 := by
    obtain ⟨N, hN⟩ := hA (u n)
    have h6 := hasDerivAt_expSum_smul χ hN
    rw [show (0 : ℂ) = 0 / (1 - 0) by simp] at h6
    have h7 := HasDerivAt.comp (0 : ℂ) h6 h4
    rwa [mul_one] at h7
  have h6 := HasDerivAt.fun_sum (u := range (M + 2)) fun n _ =>
    ((((hasDerivAt_id (0 : ℂ)).neg.pow n).const_mul (n.factorial : ℂ)⁻¹).mul (h5 n))
  have h7 : HasDerivAt (fun δ : ℂ => (1 - δ) ^ k) (-k) 0 := by
    have h8 := ((hasDerivAt_id (0 : ℂ)).const_sub 1)
    exact ((hasDerivAt_zpow k (1 - id (0 : ℂ)) (Or.inl (by simp))).comp (0 : ℂ) h8).congr_deriv
      (by simp)
  have h8 := (h7.congr_of_eventuallyEq
    (((continuous_const.sub continuous_id).continuousAt.eventually_ne (by simp)).mono h)).unique h6
  rw [sum_range_succ', sum_range_succ', sum_eq_zero fun n _ => by simp, zero_add] at h8
  have h9 (w : V) : expSum (0 : Module.End ℂ V) w = w := by
    simp [expSum_eq_sum (N := 1) (a := (0 : Module.End ℂ V)) (w := w) (by simp)]
  exact (by simpa [hu0, hu1, hv, h9] using h8 : (k : ℂ) = c).symm

end LieAlgebra

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {C : TwoChartCurve ℂ}

/-- **The values of a linear form at the words whose simple pole cancels** have the exponent given
by the level and the invariant form. -/
theorem VacuumModule.eq_of_value_poleWord {ℓ : ℕ} (N : D.VacuumModule hκ hκs ℓ) (E : C.Disc)
    {ψ : Module.Dual ℂ N.V} (hψ : ψ N.v₀ = 1) {i : ι} {p z : C.A}
    (h : IsDualPair (fun _ : Unit => E.exp) () p z) {k : ℤ}
    (hk : ∀ α β : ℂ, 1 + α * β ≠ 0 →
      N.value E ψ (D.poleWord i ((1 : ℂ) ⊗ₜ[ℂ] p) ((1 : ℂ) ⊗ₜ[ℂ] z) α β) = (1 + α * β) ^ k) :
    (k : ℂ) = -(ℓ * κ (D.rootVector i) (D.rootVector (D.opp i))) := by
  have hn := D.exists_pow_rootLoop_eq_zero N.isSmooth N.isVacuumModule.exists_pow_apply_eq_zero
  set A := N.ρ.toLieHom (loop hκ hκs (E.exp p ⊗ₜ D.rootVector i))
  set B := N.ρ.toLieHom (loop hκ hκs (E.exp z ⊗ₜ D.rootVector (D.opp i)))
  have hB : B N.v₀ = 0 := N.isVacuumModule.regular_apply _ _ fun n hn =>
    h.zero_mem n (by omega)
  have hc : B (A N.v₀) = (ℓ * κ (D.rootVector i) (D.rootVector (D.opp i))) • N.v₀ := by
    have h1 := congrArg (fun T : Module.End ℂ N.V => T N.v₀) (N.ρ.toLieHom.map_lie
      (loop hκ hκs (E.exp z ⊗ₜ D.rootVector (D.opp i))) (loop hκ hκs (E.exp p ⊗ₜ D.rootVector i)))
    simp only [loop_lie_loop, map_add, map_smul, N.ρ.map_center,
      LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.add_apply, LinearMap.smul_apply] at h1
    have h2 : LaurentSeries.residuePairing ℂ (E.exp z) (E.exp p) = 1 := by
      have h3 (n : ℤ) : (LaurentSeries.eulerDerivation ℂ (E.exp z)).coeff n =
        n * (E.exp z).coeff n := rfl
      have h4 := LaurentSeries.coeff_mul_add (m := 1) (fun n hn => by
        rw [h3, h.zero_mem n hn, mul_zero]) h.pole_mem
      rw [h3, Int.cast_one, one_mul, mul_comm (HahnSeries.coeff _ _), h.coeff_mul_coeff] at h4
      exact h4
    have h3 : N.ρ.toLieHom (loop hκ hκs ((E.exp z * E.exp p) ⊗ₜ
        ⁅D.rootVector (D.opp i), D.rootVector i⁆)) N.v₀ = 0 :=
      N.isVacuumModule.regular_apply _ _ (LaurentSeries.mul_mem_degreeGE h.zero_mem h.pole_mem)
    change _ = B (A N.v₀) - A (B N.v₀) at h1
    rw [h2, h3, hB, map_zero, zero_add, sub_zero, one_mul] at h1
    rw [← h1, mul_comm, ← smul_smul, ← hκs.eq]
    rfl
  have hs (j : ι) (a : C.A) (c : ℂ) : N.ρ.toLieHom (loop hκ hκs (E.exp (c • a) ⊗ₜ D.rootVector j)) =
      c • N.ρ.toLieHom (loop hκ hκs (E.exp a ⊗ₜ D.rootVector j)) := by
    have h1 : E.exp (c • a) = c • E.exp a := HahnSeries.ext (funext fun n =>
      LaurentSeries.coeff_algHom_smul c a n)
    have h2 (f : LaurentSeries ℂ) : N.ρ.toLieHom (loop hκ hκs ((c • f) ⊗ₜ D.rootVector j)) =
        c • N.ρ.toLieHom (loop hκ hκs (f ⊗ₜ D.rootVector j)) := by
      rw [← map_smul, ← map_smul]
      rfl
    rw [h1, h2]
  have hw (α β : ℂ) : N.value E ψ (D.poleWord i ((1 : ℂ) ⊗ₜ[ℂ] p) ((1 : ℂ) ⊗ₜ[ℂ] z) α β) =
      ψ (LieAlgebra.expSum (α • A) (LieAlgebra.expSum (β • B)
        (LieAlgebra.expSum ((-(α / (1 + α * β))) • A) N.v₀))) := by
    rw [N.value_eq_wordApply]
    simp only [poleWord, List.map_cons, List.map_nil, Prod.map, map_smul,
      Algebra.TensorProduct.lid_tmul, one_smul, wordApply, List.foldr_cons, List.foldr_nil, hs]
    rfl
  have h2 := LieAlgebra.eq_of_expSum_eq_zpow ψ (hn _ _) (hn _ _) hψ hB hc (k := -k) fun δ hδ => by
    have h4 : 1 + δ / (1 - δ) * 1 = (1 - δ)⁻¹ := by
      field_simp
      ring
    have h3 := hk (δ / (1 - δ)) 1 (h4 ▸ inv_ne_zero hδ)
    rw [hw, h4] at h3
    rw [zpow_neg, ← inv_zpow, ← h3, one_smul]
    congr 5
    field_simp
  rw [h2]
  push_cast
  ring

end HopfAlgebra.CellDatum
