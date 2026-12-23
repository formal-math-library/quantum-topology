/-
Smooth complex frames for a field of complex structures on a star-shaped set.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeTrivialisation
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Complex frames for a field of complex structures

A real linear map of square minus one on `ℂ^d` is conjugate to `i`.  A smooth field `A` of such maps
on a compact star-shaped set is conjugate to `i` by a smooth field: it is carried outward from the
centre in small steps.

## Main results

* `HeegaardFloer.SphereSplicing.exists_mul_eq_mul_mulI`: one map is conjugate to `i`.
* `HeegaardFloer.SphereSplicing.exists_complexFrame_of_starConvex`,
  `HeegaardFloer.SphereSplicing.exists_complexFrame`: a smooth field on a star-shaped set, or on a
  disc of the strip, is.
-/

open Set Filter Topology FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ}

/-- A real vector space of dimension `2 d` with a complex structure is `ℂ^d`. -/
theorem exists_linearEquiv_of_sq {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V = 2 * d)
    (A : { A : Module.End ℝ V // A * A = -1 }) :
    ∃ e : (Fin d → ℂ) ≃ₗ[ℝ] V, ∀ v, e (Complex.I • v) = A.1 (e v) := by
  let _ : Module ℂ V := Module.compHom V (Complex.lift A).toRingHom
  have hr : ∀ (z : ℂ) (v : V), z • v = Complex.lift A z v := fun _ _ => rfl
  have _ : IsScalarTower ℝ ℂ V := ⟨fun r z v => by
    rw [hr, hr, map_smul, LinearMap.smul_apply]⟩
  have hf : Module.finrank ℂ V = d := by
    have h := Module.finrank_mul_finrank ℝ ℂ V
    rw [Complex.finrank_real_complex, hd] at h
    omega
  have _ : FiniteDimensional ℂ V := FiniteDimensional.right ℝ ℂ V
  let e : (Fin d → ℂ) ≃ₗ[ℂ] V := LinearEquiv.ofFinrankEq _ _ (by simp [hf])
  refine ⟨e.restrictScalars ℝ, fun v => ?_⟩
  rw [LinearEquiv.restrictScalars_apply, map_smul, hr]
  simp

/-- A real linear map of square minus one is conjugate to `i`. -/
theorem exists_mul_eq_mul_mulI {A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : A * A = -1) :
    ∃ C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), IsUnit C ∧ A * C = C * Gauge.mulI d := by
  obtain ⟨e, he⟩ := exists_linearEquiv_of_sq (d := d) (V := Fin d → ℂ)
    (by rw [← Module.finrank_mul_finrank ℝ ℂ (Fin d → ℂ)]; simp)
    ⟨(A : (Fin d → ℂ) →ₗ[ℝ] (Fin d → ℂ)), LinearMap.ext fun v => DFunLike.congr_fun h v⟩
  refine ⟨e.toContinuousLinearEquiv, ?_, ContinuousLinearMap.ext fun v => ?_⟩
  · exact ContinuousLinearMap.isUnit_iff_bijective.2 e.bijective
  · exact (he v).symm

/-- A smooth field of maps of square minus one on a compact star-shaped set is conjugate to `i` by a
smooth field. -/
theorem exists_complexFrame_of_starConvex {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {K : Set (ℝ × ℝ)} {c : ℝ × ℝ} (hK : IsCompact K) (hc : StarConvex ℝ c K) (hcK : c ∈ K)
    (hA : ContDiffOn ℝ ∞ A K) (hsq : ∀ q ∈ K, A q * A q = -1) :
    ∃ C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ C K ∧
      ∀ q ∈ K, IsUnit (C q) ∧ A q * C q = C q * Gauge.mulI d := by
  obtain ⟨C₀, hC₀, hAC₀⟩ := exists_mul_eq_mul_mulI (hsq c hcK)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB c hcK)
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hA.continuousOn) (1 / (B + 1)) (by positivity)
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + ‖c‖) / δ)
  have hR0 : 0 ≤ R + ‖c‖ := add_nonneg ((norm_nonneg _).trans (hR c hcK)) (norm_nonneg _)
  have hN0 : (0 : ℝ) < N := (div_nonneg hR0 hδ.le).trans_lt hN
  -- the point `k / N` of the way from the centre
  let g : ℕ → ℝ × ℝ → ℝ × ℝ := fun k q => c + ((k : ℝ) / N) • (q - c)
  have hg : ∀ k ≤ N, ∀ q ∈ K, g k q ∈ K := fun k hk q hq => by
    have h := hc hq (a := 1 - (k : ℝ) / N) (b := (k : ℝ) / N)
      (sub_nonneg.2 ((div_le_one hN0).2 (Nat.cast_le.2 hk))) (by positivity) (by ring)
    convert h using 1
    simp only [g]
    module
  have hgs : ∀ k, ContDiff ℝ ∞ (g k) := fun k => by
    simp only [g]
    fun_prop
  have hgd : ∀ k, ∀ q ∈ K, dist (g (k + 1) q) (g k q) < δ := fun k q hq => by
    have e : g (k + 1) q - g k q = (1 / (N : ℝ)) • (q - c) := by
      simp only [g]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      field_simp
      ring
    rw [dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div,
      div_lt_iff₀ hN0]
    calc ‖q - c‖ ≤ R + ‖c‖ := (norm_sub_le _ _).trans (add_le_add_left (hR q hq) _)
      _ < δ * N := by rwa [div_lt_iff₀ hδ, mul_comm] at hN
  have key : ∀ k ≤ N, ∃ C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), ContDiffOn ℝ ∞ C K ∧
      ∀ q ∈ K, IsUnit (C q) ∧ A (g k q) * C q = C q * Gauge.mulI d := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨fun _ => C₀, contDiffOn_const, fun q _ => ⟨hC₀, ?_⟩⟩
      simpa [g] using hAC₀
    | succ k ih =>
      intro hk
      obtain ⟨C, hC, hCq⟩ := ih (Nat.le_of_succ_le hk)
      have hAk : ∀ j ≤ N, ContDiffOn ℝ ∞ (fun q => A (g j q)) K := fun j hj =>
        hA.comp (hgs j).contDiffOn (hg j hj)
      refine ⟨fun q => turn (A (g (k + 1) q)) (A (g k q)) * C q, ?_, fun q hq => ⟨?_, ?_⟩⟩
      · have h := contDiffOn_const (c := (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))).sub
          ((hAk _ hk).clm_comp (hAk _ (Nat.le_of_succ_le hk)))
        exact (h.const_smul (1 / 2 : ℝ)).clm_comp hC
      · refine (isUnit_turn (hsq _ (hg _ (Nat.le_of_succ_le hk) q hq)) ?_).mul (hCq q hq).1
        have h1 := hunif _ (hg _ hk q hq) _ (hg _ (Nat.le_of_succ_le hk) q hq) (hgd k q hq)
        rw [dist_eq_norm] at h1
        have h2 := hB _ (hg _ (Nat.le_of_succ_le hk) q hq)
        calc ‖A (g (k + 1) q) - A (g k q)‖ * ‖A (g k q)‖ ≤ 1 / (B + 1) * B :=
              mul_le_mul h1.le h2 (norm_nonneg _) (by positivity)
          _ < 2 := by
            rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
            linarith
      · rw [← mul_assoc, mul_turn (hsq _ (hg _ hk q hq))
          (hsq _ (hg _ (Nat.le_of_succ_le hk) q hq)), mul_assoc, (hCq q hq).2, mul_assoc]
  obtain ⟨C, hC, hCq⟩ := key N le_rfl
  refine ⟨C, hC, fun q hq => ?_⟩
  have e : g N q = q := by simp [g, div_self hN0.ne']
  simpa only [e] using hCq q hq

/-- A smooth field of maps of square minus one on a disc is conjugate to `i` by a smooth field. -/
theorem exists_complexFrame {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {c : ℝ × ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hA : ContDiffOn ℝ ∞ A {q | StripRep.distFrom c q ≤ r})
    (hA2 : ∀ q, StripRep.distFrom c q ≤ r → A q * A q = -1) :
    ∃ C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      ContDiffOn ℝ ∞ C {q | StripRep.distFrom c q ≤ r} ∧
      ∀ q, StripRep.distFrom c q ≤ r → IsUnit (C q) ∧ A q * C q = C q * Gauge.mulI d := by
  have e : {q | StripRep.distFrom c q ≤ r} = Complex.equivRealProdCLM.symm ⁻¹'
      Metric.closedBall (Complex.equivRealProdCLM.symm c) r := by
    ext q
    rw [mem_preimage, mem_closedBall_iff_norm]
    rfl
  refine exists_complexFrame_of_starConvex (c := c) ?_ ?_ ?_ hA hA2
  · rw [e]
    exact Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall _ _)
  · rw [e]
    exact ((convex_closedBall _ _).linear_preimage
      (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).toLinearMap).starConvex
      (by simpa using hr)
  · simpa [StripRep.distFrom] using hr

end HeegaardFloer.SphereSplicing
