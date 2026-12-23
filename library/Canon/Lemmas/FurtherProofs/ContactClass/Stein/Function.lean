/-
Smooth functions on a Stein domain that cut out an open book of the boundary.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.AtlasExistence
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.BoundaryPoint
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FibreMaximum
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Nondegenerate
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.WallMaximum

/-!
# Functions on a Stein domain from peaks

A generic combination of peak functions on a Stein domain has nondegenerate critical points, and its
argument makes the boundary an open book that supports the field of complex tangent lines.

## Main result

* `FurtherProofs.ContactClass.Stein.exists_function`
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter ContactOpenBook Manifold3

noncomputable section

namespace FurtherProofs.ContactClass.Stein

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ}

/-- **Functions from peaks.**  A Stein domain carries a smooth function with nondegenerate critical
points, regular at the boundary, without maxima of `ρ` on its fibres, whose zeros on the boundary
are cut out by the complex tangent lines and which turns along a given compact set of tangent
vectors where it is not small. -/
theorem exists_function [T2Space V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]
    (hρ : IsSteinFillable.IsSteinDomain ρ c) {S : Set (TangentBundle 𝓘(ℝ, ℂ × ℂ) V)}
    (hS : IsCompact S) (hSρ : ∀ p ∈ S, ρ p.proj = c ∧ realDeriv ρ p.proj (modelVector p) = 0 ∧
      realDeriv ρ p.proj (Complex.I • modelVector p) < 0) :
    ∃ (F : V → ℂ) (η : ℝ), 0 < η ∧ ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F ∧
      (∀ x, ρ x ≤ c → Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x) ∨
        ρ x < c ∧ (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F y) ∧
          ∀ v : ℂ × ℂ, v ≠ 0 → ∃ w : ℂ × ℂ,
            fderiv ℂ (fderiv ℂ (F ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) v w ≠ 0) ∧
      (∀ y, ρ y = c → ∃ v, realDeriv F y v = F y ∧ 0 < realDeriv ρ y v) ∧
      (∀ x, ρ x ≤ c → Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x) →
        ¬IsLocalMaxOn ρ (F ⁻¹' {F x}) x) ∧
      (∀ y, ρ y = c → ‖F y‖ < η → ∀ v : ℂ × ℂ, v ≠ 0 → realDeriv ρ y v = 0 →
        realDeriv ρ y (Complex.I • v) = 0 →
          0 < (conj (realDeriv F y v) * realDeriv F y (Complex.I • v)).im) ∧
      ∀ p ∈ S, η / 2 ≤ ‖F p.proj‖ →
        0 < (conj (F p.proj) * realDeriv F p.proj (modelVector p)).im := by
  obtain ⟨A⟩ := nonempty_potentialAtlas hρ
  obtain ⟨hρs, hcomp, hpsh, -⟩ := hρ
  obtain ⟨K₀, hK₀, hSK⟩ := exists_norm_realDeriv_chart_le hρs A hS fun p hp => (hSρ p hp).2.2
  obtain ⟨C₁, hC₁, hbd⟩ := exists_forall_boundary A hρs hK₀
  obtain ⟨C₂, hC₂, hwall⟩ := exists_not_isLocalMaxOn_of_hasGauge A hρs
  obtain ⟨ℓ, ⟨F, hF, hFs, hFo⟩, hℓ⟩ := ((eventually_exists_nondegenerate A hρs hcomp).and
    (eventually_ge_atTop ⌈C₁ + 4 * C₂⌉₊)).exists
  obtain ⟨t, htℓ⟩ : ∃ t : ℝ, t = ℓ := ⟨_, rfl⟩
  have ht : C₁ + 4 * C₂ ≤ t := htℓ ▸ (Nat.ceil_le.1 hℓ)
  rw [← htℓ] at hF hFo
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hw : ∀ x, ρ x ≤ c → x ∉ offWalls A (t ^ 320) →
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x) ∧ ¬IsLocalMaxOn ρ (F ⁻¹' {F x}) x := by
    intro x hx hxw
    obtain ⟨i, hi, hi1⟩ := A.exists_mem x hx
    have h1 : ∃ j, x ∈ (A.chart j).source ∧ |sqNorm (A.chart j x) - 4| < 2 / t ^ 320 := by
      simpa [offWalls, hx] using hxw
    obtain ⟨j, hj, hj4⟩ := h1
    refine hwall (R := t ^ 40) (M := t ^ 6) (ε := (t ^ 800)⁻¹) (θ := (t ^ 160)⁻¹ / 2) ?_
      (one_le_pow₀ ht1) (by positivity) (by positivity) ?_ ?_ hFs i hi hi1 (hF.hasGauge i x hi hi1)
      (hF.wall i j x hi hi1 hj hj4.le)
    · exact (by linarith : C₂ ≤ t).trans (le_self_pow₀ ht1 (by norm_num))
    · have : (t ^ 160)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
      linarith
    · have h2 := mul_inv_pow_succ_le ht0 (by linarith : 4 * C₂ ≤ t) 320
      have h3 : (t ^ 40) ^ 4 * t ^ 6 * (t ^ 800)⁻¹ = (t ^ 634)⁻¹ := by
        field_simp
      have h4 : (t ^ 634)⁻¹ ≤ (t ^ 321)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ ht1 (by norm_num))
      calc C₂ * ((t ^ 40) ^ 4 * t ^ 6 * (t ^ 800)⁻¹) ≤ C₂ * (t ^ 321)⁻¹ := by rw [h3]; gcongr
        _ ≤ (t ^ 320)⁻¹ / 4 := by linarith
        _ = ((t ^ 160)⁻¹ / 2) ^ 2 := by rw [div_pow, inv_pow, ← pow_mul]; norm_num
  refine ⟨F, Real.exp (t ^ 80 / 2 * c) * ((t ^ 30)⁻¹ / 2), by positivity, hFs, fun x hx => ?_,
    fun y hy => ?_, fun x hx hsurj => ?_, fun y hy hlt v hv hv1 hv2 => ?_, fun p hp hle => ?_⟩
  · by_cases hxw : x ∈ offWalls A (t ^ 320)
    · obtain ⟨h1, h2⟩ := hFo x hxw
      by_cases h0 : complexDeriv F x = 0
      · rcases hx.eq_or_lt with hxc | hxc
        · obtain ⟨i, hi, hi1⟩ := A.exists_mem x hx
          obtain ⟨Λ, -, hΛ⟩ := exists_chartDeriv (A.mem_maximalAtlas i) hi
          refine Or.inl fun w => ?_
          obtain ⟨v, hv⟩ := (hbd (by linarith) hF i hi hi1 hxc).1 w
          exact ⟨Λ.symm v, (hΛ hFs _).trans (by rw [Λ.apply_symm_apply, hv])⟩
        · exact Or.inr ⟨hxc, h1, h2 h0⟩
      · exact Or.inl (surjective_mfderiv_of_complexDeriv_ne_zero h1.self_of_nhds h0).1
    · exact Or.inl (hw x hx hxw).1
  · obtain ⟨i, hi, hi1⟩ := A.exists_mem y hy.le
    obtain ⟨Λ, -, hΛ⟩ := exists_chartDeriv (A.mem_maximalAtlas i) hi
    obtain ⟨v, hv, hv'⟩ := (hbd (by linarith) hF i hi hi1 hy).2.1
    exact ⟨Λ.symm v, by rw [hΛ hFs, Λ.apply_symm_apply, hv], by rwa [hΛ hρs, Λ.apply_symm_apply]⟩
  · by_cases hxw : x ∈ offWalls A (t ^ 320)
    · have h := (hFo x hxw).1
      exact not_isLocalMaxOn_fibre_of_holomorphic hρs (hpsh x hx) h
        (surjective_mfderiv_of_complexDeriv_ne_zero h.self_of_nhds
          (complexDeriv_ne_zero_of_surjective_mfderiv h.self_of_nhds hsurj)).2
    · exact (hw x hx hxw).2
  · obtain ⟨i, hi, hi1⟩ := A.exists_mem y hy.le
    obtain ⟨Λ, -, hΛ⟩ := exists_chartDeriv (A.mem_maximalAtlas i) hi
    have h := (hbd (by linarith) hF i hi hi1 hy).2.2.1 hlt (Λ v)
    rw [hΛ hFs, hΛ hFs, map_smul]
    exact h (Λ.map_ne_zero_iff.2 hv) (by rwa [← hΛ hρs]) (by rwa [← map_smul, ← hΛ hρs])
  · obtain ⟨hpc, hp1, hp2⟩ := hSρ p hp
    obtain ⟨i, hi, hi1⟩ := A.exists_mem p.proj hpc.le
    obtain ⟨Λ, hΛ', hΛ⟩ := exists_chartDeriv (A.mem_maximalAtlas i) hi
    have h := (hbd (by linarith) hF i hi hi1 hpc).2.2.2 hle (Λ (modelVector p))
    rw [hΛ hFs]
    refine h (Λ.map_ne_zero_iff.2 fun h0 => ?_) (by rwa [← hΛ hρs]) ?_
    · rw [h0, smul_zero, map_zero] at hp2
      exact lt_irrefl _ hp2
    · rw [← map_smul, ← hΛ hρs, ← hΛ']
      exact hSK p hp i hi hi1

end FurtherProofs.ContactClass.Stein
