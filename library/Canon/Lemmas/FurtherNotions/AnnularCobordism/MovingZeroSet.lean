/-
Moving the zero sets of a regular family of functions.
-/
import Canon.Lemmas.Manifold.ZeroSetFamily
import Mathlib.Topology.Connected.Clopen

/-!
# Moving the zero sets of a regular family

Let `G s` be a smooth homotopy of functions on a finite-dimensional space, whose zero sets do not
move outside a compact set and are regular inside.  Then a family of diffeomorphisms with compact
support carries the first zero set to the last one.

## Main results

* `FurtherNotions.exists_isSupportedFamily_of_regular`: the family.
-/

open Set Filter Topology Manifold
open scoped ContDiff

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Moving the zero sets of a regular family.** -/
theorem exists_isSupportedFamily_of_regular {G : ℝ → E → ℝ}
    (hG : ContDiff ℝ ∞ fun p : ℝ × E => G p.1 p.2) {O C : Set E} (hO : IsOpen O)
    (hC : IsCompact C) (hCO : C ⊆ O)
    (hfix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G t x = 0 → x ∈ C ∨ ∀ s, G s x = 0)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ C, G t x = 0 → fderiv ℝ (G t) x ≠ 0) :
    ∃ Θ, IsSupportedFamily O Θ ∧ ∀ x, G 1 (Θ 1 x) = 0 ↔ G 0 x = 0 := by
  let R : ℝ → ℝ → Prop := fun a b =>
    ∃ Θ, IsSupportedFamily O Θ ∧ ∀ x, G b (Θ 1 x) = 0 ↔ G a x = 0
  refine isPreconnected_Icc.induction₂ (s := Icc (0 : ℝ) 1) R (fun t₀ ht₀ => ?_)
    (fun a b c _ _ _ => ?_) (fun a b _ _ => ?_) (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one)
  · -- a field that crosses the zero set at the time `t₀` crosses it at near times
    let b := Module.finBasis ℝ E
    let v : E → E := fun x => ∑ i, fderiv ℝ (G t₀) x (b i) • b i
    have hGt : ∀ t, ContDiff ℝ ∞ (G t) := fun t => hG.comp (contDiff_const.prodMk contDiff_id)
    have hv : ContDiff ℝ ∞ v := ContDiff.sum fun i _ =>
      (((hGt t₀).fderiv_right (by simp)).clm_apply contDiff_const).smul contDiff_const
    have hslice : ∀ t x, fderiv ℝ (fun p : ℝ × E => G p.1 p.2) (t, x) (0, v x) =
        fderiv ℝ (G t) x (v x) := fun t x => by
      have h := ((hG.differentiable (by simp) (t, x)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)).fderiv
      exact (DFunLike.congr_fun h (v x)).symm
    have hcont : Continuous fun p : ℝ × E => fderiv ℝ (G p.1) p.2 (v p.2) := by
      have h : Continuous fun p : ℝ × E =>
          fderiv ℝ (fun p : ℝ × E => G p.1 p.2) p (0, v p.2) :=
        (hG.continuous_fderiv (by simp)).clm_apply
          (continuous_const.prodMk (hv.continuous.comp continuous_snd))
      exact h.congr fun p => hslice p.1 p.2
    have hnear : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ C, G t x = 0 → fderiv ℝ (G t) x (v x) ≠ 0 := by
      refine hC.eventually_forall_of_forall_eventually fun x hx => ?_
      by_cases h0 : G t₀ x = 0
      · have h1 : fderiv ℝ (G t₀) x (v x) ≠ 0 := fun h => hreg t₀ ht₀ x hx h0 <| by
          simp only [v, map_sum, map_smul, smul_eq_mul] at h
          rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _] at h
          have h2 : (fderiv ℝ (G t₀) x : E →ₗ[ℝ] ℝ) = 0 :=
            b.ext fun i => mul_self_eq_zero.1 (h i (Finset.mem_univ i))
          exact ContinuousLinearMap.coe_injective h2
        filter_upwards [hcont.continuousAt.eventually_ne (x := (t₀, x)) h1] with p hp _ using hp
      · filter_upwards [hG.continuous.continuousAt.eventually_ne (x := (t₀, x)) h0] with p hp h
        exact absurd h hp
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t₀ hε)]
      with t ht htb
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, t₀ + s * (t - t₀) ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ ε := by
      intro s hs
      have := ((convex_Icc (0 : ℝ) 1).inter (convex_ball t₀ ε)).add_smul_sub_mem
        ⟨ht₀, Metric.mem_ball_self hε⟩ ⟨ht, htb⟩ hs
      rwa [smul_eq_mul] at this
    obtain ⟨Θ, hΘ, h⟩ := exists_isSupportedFamily_zeroSet (G := fun s => G (t₀ + s * (t - t₀)))
      (hG.comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)) hO hC
      hCO (fun s hs x hx => (hfix _ (hmem s hs).1 x hx).imp_right fun h s => h _) hv
      fun s hs x hx h0 => hball _ (hmem s hs).2 x hx h0
    exact ⟨Θ, hΘ, fun x => by simpa using h 1 (right_mem_Icc.2 zero_le_one) x⟩
  · rintro ⟨Θ, hΘ, h⟩ ⟨Θ', hΘ', h'⟩
    exact ⟨_, hΘ'.comp hΘ, fun x => (h' _).trans (h x)⟩
  · rintro ⟨Θ, hΘ, h⟩
    obtain ⟨Θ', hΘ', h'⟩ := hΘ.exists_inverse
    exact ⟨Θ', hΘ', fun x => by rw [← h, (h' 1 x).2]⟩

end FurtherNotions
