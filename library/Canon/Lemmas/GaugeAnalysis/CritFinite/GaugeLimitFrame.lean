/-
Limits of frames whose derivatives tend to a linear expression in them.
-/
import Canon.InstantonFloer.Webs.BifoldConnection
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Limits of nearly parallel frames

Let maps `f k` into the endomorphisms of three-space have norm at most one and nearly solve
`∂_μ f = f b_μ - b'_μ f`, uniformly on compact sets.  They are then locally equi-Lipschitz, and a
pointwise limit of them solves the equation and is as smooth as its coefficients.

## Main results

* `GaugeAnalysis.exists_eventually_lipschitz`: the local bound.
* `GaugeAnalysis.hasFDerivAt_frameLimit`: the equation of the limit.
* `GaugeAnalysis.contDiffOn_frameLimit`: its smoothness.
-/

open Set Filter Metric InstantonWeb
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ}

/-- The linear map that takes the given values on the coordinate vectors. -/
def ofCoordValues (c : Fin n → End3) : Coord n →L[ℝ] End3 :=
  ∑ μ, (EuclideanSpace.proj μ : Coord n →L[ℝ] ℝ).smulRight (c μ)

/-- The map at a vector. -/
theorem ofCoordValues_apply (c : Fin n → End3) (v : Coord n) :
    ofCoordValues c v = ∑ μ, v μ • c μ := by
  simp [ofCoordValues]

/-- The map at a coordinate vector. -/
theorem ofCoordValues_single (c : Fin n → End3) (ν : Fin n) :
    ofCoordValues c (EuclideanSpace.single ν 1) = c ν := by
  rw [ofCoordValues_apply, Finset.sum_eq_single ν (fun μ _ h => by simp [h, zero_smul ℝ])
    (fun h => absurd (Finset.mem_univ ν) h)]
  simp

/-- A linear map is as near to another as its values on the coordinate vectors. -/
theorem norm_sub_ofCoordValues_le (L : Coord n →L[ℝ] End3) (c : Fin n → End3) :
    ‖L - ofCoordValues c‖ ≤ ∑ μ, ‖L (EuclideanSpace.single μ 1) - c μ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun μ _ => norm_nonneg _)
    fun v => ?_
  have hv : L v = ∑ μ, v μ • L (EuclideanSpace.single μ 1) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp [map_sum, map_smul]
  rw [sub_apply, hv, ofCoordValues_apply, ← Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [← smul_sub]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v μ) (norm_nonneg _)

/-- The maps `f k` nearly solve `∂_μ f = f b_μ - b'_μ f` along `l`, uniformly on compact subsets
of `Ω`. -/
def IsNearlyParallel {ι : Type*} (l : Filter ι) (Ω : Set (Coord n))
    (b b' : Coord n → Fin n → End3) (f : ι → Coord n → End3) : Prop :=
  (∀ k, ContDiffOn ℝ ∞ (f k) Ω) ∧ (∀ k, ∀ x ∈ Ω, ‖f k x‖ ≤ 1) ∧
    ∀ C, IsCompact C → C ⊆ Ω → ∀ ε > 0, ∀ᶠ k in l, ∀ x ∈ C, ∀ μ,
      ‖pderiv μ (f k) x - (f k x * b x μ - b' x μ * f k x)‖ ≤ ε

variable {ι : Type*} {l : Filter ι} {Ω : Set (Coord n)} {b b' : Coord n → Fin n → End3}
  {f : ι → Coord n → End3} {g : Coord n → End3}

/-- Nearly parallel maps are eventually Lipschitz near each point, with one constant. -/
theorem exists_eventually_lipschitz (hΩ : IsOpen Ω) (hb : ∀ μ, ContinuousOn (b · μ) Ω)
    (hb' : ∀ μ, ContinuousOn (b' · μ) Ω) (hf : IsNearlyParallel l Ω b b' f) {x : Coord n}
    (hx : x ∈ Ω) :
    ∃ (r K : ℝ), 0 < r ∧ closedBall x r ⊆ Ω ∧
      ∀ᶠ k in l, ∀ y ∈ closedBall x r, ‖f k y - f k x‖ ≤ K * ‖y - x‖ := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
  choose K hK using fun μ : Fin n => (isCompact_closedBall x r).exists_bound_of_continuousOn
    (((hb μ).mono hsub).norm.add ((hb' μ).mono hsub).norm)
  refine ⟨r, ∑ μ, (K μ + 1), hr, hsub, ?_⟩
  filter_upwards [hf.2.2 _ (isCompact_closedBall x r) hsub 1 one_pos] with k hk y hy
  refine (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z hz => ?_)
    (fun z hz => ?_) (mem_closedBall_self hr.le) hy
  · exact ((hf.1 k).contDiffAt (hΩ.mem_nhds (hsub hz))).differentiableAt (by simp)
  · have h := norm_sub_ofCoordValues_le (fderiv ℝ (f k) z) 0
    rw [show ofCoordValues (0 : Fin n → End3) = 0 from ContinuousLinearMap.ext fun v =>
      (ofCoordValues_apply 0 v).trans (Finset.sum_eq_zero fun μ _ => smul_zero _)] at h
    simp only [sub_zero, Pi.zero_apply] at h
    refine h.trans (Finset.sum_le_sum fun μ _ => ?_)
    have h1 : ‖f k z * b z μ - b' z μ * f k z‖ ≤ ‖b z μ‖ + ‖b' z μ‖ :=
      (norm_sub_le _ _).trans (add_le_add
        ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 k z (hsub hz))))
        ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hf.2.1 k z (hsub hz)))))
    have h2 := norm_le_norm_add_norm_sub' (fderiv ℝ (f k) z (EuclideanSpace.single μ 1))
      (f k z * b z μ - b' z μ * f k z)
    have h3 : ‖b z μ‖ + ‖b' z μ‖ ≤ K μ := (Real.le_norm_self _).trans (hK μ z hz)
    have h4 : ‖fderiv ℝ (f k) z (EuclideanSpace.single μ 1) -
        (f k z * b z μ - b' z μ * f k z)‖ ≤ 1 := hk z hz μ
    linarith

variable [l.NeBot]

/-- **A limit of nearly parallel maps is parallel.** -/
theorem hasFDerivAt_frameLimit (hΩ : IsOpen Ω) (hb : ∀ μ, ContinuousOn (b · μ) Ω)
    (hb' : ∀ μ, ContinuousOn (b' · μ) Ω) (hf : IsNearlyParallel l Ω b b' f)
    (hg : ∀ x ∈ Ω, Tendsto (fun k => f k x) l (𝓝 (g x))) {x : Coord n} (hx : x ∈ Ω) :
    HasFDerivAt g (ofCoordValues fun μ => g x * b x μ - b' x μ * g x) x := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  obtain ⟨r, K, hr, hsub, hlip⟩ := exists_eventually_lipschitz hΩ hb hb' hf hx
  set D := ofCoordValues fun μ => g x * b x μ - b' x μ * g x with hD
  set Φ : End3 × Coord n → ℝ := fun p =>
    ∑ μ, ‖(p.1 * b p.2 μ - b' p.2 μ * p.1) - (g x * b x μ - b' x μ * g x)‖ with hΦ
  have hc : ContinuousAt Φ (g x, x) := by
    have hsnd : ∀ {φ : Coord n → End3}, ContinuousOn φ Ω →
        ContinuousAt (fun p : End3 × Coord n => φ p.2) (g x, x) := fun hφ =>
      ContinuousAt.comp (hφ.continuousAt (hΩ.mem_nhds hx)) continuousAt_snd
    exact tendsto_finsetSum _ fun μ _ => (((continuousAt_fst.mul (hsnd (hb μ))).sub
      ((hsnd (hb' μ)).mul continuousAt_fst)).sub continuousAt_const).norm
  have h0 : Φ (g x, x) = 0 := by simp [hΦ]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    (hc.eventually_lt continuousAt_const (show Φ (g x, x) < ε / 2 by rw [h0]; positivity))
  obtain ⟨ρ, hρ, hρr, hρδ, hρK⟩ : ∃ ρ > 0, ρ ≤ r ∧ ρ < δ ∧ K * ρ < δ / 2 :=
    ⟨min (min r (δ / 2)) (δ / (4 * (|K| + 1))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _),
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ), by
        have h2 : (0 : ℝ) < |K| + 1 := by positivity
        calc K * min (min r (δ / 2)) (δ / (4 * (|K| + 1)))
            ≤ (|K| + 1) * (δ / (4 * (|K| + 1))) :=
              mul_le_mul (by linarith [le_abs_self K]) (min_le_right _ _) (by positivity) h2.le
          _ < δ / 2 := by field_simp; linarith⟩
  have hbound : ∀ᶠ k in l, ∀ y ∈ closedBall x ρ,
      ‖f k y - f k x - D (y - x)‖ ≤ ε * ‖y - x‖ := by
    have hC := hf.2.2 _ (isCompact_closedBall x ρ) ((closedBall_subset_closedBall hρr).trans hsub)
      (ε / (2 * (n + 1))) (by positivity)
    filter_upwards [hlip, hC, (hg x hx).eventually_mem (ball_mem_nhds _ (half_pos hδ))]
      with k hk hkε hkx y hy
    refine (convex_closedBall x ρ).norm_image_sub_le_of_norm_fderiv_le'
      (fun z hz => ((hf.1 k).contDiffAt (hΩ.mem_nhds
        (hsub (closedBall_subset_closedBall hρr hz)))).differentiableAt (by simp))
      (fun z hz => ?_) (mem_closedBall_self hρ.le) hy
    have hzx : ‖z - x‖ ≤ ρ := mem_closedBall_iff_norm.1 hz
    have hnear : Φ (f k z, z) < ε / 2 := by
      refine hδ' (max_lt ?_ (lt_of_le_of_lt hz hρδ))
      have h1 := hk z (closedBall_subset_closedBall hρr hz)
      rw [dist_eq_norm]
      calc ‖f k z - g x‖ ≤ ‖f k z - f k x‖ + ‖f k x - g x‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ < δ := by
          have h2 : ‖f k x - g x‖ < δ / 2 := mem_ball_iff_norm.1 hkx
          rcases le_or_gt 0 K with hK | hK <;>
            nlinarith [norm_nonneg (z - x), mul_le_mul_of_nonneg_left hzx (abs_nonneg K)]
    refine (norm_sub_ofCoordValues_le _ _).trans ?_
    calc ∑ μ, ‖fderiv ℝ (f k) z (EuclideanSpace.single μ 1) - (g x * b x μ - b' x μ * g x)‖
        ≤ ∑ μ : Fin n, (ε / (2 * (n + 1)) +
            ‖(f k z * b z μ - b' z μ * f k z) - (g x * b x μ - b' x μ * g x)‖) :=
          Finset.sum_le_sum fun μ _ =>
            (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hkε z hz μ) le_rfl)
      _ = n * (ε / (2 * (n + 1))) + Φ (f k z, z) := by
          simp [Finset.sum_add_distrib, hΦ]
      _ ≤ ε / 2 + ε / 2 := add_le_add (by field_simp; linarith) hnear.le
      _ = ε := add_halves ε
  filter_upwards [closedBall_mem_nhds x hρ] with y hy
  exact le_of_tendsto (((hg y (hsub (closedBall_subset_closedBall hρr hy))).sub (hg x hx)).sub_const
    _).norm (hbound.mono fun k hk => hk y hy)

/-- **A limit of nearly parallel maps is smooth.** -/
theorem contDiffOn_frameLimit (hΩ : IsOpen Ω) (hb : ∀ μ, ContDiffOn ℝ ∞ (b · μ) Ω)
    (hb' : ∀ μ, ContDiffOn ℝ ∞ (b' · μ) Ω) (hf : IsNearlyParallel l Ω b b' f)
    (hg : ∀ x ∈ Ω, Tendsto (fun k => f k x) l (𝓝 (g x))) : ContDiffOn ℝ ∞ g Ω := by
  have hd := fun x hx => hasFDerivAt_frameLimit hΩ (fun μ => (hb μ).continuousOn)
    (fun μ => (hb' μ).continuousOn) hf hg (x := x) hx
  refine contDiffOn_infty.2 fun m => ?_
  induction m with
  | zero => exact contDiffOn_zero.2 fun x hx => (hd x hx).continuousAt.continuousWithinAt
  | succ m ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine
      ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, by simp,
        ContDiffOn.congr ?_ fun x hx => (hd x hx).fderiv⟩
    unfold ofCoordValues
    exact ContDiffOn.sum fun μ _ => contDiffOn_const.smulRight
      ((ih.mul ((hb μ).of_le (by exact_mod_cast le_top))).sub
        (((hb' μ).of_le (by exact_mod_cast le_top)).mul ih))

end GaugeAnalysis

end
