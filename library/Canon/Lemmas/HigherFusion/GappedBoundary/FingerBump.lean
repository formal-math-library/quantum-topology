import Canon.Lemmas.HigherFusion.GappedBoundary.FingerGraph

/-!
# A small bump over a local graph

On a manifold with translated box coordinates near a point there is a small function whose
positive part over a slab lies on the graph and is there a constant less the square of the
distance in the first coordinates.

## Main definitions

* `HigherFusion.sideSq`: the square of the distance in the first coordinates.

## Main results

* `HigherFusion.Push.exists_bump`
-/

open Bundle Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open HigherBord

/-- The square of the distance to `z` in the coordinates below `k`. -/
def sideSq {n : ℕ} (k : ℕ) (z u : Fin n → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), (u i - z i) ^ 2

/-- It is smooth. -/
theorem contDiff_sideSq {n : ℕ} (k : ℕ) (z : Fin n → ℝ) : ContDiff ℝ ∞ (sideSq k z) := by
  unfold sideSq
  fun_prop

/-- It is not negative. -/
theorem sideSq_nonneg {n : ℕ} (k : ℕ) (z u : Fin n → ℝ) : 0 ≤ sideSq k z u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

namespace Push

variable {n r : ℕ} {K : Fin n → ℕ} (P : Push n r)
  (σ : StrSimplex (EuclideanSpace ℝ (Fin n))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) r n n K 0)

/-- The small bump over the local graph at a point. -/
theorem exists_bump {y₀ : (Fin r → ℝ) × (Fin n → ℝ)} (hy : atVertex y₀ ∈ σ.M)
    (hiso : ∀ v ∈ verticalSpace σ.M (atVertex y₀), v.2 + fderiv ℝ P.shift y₀ v = 0 → v = 0)
    (k : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ (γ : (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)) (R : (Fin r → ℝ) × (Fin n → ℝ) → ℝ)
      (κ δ : ℝ), ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ R ∧ 0 < κ ∧ 0 < δ ∧ (∀ y, |R y| ≤ μ) ∧
      (∀ y, R y ≤ κ) ∧
      (∀ y, atVertex y ∈ σ.M →
        (∀ i : Fin n, k ≤ (i : ℕ) → |(y.2 + P.shift y) i - (y₀.2 + P.shift y₀) i| < δ) →
        0 < R y → γ (y.2 + P.shift y) = y ∧
          sideSq k (y₀.2 + P.shift y₀) (y.2 + P.shift y) < κ) ∧
      ∀ u, sideSq k (y₀.2 + P.shift y₀) u < κ →
        (∀ i : Fin n, k ≤ (i : ℕ) → |u i - (y₀.2 + P.shift y₀) i| < δ) →
          atVertex (γ u) ∈ σ.M ∧ (γ u).2 + P.shift (γ u) = u ∧
            (R =ᶠ[𝓝 (γ u)] fun y => κ - sideSq k (y₀.2 + P.shift y₀) (y.2 + P.shift y)) ∧
            (∀ e, fderiv ℝ γ u e ∈ verticalSpace σ.M (atVertex (γ u)) ∧
              (fderiv ℝ γ u e).2 + fderiv ℝ P.shift (γ u) (fderiv ℝ γ u e) = e) ∧
            ∀ v ∈ verticalSpace σ.M (atVertex (γ u)),
              fderiv ℝ γ u (v.2 + fderiv ℝ P.shift (γ u) v) = v := by
  obtain ⟨γ, O, W, hγ, hO, hW, hyW, hzO, hgr, hback⟩ := P.exists_localGraph σ hy hiso
  set z := y₀.2 + P.shift y₀ with hz
  have hS : ContDiff ℝ ∞ fun y : (Fin r → ℝ) × (Fin n → ℝ) => y.2 + P.shift y :=
    contDiff_snd.add P.contDiff_shift
  have hD : ContDiff ℝ ∞ fun y => sideSq k z (y.2 + P.shift y) := (contDiff_sideSq k z).comp hS
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hW.mem_nhds hyW)
    (hD.continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds
      (show sideSq k z (y₀.2 + P.shift y₀) < μ by simpa [sideSq, hz] using hμ))))
  let χ : ContDiffBump y₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hγz : γ z = y₀ := (hback y₀ hyW hy).2
  obtain ⟨ρ, hρ, hρO⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hO.mem_nhds hzO)
    (hγ.continuous.continuousAt.preimage_mem_nhds
      (hγz.symm ▸ Metric.ball_mem_nhds y₀ (half_pos hε))))
  have hball : ∀ u, sideSq k z u < min μ (ρ ^ 2) →
      (∀ i : Fin n, k ≤ (i : ℕ) → |u i - z i| < ρ) → u ∈ Metric.ball z ρ := fun u hu hi => by
    refine (dist_pi_lt_iff hρ).2 fun i => ?_
    rw [Real.dist_eq]
    rcases Nat.lt_or_ge (i : ℕ) k with hik | hik
    · have h₁ : (u i - z i) ^ 2 ≤ sideSq k z u :=
        Finset.single_le_sum (f := fun i => (u i - z i) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, hik⟩)
      exact abs_lt_of_sq_lt_sq (h₁.trans_lt (hu.trans_le (min_le_right _ _))) hρ.le
    · exact hi i hik
  refine ⟨γ, fun y => χ y * (min μ (ρ ^ 2) - sideSq k z (y.2 + P.shift y)), min μ (ρ ^ 2), ρ, hγ,
    χ.contDiff.mul (contDiff_const.sub hD), lt_min hμ (pow_pos hρ 2), hρ, fun y => ?_, fun y => ?_,
    fun y hyM hi hpos => ?_, fun u hu hi => ?_⟩
  · beta_reduce
    by_cases hy' : y ∈ Metric.ball y₀ ε
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      refine (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans (abs_le.2 ⟨?_, ?_⟩)
      · have := (hεW hy').2
        simp only [Set.mem_preimage, Set.mem_Iio] at this
        linarith [(lt_min hμ (pow_pos hρ 2))]
      · linarith [sideSq_nonneg k z (y.2 + P.shift y), min_le_left μ (ρ ^ 2)]
    · rw [χ.zero_of_le_dist (not_lt.1 hy'), zero_mul, abs_zero]
      exact hμ.le
  · refine le_trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (sideSq_nonneg k z _)) χ.nonneg) ?_
    exact mul_le_of_le_one_left (lt_min hμ (pow_pos hρ 2)).le χ.le_one
  · beta_reduce at hpos
    have hy' : y ∈ Metric.ball y₀ ε := by
      by_contra hy'
      rw [χ.zero_of_le_dist (not_lt.1 hy'), zero_mul] at hpos
      exact lt_irrefl _ hpos
    exact ⟨(hback y (hεW hy').1 hyM).2,
      sub_pos.1 ((mul_pos_iff.1 hpos).resolve_right fun h => not_lt.2 χ.nonneg h.1).2⟩
  · obtain ⟨huO, huB⟩ := hρO (hball u hu hi)
    obtain ⟨hM, hSu, hV, hV'⟩ := hgr u huO
    rw [Set.mem_preimage, hγz] at huB
    refine ⟨hM, hSu, ?_, hV, hV'⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds huB] with y hy'
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy'), one_mul]

end Push

end HigherFusion
