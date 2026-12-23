/-
The stable manifold theorem for the zeros of a family of fields.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Eigenvectors
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.StableGraph

/-!
# The stable manifold theorem for a family of fields

Let the field `Y (p, ·)` depend on a parameter and vanish at the points `κ (p, y)`.  If the
derivative along the space at one of the zeros is diagonalisable over the reals, then the orbits
that converge exponentially to `κ (p, y)` form a smooth family.

## Main results

* `FurtherProofs.SeidelSmith.exists_stableFamily`
-/

open Filter Metric Set
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {P E N S : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup N]
  [NormedSpace ℝ N] [FiniteDimensional ℝ N] [Fintype S]

/-- **The stable manifold theorem for a family of fields.** -/
theorem exists_stableFamily {Y : P × E → E} {κ : P × E → E} {ν : P × E → E →L[ℝ] N}
    {I : N →L[ℝ] E} {z₀ : P × E} {η : ℝ} (hη : 0 < η) (hz : κ z₀ = z₀.2)
    (hY : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ Y z) (hκ : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ κ z)
    (hν : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ ν z) (h0 : ∀ᶠ z in 𝓝 z₀, Y (z.1, κ z) = 0)
    {u : S → E} {μ : S → ℝ} (hμ : ∀ i, μ i < -η ∨ 0 < μ i) (hli : LinearIndependent ℝ u)
    (hu : ∀ i, fderiv ℝ Y z₀ (0, u i) = μ i • u i)
    (hr : ∀ v, fderiv ℝ Y z₀ v ∈ Submodule.span ℝ (range u)) (hI₁ : ∀ n, ν z₀ (I n) = n)
    (hI₂ : ∀ i, μ i < 0 → I (ν z₀ (u i)) = u i)
    (hI₃ : ∀ n, ∃ a : S → ℝ, I n = ∑ i, a i • u i ∧ ∀ i, 0 < μ i → a i = 0) :
    ∃ w : (P × E) × N → ℝ →ᵇ E, w (z₀, 0) = 0 ∧ (∀ ζ, fderiv ℝ w (z₀, 0) ζ 0 = I ζ.2) ∧
      (∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ w q ∧ ν q.1 (w q 0) = q.2 ∧ ∀ t, 0 < t →
        HasDerivAt (fun t => κ q.1 + Real.exp (-η * t) • w q t)
          (Y (q.1.1, κ q.1 + Real.exp (-η * t) • w q t)) t) ∧
      ∃ δ > 0, ∀ z ∈ ball z₀ δ, ∀ x : ℝ → E, (∀ t, 0 < t → HasDerivAt x (Y (z.1, x t)) t) →
        ContinuousOn x (Ici 0) → (∀ t, 0 ≤ t → ‖x t - κ z‖ ≤ δ * Real.exp (-η * t)) →
          ∀ t, 0 ≤ t → x t = κ z + Real.exp (-η * t) • w (z, ν z (x 0 - κ z)) t := by
  classical
  let L : P × E →ₗ[ℝ] P × E := (LinearMap.inr ℝ P E) ∘ₗ (fderiv ℝ Y z₀ : P × E →ₗ[ℝ] E)
  obtain ⟨b, hb₁, hb₂⟩ := exists_basis_of_eigenvectors L (u := fun i => ((0 : P), u i)) (μ := μ)
    (fun i => by rcases hμ i with h | h <;> [exact (h.trans (neg_lt_zero.2 hη)).ne; exact h.ne'])
    (fun i => by simp [L, hu]) (hli.map' (LinearMap.inr ℝ P E) (by simp)) fun v => by
      have h1 := Submodule.mem_map_of_mem (f := LinearMap.inr ℝ P E) (hr v)
      rw [Submodule.map_span, ← range_comp] at h1
      exact h1
  have hz₀ : (z₀.1, κ z₀) = z₀ := by rw [hz]
  have hder : fderiv ℝ (fun z => ((0 : P), Y z)) z₀ = (ContinuousLinearMap.inr ℝ P E).comp
      (fderiv ℝ Y z₀) := by
    have h1 := (hY.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    exact ((ContinuousLinearMap.inr ℝ P E).hasFDerivAt.comp z₀ h1).fderiv
  obtain ⟨w, hw₀, hw₁, hw, δ, hδ, huniq⟩ := exists_stableOrbits b (Y := fun z => ((0 : P), Y z))
    (κ := fun z => (z.1, κ z)) (ν := fun z => (ν z).comp (ContinuousLinearMap.snd ℝ P E))
    (I := (ContinuousLinearMap.inr ℝ P E).comp I) (p₀ := z₀) (a := Sum.elim (fun _ => 0) μ) hη
    (by rintro (i | i) <;> [exact Or.inr le_rfl; exact (hμ i).imp_right le_of_lt])
    (by rw [hz₀]; exact hY.mono fun z h => contDiffAt_const.prodMk h)
    (hκ.mono fun z h => contDiffAt_fst.prodMk h)
    (hν.mono fun z h => h.clm_comp contDiffAt_const)
    (h0.mono fun z h => by rw [h, Prod.mk_zero_zero])
    (by
      rw [hz₀, hder]
      rintro (i | i)
      · simpa [L] using hb₁ i
      · simp [hb₂, hu])
    (fun n i hi => by
      obtain ⟨a, ha, ha'⟩ := hI₃ n
      have h1 : ((ContinuousLinearMap.inr ℝ P E).comp I) n = ∑ j, a j • b (.inr j) := by
        simp only [hb₂, ContinuousLinearMap.comp_apply, ha]
        simp
      rw [h1]
      rcases i with i | i
      · simp
      · have h2 : a i = 0 := ha' i ((hμ i).resolve_left fun h => by
          have h3 : 0 ≤ μ i := hi
          linarith)
        simp [Finsupp.single_apply, h2])
    (fun n => by simpa using hI₁ n)
    (by
      rintro (i | i) hi
      · exact absurd hi (lt_irrefl _)
      · simp [hb₂, hI₂ i hi])
  let π : (ℝ →ᵇ P × E) →L[ℝ] ℝ →ᵇ E := (ContinuousLinearMap.snd ℝ P E).compLeftContinuousBounded ℝ
  have hπ : ∀ f t, π f t = (f t).2 := fun f t => rfl
  refine ⟨fun q => π (w q), by simp [hw₀], fun ζ => ?_, ?_, δ, hδ, fun z hz x hx hxc hxd t ht => ?_⟩
  · have h1 := (hw.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt
    have h2 : fderiv ℝ (fun q => π (w q)) (z₀, 0) = π.comp (fderiv ℝ w (z₀, 0)) :=
      (π.hasFDerivAt.comp (z₀, 0) h1).fderiv
    rw [h2, ContinuousLinearMap.comp_apply, hπ, hw₁]
    rfl
  · filter_upwards [hw] with q ⟨h1, h2, h3⟩
    refine ⟨π.contDiff.contDiffAt.comp q h1, h2, fun t ht => ?_⟩
    have h4 : ∀ t, 0 < t → (w q t).1 = 0 := by
      let f : ℝ → P := fun t => Real.exp (-η * t) • (w q t).1
      have hf : ∀ t, 0 < t → HasDerivAt f 0 t := fun t ht => by
        have h5 := ((h3 t ht).sub_const (q.1.1, κ q.1)).hasFDerivAt.fst.hasDerivAt
        simpa [f] using h5
      have hlim : Tendsto f atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun t => Real.exp (-η * t) * ‖w q‖) (fun t => ?_) ?_
        · rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_mul_of_nonneg_left ((norm_fst_le _).trans ((w q).norm_coe_le_norm t))
            (Real.exp_pos _).le
        · have h5 : Tendsto (fun t : ℝ => Real.exp (-η * t)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hη))
          simpa using h5.mul_const ‖w q‖
      intro t ht
      have h5 : ∀ s, 0 < s → f s = f t := fun s hs =>
        isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
          (fun r hr => (hf r hr).differentiableAt.differentiableWithinAt)
          (fun r hr => (hf r hr).deriv) hs ht
      have h6 : f t = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr'
        ((eventually_gt_atTop 0).mono fun s hs => (h5 s hs).symm)) hlim
      exact (smul_eq_zero.1 h6).resolve_left (Real.exp_pos _).ne'
    have h5 : (q.1.1, κ q.1) + Real.exp (-η * t) • w q t =
        (q.1.1, κ q.1 + Real.exp (-η * t) • π (w q) t) :=
      Prod.ext (by simp [h4 t ht]) rfl
    have h6 := (h3 t ht).hasFDerivAt.snd.hasDerivAt
    rw [h5] at h6
    exact h6.congr_deriv (by simp)
  · have h1 := huniq z hz (fun t => (z.1, x t))
      (fun t ht => (hasDerivAt_const t _).prodMk (hx t ht)) (continuousOn_const.prodMk hxc)
      (fun t ht => by simpa [Prod.norm_def] using hxd t ht) t ht
    have h2 : x t = κ z + Real.exp (-η * t) • (w (z, ν z (x 0 - κ z)) t).2 := congrArg Prod.snd h1
    exact h2

end FurtherProofs.SeidelSmith

end
