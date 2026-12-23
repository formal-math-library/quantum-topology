/-
The line of zeros of a family of equations near a regular zero with one-dimensional kernel.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The line of zeros near a regular zero

Let the derivative of one equation at a zero be onto with a line as kernel, and let the family be
differentiable in the point with a derivative that is jointly continuous there, while in the
parameter only the value at the zero needs to be continuous.  A functional that is not zero on the
line completes the derivative to an isomorphism, so for every nearby parameter the small zeros are
one arc, parametrised continuously by the functional.

## Main results

* `FloerTheory.BorderedNice.exists_line_of_zeros`: the arc.
-/

open Set Filter Metric Function
open scoped Topology NNReal

noncomputable section

namespace FloerTheory.BorderedNice

variable {Θ W L : Type*} [TopologicalSpace Θ] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- A map onto with a line as kernel is completed to an isomorphism by a functional. -/
theorem exists_equiv_prod_of_finrank_ker_eq_one {A : W →L[ℝ] L} (hs : Surjective A)
    (hk : Module.finrank ℝ A.ker = 1) :
    ∃ (ψ : W →L[ℝ] ℝ) (T : W ≃L[ℝ] L × ℝ), ∀ w, T w = (A w, ψ w) := by
  have : Module.Finite ℝ A.ker := Module.finite_of_finrank_eq_succ hk
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional A.ker
  let e : A.ker ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (hk.trans (Module.finrank_self ℝ).symm)
  let ψ : W →L[ℝ] ℝ := (e : A.ker →L[ℝ] ℝ).comp P
  have hinj : Injective (A.prod ψ) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h1 : A w = 0 := congrArg Prod.fst hw
    have h2 : e (P w) = 0 := congrArg Prod.snd hw
    have h3 : P w = ⟨w, h1⟩ := hP ⟨w, h1⟩
    exact congrArg Subtype.val (h3.symm.trans (e.map_eq_zero_iff.1 h2))
  have hsurj : Surjective (A.prod ψ) := by
    rintro ⟨l, s⟩
    obtain ⟨w, hw⟩ := hs l
    refine ⟨w + (e.symm (s - ψ w) : A.ker), Prod.ext ?_ ?_⟩
    · have h0 : A (e.symm (s - ψ w) : A.ker) = 0 := (e.symm (s - ψ w)).2
      show A (w + (e.symm (s - ψ w) : A.ker)) = l
      rw [map_add, h0, hw, add_zero]
    · show ψ (w + (e.symm (s - ψ w) : A.ker)) = s
      rw [map_add]
      show ψ w + e (P (e.symm (s - ψ w) : A.ker)) = s
      rw [hP, e.apply_symm_apply, add_sub_cancel]
  exact ⟨ψ, .ofBijective (A.prod ψ) (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj), fun w => rfl⟩

/-- **The line of zeros.**  Near a zero at which the derivative is onto with a line as kernel, the
small zeros of the equation of every nearby parameter are one arc, parametrised continuously by a
functional, and the arc tends to the zero. -/
theorem exists_line_of_zeros {F : Θ → W → L} {D : Θ → W → W →L[ℝ] L} {θ₀ : Θ} {w₀ : W}
    (hd : ∀ᶠ q : Θ × W in 𝓝 (θ₀, w₀), HasFDerivAt (F q.1) (D q.1 q.2) q.2)
    (hD : ContinuousAt (fun q : Θ × W => D q.1 q.2) (θ₀, w₀))
    (hF : ContinuousAt (fun θ => F θ w₀) θ₀) (h₀ : F θ₀ w₀ = 0) (hs : Surjective (D θ₀ w₀))
    (hk : Module.finrank ℝ (D θ₀ w₀).ker = 1) :
    ∃ ψ : W →L[ℝ] ℝ, ∀ ε > (0 : ℝ), ∃ r ∈ Ioc 0 ε, ∃ σ > (0 : ℝ), ∃ ζ : Θ → ℝ → W,
      Tendsto (fun q : Θ × ℝ => ζ q.1 q.2) (𝓝 (θ₀, 0)) (𝓝 w₀) ∧
      ∀ᶠ θ in 𝓝 θ₀, ContinuousOn (ζ θ) (Icc (-σ) σ) ∧
        (∀ s ∈ Icc (-σ) σ,
          ζ θ s ∈ closedBall w₀ r ∧ F θ (ζ θ s) = 0 ∧ ψ (ζ θ s - w₀) = s) ∧
        ∀ z ∈ closedBall w₀ r, ∀ s ∈ Icc (-σ) σ,
          F θ z = 0 → ψ (z - w₀) = s → z = ζ θ s := by
  classical
  obtain ⟨ψ, T, hT⟩ := exists_equiv_prod_of_finrank_ker_eq_one hs hk
  refine ⟨ψ, fun ε hε => ?_⟩
  let R := T.toNonlinearRightInverse
  -- a constant with which the equation is close to its linearisation
  set K : ℝ≥0 := R.nnnorm + 1 with hKdef
  have hK : 0 < (K : ℝ) := by rw [hKdef]; push_cast; positivity
  have hRK : (R.nnnorm : ℝ) ≤ K := by rw [hKdef]; push_cast; linarith
  set c : ℝ≥0 := (2 * K)⁻¹ with hcdef
  have hc : (0 : ℝ) < c := by rw [hcdef]; push_cast; positivity
  have hcK : (K : ℝ) * c = 1 / 2 := by rw [hcdef]; push_cast; field_simp
  have hclose : ∀ᶠ q : Θ × W in 𝓝 (θ₀, w₀),
      HasFDerivAt (F q.1) (D q.1 q.2) q.2 ∧ ‖D q.1 q.2 - D θ₀ w₀‖ ≤ c := by
    refine hd.and ((Metric.tendsto_nhds.1 hD.tendsto c hc).mono fun q hq => ?_)
    exact (dist_eq_norm (D q.1 q.2) (D θ₀ w₀)).symm.le.trans hq.le
  obtain ⟨N, hN, B, hB, hNB⟩ := mem_nhds_prod_iff.1 hclose
  obtain ⟨r₁, hr₁, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hB
  set r := min r₁ ε with hrdef
  have hr : 0 < r := lt_min hr₁ hε
  have hsub : closedBall w₀ r ⊆ B := (closedBall_subset_closedBall (min_le_left _ _)).trans hball
  -- the completed equation
  let G : Θ → W → L × ℝ := fun θ z => (F θ z, ψ (z - w₀))
  have happrox : ∀ θ ∈ N, ApproximatesLinearOn (G θ) (T : W →L[ℝ] L × ℝ) (closedBall w₀ r) c := by
    intro θ hθ x hx y hy
    have h1 := (convex_closedBall w₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := F θ) (f' := D θ) (φ := D θ₀ w₀) (C := c)
      (fun z hz => (hNB (mk_mem_prod hθ (hsub hz))).1.hasFDerivWithinAt)
      (fun z hz => (hNB (mk_mem_prod hθ (hsub hz))).2) hy hx
    refine (le_of_eq ?_).trans h1
    have : G θ x - G θ y - (T : W →L[ℝ] L × ℝ) (x - y) =
        (F θ x - F θ y - D θ₀ w₀ (x - y), (0 : ℝ)) := by
      simp only [ContinuousLinearEquiv.coe_coe, hT, G, Prod.mk_sub_mk, map_sub]
      exact Prod.ext rfl (by abel_nf)
    rw [this, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  -- two points are no further apart than their values
  have hanti : ∀ θ ∈ N, ∀ x ∈ closedBall w₀ r, ∀ y ∈ closedBall w₀ r,
      ‖x - y‖ ≤ 2 * K * ‖G θ x - G θ y‖ := by
    intro θ hθ x hx y hy
    have hA : ‖x - y‖ ≤ K * ‖T (x - y)‖ := by
      have h := R.bound' (T (x - y))
      have he : R (T (x - y)) = x - y := T.symm_apply_apply _
      rw [show R.toFun (T (x - y)) = x - y from he] at h
      exact h.trans (mul_le_mul_of_nonneg_right hRK (norm_nonneg _))
    have hB' : ‖G θ x - G θ y - T (x - y)‖ ≤ c * ‖x - y‖ := happrox θ hθ x hx y hy
    have hC : ‖T (x - y)‖ ≤ ‖G θ x - G θ y‖ + c * ‖x - y‖ := by
      linarith [norm_le_norm_add_norm_sub (G θ x - G θ y) (T (x - y))]
    have := hA.trans (mul_le_mul_of_nonneg_left hC hK.le)
    rw [mul_add, ← mul_assoc, hcK] at this
    linarith [mul_nonneg hK.le (norm_nonneg (G θ x - G θ y))]
  set σ := r / (4 * K) with hσdef
  have hσ : 0 < σ := by positivity
  have hsmall : ∀ᶠ θ in 𝓝 θ₀, θ ∈ N ∧ ‖F θ w₀‖ ≤ σ := by
    refine Filter.Eventually.and hN ?_
    filter_upwards [Metric.tendsto_nhds.1 hF.tendsto σ hσ] with θ hθ
    simpa [h₀, dist_eq_norm] using hθ.le
  have hex : ∀ θ, θ ∈ N → ‖F θ w₀‖ ≤ σ → ∀ s ∈ Icc (-σ) σ,
      ∃ z ∈ closedBall w₀ r, G θ z = (0, s) := by
    intro θ hθ hFθ s hs
    refine (happrox θ hθ).surjOn_closedBall_of_nonlinearRightInverse R hr.le subset_rfl ?_
    rw [mem_closedBall, dist_eq_norm]
    show ‖((0 : L), s) - (F θ w₀, ψ (w₀ - w₀))‖ ≤ _
    have hn : ‖((0 : L), s) - (F θ w₀, ψ (w₀ - w₀))‖ ≤ σ := by
      simp only [sub_self, map_zero, Prod.mk_sub_mk, zero_sub, sub_zero, Prod.norm_mk, norm_neg,
        max_le_iff, Real.norm_eq_abs, abs_le]
      exact ⟨hFθ, hs.1, hs.2⟩
    refine hn.trans ?_
    rcases eq_or_lt_of_le (NNReal.coe_nonneg R.nnnorm) with h | h
    · -- the right inverse is zero: the spaces of values are a point, which is absurd
      exfalso
      have h1 := R.bound' ((0 : L), (1 : ℝ))
      have he : R.toFun ((0 : L), (1 : ℝ)) = T.symm (0, 1) := rfl
      rw [he, ← h, zero_mul, norm_le_zero_iff, T.symm.map_eq_zero_iff, Prod.mk_eq_zero] at h1
      exact one_ne_zero h1.2
    have hinv : (K : ℝ)⁻¹ ≤ (R.nnnorm : ℝ)⁻¹ := inv_anti₀ h hRK
    have hcr : (c : ℝ) = (K : ℝ)⁻¹ / 2 := by rw [hcdef]; push_cast; field_simp
    have : (K : ℝ)⁻¹ * r / 4 ≤ ((R.nnnorm : ℝ)⁻¹ - c) * r := by
      have : (K : ℝ)⁻¹ / 4 ≤ (R.nnnorm : ℝ)⁻¹ - c := by
        rw [hcr]; linarith [inv_pos.2 hK]
      calc (K : ℝ)⁻¹ * r / 4 = (K : ℝ)⁻¹ / 4 * r := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right this hr.le
    exact le_of_eq_of_le (by rw [hσdef]; field_simp) this
  let ζ : Θ → ℝ → W := fun θ s =>
    if h : ∃ z ∈ closedBall w₀ r, G θ z = (0, s) then h.choose else w₀
  have hζ : ∀ θ, θ ∈ N → ‖F θ w₀‖ ≤ σ → ∀ s ∈ Icc (-σ) σ,
      ζ θ s ∈ closedBall w₀ r ∧ G θ (ζ θ s) = (0, s) := fun θ hθ hFθ s hs => by
    simp only [ζ, dif_pos (hex θ hθ hFθ s hs)]
    exact (hex θ hθ hFθ s hs).choose_spec
  refine ⟨r, ⟨hr, min_le_right _ _⟩, σ, hσ, ζ, ?_, ?_⟩
  · -- the arc tends to the zero
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
      (g := fun q : Θ × ℝ => 2 * K * ‖((0 : L), q.2) - (F q.1 w₀, (0 : ℝ))‖) ?_ ?_)
    · rw [nhds_prod_eq]
      filter_upwards [hsmall.prod_mk (Icc_mem_nhds (neg_lt_zero.2 hσ) hσ)] with q hq
      obtain ⟨h1, h2⟩ := hζ q.1 hq.1.1 hq.1.2 q.2 hq.2
      have h := hanti q.1 hq.1.1 _ h1 w₀ (mem_closedBall_self hr.le)
      rw [h2] at h
      simpa [G] using h
    · have hF' : ContinuousAt (fun q : Θ × ℝ => F q.1 w₀) (θ₀, 0) :=
        ContinuousAt.comp (g := fun θ => F θ w₀) (f := Prod.fst) hF continuousAt_fst
      have h : ContinuousAt (fun q : Θ × ℝ => 2 * (K : ℝ) * ‖((0 : L), q.2) - (F q.1 w₀, (0 : ℝ))‖)
          (θ₀, 0) :=
        continuousAt_const.mul ((continuousAt_const.prodMk continuousAt_snd).sub
          (hF'.prodMk continuousAt_const)).norm
      simpa [h₀] using h.tendsto
  · filter_upwards [hsmall] with θ hθ
    refine ⟨?_, fun s hs => ?_, fun z hz s hs h1 h2 => ?_⟩
    · refine (LipschitzOnWith.of_dist_le_mul (K := 2 * K) fun s hs s' hs' => ?_).continuousOn
      obtain ⟨h1, h2⟩ := hζ θ hθ.1 hθ.2 s hs
      obtain ⟨h1', h2'⟩ := hζ θ hθ.1 hθ.2 s' hs'
      have h := hanti θ hθ.1 _ h1 _ h1'
      rw [dist_eq_norm, dist_eq_norm]
      simpa [h2, h2'] using h
    · obtain ⟨h1, h2⟩ := hζ θ hθ.1 hθ.2 s hs
      exact ⟨h1, congrArg Prod.fst h2, congrArg Prod.snd h2⟩
    · obtain ⟨h1', h2'⟩ := hζ θ hθ.1 hθ.2 s hs
      have hz' : G θ z = (0, s) := Prod.ext h1 h2
      have h := hanti θ hθ.1 _ hz _ h1'
      rw [hz', h2', sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
      exact h

end FloerTheory.BorderedNice
