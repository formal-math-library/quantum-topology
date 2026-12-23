/-
Small coordinates on a compact surface, in a scale given by finitely many points.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Tactic

/-!
# Small coordinates on a surface

A compact surface lies in a Euclidean space.  Near finitely many of its points distances are
measured in the scale of the distance from these points.  There logarithms of the charts are
coordinates of a fixed size, and so are the charts near all other points.

## Main definitions

* `FarFloer.Taubes.IsClose j Z r z z'`: the point `z'` is near `z`, in this scale.
* `FarFloer.Taubes.IsSurfaceBox j Z K z κ`: a coordinate of size one near `z`.

## Main results

* `FarFloer.Taubes.exists_isSurfaceBox`: logarithmic coordinates.
-/

open Asymptotics Complex Filter Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]

/-- A compact surface lies in a Euclidean space such that near each point the distances are
comparable with those in the chart. -/
theorem exists_isTheta_chartAt [CompactSpace D] [T2Space D] [IsManifold 𝓘(ℝ, ℂ) ∞ D] :
    ∃ (n : ℕ) (j : D → EuclideanSpace ℝ (Fin n)), IsClosedEmbedding j ∧ ∀ p : D,
      (fun q : ℂ × ℂ => j ((chartAt ℂ p).symm q.1) - j ((chartAt ℂ p).symm q.2)) =Θ[
        𝓝 (chartAt ℂ p p, chartAt ℂ p p)] fun q => q.1 - q.2 := by
  obtain ⟨n, j, hj, hj1, hj2⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := D)
  refine ⟨n, j, hj1, fun p => ?_⟩
  have hp := mem_chart_target ℂ p
  have h1 : ContDiffAt ℝ ∞ (fun y => j ((chartAt ℂ p).symm y)) (chartAt ℂ p p) :=
    (hj.contMDiffAt.comp _ ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).contMDiffAt
      ((chartAt ℂ p).open_target.mem_nhds hp))).contDiffAt
  have h2 := (mdifferentiable_chart (I := 𝓘(ℝ, ℂ)) p).symm
  let L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 n) j ((chartAt ℂ p).symm (chartAt ℂ p p))).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p).symm (chartAt ℂ p p))
  have h3 : HasFDerivAt (fun y => j ((chartAt ℂ p).symm y)) L (chartAt ℂ p p) :=
    ((hj.mdifferentiableAt (by simp)).hasMFDerivAt.comp _
      (h2.mdifferentiableAt hp).hasMFDerivAt).hasFDerivAt
  have h4 : Function.Injective L := (hj2 _).comp (h2.mfderiv_injective hp)
  refine (h1.hasStrictFDerivAt (by simp)).isTheta_sub ?_
  rw [h3.fderiv]
  exact (LinearMap.isClosedEmbedding_of_injective (f := L.toLinearMap)
    (LinearMap.ker_eq_bot.2 h4)).isInducing

variable {n : ℕ} (j : D → EuclideanSpace ℝ (Fin n)) (Z : Finset D)

/-- The distance of `z'` from `z` is less than `r` times the distances of `z` from the points of
the finite set `Z`. -/
def IsClose (r : ℝ) (z z' : D) : Prop :=
  ‖j z' - j z‖ < r * ∏ p ∈ Z, ‖j z - j p‖

/-- The map `κ` is a coordinate of size one near `z`, in the scale given by the distances from the
points of `Z`. -/
structure IsSurfaceBox (K : ℝ) (z : D) (κ : ℂ → D) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ κ (ball 0 1)
  mapsTo : MapsTo κ (ball 0 1) (↑Z)ᶜ
  apply_zero : κ 0 = z
  exists_inverse : ∃ Φ : D → ℂ, Φ z = 0 ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Φ z ∧
    ∀ᶠ y in 𝓝 z, κ (Φ y) = y
  isClose {r : ℝ} {ξ : ℂ} : ‖ξ‖ < 1 → K * ‖ξ‖ < r → IsClose j Z r z (κ ξ)
  exists_eq {r : ℝ} {z' : D} : K * r < 1 → IsClose j Z r z z' → ∃ ξ, ‖ξ‖ < K * r ∧ κ ξ = z'

variable {j Z}

theorem IsSurfaceBox.mono {K K' : ℝ} {z : D} {κ : ℂ → D} (h : IsSurfaceBox j Z K z κ)
    (hK : K ≤ K') : IsSurfaceBox j Z K' z κ where
  contMDiffOn := h.contMDiffOn
  mapsTo := h.mapsTo
  apply_zero := h.apply_zero
  exists_inverse := h.exists_inverse
  isClose hξ hr := h.isClose hξ ((mul_le_mul_of_nonneg_right hK (norm_nonneg _)).trans_lt hr)
  exists_eq {r z'} hr hz' := by
    have h1 : 0 < r := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hz')
      (Finset.prod_nonneg fun p _ => norm_nonneg (j z - j p))
    have h2 := mul_le_mul_of_nonneg_right hK h1.le
    obtain ⟨ξ, hξ, h3⟩ := h.exists_eq (h2.trans_lt hr) hz'
    exact ⟨ξ, hξ.trans_le h2, h3⟩

omit [ChartedSpace ℂ D] in
theorem isOpen_isClose (hj : Continuous j) (r : ℝ) : IsOpen {q : D × D | IsClose j Z r q.1 q.2} :=
  isOpen_lt (by fun_prop) (by fun_prop)

omit [TopologicalSpace D] [ChartedSpace ℂ D] in
theorem prod_norm_pos (hj : Function.Injective j) {z : D} (hz : z ∉ Z) :
    0 < ∏ p ∈ Z, ‖j z - j p‖ :=
  Finset.prod_pos fun _ hp => norm_pos_iff.2 (sub_ne_zero.2 fun h => hz (hj h ▸ hp))

/-- The distances from the points of `Z` near a point of the surface. -/
theorem isTheta_prod_norm (hj : Continuous j) (hj1 : Function.Injective j) {p : D}
    (hp : (fun q : ℂ × ℂ => j ((chartAt ℂ p).symm q.1) - j ((chartAt ℂ p).symm q.2)) =Θ[
      𝓝 (chartAt ℂ p p, chartAt ℂ p p)] fun q => q.1 - q.2) {y : ℂ}
    (hy : p ∈ Z ↔ chartAt ℂ p p = y) :
    (fun z => ∏ p ∈ Z, ‖j z - j p‖) =Θ[𝓝 p] fun z => ‖chartAt ℂ p z - y‖ := by
  classical
  have hφ : ContinuousAt (chartAt ℂ p) p := (chartAt ℂ p).continuousAt (mem_chart_source ℂ p)
  have h1 {Z : Finset D} (hZ : p ∉ Z) :
      (fun z => ∏ p ∈ Z, ‖j z - j p‖) =Θ[𝓝 p] fun _ => (1 : ℝ) := by
    have h2 : Tendsto (fun z => ∏ p ∈ Z, ‖j z - j p‖) (𝓝 p) (𝓝 (∏ p' ∈ Z, ‖j p - j p'‖)) :=
      Continuous.tendsto (by fun_prop) p
    have h3 := (prod_norm_pos hj1 hZ).ne'
    exact ((isEquivalent_const_iff_tendsto h3).2 h2).isTheta.trans
      (isTheta_const_const h3 one_ne_zero)
  by_cases hZ : p ∈ Z
  · have h2 : (fun z => ‖j z - j p‖) =Θ[𝓝 p] fun z => ‖chartAt ℂ p z - chartAt ℂ p p‖ := by
      have h3 := hφ.prodMk (continuousAt_const (y := chartAt ℂ p p))
      have h4 : (fun z => j ((chartAt ℂ p).symm (chartAt ℂ p z)) -
          j ((chartAt ℂ p).symm (chartAt ℂ p p))) =ᶠ[𝓝 p] fun z => j z - j p := by
        filter_upwards [(chartAt ℂ p).eventually_left_inverse (mem_chart_source ℂ p)] with z hz
        rw [hz, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
      exact ⟨((hp.1.comp_tendsto h3).congr' h4 .rfl).norm_norm,
        ((hp.2.comp_tendsto h3).congr' .rfl h4).norm_norm⟩
    have h3 := h2.mul (h1 (Finset.notMem_erase p Z))
    simp only [mul_one] at h3
    rw [← hy.1 hZ]
    exact EventuallyEq.trans_isTheta (Eventually.of_forall fun z =>
      (Finset.mul_prod_erase Z (fun p => ‖j z - j p‖) hZ).symm) h3
  · have h2 : Tendsto (fun z => ‖chartAt ℂ p z - y‖) (𝓝 p) (𝓝 ‖chartAt ℂ p p - y‖) :=
      (hφ.sub_const y).norm
    have h3 : ‖chartAt ℂ p p - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hZ (hy.2 h))
    exact (h1 hZ).trans ((isTheta_const_const one_ne_zero h3).trans
      ((isEquivalent_const_iff_tendsto h3).2 h2).isTheta.symm)

/-- **Boxes near a point**: logarithmic coordinates. -/
theorem exists_isSurfaceBox [T2Space D] [IsManifold 𝓘(ℝ, ℂ) ∞ D] (hj : IsClosedEmbedding j) {p : D}
    (hp : (fun q : ℂ × ℂ => j ((chartAt ℂ p).symm q.1) - j ((chartAt ℂ p).symm q.2)) =Θ[
      𝓝 (chartAt ℂ p p, chartAt ℂ p p)] fun q => q.1 - q.2) :
    ∃ R > 0, ∀ y : ℂ, ‖chartAt ℂ p p - y‖ < R → (p ∈ Z ↔ chartAt ℂ p p = y) →
      ∃ K, ∀ᶠ z in 𝓝 p, z ∉ Z → chartAt ℂ p z ≠ y ∧ IsSurfaceBox j Z K z fun ξ =>
        (chartAt ℂ p).symm (y + (chartAt ℂ p z - y) * exp ξ) := by
  have hj0 := hj.continuous
  have hj1 := hj.injective
  set φ := chartAt ℂ p with hφ
  have hps := mem_chart_source ℂ p
  have hφp : ContinuousAt φ p := φ.continuousAt hps
  obtain ⟨C₁, h1⟩ := hp.1.bound
  obtain ⟨C₂, h2⟩ := hp.2.bound
  have h3 : ∀ᶠ y in 𝓝 (φ p), φ.symm y ∈ Z → φ.symm y = p := by
    have h4 : ∀ᶠ z in 𝓝 p, z ∈ Z → z = p := by
      filter_upwards [(Z.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (fun h => h.2 rfl : p ∈ ((Z : Set D) \ {p})ᶜ)] with z hz hzZ
      by_contra h
      exact hz ⟨hzZ, h⟩
    have h5 := φ.continuousAt_symm (φ.map_source hps)
    rw [ContinuousAt, φ.left_inv hps] at h5
    exact h5.eventually h4
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  obtain ⟨ε', hε', h5⟩ := Metric.eventually_nhds_iff_ball.1
    (h3.and (φ.open_target.eventually_mem (φ.map_source hps)))
  obtain ⟨R, hR, hRε, hRε'⟩ : ∃ R > 0, 5 * R < ε ∧ 5 * R < ε' :=
    ⟨min ε ε' / 6, by positivity, by have := min_le_left ε ε'; linarith [lt_min hε hε'],
      by have := min_le_right ε ε'; linarith [lt_min hε hε']⟩
  refine ⟨R, hR, fun y hy hyZ => ?_⟩
  obtain ⟨h6, h7⟩ := isTheta_prod_norm hj0 hj1 hp hyZ
  obtain ⟨C₃, h6⟩ := h6.bound
  obtain ⟨C₄, h7⟩ := h7.bound
  obtain ⟨C, hC, hC₁, hC₂, hC₃, hC₄⟩ : ∃ C : ℝ, 1 ≤ C ∧ C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C :=
    ⟨max 1 (max (max C₁ C₂) (max C₃ C₄)), by simp, by simp, by simp, by simp, by simp⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  -- points near `p` in the Euclidean space lie in the chart
  obtain ⟨r, hr, h8⟩ : ∃ r > 0, ∀ z, ‖j z - j p‖ < r → z ∈ φ.source ∧ φ z ∈ ball (φ p) (5 * R) := by
    have h9 := (φ.open_source.eventually_mem hps).and (hφp.eventually
      (isOpen_ball.eventually_mem (mem_ball_self (by positivity : 0 < 5 * R))))
    rw [hj.isInducing.nhds_eq_comap, eventually_comap] at h9
    obtain ⟨r, hr, h10⟩ := Metric.eventually_nhds_iff_ball.1 h9
    exact ⟨r, hr, fun z hz => h10 _ (mem_ball_iff_norm.2 hz) z rfl⟩
  have h9 : ∀ᶠ z in 𝓝 p, φ z ∈ ball (φ p) R :=
    hφp.eventually (isOpen_ball.eventually_mem (mem_ball_self hR))
  have h10 : ∀ᶠ z in 𝓝 p, j z ∈ ball (j p) (r / 2) :=
    hj0.continuousAt.eventually (isOpen_ball.eventually_mem (mem_ball_self (half_pos hr)))
  refine ⟨2 * C ^ 2 + 4 * C * R / r, ?_⟩
  filter_upwards [h6, h7, h9, h10, φ.open_source.eventually_mem hps] with z h6 h7 h9 h10 hz hzZ
  have hμ := prod_norm_pos hj1 hzZ
  rw [mem_ball_iff_norm] at h9 h10
  set μ := ∏ p ∈ Z, ‖j z - j p‖
  set x := φ z - y with hx
  rw [norm_norm, Real.norm_of_nonneg hμ.le] at h6 h7
  replace h6 : μ ≤ C * ‖x‖ := h6.trans (by gcongr)
  replace h7 : ‖x‖ ≤ C * μ := h7.trans (by gcongr)
  have hx0 : x ≠ 0 := fun h => hμ.not_ge (h6.trans_eq (by rw [h, norm_zero, mul_zero]))
  have hxR : ‖x‖ < 2 * R := by
    have h11 := norm_add_le (φ z - φ p) (φ p - y)
    rw [sub_add_sub_cancel] at h11
    linarith
  -- the image of the box
  have hxe {ξ : ℂ} (hξ : ‖ξ‖ < 1) : ‖y + x * exp ξ - φ z‖ ≤ 2 * ‖x‖ * ‖ξ‖ := by
    rw [show y + x * exp ξ - φ z = x * (exp ξ - 1) by rw [hx]; ring, norm_mul]
    have h11 := norm_exp_sub_one_le hξ.le
    have h12 := mul_le_mul_of_nonneg_left h11 (norm_nonneg x)
    linarith
  have hb {ξ : ℂ} (hξ : ‖ξ‖ < 1) : ‖y + x * exp ξ - φ p‖ < 5 * R := by
    have h11 := norm_add_le (y + x * exp ξ - φ z) (φ z - φ p)
    rw [sub_add_sub_cancel] at h11
    have h12 := hxe hξ
    have h13 := mul_le_mul_of_nonneg_left hξ.le (by positivity : 0 ≤ 2 * ‖x‖)
    linarith
  have hz0 : y + x * exp 0 = φ z := by rw [exp_zero, hx]; ring
  have hbε {y' : ℂ} (h : ‖y' - φ p‖ < 5 * R) : y' ∈ ball (φ p) ε' :=
    mem_ball_iff_norm.2 (h.trans hRε')
  have hzR : ‖φ z - φ p‖ < 5 * R := h9.trans (by linarith)
  have h4' {y' : ℂ} (h : ‖y' - φ p‖ < 5 * R) : (y', φ z) ∈ ball (φ p, φ p) ε := by
    rw [← ball_prod_same]
    exact ⟨mem_ball_iff_norm.2 (h.trans hRε), mem_ball_iff_norm.2 (hzR.trans hRε)⟩
  have hK : 0 ≤ 4 * C * R / r := by positivity
  refine ⟨sub_ne_zero.1 hx0, ?_, fun ξ hξ hZ => ?_, ?_, ?_, fun {s ξ} hξ hs => ?_,
    fun {s z'} hs hz' => ?_⟩
  · refine (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := p)).comp (ContDiff.contMDiff
      (contDiff_const.add (contDiff_const.mul Complex.contDiff_exp))).contMDiffOn fun ξ hξ => ?_
    exact (h5 _ (hbε (hb (mem_ball_zero_iff.1 hξ)))).2
  · have h11 := h5 _ (hbε (hb (mem_ball_zero_iff.1 hξ)))
    have h12 := h11.1 hZ
    have h13 := φ.right_inv h11.2
    rw [h12, hyZ.1 (h12 ▸ hZ)] at h13
    exact mul_ne_zero hx0 (exp_ne_zero ξ) (left_eq_add.1 h13)
  · simp only [hz0, φ.left_inv hz]
  · refine ⟨fun z' => log ((φ z' - y) / x), by simp [hx0, ← hx], ?_, ?_⟩
    · have h11 : ContDiffAt ℝ ∞ (fun y' => log ((y' - y) / x)) (φ z) := by
        refine ((contDiffAt_log ?_).restrict_scalars ℝ).comp _ (by fun_prop)
        simp [← hx, hx0]
      exact h11.contMDiffAt.comp z ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (x := p)).contMDiffAt
        (φ.open_source.mem_nhds hz))
    · filter_upwards [φ.open_source.mem_nhds hz, (φ.continuousAt hz).eventually_ne
        (sub_ne_zero.1 hx0)] with z' hz' hz'y
      rw [exp_log (div_ne_zero (sub_ne_zero.2 hz'y) hx0), mul_div_cancel₀ _ hx0, add_sub_cancel,
        φ.left_inv hz']
  · have h11 := (h4 _ (h4' (hb hξ))).1
    simp only [φ.left_inv hz] at h11
    have h12 := hxe hξ
    change _ < s * μ
    have h13 : 2 * C ^ 2 * ‖ξ‖ < s := lt_of_le_of_lt (by
      have := mul_nonneg hK (norm_nonneg ξ)
      linarith) hs
    calc _ ≤ C₁ * ‖y + x * exp ξ - φ z‖ := h11
      _ ≤ C * (2 * (C * μ) * ‖ξ‖) := by gcongr; exact h12.trans (by gcongr)
      _ = 2 * C ^ 2 * ‖ξ‖ * μ := by ring
      _ < s * μ := by gcongr
  · change _ < s * μ at hz'
    have hs0 : 0 < s := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hz') hμ.le
    have h11 : ‖j z' - j p‖ < r := by
      have h12 := norm_add_le (j z' - j z) (j z - j p)
      rw [sub_add_sub_cancel] at h12
      have h13 : s * μ ≤ s * (C * (2 * R)) := by gcongr; exact h6.trans (by gcongr)
      have h14 : s * (C * (2 * R)) = (4 * C * R / r * s) * (r / 2) := by field_simp; ring
      have h15 : 4 * C * R / r * s ≤ 1 := by
        have : 0 ≤ 2 * C ^ 2 * s := by positivity
        linarith
      have h16 := mul_le_mul_of_nonneg_right h15 (half_pos hr).le
      linarith
    obtain ⟨hz's, hz'b⟩ := h8 z' h11
    have h12 := (h4 _ (h4' (mem_ball_iff_norm.1 hz'b))).2
    simp only [φ.left_inv hz, φ.left_inv hz's] at h12
    set t := (φ z' - φ z) / x with ht
    have h13 : ‖t‖ < C ^ 2 * s := by
      rw [ht, norm_div, div_lt_iff₀ (norm_pos_iff.2 hx0)]
      calc ‖φ z' - φ z‖ ≤ C * ‖j z' - j z‖ := h12.trans (by gcongr)
        _ < C * (s * μ) := by gcongr
        _ ≤ C * (s * (C * ‖x‖)) := by gcongr
        _ = C ^ 2 * s * ‖x‖ := by ring
    have h14 : 0 ≤ 4 * C * R / r * s := by positivity
    have h15 : ‖t‖ ≤ 1 / 2 := by linarith
    have h16 : 1 + t ≠ 0 := fun h => by
      rw [← neg_eq_iff_add_eq_zero.2 h, norm_neg, norm_one] at h15
      norm_num at h15
    refine ⟨log (1 + t), ?_, ?_⟩
    · have h17 := norm_log_one_add_half_le_self h15
      linarith [norm_nonneg t]
    · rw [exp_log h16, mul_add, mul_one, ht, mul_div_cancel₀ _ hx0, hx]
      simp [φ.left_inv hz's]

end FarFloer.Taubes
