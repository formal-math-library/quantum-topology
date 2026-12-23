/-
The holomorphic differentials of a hyperelliptic curve.
-/
import Canon.Analysis.Complex.TopologicalRecursion.LogCurve
import Canon.Lemmas.Links2.Hyperelliptic.Derivative
import Canon.Published2.Hyperelliptic.Differential

/-!
# Holomorphic differentials on hyperelliptic surfaces

On an affine piece of a surface one of the coordinates is a local coordinate at each point.  The
differential `A(x) dx / y` is holomorphic on an affine piece.  On a surface with a model of
genus `g` it is holomorphic everywhere if the degree of `A` is less than `g`.
-/

open Polynomial Set Filter Topology Manifold TopologicalRecursion

open scoped ContDiff

namespace Published2.Hyperelliptic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}

/-- The coefficient of the differential `k df` in a chart. -/
theorem chartCoeff_eq {η f : S → ℂ} {k : ℂ} {z : S} {t : ℂ} (ht : t ∈ (chartAt ℂ z).target)
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f ((chartAt ℂ z).symm t))
    (h : η ((chartAt ℂ z).symm t) =
      k * deriv (f ∘ (extChartAt 𝓘(ℂ) ((chartAt ℂ z).symm t)).symm)
        (extChartAt 𝓘(ℂ) ((chartAt ℂ z).symm t) ((chartAt ℂ z).symm t))) :
    chartCoeff η z t = k * deriv (f ∘ (chartAt ℂ z).symm) t := by
  have : IsManifold 𝓘(ℂ) 1 S := .of_le (n := ω) (by simp)
  obtain ⟨q, hq⟩ : ∃ q, q = (chartAt ℂ z).symm t := ⟨_, rfl⟩
  have h₀ : chartCoeff η z t = η q * deriv (chartAt ℂ q ∘ (chartAt ℂ z).symm) t := by
    rw [hq]
    rfl
  rw [← hq] at hf h
  have h₁ : DifferentiableAt ℂ (f ∘ (chartAt ℂ q).symm) ((chartAt ℂ q ∘ (chartAt ℂ z).symm) t) := by
    rw [Function.comp_apply, ← hq]
    refine differentiableAt_comp_symm ((chartAt ℂ q).map_source (mem_chart_source ℂ q)) ?_
    rwa [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]
  have h₂ : DifferentiableAt ℂ (chartAt ℂ q ∘ (chartAt ℂ z).symm) t :=
    mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp t
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ q) (hq ▸ mem_chart_source ℂ q))
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ z) ht))
  have h₃ : (f ∘ (chartAt ℂ q).symm) ∘ (chartAt ℂ q ∘ (chartAt ℂ z).symm) =ᶠ[𝓝 t]
      f ∘ (chartAt ℂ z).symm := by
    have h₄ := ((chartAt ℂ z).continuousAt_symm ht).eventually_mem
      ((chartAt ℂ q).open_source.mem_nhds (hq ▸ mem_chart_source ℂ q))
    filter_upwards [h₄] with s hs
    exact congrArg f ((chartAt ℂ q).left_inv hs)
  rw [h₀, h, mul_assoc, ← h₃.deriv_eq, deriv_comp t h₁ h₂, Function.comp_apply, ← hq]
  rfl

variable {p : ℂ[X]} {U : Set S} {x y : S → ℂ}

namespace IsAffinePiece

/-- The coefficient of `A(x) dx / y` in a chart, where `y ≠ 0`. -/
theorem chartCoeff_pieceCoeff (h : IsAffinePiece (curvePolynomial p) U x y) (A : ℂ[X]) {z : S}
    {t : ℂ} (ht : t ∈ (chartAt ℂ z).target) (hU : (chartAt ℂ z).symm t ∈ U)
    (hy : y ((chartAt ℂ z).symm t) ≠ 0) : chartCoeff (pieceCoeff p A x y) z t =
      A.eval (x ((chartAt ℂ z).symm t)) / y ((chartAt ℂ z).symm t) *
        deriv (x ∘ (chartAt ℂ z).symm) t :=
  chartCoeff_eq ht ((h.mdifferentiableOn_x _ hU).mdifferentiableAt (h.isOpen.mem_nhds hU))
    (if_neg hy)

/-- The coefficient of `A(x) dx / y = 2 A(x) dy / p'(x)` in a chart, where `p'(x) ≠ 0`. -/
theorem chartCoeff_pieceCoeff' (h : IsAffinePiece (curvePolynomial p) U x y) (A : ℂ[X]) {z : S}
    {t : ℂ} (ht : t ∈ (chartAt ℂ z).target) (hU : (chartAt ℂ z).symm t ∈ U)
    (hp : p.derivative.eval (x ((chartAt ℂ z).symm t)) ≠ 0) :
    chartCoeff (pieceCoeff p A x y) z t =
      2 * A.eval (x ((chartAt ℂ z).symm t)) / p.derivative.eval (x ((chartAt ℂ z).symm t)) *
        deriv (y ∘ (chartAt ℂ z).symm) t := by
  by_cases hy : y ((chartAt ℂ z).symm t) = 0
  · exact chartCoeff_eq ht ((h.mdifferentiableOn_y _ hU).mdifferentiableAt (h.isOpen.mem_nhds hU))
      (if_pos hy)
  · rw [h.chartCoeff_pieceCoeff A ht hU hy]
    have h₁ := h.two_mul_deriv ht hU
    field_simp
    linear_combination (-A.eval (x ((chartAt ℂ z).symm t))) * h₁

/-- The differential `A(x) dx / y` is holomorphic on the affine piece. -/
theorem analyticAt_chartCoeff (h : IsAffinePiece (curvePolynomial p) U x y) (A : ℂ[X]) {z : S}
    (hz : z ∈ U) : AnalyticAt ℂ (chartCoeff (pieceCoeff p A x y) z) (extChartAt 𝓘(ℂ) z z) := by
  change AnalyticAt ℂ _ (chartAt ℂ z z)
  have hz₀ := mem_chart_source ℂ z
  have ht₀ := (chartAt ℂ z).map_source hz₀
  have hW : ∀ᶠ t in 𝓝 (chartAt ℂ z z), t ∈ (chartAt ℂ z).target ∧ (chartAt ℂ z).symm t ∈ U :=
    ((chartAt ℂ z).open_target.eventually_mem ht₀).and
      (((chartAt ℂ z).continuousAt_symm ht₀).eventually_mem
        (h.isOpen.mem_nhds (by rwa [(chartAt ℂ z).left_inv hz₀])))
  have ha {f : S → ℂ} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
      AnalyticAt ℂ (f ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) :=
    DifferentiableOn.analyticAt (fun t ht => (differentiableAt_comp_symm ht.1
      ((hf _ ht.2).mdifferentiableAt (h.isOpen.mem_nhds ht.2))).differentiableWithinAt) hW
  have hx := ha h.mdifferentiableOn_x
  have hy := ha h.mdifferentiableOn_y
  have he (q : ℂ[X]) : AnalyticAt ℂ (fun t => q.eval (x ((chartAt ℂ z).symm t))) (chartAt ℂ z z) :=
    (AnalyticOnNhd.eval_polynomial q _ (mem_univ _)).comp hx
  by_cases h₀ : y z = 0
  · have h₁ : p.derivative.eval (x z) ≠ 0 := by
      have h₂ := h.mem z hz
      rw [affineCurve, mem_ofPred_eq, h₀, zero_pow two_ne_zero] at h₂
      exact (separable_iff.1 h.separable (x z)).resolve_left (not_not_intro h₂.symm)
    have h₃ : p.derivative.eval (x ((chartAt ℂ z).symm (chartAt ℂ z z))) ≠ 0 := by
      rwa [(chartAt ℂ z).left_inv hz₀]
    refine ((((analyticAt_const (v := (2 : ℂ))).mul (he A)).div (he p.derivative) h₃).mul
      hy.deriv).congr ?_
    filter_upwards [hW, (he p.derivative).continuousAt.eventually_ne h₃] with t ht ht'
    exact (h.chartCoeff_pieceCoeff' A ht.1 ht.2 ht').symm
  · have h₃ : (y ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ≠ 0 := by
      rwa [Function.comp_apply, (chartAt ℂ z).left_inv hz₀]
    refine (((he A).div hy h₃).mul hx.deriv).congr ?_
    filter_upwards [hW, hy.continuousAt.eventually_ne h₃] with t ht ht'
    exact (h.chartCoeff_pieceCoeff A ht.1 ht.2 ht').symm

/-- The differential `A(x) dx / y` times `y` is `A(x) dx`, and times `p'(x)` it is `2 A(x) dy`. -/
theorem pieceCoeff_mul (h : IsAffinePiece (curvePolynomial p) U x y) (A : ℂ[X]) {z : S}
    (hz : z ∈ U) : pieceCoeff p A x y z * y z =
        A.eval (x z) * deriv (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) ∧
      pieceCoeff p A x y z * p.derivative.eval (x z) =
        2 * A.eval (x z) * deriv (y ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) := by
  have hz₀ := mem_chart_source ℂ z
  have h₁ := h.two_mul_deriv ((chartAt ℂ z).map_source hz₀)
    (by rwa [(chartAt ℂ z).left_inv hz₀])
  rw [(chartAt ℂ z).left_inv hz₀] at h₁
  have h₂ : p.eval (x z) = y z ^ 2 := (h.mem z hz).symm
  rw [pieceCoeff]
  change (if _ then _ * deriv (y ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)
    else _ * deriv (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)) * _ = _ ∧ (if _ then _ *
      deriv (y ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)
    else _ * deriv (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z)) * _ = _
  split_ifs with h₀
  · have h₃ : p.derivative.eval (x z) ≠ 0 :=
      (separable_iff.1 h.separable (x z)).resolve_left (by simp [h₂, h₀])
    have h₄ : deriv (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) = 0 := by
      rw [h₀, mul_zero, zero_mul] at h₁
      exact (mul_eq_zero.1 h₁.symm).resolve_left h₃
    rw [h₄, h₀]
    exact ⟨by simp, by field_simp⟩
  · refine ⟨by field_simp, ?_⟩
    field_simp
    linear_combination (-A.eval (x z)) * h₁

end IsAffinePiece

variable {E : Equation g} {V : Set S} {u v : S → ℂ}

/-- In the coordinates `u = 1 / x` and `v = y / x ^ (g + 1)` the differential `A(x) dx / y`, for a
polynomial `A` of degree less than `g`, is `-B(u) du / v` with `B(u) = u ^ (g - 1) A(1 / u)`. -/
theorem IsModel.pieceCoeff_eq (h : IsModel E U V x y u v) {A : ℂ[X]} (hA : A.degree < g)
    {z : S} (hU : z ∈ U) (hV : z ∈ V) : pieceCoeff E.1 A x y z =
      -pieceCoeff E.atInfinity.1 (A.reflect (g - 1)) u v z := by
  rcases eq_or_ne A 0 with rfl | h₀
  · simp [pieceCoeff]
  replace hA := (natDegree_lt_iff_degree_lt h₀).2 hA
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
  have hz := mem_chart_source ℂ z
  have ht := (chartAt ℂ z).map_source hz
  have hzt := (chartAt ℂ z).left_inv hz
  obtain ⟨hu, hv⟩ := h.eq_change z ⟨hU, hV⟩
  have hx₀ : x z ≠ 0 := (h.mem_iff z hU).1 hV
  have ha {f : S → ℂ} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U) :
      DifferentiableAt ℂ (f ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) :=
    differentiableAt_comp_symm ht (by
      rw [hzt]
      exact (hf z hU).mdifferentiableAt (h.affine.isOpen.mem_nhds hU))
  have hx := ha h.affine.mdifferentiableOn_x
  have hy := ha h.affine.mdifferentiableOn_y
  have he : ∀ᶠ t in 𝓝 (chartAt ℂ z z), (chartAt ℂ z).symm t ∈ U ∩ V :=
    ((chartAt ℂ z).continuousAt_symm ht).eventually_mem
      ((h.affine.isOpen.inter h.infinity.isOpen).mem_nhds (by rw [hzt]; exact ⟨hU, hV⟩))
  have hu' := h.hasDerivAt_u hU hV
  have hA' : (A.reflect n).eval (u z) = (x z)⁻¹ ^ n * A.eval (x z) := by
    rw [hu, eval_reflect (by omega) (inv_ne_zero hx₀), inv_inv]
  rw [add_tsub_cancel_right]
  by_cases hy₀ : y z = 0
  · have hv₀ : v z = 0 := by rw [hv, hy₀, zero_mul]
    have hp₀ : E.1.eval (x z) = 0 := by
      rw [← show y z ^ 2 = E.1.eval (x z) from h.affine.mem z hU, hy₀, zero_pow two_ne_zero]
    have hp₁ : E.1.derivative.eval (x z) ≠ 0 :=
      (separable_iff.1 E.2.1 (x z)).resolve_left (not_not_intro hp₀)
    have hv' : deriv (v ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) =
        deriv (y ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) * (x z)⁻¹ ^ (n + 1 + 1) := by
      have h₁ := hy.hasDerivAt.mul (hu'.pow (n + 1 + 1))
      rw [Function.comp_apply, hzt, hy₀, zero_mul, add_zero, Pi.pow_apply, Function.comp_apply,
        hzt, hu] at h₁
      refine (h₁.congr_of_eventuallyEq ?_).deriv
      filter_upwards [he] with t ht using (h.eq_change _ ht).2
    have hq : E.atInfinity.1.derivative.eval (u z) =
        -((x z)⁻¹ ^ (2 * (n + 1)) * E.1.derivative.eval (x z)) := by
      change (E.1.reflect (2 * (n + 1) + 1 + 1)).derivative.eval (u z) = _
      have hw := inv_ne_zero hx₀
      rw [hu, eval_derivative_reflect E.natDegree_le hw, inv_inv, hp₀, mul_zero, zero_add,
        pow_succ, pow_succ]
      generalize (x z)⁻¹ = w at hw
      field_simp
    rw [pieceCoeff, if_pos hy₀, pieceCoeff, if_pos hv₀, hA', hq]
    change _ * deriv (y ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) =
      -(_ * deriv (v ∘ (chartAt ℂ z).symm) (chartAt ℂ z z))
    rw [hv']
    field_simp
    ring
  · have hv₀ : v z ≠ 0 := by
      rw [hv, hu]
      exact mul_ne_zero hy₀ (pow_ne_zero _ (inv_ne_zero hx₀))
    rw [pieceCoeff, if_neg hy₀, pieceCoeff, if_neg hv₀, hA', hv, hu]
    change _ * deriv (x ∘ (chartAt ℂ z).symm) (chartAt ℂ z z) =
      -(_ * deriv (u ∘ (chartAt ℂ z).symm) (chartAt ℂ z z))
    rw [hu'.deriv, show (x z)⁻¹ ^ (n + 1 + 1) = (x z)⁻¹ ^ n * (x z)⁻¹ ^ 2 from pow_add _ n 2]
    field_simp

/-- On the second affine piece the differential `A(x) dx / y` is `-B(u) du / v`. -/
theorem IsModel.differential_of_mem (h : IsModel E U V x y u v) (A : degreeLT ℂ g) {z : S}
    (hz : z ∈ V) : differential h A z =
      -pieceCoeff E.atInfinity.1 (A.1.reflect (g - 1)) u v z := by
  rw [differential]
  split_ifs with hz'
  exacts [h.pieceCoeff_eq (mem_degreeLT.1 A.2) hz' hz, rfl]

/-- The differential `A(x) dx / y` is holomorphic on the whole hyperelliptic surface. -/
theorem IsModel.isHolomorphicForm_differential (h : IsModel E U V x y u v) (A : degreeLT ℂ g) :
    IsHolomorphicForm (differential h A) := fun z => by
  have hc {N : Set S} (hN : IsOpen N) (hz : z ∈ N) :
      ∀ᶠ t in 𝓝 (extChartAt 𝓘(ℂ) z z), (extChartAt 𝓘(ℂ) z).symm t ∈ N :=
    (continuousAt_extChartAt_symm z).eventually_mem (hN.mem_nhds (by simpa using hz))
  by_cases hz : z ∈ U
  · refine (h.affine.analyticAt_chartCoeff A hz).congr ?_
    filter_upwards [hc h.affine.isOpen hz] with t ht
    rw [chartCoeff, chartCoeff, differential, if_pos ht]
  · have hz' : z ∈ V := (h.union_eq.ge (mem_univ z)).resolve_left hz
    refine (h.infinity.analyticAt_chartCoeff (A.1.reflect (g - 1)) hz').neg.congr ?_
    filter_upwards [hc h.infinity.isOpen hz'] with t ht
    rw [Pi.neg_apply, chartCoeff, chartCoeff, h.differential_of_mem A ht, neg_mul]

end Published2.Hyperelliptic
