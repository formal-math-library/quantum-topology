/-
Functions on the plane of complex dimension two, cut off and carried to a complex surface by charts.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Functions carried to a complex surface by a chart

A function on the plane of complex dimension two is cut off outside the ball of radius two and
carried to a complex surface by a chart.  The result of a holomorphic function is smooth, and
holomorphic off a thin wall.

## Main definitions

* `FurtherProofs.ContactClass.Stein.spread φ T S`: the function `S` carried by the chart `φ`.

## Main results

* `FurtherProofs.ContactClass.Stein.contMDiff_spread`: it is smooth.
* `FurtherProofs.ContactClass.Stein.eventually_mdifferentiableAt_spread`: it is holomorphic off
  the wall.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace FurtherProofs.ContactClass.Stein

/-- A complex chart is a smooth chart. -/
theorem mem_maximalAtlas_real {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace X] [ChartedSpace E X]
    {φ : OpenPartialHomeomorph X E} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω X) :
    φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X := by
  refine mem_maximalAtlas_iff.2 fun e he => ?_
  have h := mem_maximalAtlas_iff.1 hφ e he
  have key : ∀ e' : OpenPartialHomeomorph E E, e' ∈ contDiffGroupoid ω 𝓘(ℂ, E) →
      e' ∈ contDiffGroupoid ∞ 𝓘(ℝ, E) := fun e' he' => by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he' ⊢
    have h1 : ContDiffOn ℂ ω _ _ := he'.1
    have h2 : ContDiffOn ℂ ω _ _ := he'.2
    exact ⟨(h1.restrict_scalars ℝ).of_le le_top, (h2.restrict_scalars ℝ).of_le le_top⟩
  exact ⟨key _ h.1, key _ h.2⟩

/-- The square of the Euclidean norm. -/
def sqNorm (b : ℂ × ℂ) : ℝ := Complex.normSq b.1 + Complex.normSq b.2

/-- The cut-off, which falls from one to zero where the square of the norm grows from `4` to
`4 + 1 / T`. -/
def cutoff (T : ℝ) (b : ℂ × ℂ) : ℝ := Real.smoothTransition (1 - T * (sqNorm b - 4))

/-- The square of the Euclidean norm is smooth. -/
theorem contDiff_sqNorm : ContDiff ℝ ∞ sqNorm := by
  have h : sqNorm = fun b : ℂ × ℂ => Complex.reCLM b.1 * Complex.reCLM b.1 +
      Complex.imCLM b.1 * Complex.imCLM b.1 + (Complex.reCLM b.2 * Complex.reCLM b.2 +
        Complex.imCLM b.2 * Complex.imCLM b.2) := rfl
  rw [h]
  fun_prop

/-- The cut-off is smooth. -/
theorem contDiff_cutoff (T : ℝ) : ContDiff ℝ ∞ (cutoff T) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_sqNorm.sub contDiff_const)))

/-- The maximum norm is at most the Euclidean norm. -/
theorem sq_norm_le_sqNorm (b : ℂ × ℂ) : ‖b‖ ^ 2 ≤ sqNorm b := by
  rw [sqNorm, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Prod.norm_def]
  rcases max_choice ‖b.1‖ ‖b.2‖ with h | h <;> rw [h] <;>
    nlinarith [sq_nonneg ‖b.1‖, sq_nonneg ‖b.2‖]

/-- The Euclidean norm is at most the maximum norm times the root of two. -/
theorem sqNorm_le (b : ℂ × ℂ) : sqNorm b ≤ 2 * ‖b‖ ^ 2 := by
  rw [sqNorm, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le b) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le b) 2
  linarith

/-- A point of the support of the cut-off has norm less than three. -/
theorem norm_lt_of_sqNorm_le {b : ℂ × ℂ} (hb : sqNorm b ≤ 5) : ‖b‖ < 3 := by
  nlinarith [sq_norm_le_sqNorm b, norm_nonneg b]

variable {T : ℝ} {b : ℂ × ℂ}

/-- The cut-off is one inside. -/
theorem cutoff_of_le (hT : 0 ≤ T) (hb : sqNorm b ≤ 4) : cutoff T b = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

/-- The cut-off is zero outside. -/
theorem cutoff_of_ge (hT : 0 < T) (hb : 4 + 1 / T ≤ sqNorm b) : cutoff T b = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : T * (1 / T) = 1 := mul_one_div_cancel hT.ne'
  nlinarith

variable {V : Type*} [TopologicalSpace V] {φ : OpenPartialHomeomorph V (ℂ × ℂ)}
  {S : ℂ × ℂ → ℂ} {x : V}

open Classical in
/-- A function, cut off and carried to a surface by a chart. -/
def spread (φ : OpenPartialHomeomorph V (ℂ × ℂ)) (T : ℝ) (S : ℂ × ℂ → ℂ) (x : V) : ℂ :=
  if x ∈ φ.source then cutoff T (φ x) * S (φ x) else 0

/-- The value in the domain of the chart. -/
theorem spread_of_mem (hx : x ∈ φ.source) : spread φ T S x = cutoff T (φ x) * S (φ x) :=
  if_pos hx

/-- The value outside the domain of the chart. -/
theorem spread_of_notMem (hx : x ∉ φ.source) : spread φ T S x = 0 :=
  if_neg hx

/-- The result is linear in the function. -/
theorem spread_sum {ι : Type*} (s : Finset ι) (S : ι → ℂ × ℂ → ℂ) :
    spread φ T (fun b => ∑ i ∈ s, S i b) x = ∑ i ∈ s, spread φ T (S i) x := by
  by_cases hx : x ∈ φ.source
  · simp only [spread_of_mem hx, Finset.mul_sum]
  · simp only [spread_of_notMem hx, Finset.sum_const_zero]

/-- The result is linear in the function. -/
theorem spread_const_mul (d : ℂ) : spread φ T (fun b => d * S b) x = d * spread φ T S x := by
  by_cases hx : x ∈ φ.source
  · simp only [spread_of_mem hx]
    ring
  · simp only [spread_of_notMem hx, mul_zero]

/-- Inside, the result is the function. -/
theorem spread_eventuallyEq (hT : 0 ≤ T) (hx : x ∈ φ.source) (h : sqNorm (φ x) < 4) :
    spread φ T S =ᶠ[𝓝 x] S ∘ φ := by
  filter_upwards [φ.open_source.mem_nhds hx, (φ.continuousAt hx).preimage_mem_nhds
    ((isOpen_lt contDiff_sqNorm.continuous continuous_const).mem_nhds h)] with y hy hy'
  rw [spread_of_mem hy, cutoff_of_le hT hy'.le]
  simp

variable [T2Space V]

/-- Outside, the result vanishes. -/
theorem spread_eventuallyEq_zero (hφ : closedBall 0 4 ⊆ φ.target) (hT : 1 ≤ T)
    (h : x ∈ φ.source → 4 + 1 / T < sqNorm (φ x)) : spread φ T S =ᶠ[𝓝 x] 0 := by
  have hT0 : 0 < T := by linarith
  have hsub : {b | sqNorm b ≤ 4 + 1 / T} ⊆ closedBall 0 4 := fun b hb => by
    have h1 : 1 / T ≤ 1 := (div_le_one hT0).2 hT
    have h2 : sqNorm b ≤ 4 + 1 / T := hb
    exact mem_closedBall_zero_iff.2 (by linarith [norm_lt_of_sqNorm_le (b := b) (by linarith)])
  have hK : IsCompact {b | sqNorm b ≤ 4 + 1 / T} := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_le contDiff_sqNorm.continuous continuous_const) hsub
  have hK' : IsClosed (φ.symm '' {b | sqNorm b ≤ 4 + 1 / T}) :=
    (hK.image_of_continuousOn (φ.continuousOn_symm.mono (hsub.trans hφ))).isClosed
  have hx : x ∉ φ.symm '' {b | sqNorm b ≤ 4 + 1 / T} := by
    rintro ⟨b, hb, rfl⟩
    have hb' := hφ (hsub hb)
    have := h (φ.map_target hb')
    rw [φ.right_inv hb'] at this
    exact absurd hb (not_le.2 this)
  filter_upwards [hK'.isOpen_compl.mem_nhds hx] with y hy
  by_cases hy' : y ∈ φ.source
  · rw [spread_of_mem hy', cutoff_of_ge hT0]
    · simp
    · by_contra! hlt
      exact hy ⟨φ y, hlt.le, φ.left_inv hy'⟩
  · exact spread_of_notMem hy'

variable [ChartedSpace (ℂ × ℂ) V]

/-- **The result is smooth.** -/
theorem contMDiff_spread (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V)
    (hφ' : closedBall 0 4 ⊆ φ.target) (hT : 1 ≤ T) (hS : ContDiff ℝ ∞ S) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ (spread φ T S) := fun x => by
  by_cases hx : x ∈ φ.source
  · have h1 : ContDiff ℝ ∞ fun b => (cutoff T b : ℂ) * S b :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_cutoff T)).mul hS
    refine (h1.contMDiff.contMDiffAt.comp x
      ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real hφ)).contMDiffAt
        (φ.open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hx] with y hy using spread_of_mem hy
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (spread_eventuallyEq_zero hφ' hT fun h => absurd h hx)

/-- **The result of a holomorphic function is holomorphic off the wall.** -/
theorem eventually_mdifferentiableAt_spread
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V) (hφ' : closedBall 0 4 ⊆ φ.target)
    (hT : 1 ≤ T) (hS : Differentiable ℂ S)
    (hx : x ∈ φ.source → sqNorm (φ x) < 4 ∨ 4 + 1 / T < sqNorm (φ x)) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (spread φ T S) y := by
  by_cases h : x ∈ φ.source ∧ sqNorm (φ x) < 4
  · filter_upwards [φ.open_source.mem_nhds h.1,
      (spread_eventuallyEq (S := S) (zero_le_one.trans hT) h.1 h.2).eventually_nhds] with y hy he
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ he
    exact hS.differentiableAt.mdifferentiableAt.comp y
      (((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
  · have h0 := spread_eventuallyEq_zero (S := S) hφ' hT fun hs =>
      (hx hs).resolve_left fun hlt => h ⟨hs, hlt⟩
    filter_upwards [h0.eventually_nhds] with y he
    exact mdifferentiableAt_const.congr_of_eventuallyEq he

end FurtherProofs.ContactClass.Stein
