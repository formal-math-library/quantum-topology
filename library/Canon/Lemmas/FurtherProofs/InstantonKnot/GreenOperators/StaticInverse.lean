/-
Inverses of static operators over the line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TimeDerivative
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The Green operators of static operators

Let `G` be the inverse of a self-adjoint operator `A` on a Hilbert space. Over the line the operator
`d/dt + A` has the inverse `(1 + G d/dt)⁻¹ G`. This formula makes sense for all self-adjoint bounded
operators `G`, and its value depends continuously on `G`: so it does not matter whether the domain
of `A` is fixed.

## Main definitions

* `FurtherProofs.InstantonKnot.staticInverse G`: the operator `(1 + G d/dt)⁻¹`.
* `FurtherProofs.InstantonKnot.timeGreen G`: the operator `(1 + G d/dt)⁻¹ G`.

## Main results

* `FurtherProofs.InstantonKnot.IsTimeDeriv.timeGreen_eq`: the solutions of the equation.
* `FurtherProofs.InstantonKnot.norm_timeGreen_sub_le`: the dependence on `G`.
* `FurtherProofs.InstantonKnot.isGreen_timeGreen`: the operators are Green operators if `G` is
  compact.
-/

open scoped ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {x x' y : SquarePaths H}
  {G G' : H →L[ℝ] H}

/-- The map `x ↦ x + G x'`. -/
def staticMap (G : H →L[ℝ] H) : timeGraph H →ₗ[ℝ] SquarePaths H :=
  (LinearMap.fst ℝ _ _ + (G.compLpL 2 volume).toLinearMap ∘ₗ LinearMap.snd ℝ _ _) ∘ₗ
    (timeGraph H).subtype

/-- The value of the map. -/
theorem staticMap_apply (G : H →L[ℝ] H) (p : timeGraph H) :
    staticMap G p = p.1.1 + G.compLpL 2 volume p.1.2 := rfl

/-- The estimate. -/
theorem norm_le_norm_staticMap (hG : G.toLinearMap.IsSymmetric) (p : timeGraph H) :
    ‖p.1.1‖ ≤ ‖staticMap G p‖ := by
  have h1 := IsTimeDeriv.inner_add p.2 (IsTimeDeriv.compLpL G p.2)
  rw [real_inner_comm, inner_compLpL hG] at h1
  have h2 : ⟪p.1.1, G.compLpL 2 volume p.1.2⟫ = 0 := by
    rw [← inner_compLpL hG, real_inner_comm]
    linarith
  rw [staticMap_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_add_sq_real, h2]
  nlinarith [sq_nonneg ‖G.compLpL 2 volume p.1.2‖]

/-- The map has dense range. -/
theorem denseRange_staticMap [CompleteSpace H] (hG : G.toLinearMap.IsSymmetric) :
    DenseRange (staticMap G) := by
  have h0 : (LinearMap.range (staticMap G)).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro y hy
    have hc := continuous_cutPath_one y
    have hc' : Continuous fun s => cutPath 1 (-s) y := hc.comp continuous_neg
    have hz (h : ℝ) : ∫ s in (0 : ℝ)..h, cutPath 1 (-s) y = 0 := by
      set z := ∫ s in (0 : ℝ)..h, cutPath 1 (-s) y with hz
      have h1 : ⟪∫ s in (0 : ℝ)..h, cutPath 1 s z, y⟫ +
          ⟪cutPath 1 h z - z, G.compLpL 2 volume y⟫ = 0 := by
        rw [← inner_compLpL hG, ← inner_add_left]
        exact hy _ ⟨⟨(_, _), isTimeDeriv_integral z h⟩, rfl⟩
      have h2 : ⟪∫ s in (0 : ℝ)..h, cutPath 1 s z, y⟫ = ⟪z, z⟫ := by
        nth_rw 3 [hz]
        rw [real_inner_comm, ← innerSL_apply_apply ℝ, ← innerSL_apply_apply ℝ z,
          ← ContinuousLinearMap.intervalIntegral_comp_comm _
            ((continuous_cutPath_one z).intervalIntegrable _ _),
          ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc'.intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [innerSL_apply_apply]
        rw [real_inner_comm, ← inner_cutPath_one s z, cutPath_one_add, add_neg_cancel, cutPath_one]
      have h3 (a : ℝ) : ⟪cutPath 1 a z, G.compLpL 2 volume y⟫ =
          ∫ s in (0 : ℝ)..h, ⟪cutPath 1 (a - s) y, G.compLpL 2 volume y⟫ := by
        rw [hz, ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hc'.intervalIntegrable _ _),
          real_inner_comm, ← innerSL_apply_apply ℝ,
          ← ContinuousLinearMap.intervalIntegral_comp_comm _
            ((show Continuous fun s => cutPath 1 a (cutPath 1 (-s) y) from
              (cutPath 1 a).continuous.comp hc').intervalIntegrable _ _)]
        refine intervalIntegral.integral_congr fun s _ => ?_
        simp only [innerSL_apply_apply]
        rw [real_inner_comm, cutPath_one_add, sub_eq_add_neg]
      have h4 (s : ℝ) : ⟪cutPath 1 (-s) y, G.compLpL 2 volume y⟫ =
          ⟪cutPath 1 s y, G.compLpL 2 volume y⟫ := by
        rw [← inner_cutPath_one s, cutPath_one_add, add_neg_cancel, cutPath_one,
          ← compLpL_cutPath, ← inner_compLpL hG, real_inner_comm]
      have h5 := h3 0
      simp only [cutPath_one, zero_sub, h4] at h5
      rw [h2, inner_sub_left, h3 h, h5, intervalIntegral.integral_comp_sub_left
        (fun s => ⟪cutPath 1 s y, G.compLpL 2 volume y⟫), sub_self, sub_zero, sub_self,
        add_zero] at h1
      exact inner_self_eq_zero.1 h1
    have h1 : HasDerivAt (fun h => ∫ s in (0 : ℝ)..h, cutPath 1 (-s) y) (cutPath 1 (-0) y) 0 :=
      (hc'.integral_hasStrictDerivAt 0 0).hasDerivAt
    rw [neg_zero, cutPath_one] at h1
    simp only [hz] at h1
    exact h1.unique (hasDerivAt_const 0 0)
  intro x
  have h1 : x ∈ (LinearMap.range (staticMap G)).topologicalClosure := h0 ▸ Submodule.mem_top
  exact h1

/-- The operator `(1 + G d/dt)⁻¹`. -/
def staticInverse [CompleteSpace H] (G : H →L[ℝ] H) : SquarePaths H →L[ℝ] SquarePaths H :=
  (LinearMap.fst ℝ _ _ ∘ₗ (timeGraph H).subtype).extendOfNorm (staticMap G)

/-- **The Green operator** of a static operator with the inverse `G`. -/
def timeGreen [CompleteSpace H] (G : H →L[ℝ] H) : SquarePaths H →L[ℝ] SquarePaths H :=
  staticInverse G ∘L G.compLpL 2 volume

section Static

variable [CompleteSpace H] (hG : G.toLinearMap.IsSymmetric)

include hG

/-- The inverse on given paths. -/
theorem IsTimeDeriv.staticInverse_eq (h : IsTimeDeriv x x') :
    staticInverse G (x + G.compLpL 2 volume x') = x :=
  LinearMap.extendOfNorm_eq (denseRange_staticMap hG)
    ⟨1, fun p => (norm_le_norm_staticMap hG p).trans_eq (one_mul _).symm⟩ ⟨(x, x'), h⟩

/-- The inverse is a contraction. -/
theorem norm_staticInverse_apply_le (y : SquarePaths H) : ‖staticInverse G y‖ ≤ ‖y‖ :=
  (LinearMap.norm_extendOfNorm_apply_le (denseRange_staticMap hG) 1
    (fun p => (norm_le_norm_staticMap hG p).trans_eq (one_mul _).symm) y).trans_eq (one_mul _)

/-- **The equation.** -/
theorem IsTimeDeriv.timeGreen_eq (h : IsTimeDeriv x x') (hy : G.compLpL 2 volume y = x) :
    timeGreen G (x' + y) = x := by
  have h1 := h.staticInverse_eq hG
  rw [timeGreen, ContinuousLinearMap.comp_apply, map_add, hy, add_comm]
  exact h1

/-- Paths are given on a dense set. -/
theorem induction_staticMap {P : SquarePaths H → Prop} (hP : IsClosed {y | P y})
    (h : ∀ x x', IsTimeDeriv x x' → P (x + G.compLpL 2 volume x')) (y : SquarePaths H) : P y :=
  (denseRange_staticMap hG).induction_on y hP fun p => h _ _ p.2

/-- The two factors of a Green operator commute. -/
theorem timeGreen_apply (y : SquarePaths H) :
    timeGreen G y = G.compLpL 2 volume (staticInverse G y) := by
  refine induction_staticMap hG (P := fun y => timeGreen G y = G.compLpL 2 volume
    (staticInverse G y)) (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' h => ?_) y
  rw [h.staticInverse_eq hG, timeGreen, ContinuousLinearMap.comp_apply, map_add]
  exact (h.compLpL G).staticInverse_eq hG

theorem norm_timeGreen_apply_le (y : SquarePaths H) : ‖timeGreen G y‖ ≤ ‖G‖ * ‖y‖ := by
  rw [timeGreen_apply hG]
  exact ((G.compLpL 2 volume).le_opNorm _).trans (mul_le_mul G.norm_compLpL_le
    (norm_staticInverse_apply_le hG y) (norm_nonneg _) (norm_nonneg _))

/-- **The Green operators depend continuously on the static operators.** -/
theorem timeGreen_sub_apply (hG' : G'.toLinearMap.IsSymmetric) (y : SquarePaths H) :
    timeGreen G y - timeGreen G' y =
      staticInverse G ((G - G').compLpL 2 volume (staticInverse G' y)) := by
  refine induction_staticMap hG' (P := fun y => timeGreen G y - timeGreen G' y =
      staticInverse G ((G - G').compLpL 2 volume (staticInverse G' y)))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' h => ?_) y
  have h1 := (h.compLpL G').staticInverse_eq hG
  rw [timeGreen_apply hG', h.staticInverse_eq hG', sub_compLpL, map_sub, timeGreen,
    ContinuousLinearMap.comp_apply, map_add, map_add]
  rw [map_add] at h1
  rw [sub_eq_sub_iff_add_eq_add, add_assoc, add_comm (staticInverse G _) (staticInverse G _), h1]

/-- The bound of the difference of two Green operators. -/
theorem norm_timeGreen_sub_le (hG' : G'.toLinearMap.IsSymmetric) :
    ‖timeGreen G - timeGreen G'‖ ≤ ‖G - G'‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => by
    rw [sub_apply, timeGreen_sub_apply hG hG']
    refine (norm_staticInverse_apply_le hG _).trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
    exact mul_le_mul (ContinuousLinearMap.norm_compLpL_le _) (norm_staticInverse_apply_le hG' y)
      (norm_nonneg _) (norm_nonneg _)

open PropertyP in
/-- A Green operator is a limit of operators of finite rank on bounded intervals. -/
private theorem cutPath_comp_timeGreen_mem (hGc : IsCompactOperator G) {θ : ℝ →ᵇ ℝ}
    (hθ : HasCompactSupport θ) :
    cutPath θ 0 ∘L timeGreen G ∈ approximable (SquarePaths H) (SquarePaths H) := by
  have h1 (z : H) : cutPath θ 0 ∘L ((innerSL ℝ (G z)).compLpL 2 volume ∘L staticInverse G) ∈
      approximable (SquarePaths H) (SquarePaths ℝ) := by
    refine mem_approximable_of_isTimeDeriv (T' := (innerSL ℝ z).compLpL 2 volume ∘L
      (.id ℝ _ - staticInverse G)) (fun y => ?_) hθ
    refine induction_staticMap hG (P := fun y => IsTimeDeriv
      ((innerSL ℝ (G z)).compLpL 2 volume (staticInverse G y))
      ((innerSL ℝ z).compLpL 2 volume (y - staticInverse G y)))
      (isClosed_timeGraph.preimage (f := fun y => ((innerSL ℝ (G z)).compLpL 2 volume
        (staticInverse G y), (innerSL ℝ z).compLpL 2 volume (y - staticInverse G y)))
          (by fun_prop)) (fun x x' h => ?_) y
    rw [h.staticInverse_eq hG, add_sub_cancel_left]
    refine (congrArg (IsTimeDeriv _) (Lp.ext ?_)).mp (h.compLpL (innerSL ℝ (G z)))
    filter_upwards [(innerSL ℝ (G z)).coeFn_compLpL (p := 2) x', G.coeFn_compLpL (p := 2) x',
      (innerSL ℝ z).coeFn_compLpL (p := 2) (G.compLpL 2 volume x')] with t h1 h2 h3
    rw [h1, h3, h2]
    exact hG _ _
  have h2 (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
      cutPath θ 0 ∘L (V.starProjection ∘L G).compLpL 2 volume ∘L staticInverse G ∈
        approximable (SquarePaths H) (SquarePaths H) := by
    let b := stdOrthonormalBasis ℝ V
    have h3 : V.starProjection ∘L G =
        ∑ i, ContinuousLinearMap.toSpanSingleton ℝ (b i : H) ∘L innerSL ℝ (G (b i)) := by
      rw [b.starProjection_eq_sum_rankOne]
      ext y
      simp only [ContinuousLinearMap.comp_apply, sum_apply,
        InnerProductSpace.rankOne_apply, ContinuousLinearMap.toSpanSingleton_apply,
        innerSL_apply_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg (· • (b i : H)) (hG _ _).symm
    have h4 (A : H →L[ℝ] H) : A.compLpL 2 (volume : Measure ℝ) =
      ContinuousLinearMap.compLpL₂ 2 volume (.id ℝ (H →L[ℝ] H)) A := rfl
    have h5 : cutPath θ 0 ∘L (V.starProjection ∘L G).compLpL 2 volume ∘L staticInverse G =
        ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (b i : H)).compLpL 2 volume ∘L
          (cutPath θ 0 ∘L ((innerSL ℝ (G (b i))).compLpL 2 volume ∘L staticInverse G)) := by
      rw [h3, h4, map_sum]
      refine ContinuousLinearMap.ext fun y => ?_
      simp only [ContinuousLinearMap.comp_apply, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [compLpL_cutPath, ← h4]
      refine congrArg _ (Lp.ext ?_)
      filter_upwards [(ContinuousLinearMap.toSpanSingleton ℝ (b i : H) ∘L
          innerSL ℝ (G (b i))).coeFn_compLpL (p := 2) (staticInverse G y),
        (ContinuousLinearMap.toSpanSingleton ℝ (b i : H)).coeFn_compLpL (p := 2)
          ((innerSL ℝ (G (b i))).compLpL 2 volume (staticInverse G y)),
        (innerSL ℝ (G (b i))).coeFn_compLpL (p := 2) (staticInverse G y)] with t h5 h6 h7
      rw [h5, h6, h7]
      rfl
    rw [h5]
    exact sum_mem fun i _ => comp_mem_approximable _ (h1 _)
  refine Metric.mem_of_closed' (Submodule.isClosed_topologicalClosure _) |>.2 fun ε hε => ?_
  obtain ⟨A, hA, hA'⟩ := Metric.mem_closure_iff.1 (mem_approximable_of_isCompactOperator hGc)
    (ε / (‖θ‖ + 1)) (by positivity)
  have : FiniteDimensional ℝ A.range := mem_finiteRank_iff.1 hA
  refine ⟨_, h2 A.range, ?_⟩
  have h3 : ‖G - A.range.starProjection ∘L G‖ ≤ dist G A := by
    refine ContinuousLinearMap.opNorm_le_bound _ dist_nonneg fun y => ?_
    rw [dist_eq_norm]
    refine le_trans ?_ ((G - A).le_opNorm y)
    rw [sub_apply, ContinuousLinearMap.comp_apply, Submodule.starProjection_minimal]
    refine ciInf_le (f := fun z : A.range => ‖G y - z‖) ⟨0, ?_⟩ ⟨A y, y, rfl⟩
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (M := ‖θ‖ * dist G A) (by positivity)
    fun y => ?_).trans_lt ?_
  · rw [sub_apply, ContinuousLinearMap.comp_apply, timeGreen_apply hG, mul_assoc]
    change ‖cutPath θ 0 (G.compLpL 2 volume (staticInverse G y)) - cutPath θ 0
      ((A.range.starProjection ∘L G).compLpL 2 volume (staticInverse G y))‖ ≤ _
    rw [← map_sub, ← sub_compLpL]
    refine (norm_cutPath_le_mul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg θ))
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
      ((ContinuousLinearMap.norm_compLpL_le _).trans h3) (norm_staticInverse_apply_le hG y)
        (norm_nonneg _) dist_nonneg))
  · rw [lt_div_iff₀ (by positivity), mul_comm] at hA'
    exact (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt hA'

/-- Green operators and cut-offs. -/
theorem timeGreen_cutPath {θ θ' : ℝ →ᵇ ℝ} (hθ : ∀ t, HasDerivAt θ (θ' t) t) (c : ℝ)
    (y : SquarePaths H) : timeGreen G (cutPath θ c y) = cutPath θ c (timeGreen G y) -
      G.compLpL 2 volume (timeGreen G (cutPath θ' c (staticInverse G y))) := by
  refine induction_staticMap hG (P := fun y => timeGreen G (cutPath θ c y) =
    cutPath θ c (timeGreen G y) - G.compLpL 2 volume
      (timeGreen G (cutPath θ' c (staticInverse G y))))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x x' h => ?_) y
  have h1 := (h.cut hθ c).staticInverse_eq hG
  rw [h.staticInverse_eq hG, timeGreen_apply hG, timeGreen_apply hG, h.staticInverse_eq hG,
    ← compLpL_cutPath, ← map_sub]
  refine congrArg _ (eq_sub_iff_add_eq.2 ?_)
  rw [timeGreen, ContinuousLinearMap.comp_apply, ← map_add, map_add (cutPath θ c),
    ← compLpL_cutPath, add_assoc, ← map_add]
  exact h1

/-- **Green operators of static operators** almost commute with slow functions of the time, and
they are compact on bounded intervals. -/
theorem isGreen_timeGreen (hGc : IsCompactOperator G) : IsGreen (timeGreen G) where
  exists_norm_sub_le := by
    refine ⟨‖G‖ * ‖G‖, fun θ c s hθ hθ1 hs y => ?_⟩
    have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0)
    let θ' : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (deriv θ) (hθ.continuous_deriv (by simp)) s hs
    have hθ' : ‖θ'‖ ≤ s := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hs0 hs
    have hG1 (y : SquarePaths H) : ‖G.compLpL 2 volume y‖ ≤ ‖G‖ * ‖y‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _))
    rw [timeGreen_cutPath hG (θ' := θ')
      (fun t => ((hθ.differentiable (by simp)) t).hasDerivAt), sub_sub_cancel_left, norm_neg]
    refine (hG1 _).trans ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_staticInverse_apply_le hG _).trans ((hG1 _).trans
      (mul_le_mul_of_nonneg_left ((norm_cutPath_le_mul _ _ _).trans ?_) (norm_nonneg G))))
        (norm_nonneg G)
    exact mul_le_mul hθ' (norm_staticInverse_apply_le hG y) (norm_nonneg _) hs0
  mem_approximable := cutPath_comp_timeGreen_mem hG hGc

end Static

end FurtherProofs.InstantonKnot
