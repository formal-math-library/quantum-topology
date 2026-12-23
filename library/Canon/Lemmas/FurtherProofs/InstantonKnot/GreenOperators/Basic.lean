/-
Operators over a line which are given by bounded operators on a Hilbert space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TimeCuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineCylinder

/-!
# Operators over a line with a Green operator

Let `R` be the inverse of an operator `d/dt + A` over the line. The operators `d/dt + A + b` with
bounded terms `b` are `1 + b R` after it, so that their signs are those of bounded operators on one
Hilbert space. Such operators may be added, with all bounded terms between them.

## Main definitions

* `FurtherProofs.InstantonKnot.IsGreen R`: the operator `R` commutes with shifts of the time, and
  almost with slow functions of the time, and it is compact on bounded intervals.
* `FurtherProofs.InstantonKnot.greenOperator R b`: the operator `1 + b R`.
* `FurtherProofs.InstantonKnot.greenOperators σ R β₀ β₁`: those whose terms converge.

## Main result

* `FurtherProofs.InstantonKnot.IsGreen.exists_isSplit`: **operators split** if the line is cut.
-/

open scoped ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FurtherProofs.PropertyP
open FloerAnalysis (fibreMul coeFn_fibreMul)
open ContinuousLinearMap (IsFredholm)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The operator `R` commutes with shifts of the time (the case `θ = 1`), and almost with slow
functions of the time, and it is compact on bounded intervals. -/
structure IsGreen (R : SquarePaths H →L[ℝ] SquarePaths H) : Prop where
  exists_norm_sub_le : ∃ C, ∀ (θ : ℝ →ᵇ ℝ) (c s : ℝ), ContDiff ℝ ∞ θ → (∀ t, |θ t| ≤ 1) →
    (∀ t, |deriv θ t| ≤ s) → ∀ f, ‖R (cutPath θ c f) - cutPath θ c (R f)‖ ≤ C * s * ‖f‖
  mem_approximable {θ : ℝ →ᵇ ℝ} : HasCompactSupport θ →
    cutPath θ 0 ∘L R ∈ approximable (SquarePaths H) (SquarePaths H)

/-- The operator `1 + b R`. -/
def greenOperator (R : SquarePaths H →L[ℝ] SquarePaths H) (b : ℝ →ᵇ H →L[ℝ] H) :
    SquarePaths H →L[ℝ] SquarePaths H :=
  .id ℝ (SquarePaths H) + fibreMul volume 2 b ∘L R

/-- The operators `1 + b R` whose terms `b` converge to `β₁` in the direction of `σ` and to `β₀` in
the other direction. -/
def greenOperators (σ : ℝ) (R : SquarePaths H →L[ℝ] SquarePaths H) (β₀ β₁ : H →L[ℝ] H) :
    Set (SquarePaths H →L[ℝ] SquarePaths H) :=
  {K | ∃ b : ℝ →ᵇ H →L[ℝ] H, Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀) ∧
    Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁) ∧ K = greenOperator R b}

variable {R : SquarePaths H →L[ℝ] SquarePaths H} {b b' : ℝ →ᵇ H →L[ℝ] H} {σ : ℝ}
  {β₀ β₁ β₂ : H →L[ℝ] H}

theorem greenOperator_sub (R : SquarePaths H →L[ℝ] SquarePaths H) (b b' : ℝ →ᵇ H →L[ℝ] H) :
    greenOperator R b' - greenOperator R b = fibreMul volume 2 (b' - b) ∘L R := by
  have h := map_sub (fibreMul (V := H) (U := H) (volume : Measure ℝ) 2) b' b
  rw [greenOperator, greenOperator, add_sub_add_left_eq_sub, h, ContinuousLinearMap.sub_comp]

/-- A term is small where it is small. -/
theorem norm_fibreMul_cutPath_le {θ : ℝ →ᵇ ℝ} {c ε : ℝ} (hε : 0 ≤ ε) (hθ : ∀ t, |θ t| ≤ 1)
    (hb : ∀ t, θ t ≠ 0 → ‖b t‖ ≤ ε) (f : SquarePaths H) :
    ‖fibreMul volume 2 b (cutPath θ c f)‖ ≤ ε * ‖f‖ := by
  refine le_trans (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
    (mul_le_mul_of_nonneg_left (norm_cutPath_le (c := c) hθ f) hε)
  filter_upwards [coeFn_fibreMul b (cutPath θ c f), coeFn_cutPath θ c f] with t h1 h2
  rw [h1, h2]
  rcases eq_or_ne (θ t) 0 with h0 | h0
  · rw [h0, zero_smul, map_zero, norm_zero, mul_zero]
  · exact (b t).le_of_opNorm_le (hb t h0) _

theorem norm_fibreMul_le {ε : ℝ} (hb : ∀ t, ‖b t‖ ≤ ε) (f : SquarePaths H) :
    ‖fibreMul volume 2 b f‖ ≤ ε * ‖f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_fibreMul b f] with t h1
  rw [h1]
  exact (b t).le_of_opNorm_le (hb t) _

/-- Terms commute with cutting off, up to their change. -/
theorem norm_fibreMul_cutPath_sub_le {θ : ℝ →ᵇ ℝ} {c ε : ℝ} (hε : 0 ≤ ε) (hθ : ∀ t, |θ t| ≤ 1)
    (hb : ∀ t, θ t ≠ 0 → ‖b' t - b (t + c)‖ ≤ ε) (f : SquarePaths H) :
    ‖fibreMul volume 2 b' (cutPath θ c f) - cutPath θ c (fibreMul volume 2 b f)‖ ≤ ε * ‖f‖ := by
  have hm := measurePreserving_add_right (volume : Measure ℝ) c
  rw [← Lp.norm_compMeasurePreserving f hm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (fibreMul volume 2 b' (cutPath θ c f))
      (cutPath θ c (fibreMul volume 2 b f)), coeFn_fibreMul b' (cutPath θ c f), coeFn_cutPath θ c f,
    coeFn_cutPath θ c (fibreMul volume 2 b f), hm.quasiMeasurePreserving.ae (coeFn_fibreMul b f),
    Lp.coeFn_compMeasurePreserving f hm] with t h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, h3, h4, h5, h6, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
  rcases eq_or_ne (θ t) 0 with h0 | h0
  · rw [h0, abs_zero, zero_mul]
    exact mul_nonneg hε (norm_nonneg _)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (hθ t)).trans
      ((b' t - b (t + c)).le_of_opNorm_le (hb t h0) _)

/-- **Operators with the same limits** differ by a limit of operators of finite rank. -/
theorem IsGreen.sub_mem_approximable (hR : IsGreen R) (hσ : σ * σ = 1)
    {K K' : SquarePaths H →L[ℝ] SquarePaths H} (hK : K ∈ greenOperators σ R β₀ β₁)
    (hK' : K' ∈ greenOperators σ R β₀ β₁) :
    K' - K ∈ approximable (SquarePaths H) (SquarePaths H) := by
  obtain ⟨b, h₀, h₁, rfl⟩ := hK
  obtain ⟨b', h₀', h₁', rfl⟩ := hK'
  rw [greenOperator_sub]
  have h2 := h₀'.sub h₀
  have h3 := h₁'.sub h₁
  rw [sub_self] at h2 h3
  refine (Submodule.isClosed_topologicalClosure _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨r, h4, h5⟩ := ((eventually_forall_norm_sub_le_of_atBot (b := ⇑(b' - b)) hσ h2
    (ε := ε / (2 * (‖R‖ + 1))) (by positivity)).and (eventually_forall_norm_sub_le_of_atTop
      (b := ⇑(b' - b)) hσ h3 (ε := ε / (2 * (‖R‖ + 1))) (by positivity))).exists
  let θ : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun t => max 0 (min 1 (r + 1 - |t|))) (by fun_prop) 1
    fun t => (Real.norm_of_nonneg (le_max_left _ _)).trans_le
      (max_le zero_le_one (min_le_left _ _))
  have hθ : HasCompactSupport θ :=
    .intro (isCompact_Icc (a := -(r + 1)) (b := r + 1)) fun t ht => by
      have h6 : r + 1 < |t| := not_le.1 fun h6 => ht (abs_le.1 h6)
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
  refine ⟨fibreMul volume 2 (b' - b) ∘L cutPath θ 0 ∘L R,
    comp_mem_approximable _ (hR.mem_approximable hθ), ?_⟩
  have h6 (f : SquarePaths H) : ‖fibreMul volume 2 (b' - b) (cutPath (1 - θ) 0 f)‖ ≤
      ε / (2 * (‖R‖ + 1)) * ‖f‖ := by
    refine norm_fibreMul_cutPath_le (by positivity) (fun t => ?_) (fun t ht => ?_) f
    · have h7 : (1 - θ) t = 1 - max 0 (min 1 (r + 1 - |t|)) := rfl
      rw [h7]
      exact abs_le.2 ⟨by linarith [max_le zero_le_one (min_le_left 1 (r + 1 - |t|))],
        by linarith [le_max_left 0 (min 1 (r + 1 - |t|))]⟩
    · have h7 : r < |t| := not_le.1 fun h7 => ht <| by
        change 1 - max 0 (min 1 (r + 1 - |t|)) = 0
        rw [min_eq_left (by linarith), max_eq_right zero_le_one, sub_self]
      have h8 : |σ * t| = |t| := by
        rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
        linear_combination t ^ 2 * hσ
      rw [← h8] at h7
      rw [← sub_zero ((b' - b) t)]
      rcases lt_abs.1 h7 with h | h
      exacts [h5 t h.le, h4 t (by linarith)]
  rw [dist_eq_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (M := ε / 2) (by positivity) fun f => ?_).trans_lt
    (half_lt_self hε)
  have h7 : cutPath (1 - θ) 0 (R f) = R f - cutPath θ 0 (R f) := by
    rw [eq_sub_iff_add_eq, ← cutPath_add_apply, sub_add_cancel, cutPath_one]
  have h8 := h6 (R f)
  rw [h7, map_sub] at h8
  refine h8.trans ((mul_le_mul_of_nonneg_left (R.le_opNorm f) (by positivity)).trans ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg f)
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [norm_nonneg R]

theorem abs_deriv_neckPath_le (s x t : ℝ) : |deriv (neckPath s x) t| ≤ |s| * neckSlope := by
  have h1 : HasDerivAt (neckPath s x) (deriv neckLeft (s * t + x) * s) t := by
    have h2 : HasDerivAt (fun t => s * t + x) s t := by
      simpa using ((hasDerivAt_id t).const_mul s).add_const x
    exact ((contDiff_neckLeft.differentiable (by simp)) _).hasDerivAt.comp t h2
  rw [h1.deriv, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_deriv_neckLeft_le _) (abs_nonneg s)

theorem contDiff_neckPath (s x : ℝ) : ContDiff ℝ ∞ (neckPath s x) :=
  contDiff_neckLeft.comp (by fun_prop)

/-- Operators commute with cutting off, up to the slope of the cut-off and the change of the
terms. -/
private theorem norm_greenOperator_cutPath_sub_le {θ : ℝ →ᵇ ℝ} {c δ ε B : ℝ} (hε : 0 ≤ ε)
    (hB : ‖b'‖ ≤ B) (hθ : ∀ t, |θ t| ≤ 1)
    (hR : ∀ f, ‖R (cutPath θ c f) - cutPath θ c (R f)‖ ≤ δ * ‖f‖)
    (hb : ∀ t, θ t ≠ 0 → ‖b' t - b (t + c)‖ ≤ ε) (f : SquarePaths H) :
    ‖greenOperator R b' (cutPath θ c f) - cutPath θ c (greenOperator R b f)‖ ≤
      (B * δ + ε * ‖R‖) * ‖f‖ := by
  have h1 : greenOperator R b' (cutPath θ c f) - cutPath θ c (greenOperator R b f) =
      fibreMul volume 2 b' (R (cutPath θ c f) - cutPath θ c (R f)) +
        (fibreMul volume 2 b' (cutPath θ c (R f)) - cutPath θ c (fibreMul volume 2 b (R f))) := by
    have h2 : cutPath θ c (greenOperator R b f) = cutPath θ c f +
      cutPath θ c (fibreMul volume 2 b (R f)) := map_add _ _ _
    have h3 : greenOperator R b' (cutPath θ c f) = cutPath θ c f +
      fibreMul volume 2 b' (R (cutPath θ c f)) := rfl
    rw [h2, h3, map_sub]
    abel
  rw [h1, add_mul, mul_assoc, mul_assoc]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_fibreMul_le (fun t => (b'.norm_coe_le_norm t).trans hB) _).trans
      (mul_le_mul_of_nonneg_left (hR f) ((norm_nonneg _).trans hB))
  · exact (norm_fibreMul_cutPath_sub_le hε hθ hb _).trans
      (mul_le_mul_of_nonneg_left (R.le_opNorm f) hε)

/-- **Operators split** if the terms agree on the pieces up to `ε`. -/
theorem IsGreen.exists_isSplit (hR : IsGreen R) (hσ : σ * σ = 1) : ∃ C, 0 ≤ C ∧
    ∀ {a : ℝ} {r : Ioi (0 : ℝ)} {B ε : ℝ} {b b' b'' : ℝ →ᵇ H →L[ℝ] H}, 0 ≤ ε → ‖b‖ ≤ B → ‖b'‖ ≤ B →
      ‖b''‖ ≤ B → (∀ t, σ * t + 2 * a < 3 / 2 * r → ‖b' t - b t‖ ≤ ε) →
      (∀ t, -σ * t < 3 / 2 * r → ‖b'' t - b (t + σ * (2 * r - 2 * a))‖ ≤ ε) →
      (timePieces hσ a r).IsSplit (greenOperator R b)
        ((greenOperator R b').prodMap (greenOperator R b'')) (C * (B / r + ε)) := by
  obtain ⟨C, hC⟩ := hR.exists_norm_sub_le
  refine ⟨2 * (|C| * neckSlope + ‖R‖), ?_, fun {a r B ε b b' b''} hε hb hb' hb'' h' h'' => ?_⟩
  · have := neckSlope_nonneg
    positivity
  have hr : (0 : ℝ) < r := r.2
  have hs1 : |σ| = 1 := by
    rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
  have h1 {s : ℝ} (hs : |s| = 1 / r) (x c : ℝ) (f : SquarePaths H) :
      ‖R (cutPath (neckPath s x) c f) - cutPath (neckPath s x) c (R f)‖ ≤
        |C| * (neckSlope / r) * ‖f‖ := by
    refine (hC (neckPath s x) c (neckSlope / r) (contDiff_neckPath s x) (abs_neckPath_le s x)
      (fun t => ?_) f).trans ?_
    · refine (abs_deriv_neckPath_le s x t).trans_eq ?_
      rw [hs, one_div_mul_eq_div]
    · have := neckSlope_nonneg
      gcongr
      exact le_abs_self C
  have h2 : |σ / r| = 1 / r := by rw [abs_div, hs1, abs_of_pos hr]
  have h3 : |-σ / r| = 1 / r := by rw [abs_div, abs_neg, hs1, abs_of_pos hr]
  have h4 {s x y t : ℝ} (hy : s / r * t + y = (s * t + x) / r - 1) (ht : neckPath (s / r) y t ≠ 0) :
      s * t + x < 3 / 2 * r := by
    rw [neckPath_apply, hy] at ht
    have h5 : (s * t + x) / r - 1 < 1 / 2 := not_le.1 fun h5 => ht (neckLeft_eq_zero h5)
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hr] at h5
    linarith
  have c1 := norm_greenOperator_cutPath_sub_le hε hb' (abs_neckPath_le _ _)
    (h1 h2 (2 * a / r - 1) 0) fun t ht => by
      rw [add_zero]
      exact h' t (h4 (by ring) ht)
  have c2 := norm_greenOperator_cutPath_sub_le hε hb'' (abs_neckPath_le _ _)
    (h1 h3 (-1) (σ * (2 * r - 2 * a))) fun t ht => h'' t (by
      simpa using h4 (x := 0) (by ring) ht)
  have c3 := norm_greenOperator_cutPath_sub_le hε hb (abs_neckPath_le _ _)
    (h1 h2 (2 * a / r - 1) 0) fun t ht => by
      rw [add_zero, norm_sub_rev]
      exact h' t (h4 (by ring) ht)
  have c4 := norm_greenOperator_cutPath_sub_le hε hb (abs_neckPath_le _ _)
    (h1 h3 (1 - 2 * a / r) (-(σ * (2 * r - 2 * a)))) fun t ht => by
      have h5 := h'' (t + -(σ * (2 * r - 2 * a))) (by
        have h6 := h4 (x := 2 * r - 2 * a) (by field_simp; ring) ht
        linear_combination h6 + (2 * r - 2 * a) * hσ)
      rwa [neg_add_cancel_right, norm_sub_rev] at h5
  have h5 : 2 * (B * (|C| * (neckSlope / r)) + ε * ‖R‖) ≤
      2 * (|C| * neckSlope + ‖R‖) * (B / r + ε) := by
    have := neckSlope_nonneg
    have hB : 0 ≤ B := (norm_nonneg _).trans hb
    have h6 : 2 * (|C| * neckSlope + ‖R‖) * (B / r + ε) -
      2 * (B * (|C| * (neckSlope / r)) + ε * ‖R‖) = 2 * (|C| * neckSlope * ε + ‖R‖ * (B / r)) := by
      ring
    have h7 : 0 ≤ 2 * (|C| * neckSlope * ε + ‖R‖ * (B / r)) := by positivity
    linarith
  have h8 : 0 ≤ B * (|C| * (neckSlope / r)) + ε * ‖R‖ := by
    have := neckSlope_nonneg
    have hB : 0 ≤ B := (norm_nonneg _).trans hb
    positivity
  generalize B * (|C| * (neckSlope / r)) + ε * ‖R‖ = K at c1 c2 c3 c4 h5 h8
  refine ⟨fun u => ?_, fun v => ?_⟩
  · refine (Prod.norm_def _).trans_le (max_le ?_ ?_)
    · exact (c1 u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))
    · exact (c2 u).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))
  · have h6 := (c3 v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) h8)
    have h7 := (c4 v.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) h8)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 (norm_nonneg v))
    refine (congrArg norm ?_).trans_le ((norm_add_le _ _).trans ((add_le_add h6 h7).trans_eq
      (by ring)))
    change greenOperator R b (_ + _) - (_ + _) = _
    rw [map_add, add_sub_add_comm]
    rfl

end FurtherProofs.InstantonKnot
