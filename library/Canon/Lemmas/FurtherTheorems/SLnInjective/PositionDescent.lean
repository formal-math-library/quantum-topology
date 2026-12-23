/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionGerm

/-!
# The descent of a vertex to the bottom of a web over the half-space

A vertex whose edges leave it upwards, with no other part of the web close to the vertical line
below it, is moved down along this line and becomes a standard vertex at the bottom.

## Main results

* `FurtherTheorems.SLnInjective.exists_descent`: the descent of a vertex.
* `FurtherTheorems.SLnInjective.bottomPicture_append`: one more vertex in the picture at the bottom.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Manifold Function

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {n : ℕ} {A : Set (TangentPair (𝓡 3) Space)} {V : Set Space}
  {w : Fin 3 → List Bool} {v : List Bool}

/-- The slope of the profile of the fans. -/
def fanSlope (u : ℝ) : ℝ :=
  1 - Real.smoothTransition u + Real.smoothTransition u * u⁻¹

theorem contDiff_fanSlope : ContDiff ℝ ∞ fanSlope := by
  have h1 : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition u * u⁻¹ := by
    have h2 : ContDiff ℝ ∞ fun u : ℝ => u⁻¹ * expNegInvGlue u := by
      simpa using expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) Polynomial.X
    have h3 : ContDiff ℝ ∞ fun u : ℝ => expNegInvGlue u + expNegInvGlue (1 - u) :=
      expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
    have h4 := h2.div h3 fun u => (Real.smoothTransition.pos_denom u).ne'
    refine (congrArg (ContDiff ℝ ∞) (funext fun u => ?_)).mp h4
    rw [Real.smoothTransition, Pi.div_apply]
    ring
  exact (contDiff_const.sub Real.smoothTransition.contDiff).add h1

theorem fanSlope_pos (u : ℝ) : 0 < fanSlope u := by
  unfold fanSlope
  rcases le_or_gt u 0 with h | h
  · simp [Real.smoothTransition.zero_of_nonpos h]
  · have h0 := Real.smoothTransition.pos_of_pos h
    have h1 := Real.smoothTransition.le_one u
    have := mul_pos h0 (inv_pos.2 h)
    linarith

theorem mul_fanSlope (u : ℝ) : u * fanSlope u = fan u := by
  have h1 : Real.smoothTransition (1 - u) = 1 - Real.smoothTransition u := by
    have := (Real.smoothTransition.pos_denom u).ne'
    rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
      add_comm (expNegInvGlue (1 - u))]
    field_simp
    ring
  rw [fan, fanSlope, h1]
  rcases eq_or_ne u 0 with rfl | h
  · simp
  · field_simp
    ring

theorem fan_le_one (u : ℝ) : fan u ≤ 1 := by
  rcases le_or_gt 1 u with h | h
  · exact (fan_of_one_le h).le
  · have h0 := Real.smoothTransition.nonneg (1 - u)
    rw [fan]
    nlinarith [mul_nonneg (sub_nonneg.2 h.le) h0]

/-- The height function of the descent of a vertex. -/
theorem exists_drop {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 8) : ∃ μ : ℝ → ℝ → ℝ,
    ContDiff ℝ ∞ (uncurry μ) ∧ (∀ x, μ 0 x = x) ∧ (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, 0 < deriv (μ s) x) ∧
    (∀ s x, 2 + 3 * ρ / 4 ≤ x → μ s x = x) ∧
    (∀ x ≤ 2 + ρ / 2, μ 1 x = 1 / 16 + 5 / (8 * ρ) * (x - 2)) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, 2 ≤ x → x ≤ 2 + 3 * ρ / 4 →
      1 / 16 + 5 / (8 * ρ) * (x - 2) ≤ μ s x ∧ μ s x ≤ x := by
  set S : ℝ := 5 / (8 * ρ) with hS
  have hSρ : S * ρ = 5 / 8 := by
    rw [hS]
    field_simp
  have hS1 : 5 ≤ S := by
    rw [hS, le_div_iff₀ (by positivity)]
    linarith
  have h01 : 2 + ρ / 2 < 2 + 3 * ρ / 4 := by linarith
  let T : ℝ → ℝ := step (2 + ρ / 2) (2 + 3 * ρ / 4)
  have hT : ∀ x, 0 ≤ T x ∧ T x ≤ 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hTs : ContDiff ℝ ∞ T := contDiff_step _ _
  have hg : ∀ x ≤ 2 + 3 * ρ / 4, 0 ≤ x - (1 / 16 + S * (x - 2)) := fun x hx => by
    rcases le_or_gt x 2 with h | h
    · nlinarith
    · have : S * (x - 2) ≤ S * (3 * ρ / 4) := by gcongr; linarith
      nlinarith
  refine ⟨fun s x => x - s * ((1 - T x) * (x - (1 / 16 + S * (x - 2)))), ?_, fun x => by ring,
    fun s hs x => ?_, fun s x hx => ?_, fun x hx => ?_, fun s hs x hx2 hx => ?_⟩
  · have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => T q.2 := hTs.comp contDiff_snd
    show ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      q.2 - q.1 * ((1 - T q.2) * (q.2 - (1 / 16 + S * (q.2 - 2))))
    fun_prop
  · have hTd := (hTs.differentiable (by simp) x).hasDerivAt
    have h1 : HasDerivAt (fun x : ℝ => x - s * ((1 - T x) * (x - (1 / 16 + S * (x - 2)))))
        (1 - s * ((0 - deriv T x) * (x - (1 / 16 + S * (x - 2))) +
          (1 - T x) * (1 - (0 + S * (1 - 0))))) x :=
      (hasDerivAt_id x).sub ((((hasDerivAt_const x 1).sub hTd).mul ((hasDerivAt_id x).sub
        ((hasDerivAt_const x _).add (((hasDerivAt_id x).sub (hasDerivAt_const x 2)).const_mul
          S)))).const_mul s)
    rw [h1.deriv]
    have h3 : 0 ≤ deriv T x * (x - (1 / 16 + S * (x - 2))) := by
      rcases le_or_gt x (2 + 3 * ρ / 4) with h | h
      · exact mul_nonneg (monotone_step h01).deriv_nonneg (hg x h)
      · have : T =ᶠ[𝓝 x] fun _ => 1 := by
          filter_upwards [lt_mem_nhds h] with y hy using step_of_ge h01 hy.le
        rw [this.deriv_eq, deriv_const, zero_mul]
    have h4 : 0 ≤ (1 - T x) * (S - 1) := mul_nonneg (sub_nonneg.2 (hT x).2) (by linarith)
    have h5 := mul_nonneg hs.1 (add_nonneg h3 h4)
    nlinarith
  · simp [T, step_of_ge h01 hx]
  · simp [T, step_of_le h01 hx]
  · have h1 := hg x hx
    have h2 := mul_nonneg (sub_nonneg.2 (hT x).2) h1
    have h3 := mul_nonneg hs.1 h2
    refine ⟨?_, by linarith⟩
    have h4 : (1 - T x) * (x - (1 / 16 + S * (x - 2))) ≤ x - (1 / 16 + S * (x - 2)) :=
      mul_le_of_le_one_left h1 (by linarith [(hT x).1])
    have h5 := mul_le_of_le_one_left h2 hs.2
    linarith

/-- The places of strands are between `-1` and `1`. -/
theorem abs_strandPos_le {N : ℕ} (j : Fin N) : |strandPos N j| ≤ 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Fin.pos j)
  have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.2
  rw [strandPos, abs_le]
  constructor
  · rw [le_div_iff₀ hN]
    linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  · rw [div_le_one hN]
    linarith

/-- The profile of the fans is between `0` and `1`. -/
theorem abs_fan_le {u : ℝ} (hu : 0 ≤ u) : |fan u| ≤ 1 := by
  rw [abs_of_nonneg (by rw [← mul_fanSlope]; exact mul_nonneg hu (fanSlope_pos u).le)]
  exact fan_le_one u

/-- The norm of a vector of space is at most the sum of its coordinates. -/
theorem norm_le_add_abs (p : Space) : ‖p‖ ≤ |p 0| + |p 1| + |p 2| := by
  have : p = EuclideanSpace.single 0 (p 0) + EuclideanSpace.single 1 (p 1) +
      EuclideanSpace.single 2 (p 2) := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [this]
  refine (norm_add₃_le).trans ?_
  simp

/-- The free part around the vertical line below a vertex. -/
theorem exists_column {y₀ z₀ r : ℝ} (hA : IsHalfWeb n A V) (hr : 0 < r)
    (hcol : ∀ x < 2, !₂[x, y₀, z₀] ∉ Sigma.fst '' A) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧ 2 * ρ < r ∧ ∀ p : Space, 1 / 4 ≤ p 0 → p 0 ≤ 2 + ρ → |p 1 - y₀| ≤ ρ →
      |p 2 - z₀| ≤ ρ → p ∈ Sigma.fst '' A → p ∈ Metric.ball !₂[2, y₀, z₀] r ∧
        (p ∈ V → p = !₂[2, y₀, z₀]) := by
  set q : Space := !₂[2, y₀, z₀] with hqdef
  let C : Set Space := (Sigma.fst '' A ∩ {p | 1 / 4 ≤ p 0}) \ Metric.ball q r ∪ V \ {q}
  have hC : IsCompact C := ((hA.isCompact _ (by norm_num)).diff Metric.isOpen_ball).union
    (hA.finite.subset sdiff_subset).isCompact
  let σ : Set Space := (fun x : ℝ => (!₂[x, y₀, z₀] : Space)) '' Icc (1 / 4) 2
  have hσ : IsCompact σ := isCompact_Icc.image (by fun_prop)
  have hd : Disjoint σ C := by
    rw [disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxC
    rcases hx.2.lt_or_eq with h | rfl
    · rcases hxC with hxC | hxC
      · exact hcol x h hxC.1.1
      · exact hcol x h (hA.subset hxC.1)
    · rcases hxC with hxC | hxC
      · exact hxC.2 (Metric.mem_ball_self hr)
      · exact hxC.2 rfl
  obtain ⟨δ, hδ, hδd⟩ := hd.exists_thickenings hσ hC.isClosed
  refine ⟨min (1 / 8) (min (r / 3) (δ / 4)), by positivity, min_le_left _ _, ?_,
    fun p h0 h0' h1 h2 hp => ?_⟩
  · have := (min_le_right (1 / 8) (min (r / 3) (δ / 4))).trans (min_le_left _ _)
    linarith
  · have hρ := (min_le_right (1 / 8) (min (r / 3) (δ / 4))).trans (min_le_right _ _)
    have hpσ : p ∈ Metric.thickening δ σ := by
      refine Metric.mem_thickening_iff.2 ⟨!₂[min (p 0) 2, y₀, z₀], ⟨_, ⟨le_min h0 (by norm_num),
        min_le_right _ _⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      refine (norm_le_add_abs _).trans_lt ?_
      have h3 : |p 0 - min (p 0) 2| ≤ δ / 4 := by
        rcases le_total (p 0) 2 with h | h
        · rw [min_eq_left h, sub_self, abs_zero]
          positivity
        · rw [min_eq_right h, abs_of_nonneg (by linarith)]
          linarith
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linarith
    have hpC : p ∉ C := fun h => disjoint_left.1 hδd hpσ (Metric.self_subset_thickening hδ _ h)
    constructor
    · by_contra h
      exact hpC (.inl ⟨⟨hp, h0⟩, h⟩)
    · intro hpV
      by_contra h
      exact hpC (.inr ⟨hpV, h⟩)

/-- The framed points near a fan. -/
theorem HasFanAt.mem_iff {b : Bool} {q : Space} {r : ℝ} (h : HasFanAt n b A q r)
    {x : TangentPair (𝓡 3) Space} (hx : x.1 ∈ Metric.ball q r) :
    x ∈ A ↔ ∃ (j : Fin n) (t : ℝ), 0 ≤ t ∧
      x ∈ upRay (!₂[t, strandPos n j * t, 0] + q) (dirSign b • !₂[1, strandPos n j, 0]) := by
  have hray : ∀ p d : Space, tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (fun y => y + q) '' upRay p d =
      upRay (p + q) d := fun p d => by
    have hd : fderiv ℝ (fun y : Space => y + q) p = ContinuousLinearMap.id ℝ Space := by
      rw [fderiv_add_const, fderiv_fun_id]
    rw [tangentPairMap_image_upRay (b := 1) (c := 0) one_pos (by simp [hd]), hd]
    rfl
  have h1 : x ∈ A ↔ x ∈ A ∩ pairsOver (Metric.ball q r) := ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  rw [h1, h.2, oriented_linearFan]
  constructor
  · rintro ⟨y, ⟨hy, -⟩, rfl⟩
    obtain ⟨j, hy⟩ := mem_iUnion.1 hy
    obtain ⟨t, hy⟩ := mem_iUnion.1 hy
    exact ⟨j, t, t.2, (hray _ _).subset (mem_image_of_mem _ hy)⟩
  · rintro ⟨j, t, ht, hxt⟩
    rw [← hray] at hxt
    obtain ⟨y, hy, rfl⟩ := hxt
    refine ⟨y, ⟨mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨t, ht⟩, hy⟩⟩, ?_⟩, rfl⟩
    have h2 : y.1 + q ∈ Metric.ball q r := hx
    show y.1 ∈ Metric.ball 0 r
    simpa [dist_eq_norm] using h2

/-- The factor by which the edges of a vertex are spread at the height `X`. -/
def fanWidth (S X : ℝ) : ℝ :=
  (1 - step (1 / 4) (3 / 8) X) * (4 * S * fanSlope (16 * X - 1)) + step (1 / 4) (3 / 8) X

theorem contDiff_fanWidth (S : ℝ) : ContDiff ℝ ∞ (fanWidth S) := by
  have h1 := contDiff_step (1 / 4) (3 / 8)
  have h2 : ContDiff ℝ ∞ fun X : ℝ => fanSlope (16 * X - 1) := contDiff_fanSlope.comp (by fun_prop)
  exact ((contDiff_const.sub h1).mul (contDiff_const.mul h2)).add h1

theorem fanWidth_pos {S : ℝ} (hS : 0 < S) (X : ℝ) : 0 < fanWidth S X := by
  have h0 : 0 ≤ step (1 / 4) (3 / 8) X := Real.smoothTransition.nonneg _
  have h1 : step (1 / 4) (3 / 8) X ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 < 4 * S * fanSlope (16 * X - 1) := mul_pos (by positivity) (fanSlope_pos _)
  rcases h1.lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) h2) h0
  · rw [fanWidth, h]
    norm_num

theorem fanWidth_of_ge {S X : ℝ} (hX : 3 / 8 ≤ X) : fanWidth S X = 1 := by
  rw [fanWidth, step_of_ge (by norm_num) hX]
  ring

theorem fanWidth_of_le {S X : ℝ} (hX : X ≤ 1 / 4) :
    fanWidth S X = 4 * S * fanSlope (16 * X - 1) := by
  rw [fanWidth, step_of_le (by norm_num) hX]
  ring

/-- The edges of a vertex that descends stay in a box. -/
theorem fanWidth_mul_le {S X t : ℝ} (ht : 0 ≤ t) (ht8 : t ≤ 1 / 8)
    (hX : 1 / 16 + S * t ≤ X) (hS : 0 ≤ S) : fanWidth S X * t ≤ 1 / 4 := by
  have h0 : 0 ≤ step (1 / 4) (3 / 8) X := Real.smoothTransition.nonneg _
  have h1 : step (1 / 4) (3 / 8) X ≤ 1 := Real.smoothTransition.le_one _
  have hSt := mul_nonneg hS ht
  have h2 : 4 * S * fanSlope (16 * X - 1) * t ≤ 1 / 4 := by
    have h3 : 4 * S * t ≤ (16 * X - 1) / 4 := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (fanSlope_pos (16 * X - 1)).le
    have h5 : (16 * X - 1) / 4 * fanSlope (16 * X - 1) = fan (16 * X - 1) / 4 := by
      rw [← mul_fanSlope]
      ring
    have h6 := fan_le_one (16 * X - 1)
    calc 4 * S * fanSlope (16 * X - 1) * t = 4 * S * t * fanSlope (16 * X - 1) := by ring
      _ ≤ 1 / 4 := by rw [h5] at h4; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)
  have h4 := mul_le_mul_of_nonneg_left ht8 h0
  rw [fanWidth]
  nlinarith

/-- **The descent of a vertex.** -/
theorem exists_descent {b : Bool} {a y₀ z₀ r : ℝ} (hA : IsHalfWeb n A V) (hy : |y₀ - a| < 1 / 8)
    (hz : |z₀| < 1 / 8) (hq : !₂[2, y₀, z₀] ∈ V) (hfan : HasFanAt n b A !₂[2, y₀, z₀] r)
    (hcol : ∀ x < 2, !₂[x, y₀, z₀] ∉ Sigma.fst '' A)
    (hlow : ∀ p ∈ Sigma.fst '' A, p 0 < 1 / 2 → 1 / 2 ≤ |p 1 - a|) :
    ∃ Θ, IsSupportedFamily {p : Space | 0 < p 0} Θ ∧
      tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ 1) '' A ∩ pairsOver {p | p 0 < 1 / 4} =
        (A ∪ oriented b (upFan n a)) ∩ pairsOver {p | p 0 < 1 / 4} ∧
      Θ 1 '' V ∩ {p | p 0 < 1 / 4} = V ∩ {p | p 0 < 1 / 4} ∪ {!₂[1 / 16, a, 0]} := by
  obtain ⟨ρ, hρ, hρ8, hρr, hcolumn⟩ := exists_column hA hfan.1 hcol
  obtain ⟨μ, hμ, hμ0, hμd, hμfix, hμlow, hμle⟩ := exists_drop hρ hρ8
  set S : ℝ := 5 / (8 * ρ) with hS
  have hSpos : 0 < S := by positivity
  have hSρ : S * ρ = 5 / 8 := by
    rw [hS]
    field_simp
  let χ : ℝ → ℝ := step (1 / 4) (3 / 8)
  have hχ : ContDiff ℝ ∞ χ := contDiff_step _ _
  have hχμ : ContDiff ℝ ∞ (uncurry fun s x => χ (μ s x)) := hχ.comp hμ
  have hWμ : ContDiff ℝ ∞ (uncurry fun s x => fanWidth S (μ s x)) := (contDiff_fanWidth S).comp hμ
  let α : ℝ → ℝ → ℝ := fun s x =>
    (1 - χ (μ s x)) * a + χ (μ s x) * y₀ - fanWidth S (μ s x) * y₀
  let γ : ℝ → ℝ → ℝ := fun s x => -((1 - χ (μ s x)) * z₀)
  have hα : ContDiff ℝ ∞ (uncurry α) :=
    (((contDiff_const.sub hχμ).mul contDiff_const).add (hχμ.mul contDiff_const)).sub
      (hWμ.mul contDiff_const)
  have hγ : ContDiff ℝ ∞ (uncurry γ) := ((contDiff_const.sub hχμ).mul contDiff_const).neg
  let F : ℝ → Space → Space := fun s =>
    fibreMap (μ s) (α s) (fun x => fanWidth S (μ s x)) (γ s) fun _ => 1
  have hF : ∀ s (p : Space), F s p = !₂[μ s (p 0), (1 - χ (μ s (p 0))) * a + χ (μ s (p 0)) * y₀ +
      fanWidth S (μ s (p 0)) * (p 1 - y₀), p 2 - (1 - χ (μ s (p 0))) * z₀] := fun s p => by
    ext i
    fin_cases i
    · rfl
    · simp [F, fibreMap, α]
      ring
    · simp [F, fibreMap, γ]
      ring
  have hFid : ∀ s (p : Space), μ s (p 0) = p 0 → 3 / 8 ≤ p 0 → F s p = p := fun s p h1 h2 => by
    rw [hF, h1, fanWidth_of_ge h2, show χ (p 0) = 1 from step_of_ge (by norm_num) h2]
    ext i
    fin_cases i <;> simp
  -- the edges near the vertex
  let leg : Fin n → ℝ → Space := fun j t => !₂[2 + t, y₀ + strandPos n j * t, z₀]
  let K : Set Space := ⋃ j : Fin n, leg j '' Icc 0 ρ
  have hK : IsCompact K := isCompact_iUnion fun j => isCompact_Icc.image (by fun_prop)
  let O : Set Space := {p | 1 / 4 < p 0 ∧ p 0 < 2 + ρ ∧ |p 1 - y₀| < ρ ∧ |p 2 - z₀| < ρ} ∪
    {p | 1 / 32 < p 0 ∧ p 0 < 1 / 2 ∧ |p 1 - a| < 1 / 2 ∧ |p 2| < 1 / 2}
  have hc : ∀ i : Fin 3, Continuous fun p : Space => p i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  have hO : IsOpen O := by
    refine IsOpen.union ?_ ?_
    · exact (isOpen_lt continuous_const (hc 0)).inter ((isOpen_lt (hc 0) continuous_const).inter
        ((isOpen_lt ((hc 1).sub continuous_const).abs continuous_const).inter
          (isOpen_lt ((hc 2).sub continuous_const).abs continuous_const)))
    · exact (isOpen_lt continuous_const (hc 0)).inter ((isOpen_lt (hc 0) continuous_const).inter
        ((isOpen_lt ((hc 1).sub continuous_const).abs continuous_const).inter
          (isOpen_lt (hc 2).abs continuous_const)))
  have hlegμ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, 0 ≤ t → t ≤ 3 * ρ / 4 →
      1 / 16 + S * t ≤ μ s (2 + t) ∧ μ s (2 + t) ≤ 2 + t := fun s hs t h0 h1 => by
    simpa using hμle s hs (2 + t) (by linarith) (by linarith)
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F s p ∈ O ∨ p ∈ {p : Space | 2 + 3 * ρ / 4 < p 0} := by
    intro s hs p hp
    obtain ⟨j, hp⟩ := mem_iUnion.1 hp
    obtain ⟨t, ht, rfl⟩ := hp
    rcases lt_or_ge (3 * ρ / 4) t with h | h
    · exact .inr (show 2 + 3 * ρ / 4 < 2 + t by linarith)
    · left
      obtain ⟨h1, h2⟩ := hlegμ s hs t ht.1 h
      have hSt := mul_nonneg hSpos.le ht.1
      have hjt : |strandPos n j * t| ≤ t := by
        rw [abs_mul, abs_of_nonneg ht.1]
        exact mul_le_of_le_one_left ht.1 (abs_strandPos_le j)
      rw [hF]
      show _ ∈ O
      simp only [leg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      set X := μ s (2 + t)
      rcases lt_or_ge X (3 / 8) with h3 | h3
      · right
        have h0 : 0 ≤ χ X := Real.smoothTransition.nonneg _
        have h1' : χ X ≤ 1 := Real.smoothTransition.le_one _
        refine ⟨?_, ?_, ?_, ?_⟩
        · show 1 / 32 < X
          linarith
        · show X < 1 / 2
          linarith
        · show |(1 - χ X) * a + χ X * y₀ + fanWidth S X * (y₀ + strandPos n j * t - y₀) - a| < 1 / 2
          have h4 : fanWidth S X * |strandPos n j * t| ≤ 1 / 4 :=
            (mul_le_mul_of_nonneg_left hjt (fanWidth_pos hSpos X).le).trans
              (fanWidth_mul_le ht.1 (ht.2.trans hρ8) h1 hSpos.le)
          have h5 : |χ X * (y₀ - a)| ≤ 1 / 8 := by
            rw [abs_mul, abs_of_nonneg h0]
            exact (mul_le_of_le_one_left (abs_nonneg _) h1').trans hy.le
          have h6 : (1 - χ X) * a + χ X * y₀ + fanWidth S X * (y₀ + strandPos n j * t - y₀) - a =
              χ X * (y₀ - a) + fanWidth S X * (strandPos n j * t) := by ring
          rw [h6]
          refine (abs_add_le _ _).trans_lt ?_
          rw [abs_mul (fanWidth S X), abs_of_pos (fanWidth_pos hSpos X)]
          linarith
        · show |z₀ - (1 - χ X) * z₀| < 1 / 2
          have h6 : z₀ - (1 - χ X) * z₀ = χ X * z₀ := by ring
          rw [h6, abs_mul, abs_of_nonneg h0]
          exact (mul_le_of_le_one_left (abs_nonneg _) h1').trans_lt (by linarith)
      · left
        rw [fanWidth_of_ge h3, show χ X = 1 from step_of_ge (by norm_num) h3]
        refine ⟨?_, ?_, ?_, ?_⟩
        · show 1 / 4 < X
          linarith
        · show X < 2 + ρ
          linarith
        · show |(1 - 1) * a + 1 * y₀ + 1 * (y₀ + strandPos n j * t - y₀) - y₀| < ρ
          have h6 : (1 - 1) * a + 1 * y₀ + 1 * (y₀ + strandPos n j * t - y₀) - y₀ =
              strandPos n j * t := by ring
          rw [h6]
          linarith
        · show |z₀ - (1 - 1) * z₀ - z₀| < ρ
          simpa using hρ
  obtain ⟨Θ, hΘ, hΘK⟩ := exists_family_fibreMap (W := {p : Space | 1 < p 0}) hμ hα hWμ hγ
    (δ := fun _ _ => 1) contDiff_const
    (fun s hs x => ⟨hμd s hs x, fanWidth_pos hSpos _, one_pos⟩) hK
    (isOpen_lt continuous_const (hc 0)) (fun p hp => by
      obtain ⟨j, hp⟩ := mem_iUnion.1 hp
      obtain ⟨t, ht, rfl⟩ := hp
      exact show 1 < 2 + t by linarith [ht.1]) (fun p hp => hFid 0 p (hμ0 _)
        (le_trans (by norm_num) (show (1 : ℝ) < p 0 from hp).le)) hO
    (isOpen_lt continuous_const (hc 0) : IsOpen {p : Space | 2 + 3 * ρ / 4 < p 0})
    (fun s p hp => hFid s p (hμfix s _ (show 2 + 3 * ρ / 4 < p 0 from hp.1).le)
        (le_trans (by norm_num) (show (1 : ℝ) < p 0 from hp.2).le)) hmaps
  have hlegq : ∀ j t, leg j t = !₂[t, strandPos n j * t, 0] + !₂[2, y₀, z₀] := fun j t => by
    ext i
    fin_cases i <;> simp [leg, add_comm]
  -- the part of the web in the support
  have hmemO : ∀ p ∈ Sigma.fst '' A, p ∈ O → p ∈ Metric.ball !₂[2, y₀, z₀] r ∧ p 0 < 2 + ρ ∧
      (p ∈ V → p = !₂[2, y₀, z₀]) := by
    rintro p hp (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
    · have := hcolumn p h0.le h1.le h2.le h3.le hp
      exact ⟨this.1, h1, this.2⟩
    · exact absurd h2 (not_lt.2 (hlow p hp h1))
  have hray : ∀ x ∈ A, x.1 ∈ O → ∃ j t, 0 ≤ t ∧ t < ρ ∧
      x ∈ upRay (leg j t) (dirSign b • !₂[1, strandPos n j, 0]) := fun x hx hxO => by
    obtain ⟨h1, h2, -⟩ := hmemO x.1 (mem_image_of_mem _ hx) hxO
    obtain ⟨j, t, ht, h3⟩ := (hfan.mem_iff h1).1 hx
    rw [← hlegq] at h3
    refine ⟨j, t, ht, ?_, h3⟩
    rw [fst_of_mem_upRay h3] at h2
    have : 2 + t < 2 + ρ := h2
    linarith
  have hlegK : ∀ j, ∀ t ∈ Icc 0 ρ, Θ 1 =ᶠ[𝓝 (leg j t)] F 1 := fun j t ht =>
    hΘK.filter_mono (nhds_le_nhdsSet (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩))
  have hnot : ∀ p ∈ Sigma.fst '' A, p 0 < 1 / 4 → p ∉ O := by
    rintro _ ⟨x, hx, rfl⟩ h hO'
    obtain ⟨j, t, ht, -, h1⟩ := hray x hx hO'
    rw [fst_of_mem_upRay h1] at h
    have : 2 + t < 1 / 4 := h
    linarith
  have hFleg : ∀ j t, S * t < 3 / 16 →
      F 1 (leg j t) = !₂[1 / 16 + S * t, fanGraph n a j (1 / 16 + S * t), 0] := fun j t ht => by
    have h1 : t < ρ / 2 := by
      by_contra! h
      have := mul_le_mul_of_nonneg_left h hSpos.le
      linarith
    have h2 : μ 1 (leg j t 0) = 1 / 16 + S * t := by
      show μ 1 (2 + t) = _
      rw [hμlow _ (by linarith)]
      ring
    have h3 : 1 / 16 + S * t ≤ 1 / 4 := by linarith
    rw [hF, h2, fanWidth_of_le h3, show χ (1 / 16 + S * t) = 0 from step_of_le (by norm_num) h3]
    ext i
    fin_cases i
    · rfl
    · show (1 - 0) * a + 0 * y₀ + 4 * S * fanSlope (16 * (1 / 16 + S * t) - 1) *
        (y₀ + strandPos n j * t - y₀) = fanGraph n a j (1 / 16 + S * t)
      rw [fanGraph, ← mul_fanSlope]
      ring
    · show z₀ - (1 - 0) * z₀ = 0
      ring
  have himage : ∀ j t, 0 ≤ t → S * t < 3 / 16 → tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (F 1) ''
      upRay (leg j t) (dirSign b • !₂[1, strandPos n j, 0]) =
        upRay !₂[1 / 16 + S * t, fanGraph n a j (1 / 16 + S * t), 0]
          (dirSign b • !₂[1, deriv (fanGraph n a j) (1 / 16 + S * t), 0]) := by
    intro j t ht hSt
    have hl : HasDerivAt (fun τ : ℝ => t + dirSign b * τ) (dirSign b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (dirSign b)).const_add t
    have hX : HasDerivAt (fun τ : ℝ => 1 / 16 + S * (t + dirSign b * τ)) (S * dirSign b) 0 :=
      (hl.const_mul S).const_add _
    have hG : HasDerivAt (fun τ : ℝ => fanGraph n a j (1 / 16 + S * (t + dirSign b * τ)))
        (deriv (fanGraph n a j) (1 / 16 + S * t) * (S * dirSign b)) 0 := by
      have := ((contDiff_fanGraph n a j).differentiable (by simp)
        (1 / 16 + S * (t + dirSign b * 0))).hasDerivAt.comp (0 : ℝ) hX
      rwa [mul_zero, add_zero] at this
    have hs : ∀ {g : ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (uncurry g) → Differentiable ℝ (g 1) :=
      fun {g} hg => (hg.comp (contDiff_prodMk_right 1)).differentiable (by simp)
    have hFs : Differentiable ℝ (F 1) := ((contDiff_fibreMap hμ hα hWμ hγ
      (δ := fun _ _ => 1) contDiff_const).comp (contDiff_prodMk_right 1)).differentiable (by simp)
    have hc : HasDerivAt (fun τ : ℝ => leg j (t + dirSign b * τ))
        (dirSign b • !₂[1, strandPos n j, 0]) 0 := by
      convert EuclideanSurface.hasDerivAt_vec3 (hl.const_add 2)
        ((hl.const_mul (strandPos n j)).const_add y₀) (hasDerivAt_const 0 z₀) using 1
      ext i
      fin_cases i <;> simp [mul_comm]
    have hc' : HasDerivAt (fun τ : ℝ => F 1 (leg j (t + dirSign b * τ)))
        (S • dirSign b • !₂[1, deriv (fanGraph n a j) (1 / 16 + S * t), 0]) 0 := by
      have h1 : (fun τ : ℝ => F 1 (leg j (t + dirSign b * τ))) =ᶠ[𝓝 0] fun τ =>
          !₂[1 / 16 + S * (t + dirSign b * τ),
            fanGraph n a j (1 / 16 + S * (t + dirSign b * τ)), 0] := by
        have h2 : Continuous fun τ : ℝ => S * (t + dirSign b * τ) := by fun_prop
        filter_upwards [(isOpen_lt h2 continuous_const).mem_nhds
          (show S * (t + dirSign b * 0) < 3 / 16 by simpa using hSt)] with τ hτ
        exact hFleg _ _ hτ
      have h3 : S • dirSign b • (!₂[1, deriv (fanGraph n a j) (1 / 16 + S * t), 0] : Space) =
          !₂[S * dirSign b, deriv (fanGraph n a j) (1 / 16 + S * t) * (S * dirSign b), 0] := by
        ext i
        fin_cases i
        · simp
        · simp
          ring
        · simp
      rw [h3]
      exact (EuclideanSurface.hasDerivAt_vec3 hX hG (hasDerivAt_const 0 0)).congr_of_eventuallyEq h1
    rw [fibreMap_image_upRay (hFs _) (hs hμ) (hs hα) (hs hWμ) (hs hγ) (differentiable_const _)
      one_pos hc (by simp) hc', upRay_smul _ _ hSpos]
    exact congrArg (fun p => upRay p _) (hFleg j t hSt)
  have hlegO : ∀ j t, 0 ≤ t → t < ρ → ∀ x ∈ upRay (leg j t) (dirSign b • !₂[1, strandPos n j, 0]),
      tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (Θ 1) x =
        tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (F 1) x := fun j t ht ht' x hx =>
    tangentPairMap_congr (by rw [fst_of_mem_upRay hx]; exact hlegK j t ⟨ht, ht'.le⟩)
  have hOpos : O ⊆ {p : Space | 0 < p 0} := by
    rintro p (h | h)
    · exact lt_trans (by norm_num) h.1
    · exact lt_trans (by norm_num) h.1
  refine ⟨Θ, hΘ.mono hOpos, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy4⟩
      refine ⟨?_, hy4⟩
      by_cases hxO : x.1 ∈ O
      · right
        obtain ⟨j, t, ht, htρ, h1⟩ := hray x hx hxO
        rw [hlegO j t ht htρ x h1] at hy4 ⊢
        have hSt : S * t < 3 / 16 := by
          have h2 : μ 1 (2 + t) < 1 / 4 := by
            have h3 : F 1 x.1 0 < 1 / 4 := hy4
            rwa [fst_of_mem_upRay h1] at h3
          rcases le_or_gt t (ρ / 2) with h3 | h3
          · rw [hμlow _ (by linarith)] at h2
            linarith
          · have h4 := (strictMono_of_deriv_pos (hμd 1 (by simp))).monotone
              (show 2 + ρ / 2 ≤ 2 + t by linarith)
            rw [hμlow _ le_rfl] at h4
            linarith
        rw [oriented_upFan]
        refine mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨⟨1 / 16 + S * t, ?_⟩, ?_⟩⟩
        · have := mul_nonneg hSpos.le ht
          exact show 1 / 16 ≤ 1 / 16 + S * t by linarith
        · exact (himage j t ht hSt).subset (mem_image_of_mem _ h1)
      · rw [tangentPairMap_of_notMem hΘ 1 hxO]
        exact .inl hx
    · rintro ⟨hyA | hyF, hy4⟩
      · exact ⟨⟨y, hyA, tangentPairMap_of_notMem hΘ 1 (hnot _ (mem_image_of_mem _ hyA) hy4)⟩, hy4⟩
      · refine ⟨?_, hy4⟩
        rw [oriented_upFan] at hyF
        obtain ⟨j, hyF⟩ := mem_iUnion.1 hyF
        obtain ⟨⟨X, hX⟩, hyF⟩ := mem_iUnion.1 hyF
        have hX4 : X < 1 / 4 := by
          have h1 : y.1 0 < 1 / 4 := hy4
          rwa [fst_of_mem_upRay hyF] at h1
        have hX1 : (1 / 16 : ℝ) ≤ X := hX
        obtain ⟨t, rfl⟩ : ∃ t, X = 1 / 16 + S * t := ⟨(X - 1 / 16) / S, by field_simp; ring⟩
        have ht : 0 ≤ t := nonneg_of_mul_nonneg_right (by linarith) hSpos
        have htρ : t < ρ := lt_of_mul_lt_mul_left (by linarith : S * t < S * ρ) hSpos.le
        rw [← himage j t ht (by linarith)] at hyF
        obtain ⟨x, hx, rfl⟩ := hyF
        have hxb : x.1 ∈ Metric.ball !₂[2, y₀, z₀] r := by
          rw [fst_of_mem_upRay hx, hlegq, mem_ball_iff_norm, add_sub_cancel_right]
          refine (norm_le_add_abs _).trans_lt ?_
          have h1 : |strandPos n j * t| ≤ t := by
            rw [abs_mul, abs_of_nonneg ht]
            exact mul_le_of_le_one_left ht (abs_strandPos_le j)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, abs_zero,
            abs_of_nonneg ht]
          linarith
        exact ⟨x, (hfan.mem_iff hxb).2 ⟨j, t, ht, by rwa [← hlegq]⟩, hlegO j t ht htρ x hx⟩
  · have hΘq : Θ 1 !₂[2, y₀, z₀] = !₂[1 / 16, a, 0] := by
      obtain ⟨x, hx, hxq⟩ := hA.subset hq
      obtain ⟨j, -⟩ := (hfan.mem_iff (hxq ▸ Metric.mem_ball_self hfan.1)).1 hx
      have h1 : leg j 0 = !₂[2, y₀, z₀] := by
        rw [hlegq]
        ext i
        fin_cases i <;> simp
      rw [← h1, (hlegK j 0 ⟨le_rfl, hρ.le⟩).self_of_nhds, hFleg j 0 (by norm_num)]
      ext i
      fin_cases i
      · simp
      · simp [fanGraph, ← mul_fanSlope]
      · simp
    ext p
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hp4⟩
      by_cases hpO : p ∈ O
      · right
        rw [(hmemO p (hA.subset hp) hpO).2.2 hp]
        exact hΘq
      · rw [hΘ.eq_of_notMem 1 hpO] at hp4 ⊢
        exact .inl ⟨hp, hp4⟩
    · rintro (⟨hp, hp4⟩ | rfl)
      · exact ⟨⟨p, hp, hΘ.eq_of_notMem 1 (hnot p (hA.subset hp) hp4)⟩, hp4⟩
      · refine ⟨⟨_, hq, hΘq⟩, ?_⟩
        show (1 / 16 : ℝ) < 1 / 4
        norm_num

/-- One more vertex in the picture at the bottom. -/
theorem bottomPicture_append (n : ℕ) (w : Fin 3 → List Bool) (v : List Bool) (b : Bool) :
    bottomPicture n w (v ++ [b]) =
      bottomPicture n w v ∪ oriented b (upFan n (vertexPlace v.length)) := by
  rw [bottomPicture, bottomPicture, union_assoc]
  congr 1
  ext x
  simp only [mem_union, mem_iUnion, List.get_eq_getElem]
  constructor
  · rintro ⟨⟨i, hi⟩, hx⟩
    rcases Nat.lt_or_ge i v.length with h | h
    · exact .inl ⟨⟨i, h⟩, by simpa [List.getElem_append_left h] using hx⟩
    · have : i = v.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst this
      exact .inr (by simpa using hx)
  · rintro (⟨⟨i, hi⟩, hx⟩ | hx)
    · exact ⟨⟨i, by simp; omega⟩, by simpa [List.getElem_append_left hi] using hx⟩
    · exact ⟨⟨v.length, by simp⟩, by simpa using hx⟩

/-- One more vertex in the picture at the bottom. -/
theorem bottomVertices_append (v : List Bool) (b : Bool) :
    bottomVertices (v ++ [b]) = bottomVertices v ∪ {!₂[1 / 16, vertexPlace v.length, 0]} := by
  ext p
  constructor
  · rintro ⟨i, hi, rfl⟩
    rcases Nat.lt_or_ge i v.length with h | h
    · exact .inl ⟨i, h, rfl⟩
    · have : i = v.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      exact .inr (this ▸ rfl)
  · rintro (⟨i, hi, rfl⟩ | rfl)
    · exact ⟨i, by simp; omega, rfl⟩
    · exact ⟨v.length, by simp, rfl⟩

/-- The picture at the bottom is away from the place of the next vertex. -/
theorem le_of_mem_bottomPicture {x : TangentPair (𝓡 3) Space} (hx : x ∈ bottomPicture n w v) :
    1 / 2 ≤ |x.1 1 - vertexPlace v.length| := by
  refine le_trans ?_ (le_abs_self _)
  rcases hx with hx | hx
  · obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    rw [oriented_upLine] at hx
    obtain ⟨t, hx⟩ := mem_iUnion.1 hx
    rw [fst_of_mem_upRay hx]
    have h1 := abs_le.1 (abs_strandPos_le j)
    have h2 : -2 ≤ portPlace k := by
      fin_cases k <;> norm_num [portPlace]
    have h3 := Nat.cast_nonneg (α := ℝ) v.length
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, strandPlace, vertexPlace]
    linarith
  · obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    rw [oriented_upFan] at hx
    obtain ⟨j, hx⟩ := mem_iUnion.1 hx
    obtain ⟨t, hx⟩ := mem_iUnion.1 hx
    rw [fst_of_mem_upRay hx]
    have h1 := abs_strandPos_le j
    have h2 : |fan (16 * t - 1)| ≤ 1 := abs_fan_le (by linarith [show (1 / 16 : ℝ) ≤ t from t.2])
    have h3 : |strandPos n j * fan (16 * t - 1)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ h1 (abs_nonneg _) h2
    have h4 : ((i : ℕ) : ℝ) + 1 ≤ v.length := by exact_mod_cast i.2
    have h5 := abs_le.1 h3
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, fanGraph, vertexPlace]
    linarith

end FurtherTheorems.SLnInjective
