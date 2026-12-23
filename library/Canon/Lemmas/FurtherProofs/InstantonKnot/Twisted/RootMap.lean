/-
The phases of two functions without zeros as a map to the torus.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexCharts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.FlatBundle
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Cover
import Canon.Lemmas.Topology.LogPieces

/-!
# The phases of two functions as a map to the torus

On charts with convex domains two functions without zeros have continuous phases, and these are the
first two coordinates of a map to the torus.  If the functions have values in the circle, then the
flat bundle of this map is marked by the curve on which both are one.

## Main definition

* `FurtherProofs.InstantonKnot.TorusMap.IsPhase`: the coordinates are the phases.

## Main results

* `FurtherProofs.InstantonKnot.TorusMap.exists_isPhase`: the phases exist.
* `FurtherProofs.InstantonKnot.TorusMap.IsPhase.isMarking_cornerLift`: the marking.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter InstantonWeb GaugeAnalysis.ConvexCharts GaugeAnalysis.Marking GaugeAnalysis.TwistedTorus

noncomputable section

namespace FurtherProofs.InstantonKnot.TorusMap

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} {Θ : TorusMap A}
  {a : PropertyP.RootData (Fin 2) M} {i : A.Index} {x : Coord n}

/-- The first two coordinates of a map to the torus are the phases of two functions. -/
def IsPhase (Θ : TorusMap A) (a : PropertyP.RootData (Fin 2) M) : Prop :=
  ∀ i, ∀ x ∈ A.domain i, ∀ k : Fin 2, a.toFun k (A.chart i x) =
    ‖a.toFun k (A.chart i x)‖ * Circle.exp (2 * π * Θ.toFun i x k.castSucc)

/-- **Phases exist** on charts with convex domains. -/
theorem exists_isPhase (hA : ∀ i, Convex ℝ (A.domain i)) (a : PropertyP.RootData (Fin 2) M) :
    ∃ Θ : TorusMap A, Θ.IsPhase a := by
  have h : ∀ (i : A.Index) (k : Fin 2), ∃ l : Coord n → ℂ, ContinuousOn l (A.domain i) ∧
      ∀ x ∈ A.domain i, Complex.exp (l x) = a.toFun k (A.chart i x) := fun i k => by
    rcases (A.domain i).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
    · exact ⟨0, by simp [h], by simp [h]⟩
    · exact Complex.exists_continuousOn_log_of_starConvex ((hA i).starConvex hx₀) hx₀
        ((a.continuous_toFun k).comp_continuousOn (A.continuousOn_chart i)) fun _ _ => a.ne_zero k _
  choose l hl hle using h
  have hint : ∀ (i j : A.Index) (x y : Coord n), x ∈ A.domain i → y ∈ A.domain j →
      A.chart i x = A.chart j y → ∀ k, ∃ m : ℤ,
        (l j k y).im / (2 * π) - (l i k x).im / (2 * π) = m := fun i j x y hx hy h k => by
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hle j k y hy).trans ((congrArg _ h.symm).trans (hle i k x hx).symm))
    refine ⟨m, ?_⟩
    have h1 := congrArg Complex.im hm
    simp at h1
    field_simp
    linarith
  refine ⟨⟨fun i x => !₂[(l i 0 x).im / (2 * π), (l i 1 x).im / (2 * π), 0], fun i => ?_, ?_⟩, ?_⟩
  · refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun k => ?_)
    fin_cases k
    · exact (Complex.continuous_im.comp_continuousOn (hl i 0)).div_const _
    · exact (Complex.continuous_im.comp_continuousOn (hl i 1)).div_const _
    · exact continuousOn_const
  · intro i j x y hx hy h k
    fin_cases k
    · exact hint i j x y hx hy h 0
    · exact hint i j x y hx hy h 1
    · exact ⟨0, by simp⟩
  · intro i x hx k
    have h1 : ∀ z : ℂ, Complex.exp z = ‖Complex.exp z‖ * Circle.exp (2 * π * (z.im / (2 * π))) :=
      fun z => by
        rw [mul_div_cancel₀ _ (by positivity), Circle.coe_exp, Complex.norm_exp, Complex.ofReal_exp,
          ← Complex.exp_add, Complex.re_add_im]
    rw [← hle i k x hx]
    fin_cases k
    · exact h1 _
    · exact h1 _

namespace IsPhase

variable (h : Θ.IsPhase a)
include h

/-- Near a point the phase is that of the quotient of two values. -/
theorem eventuallyEq (hx : x ∈ A.domain i) (k : Fin 2) : (fun y => Θ.toFun i y k.castSucc) =ᶠ[𝓝 x]
    fun y => Θ.toFun i x k.castSucc +
      (Complex.log (a.toFun k (A.chart i y) / a.toFun k (A.chart i x))).im / (2 * π) := by
  have hc : ContinuousAt (fun y => Θ.toFun i y k.castSucc) x :=
    (PiLp.continuous_apply 2 _ _).continuousAt.comp (Θ.continuousAt hx)
  filter_upwards [hc.eventually_mem (Metric.ball_mem_nhds _ (half_pos one_pos)),
    (A.isOpen_domain i).mem_nhds hx] with y hy hyi
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have h1 := abs_lt.1 hy
  have hr (z : Coord n) : 0 < ‖a.toFun k (A.chart i z)‖ := norm_pos_iff.2 (a.ne_zero k _)
  have h2 : a.toFun k (A.chart i y) / a.toFun k (A.chart i x) =
      (‖a.toFun k (A.chart i y)‖ / ‖a.toFun k (A.chart i x)‖ : ℝ) *
        Complex.exp ((2 * π * (Θ.toFun i y k.castSucc - Θ.toFun i x k.castSucc) : ℝ) *
          Complex.I) := by
    conv_lhs => rw [h i y hyi k, h i x hx k, Circle.coe_exp, Circle.coe_exp]
    rw [mul_sub, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_div]
    ring
  rw [h2, Complex.log_im, Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I
    (div_pos (hr y) (hr x)) ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩]
  field_simp
  ring

/-- A function is positive where its phase is an integer. -/
theorem eq_norm_iff (hx : x ∈ A.domain i) (k : Fin 2) :
    a.toFun k (A.chart i x) = ‖a.toFun k (A.chart i x)‖ ↔
      Θ.toFun i x ∉ offInteger k.castSucc := by
  have hr : (‖a.toFun k (A.chart i x)‖ : ℂ) ≠ 0 := by simpa using a.ne_zero k _
  conv_lhs => rw [h i x hx k]
  simp only [norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one]
  rw [mul_eq_left₀ hr, Circle.coe_eq_one, Circle.exp_eq_one]
  simp only [offInteger, mem_ofPred_eq, not_forall, not_not]
  refine exists_congr fun m => ?_
  rw [mul_comm (m : ℝ)]
  exact mul_right_inj' (by positivity)

variable (ha : ∀ k m, ‖a.toFun k m‖ = 1)
include ha

/-- A function with values in the circle as the exponential of its phase. -/
theorem eq_exp (hx : x ∈ A.domain i) (k : Fin 2) :
    a.toFun k (A.chart i x) = Circle.exp (2 * π * Θ.toFun i x k.castSucc) := by
  rw [h i x hx k, ha, Complex.ofReal_one, one_mul]

/-- Two functions with values in the circle are one where their phases are integers. -/
theorem mem_iff (i : A.Index) (x : Coord n) (hx : x ∈ A.domain i) :
    A.chart i x ∈ {m | ∀ k, a.toFun k m = 1} ↔
      Θ.toFun i x ∉ offInteger 0 ∧ Θ.toFun i x ∉ offInteger 1 := by
  have h1 (k : Fin 2) := h.eq_norm_iff hx k
  simp only [ha, Complex.ofReal_one] at h1
  rw [mem_ofPred_eq, Fin.forall_fin_two, h1, h1]
  rfl

/-- **The marking** of the flat bundle by the curve on which both functions are one, if they have a
continuous section through each of its points. -/
theorem isMarking_cornerLift (hA : ∀ i, Convex ℝ (A.domain i))
    (hc : ∀ m, (∀ k, a.toFun k m = 1) → IsCodimTwoAt n (univ \ ∅) {m | ∀ k, a.toFun k m = 1} m)
    (hs : ∀ m, (∀ k, a.toFun k m = 1) → ∃ s : (Fin 2 → ℝ) → M, s 0 = m ∧ ∀ᶠ v in 𝓝 0,
      ContinuousAt s v ∧ ∀ k, a.toFun k (s v) = Circle.exp (2 * π * v k)) :
    (Θ.cornerLift (h.mem_iff ha)).IsMarking univ {m | ∀ k, a.toFun k m = 1} := by
  refine Θ.isMarking_cornerLift _ hc fun m hm => ?_
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
  obtain ⟨s, hs0, hs⟩ := hs _ hm
  have hinj := injOn_chart (hA i) fun y hy => isFree_of_mem_domain hy
  have him : A.chart i x ∈ A.chart i '' A.domain i := ⟨x, hx, rfl⟩
  set u₀ := (Θ.toFun i x 0, Θ.toFun i x 1) with hu₀
  let v : ℝ × ℝ → Fin 2 → ℝ := fun u => ![u.1 - Θ.toFun i x 0, u.2 - Θ.toFun i x 1]
  have hv0 : v u₀ = 0 := by
    funext k
    fin_cases k <;> simp [v, hu₀]
  have hv : Tendsto v (𝓝 u₀) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ hv0
  have hsv : Tendsto (fun u => s (v u)) (𝓝 u₀) (𝓝 (A.chart i x)) :=
    (hs0 ▸ hs.self_of_nhds.1.tendsto).comp hv
  have hc : Tendsto (fun u => inv A i (s (v u))) (𝓝 u₀) (𝓝 x) :=
    (inv_chart hinj hx ▸ (continuousAt_inv hinj him).tendsto).comp hsv
  have hd (k : Fin 2) : Tendsto (fun u => |Θ.toFun i (inv A i (s (v u))) k.castSucc - v u k -
      Θ.toFun i x k.castSucc|) (𝓝 u₀) (𝓝 0) := by
    have h1 := (((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) k.castSucc).tendsto _).comp
      ((Θ.continuousAt hx).tendsto.comp hc)).sub
        (((continuous_apply k).tendsto _).comp hv)).sub_const (Θ.toFun i x k.castSucc)).abs
    simpa using h1
  have hc0 : inv A i (s (v u₀)) = x := by rw [hv0, hs0, inv_chart hinj hx]
  refine ⟨i, x, hx, rfl, fun u => inv A i (s (v u)), hc0, ?_⟩
  filter_upwards [hv.eventually hs, (hd 0).eventually_lt_const one_pos,
    (hd 1).eventually_lt_const one_pos,
    hsv.eventually ((A.isOpen_image i _ (A.isOpen_domain i) Subset.rfl).mem_nhds him)]
    with u hu h0 h1 hui
  have key {r q t : ℝ} {l l' : ℤ} (h1 : q = r + l) (h2 : t = l') (h3 : |r - q - t| < 1) :
      r = q + t := by
    rw [h1, h2, sub_add_cancel_left, ← Int.cast_neg, ← Int.cast_sub, ← Int.cast_abs] at h3
    have h4 : -l - l' = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [h1, h2, ← sub_eq_zero.1 h4, Int.cast_neg, add_neg_cancel_right]
  have hk (k : Fin 2) (h0 : |Θ.toFun i (inv A i (s (v u))) k.castSucc - v u k -
      Θ.toFun i x k.castSucc| < 1) :
      Θ.toFun i (inv A i (s (v u))) k.castSucc = v u k + Θ.toFun i x k.castSucc := by
    have h2 := h.eq_exp ha (inv_spec hui).1 k
    rw [(inv_spec hui).2, hu.2 k, Circle.coe_inj, Circle.exp_eq_exp] at h2
    obtain ⟨l, hl⟩ := h2
    obtain ⟨l', hl'⟩ : ∃ l' : ℤ, Θ.toFun i x k.castSucc = l' := by
      simpa [offInteger] using (h.eq_norm_iff hx k).1 (by simp [hm k])
    have h3 : v u k = Θ.toFun i (inv A i (s (v u))) k.castSucc + l :=
      mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by rw [hl]; ring)
    exact key h3 hl' h0
  exact ⟨ContinuousAt.comp (f := fun u => s (v u)) (continuousAt_inv hinj hui)
    (ContinuousAt.comp hu.1 (by fun_prop)), (hk 0 h0).trans (sub_add_cancel _ _),
      (hk 1 h1).trans (sub_add_cancel _ _)⟩

end IsPhase

end FurtherProofs.InstantonKnot.TorusMap
