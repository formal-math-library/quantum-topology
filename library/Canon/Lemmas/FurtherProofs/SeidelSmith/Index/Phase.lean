/-
Changes of the argument of a function on the strip.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.CR.ArgLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting

/-!
# Phases on the strip

A continuous function without zeros on the strip that turns at the ends, as a function of `s`, with
constant speeds, has on its edges changes of the argument whose difference is the difference of
these speeds.

## Main results

* `SeidelSmith.StripIndex.tendsto_argument_jump`: the turn at one end.
* `SeidelSmith.StripIndex.speed_sub_speed`: the comparison.
-/

open Set Filter HeegaardFloer Complex
open scoped Topology

noncomputable section

namespace SeidelSmith.StripIndex

/-- A continuous function without zeros on the strip has a continuous argument. -/
theorem exists_argument_strip {c : ℝ × ℝ → ℂ} (hc : ContinuousOn c strip)
    (h0 : ∀ q ∈ strip, c q ≠ 0) :
    ∃ α : ℝ × ℝ → ℝ, ContinuousOn α strip ∧ ∀ q ∈ strip, c q = ‖c q‖ * exp (α q * I) := by
  classical
  have hK : Convex ℝ strip := (convex_Icc 0 1).prod convex_univ
  have hmem : ((0, 0) : ℝ × ℝ) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have : ContractibleSpace strip := hK.contractibleSpace ⟨_, hmem⟩
  have : LocallyPathConnectedSpace strip := hK.locallyPathConnectedSpace
  obtain ⟨L, hL, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨strip.domRestrict c, continuousOn_iff_continuous_domRestrict.1 hc⟩ (a₀ := ⟨_, hmem⟩)
    (e₀ := log (c (0, 0))) (exp_log (h0 _ hmem)) fun a => h0 a a.2
  refine ⟨fun x => if h : x ∈ strip then (L ⟨x, h⟩).im else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_im.comp L.continuous).congr fun a => by simp [a.2]
  · have h : exp (L ⟨x, hx⟩) = c x := congrFun hL.2 ⟨x, hx⟩
    simp only [dif_pos hx]
    rw [← h, norm_exp, ofReal_exp, ← exp_add, re_add_im]

/-- **The turn at an end.** If a function tends, uniformly in `s`, to a constant turned with the
speed `Φ`, the change of its argument across the strip tends to `Φ`. -/
theorem tendsto_argument_jump {c : ℝ × ℝ → ℂ} {α : ℝ × ℝ → ℝ} (hc : ContinuousOn c strip)
    (hα : ContinuousOn α strip) (hcα : ∀ q ∈ strip, c q = ‖c q‖ * exp (α q * I)) {C : ℂ}
    (hC : C ≠ 0) {Φ : ℝ} {l : Filter ℝ}
    (h : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖c (s, t) - C * exp ((s * Φ : ℝ) * I)‖ ≤ ε) :
    Tendsto (fun t => α (1, t) - α (0, t)) l (𝓝 Φ) := by
  have hCn : 0 < ‖C‖ := norm_pos_iff.2 hC
  set v : ℝ → ℝ → ℂ := fun t s => c (s, t) / (C * exp ((s * Φ : ℝ) * I)) with hv
  have hne : ∀ s : ℝ, C * exp ((s * Φ : ℝ) * I) ≠ 0 := fun s => mul_ne_zero hC (exp_ne_zero _)
  have hnorm : ∀ s : ℝ, ‖C * exp ((s * Φ : ℝ) * I)‖ = ‖C‖ := fun s => by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
  have hv1 : ∀ ε > 0, ∀ᶠ t in l, ∀ s ∈ Icc (0 : ℝ) 1, ‖v t s - 1‖ ≤ ε := fun ε hε => by
    filter_upwards [h (ε * ‖C‖) (by positivity)] with t ht s hs
    have e : v t s - 1 = (c (s, t) - C * exp ((s * Φ : ℝ) * I)) / (C * exp ((s * Φ : ℝ) * I)) := by
      simp only [hv, sub_div, div_self (hne s)]
    rw [e, norm_div, hnorm, div_le_iff₀ hCn]
    exact ht s hs
  have hlim : ∀ s ∈ Icc (0 : ℝ) 1, Tendsto (fun t => (v t s).arg) l (𝓝 0) := fun s hs => by
    have h1 : Tendsto (fun t => v t s) l (𝓝 1) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hv1 (ε / 2) (by positivity)] with t ht
      rw [dist_eq_norm]
      linarith [ht s hs]
    have h2 := ((continuousAt_arg (x := 1) (by simp)).tendsto).comp h1
    rwa [arg_one] at h2
  have key : ∀ᶠ t in l, α (1, t) - α (0, t) = Φ + ((v t 1).arg - (v t 0).arg) := by
    filter_upwards [hv1 (1 / 2) (by norm_num)] with t ht
    have hmem : ∀ s : Icc (0 : ℝ) 1, ((s : ℝ), t) ∈ strip := fun s => ⟨s.2, mem_univ _⟩
    have hcs : Continuous fun s : Icc (0 : ℝ) 1 => c (s, t) :=
      hc.comp_continuous (by fun_prop) hmem
    have hvc : Continuous fun s : Icc (0 : ℝ) 1 => v t s := by
      refine hcs.div ?_ fun s => hne s
      fun_prop
    have hslit : ∀ s : Icc (0 : ℝ) 1, v t s ∈ slitPlane := fun s => by
      refine Or.inl ?_
      have h1 := (abs_re_le_norm (v t s - 1)).trans (ht s s.2)
      rw [sub_re, one_re] at h1
      linarith [(abs_le.1 h1).1]
    have harg : Continuous fun s : Icc (0 : ℝ) 1 => (v t s).arg :=
      continuous_iff_continuousAt.2 fun s =>
        (continuousAt_arg (hslit s)).comp (f := fun s : Icc (0 : ℝ) 1 => v t s) hvc.continuousAt
    have h1 := FloerAnalysis.CR.sub_eq_sub_of_real_mul
      (α := fun s : Icc (0 : ℝ) 1 => α (s, t))
      (β := fun s : Icc (0 : ℝ) 1 => (s : ℝ) * Φ + (v t s).arg + C.arg)
      (hα.comp_continuous (by fun_prop) hmem) (by fun_prop) (fun s => ⟨1, ?_⟩)
      ⟨1, right_mem_Icc.2 zero_le_one⟩ ⟨0, left_mem_Icc.2 zero_le_one⟩
    · simp only at h1
      rw [h1]
      ring
    · have e1 : c (s, t) = v t s * (C * exp ((s * Φ : ℝ) * I)) := by
        simp only [hv, div_mul_cancel₀ _ (hne _)]
      have e2 := hcα _ (hmem s)
      have hn : ‖c ((s : ℝ), t)‖ = ‖v t s‖ * ‖C‖ := by rw [e1, norm_mul, hnorm]
      have hvn : ‖v t s‖ ≠ 0 := norm_ne_zero_iff.2 (slitPlane_ne_zero (hslit s))
      have hprod : ((‖v t s‖ * ‖C‖ : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (mul_ne_zero hvn hCn.ne')
      have e3 : ((‖v t s‖ * ‖C‖ : ℝ) : ℂ) * exp (α (s, t) * I) =
          v t s * (C * exp ((s * Φ : ℝ) * I)) := by
        rw [← hn]
        exact e2.symm.trans e1
      refine mul_left_cancel₀ hprod (e3.trans ?_)
      conv_lhs => rw [← norm_mul_exp_arg_mul_I (v t s), ← norm_mul_exp_arg_mul_I C]
      push_cast
      rw [add_mul, add_mul, exp_add, exp_add]
      ring
  refine Tendsto.congr' (key.mono fun t ht => ht.symm) ?_
  have := (tendsto_const_nhds (x := Φ)).add
    ((hlim 1 (right_mem_Icc.2 zero_le_one)).sub (hlim 0 (left_mem_Icc.2 zero_le_one)))
  simpa using this

/-- **Speeds at the ends and phases on the edges.** A continuous function without zeros on the
strip that is a real multiple of `exp (i f₀)` and `exp (i f₁)` on the two edges and turns with the
speeds `Φm` and `Φp` at the ends. -/
theorem speed_sub_speed {c : ℝ × ℝ → ℂ} (hc : ContinuousOn c strip) (h0 : ∀ q ∈ strip, c q ≠ 0)
    {f₀ f₁ : ℝ → ℝ} (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (h₀ : ∀ t, ∃ r : ℝ, c (0, t) = r * exp (f₀ t * I))
    (h₁ : ∀ t, ∃ r : ℝ, c (1, t) = r * exp (f₁ t * I)) {f₀m f₀p f₁m f₁p : ℝ}
    (hf₀m : Tendsto f₀ atBot (𝓝 f₀m)) (hf₀p : Tendsto f₀ atTop (𝓝 f₀p))
    (hf₁m : Tendsto f₁ atBot (𝓝 f₁m)) (hf₁p : Tendsto f₁ atTop (𝓝 f₁p)) {Cm Cp : ℂ}
    (hCm : Cm ≠ 0) (hCp : Cp ≠ 0) {Φm Φp : ℝ}
    (hm : ∀ ε > 0, ∀ᶠ t in atBot, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖c (s, t) - Cm * exp ((s * Φm : ℝ) * I)‖ ≤ ε)
    (hp : ∀ ε > 0, ∀ᶠ t in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖c (s, t) - Cp * exp ((s * Φp : ℝ) * I)‖ ≤ ε) :
    Φp - Φm = f₁p - f₁m - (f₀p - f₀m) := by
  obtain ⟨α, hα, hcα⟩ := exists_argument_strip hc h0
  have edge : ∀ {a : ℝ} {f : ℝ → ℝ}, a ∈ Icc (0 : ℝ) 1 → Continuous f →
      (∀ t, ∃ r : ℝ, c (a, t) = r * exp (f t * I)) → ∀ t t', α (a, t) - α (a, t') = f t - f t' := by
    intro a f ha hf h
    have hmem : ∀ t : ℝ, (a, t) ∈ strip := fun t => ⟨ha, mem_univ _⟩
    refine FloerAnalysis.CR.sub_eq_sub_of_real_mul (α := fun t => α (a, t))
      (hα.comp_continuous (by fun_prop) hmem) hf fun t => ?_
    obtain ⟨r, hr⟩ := h t
    refine ⟨r / ‖c (a, t)‖, ?_⟩
    have hn : (‖c (a, t)‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 _ (hmem t)))
    have e := hcα _ (hmem t)
    rw [ofReal_div, div_mul_eq_mul_div, eq_div_iff hn, mul_comm, ← e, hr]
  have e0 := edge (left_mem_Icc.2 zero_le_one) hf₀ h₀
  have e1 := edge (right_mem_Icc.2 zero_le_one) hf₁ h₁
  have hlim := (tendsto_argument_jump hc hα hcα hCp hp).sub
    ((tendsto_argument_jump hc hα hcα hCm hm).comp tendsto_neg_atTop_atBot)
  refine tendsto_nhds_unique hlim ?_
  refine ((hf₁p.sub (hf₁m.comp tendsto_neg_atTop_atBot)).sub
    (hf₀p.sub (hf₀m.comp tendsto_neg_atTop_atBot))).congr fun t => ?_
  simp only [Function.comp_apply]
  linarith [e0 t (-t), e1 t (-t)]

end SeidelSmith.StripIndex
