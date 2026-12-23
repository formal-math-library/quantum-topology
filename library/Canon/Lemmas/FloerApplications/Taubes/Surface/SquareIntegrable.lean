/-
Decaying functions on a punctured surface are square integrable.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Area
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends
import Canon.Lemmas.VonNeumann.Modular.Kernel

/-!
# Square integrable functions on a punctured surface

A punctured surface is the union of a compact piece and of half-cylinders of circumference one.  So
functions that decay exponentially at the punctures are square integrable.

## Main definition

* `FarFloer.Taubes.endStrip s R`: the part of an end with one value of each angle.

## Main results

* `FarFloer.Taubes.eventually_mem_endStrip`, `FarFloer.Taubes.exists_injOn_endStrip`: it gives each
  point near the puncture once.
* `FarFloer.Taubes.lintegral_lt_top_of_nhds`: integrability is a local property of the closed
  surface.
* `FarFloer.Taubes.exists_setLIntegral_endStrip`: integrals over an end.
* `FarFloer.Taubes.memLp_of_isBigO`: decaying functions are square integrable.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {f : v.Domain → ℂ} {p : v.Domain} {s : ℤˣ}

/-- The part of an end with one value of each angle. -/
def endStrip (s : ℤˣ) (R : ℝ) : Set ℂ := {ζ | R < (s : ℤ) * ζ.re ∧ ζ.im ∈ Ico 0 1}

theorem measurableSet_endStrip (R : ℝ) : MeasurableSet (endStrip s R) :=
  (measurableSet_lt measurable_const (measurable_re.const_mul _)).inter
    (measurable_im measurableSet_Ico)

private theorem units_mul_self (s : ℤˣ) : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
  rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]

/-- The coordinates with angles between zero and one make up a punctured neighbourhood. -/
theorem eventually_mem_endStrip [T1Space v.Domain] (p : v.Domain) (s : ℤˣ) (R : ℝ) :
    ∀ᶠ z in 𝓝[≠] p, z ∈ endMap v p s '' endStrip s R := by
  refine (eventually_nhdsNE_iff s).2 ⟨R, fun x hx t => ?_⟩
  have h1 : Function.Periodic (endMap v p s) I := endMap_add_I v p s
  refine ⟨(s : ℤ) * (x + t * I) - (⌊(s : ℤ) * t⌋ : ℤ) * I, ⟨?_, ?_⟩, h1.sub_int_mul_eq _⟩
  · simpa [← mul_assoc, units_mul_self] using hx
  · have h2 : (((s : ℤ) : ℂ) * (x + t * I) - (⌊(s : ℤ) * t⌋ : ℤ) * I).im =
        Int.fract ((s : ℤ) * t) := by
      rw [← Int.self_sub_floor]
      simp
    rw [h2]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- There the coordinate is injective far out. -/
theorem exists_injOn_endStrip [T1Space v.Domain] (p : v.Domain) (s : ℤˣ) :
    ∃ R, InjOn (endMap v p s) (endStrip s R) := by
  obtain ⟨R, hR⟩ := exists_endMap (p := p) (P := fun _ => True) s (.of_forall fun _ => trivial)
  refine ⟨R, fun ζ hζ ζ' hζ' h => ?_⟩
  obtain ⟨n, hn⟩ := exists_endCoordinate_endMap (hR ζ hζ.1).1
  obtain ⟨m, hm⟩ := exists_endCoordinate_endMap (hR ζ' hζ'.1).1
  rw [h, hm] at hn
  have h1 : ζ'.re = ζ.re := by simpa using congrArg re hn
  have h2 : ζ'.im - m = ζ.im - n := by simpa using congrArg im hn
  have h3 := congrArg Int.fract h2
  rw [Int.fract_sub_intCast, Int.fract_sub_intCast, Int.fract_eq_self.2 hζ.2,
    Int.fract_eq_self.2 hζ'.2] at h3
  exact Complex.ext h1.symm h3.symm

/-- Exponentials are integrable over the strip. -/
theorem lintegral_endStrip_lt_top (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ ζ in endStrip s R, ENNReal.ofReal (Real.exp (-δ * |ζ.re|)) < ⊤ := by
  have h1 : ∫⁻ ζ in endStrip s R, ENNReal.ofReal (Real.exp (-δ * |ζ.re|)) ≤
      ∫⁻ ζ : ℂ, ENNReal.ofReal (Real.exp (-δ * |ζ.re|)) * (Ico (0 : ℝ) 1).indicator 1 ζ.im := by
    rw [← lintegral_indicator (measurableSet_endStrip R)]
    refine lintegral_mono fun ζ => ?_
    by_cases hζ : ζ ∈ endStrip s R
    · rw [indicator_of_mem hζ, indicator_of_mem hζ.2, Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hζ]
      exact zero_le
  refine h1.trans_lt ?_
  have h2 : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-δ * |x|)) := by fun_prop
  have h3 : Measurable ((Ico (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Ico
  have h4 := volume_preserving_equiv_real_prod.lintegral_comp
    ((h2.comp measurable_fst).mul (h3.comp measurable_snd))
  refine (h4.trans (lintegral_prod_mul h2.aemeasurable h3.aemeasurable)).trans_lt ?_
  refine ENNReal.mul_lt_top ?_ ?_
  · exact (TomitaTakesaki.integrable_exp_neg_abs hδ).lintegral_lt_top
  · rw [lintegral_indicator measurableSet_Ico]
    simp

/-- Turns have norm one. -/
theorem norm_exp_turn (k : ℤ) (t : ℝ) : ‖exp (2 * Real.pi * k * t * I)‖ = 1 := by
  rw [← norm_exp_ofReal_mul_I (2 * Real.pi * k * t)]
  push_cast
  rfl

variable [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)

/-- A function is integrable if it is so near each point of the closed surface. -/
theorem lintegral_lt_top_of_nhds [CompactSpace v.Domain] {g : v.Domain → ℝ≥0∞}
    (h : ∀ z, ∃ U ∈ 𝓝 z, ∫⁻ w in {w : surface v | (w : v.Domain) ∈ U}, g w
      ∂(surfaceMetric hX).volume < ⊤) : ∫⁻ w : surface v, g w ∂(surfaceMetric hX).volume < ⊤ := by
  have h1 := isCompact_univ.induction_on (p := fun U : Set v.Domain =>
    ∫⁻ w in {w : surface v | (w : v.Domain) ∈ U}, g w ∂(surfaceMetric hX).volume < ⊤) (by simp)
    (fun U V hUV hV => (lintegral_mono_set fun (w : surface v) hw => hUV hw).trans_lt hV)
    (fun U V hU hV => (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hU, hV⟩))
    fun z _ => by simpa [nhdsWithin_univ] using h z
  simpa using h1

/-- **Integrals over an end.** -/
theorem exists_setLIntegral_endStrip (hp : p ∈ v.punctures) : ∃ R₀, ∀ R ≥ R₀,
    ∀ g : v.Domain → ℝ≥0∞,
      ∫⁻ z in {z : surface v | (z : v.Domain) ∈ endMap v p (σ p) '' endStrip (σ p) R}, g z
        ∂(surfaceMetric hX).volume = ∫⁻ ζ in endStrip (σ p) R, g (endMap v p (σ p) ζ) := by
  obtain ⟨R₁, hR₁, -⟩ := exists_isCoordinate_end hX hp (.of_forall fun _ => trivial)
  obtain ⟨R₂, hR₂⟩ := exists_injOn_endStrip p (σ p)
  refine ⟨max R₁ R₂, fun R hR g => ?_⟩
  rw [hR₁.setLIntegral_image hX (measurableSet_endStrip R)
    (fun ζ hζ => ((le_max_left _ _).trans hR).trans_lt hζ.1)
    (hR₂.mono fun ζ (hζ : ζ ∈ endStrip (σ p) R) =>
      show ζ ∈ endStrip (σ p) R₂ from ⟨((le_max_right _ _).trans hR).trans_lt hζ.1, hζ.2⟩)]
  refine lintegral_congr fun ζ => ?_
  rw [← ofReal_norm, norm_exp_turn, ENNReal.ofReal_one, one_pow, one_mul]

/-- **Decaying functions are square integrable.** -/
theorem memLp_of_isBigO [CompactSpace v.Domain] (hf : ContinuousOn f v.interior)
    (h : ∀ p ∈ v.punctures, ∃ δ > 0, f =O[𝓝[≠] p]
      fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|)) :
    MemLp (fun z : surface v => f z) 2 (surfaceMetric hX).volume := by
  have h1 : Continuous fun z : surface v => f z :=
    hf.comp_continuous continuous_subtype_val fun z => z.2
  refine (memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable).2
    ⟨(h1.norm.pow 2).aestronglyMeasurable, ?_⟩
  refine lintegral_lt_top_of_nhds hX (g := fun z => ‖‖f z‖ ^ 2‖ₑ) fun z => ?_
  by_cases hz : z ∈ v.punctures
  · obtain ⟨δ, hδ, h2⟩ := h z hz
    obtain ⟨C, h3⟩ := h2.bound
    obtain ⟨R, hR⟩ := exists_endMap (σ z) h3
    obtain ⟨R', hR'⟩ := exists_setLIntegral_endStrip hX hz
    set r := max R R'
    have h4 (ζ : ℂ) (hζ : ζ ∈ endStrip (σ z) r) : R < σ z * ζ.re :=
      (le_max_left _ _).trans_lt hζ.1
    have h6 : {w : surface v | (w : v.Domain) ∈
        {w | w ≠ z → w ∈ endMap v z (σ z) '' endStrip (σ z) r}} ⊆
          {w : surface v | (w : v.Domain) ∈ endMap v z (σ z) '' endStrip (σ z) r} :=
      fun w hw => hw fun e => w.2 (e ▸ hz)
    refine ⟨_, eventually_nhdsWithin_iff.1 (eventually_mem_endStrip z (σ z) r),
      (lintegral_mono_set h6).trans_lt ?_⟩
    rw [hR' r (le_max_right _ _) fun z => ‖‖f z‖ ^ 2‖ₑ]
    refine (setLIntegral_mono' (measurableSet_endStrip r) fun ζ hζ => ?_).trans_lt
      ((lintegral_const_mul' (ENNReal.ofReal (C ^ 2)) _ ENNReal.ofReal_ne_top).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (lintegral_endStrip_lt_top (s := σ z) r (mul_pos two_pos hδ))))
    have h7 := (hR ζ (h4 ζ hζ)).2.2
    obtain ⟨n, hn⟩ := exists_endCoordinate_endMap (hR ζ (h4 ζ hζ)).1
    have h8 : (ζ - n * I).re = ζ.re := by simp
    rw [hn, h8, Real.norm_of_nonneg (Real.exp_pos _).le] at h7
    have h10 : Real.exp (-(2 * δ) * |ζ.re|) = Real.exp (-δ * |ζ.re|) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [← ofReal_norm, norm_pow, norm_norm, h10, ← ENNReal.ofReal_mul (sq_nonneg C), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h7 2)
  · have h2 := (hf.continuousAt (isOpen_punctured.mem_nhds hz)).norm.eventually_le_const
      (lt_add_one _)
    obtain ⟨U, hU, h3⟩ := (surfaceMetric hX).volume.finiteAt_nhds (⟨z, hz⟩ : surface v)
    refine ⟨_, h2.and ((surface v).2.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hU),
      (setLIntegral_mono (g := fun _ => ENNReal.ofReal ((‖f z‖ + 1) ^ 2)) measurable_const
        fun w hw => ?_).trans_lt ?_⟩
    · rw [← ofReal_norm, norm_pow, norm_norm]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hw.1 2)
    · rw [setLIntegral_const]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono fun w hw => ?_).trans_lt h3)
      obtain ⟨w', hw', e⟩ := hw.2
      exact Subtype.ext e ▸ hw'

end FarFloer.Taubes
