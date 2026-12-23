/-
Skew forms on the sphere and on the Klein bottle in space-time.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Canon.Lemmas.FurtherNotions.FoamSeams.KleinBottle

/-!
# Skew forms on two surfaces in space-time

A surface is orientable when a continuous field of skew forms is non-zero on any two independent
tangent vectors.  The round sphere has such a field and the Klein bottle has none.

## Main results

* `FurtherNotions.FoamSeams.isConnected_kleinSet`: the Klein bottle is connected.
* `FurtherNotions.FoamSeams.exists_reversing_frame`: a loop that reverses orientation.
* `FurtherNotions.FoamSeams.exists_eq_zero_kleinSet`: skew forms on the Klein bottle vanish somewhere.
* `FurtherNotions.FoamSeams.exists_ne_zero_sphereSet`: a field of skew forms on the sphere.
-/

open Set Filter Topology InstantonWeb
open InstantonWeb.FoamSphere (vec vec_zero vec_one vec_two event_ext sphereSet)

noncomputable section

namespace FurtherNotions.FoamSeams

/-- The velocity of a curve in a set is tangent to the set. -/
theorem mem_tangentConeAt_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {γ : ℝ → E} {v : E} {s : ℝ} (hγ : ∀ s, γ s ∈ S) (h : HasDerivAt γ v s) :
    v ∈ tangentConeAt ℝ S (γ s) := by
  have h1 := h.hasFDerivAt.hasFDerivWithinAt (s := univ).mapsTo_tangent_cone
    (show (1 : ℝ) ∈ tangentConeAt ℝ univ s by rw [tangentConeAt_univ]; trivial)
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1
  exact tangentConeAt_mono (image_subset_iff.2 fun s _ => hγ s) h1

/-- A function that is constant on a set has derivative zero along its tangent vectors. -/
theorem apply_eq_zero_of_mem_tangentConeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x v : E} {c : ℝ} (hf : ∀ y ∈ S, f y = c)
    (hx : x ∈ S) (h : HasFDerivAt f f' x) (hv : v ∈ tangentConeAt ℝ S x) : f' v = 0 := by
  have h1 := h.hasFDerivWithinAt (s := S).mapsTo_tangent_cone hv
  refine tangentConeAt_subset_zero (𝕜 := ℝ) (fun ha => ?_) h1
  obtain ⟨_, ⟨-, y, hy, rfl⟩, hne⟩ := accPt_iff_nhds.1 ha univ univ_mem
  exact hne ((hf y hy).trans (hf x hx).symm)

/-! ### The Klein bottle -/

/-- The outer circle of the bottle. -/
def outerCircle (s : ℝ) : SpaceTime := tube (s, vec 0 (1 / 8) 0)

/-- The velocity of the outer circle. -/
def alongCircle (s : ℝ) : SpaceTime := (-(3 / 8 * Real.sin s), vec (3 / 8 * Real.cos s) 0 0)

/-- The velocity across the outer circle. -/
def acrossCircle (s : ℝ) : SpaceTime :=
  (0, vec 0 (1 / 8 * Real.cos (s / 2)) (1 / 8 * Real.sin (s / 2)))

theorem tube_mem_kleinSet (s φ : ℝ) : tube (s, vec φ (1 / 8) 0) ∈ kleinSet :=
  (tube_mem_kleinSet_iff (by norm_num) (by norm_num)).2 ⟨rfl, rfl⟩

/-- The tube over the small circles, in coordinates. -/
theorem tube_eq (s φ : ℝ) : tube (s, vec φ (1 / 8) 0) =
    ((1 / 4 + 1 / 8 * Real.cos φ) * Real.cos s + 1 / 2,
      vec ((1 / 4 + 1 / 8 * Real.cos φ) * Real.sin s) (1 / 8 * Real.sin φ * Real.cos (s / 2))
        (1 / 8 * Real.sin φ * Real.sin (s / 2))) := by
  have e (a b : ℝ) : ((a : ℂ) * Complex.exp (b * Complex.I)).re = a * Real.cos b ∧
      ((a : ℂ) * Complex.exp (b * Complex.I)).im = a * Real.sin b := by
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  have h2 : tubeSecond (s, vec φ (1 / 8) 0) =
      ((1 / 8 * Real.sin φ : ℝ) : ℂ) * Complex.exp ((s / 2 : ℝ) * Complex.I) := by
    rw [tubeSecond]
    simp
  rw [tube, ofCoords, h2, (e _ _).1, (e _ _).2, tubeFirst, (e _ _).1, (e _ _).2]
  rfl

/-- The bottle is connected. -/
theorem isConnected_kleinSet : IsConnected kleinSet := by
  have e : kleinSet = range fun p : ℝ × ℝ => tube (p.1, vec p.2 (1 / 8) 0) := by
    refine Subset.antisymm (fun q hq => ?_) (range_subset_iff.2 fun p => tube_mem_kleinSet p.1 p.2)
    obtain ⟨u, hu, h1, h2⟩ := exists_tube_eq hq
    exact ⟨(u.1, u.2 0), by rw [← hu]; exact congrArg tube (event_ext rfl rfl h1.symm h2.symm)⟩
  rw [e]
  refine isConnected_range ?_
  simp only [tube_eq]
  exact Continuous.prodMk (by fun_prop) ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))

/-- The velocity of a curve of events. -/
theorem hasDerivAt_event {f a b c : ℝ → ℝ} {f' a' b' c' s : ℝ} (hf : HasDerivAt f f' s)
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s) :
    HasDerivAt (fun s => ((f s, vec (a s) (b s) (c s)) : SpaceTime)) (f', vec a' b' c') s :=
  hf.prodMk ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption))

/-- A curve of events is continuous when its coordinates are. -/
theorem continuous_event {f a b c : ℝ → ℝ} (hf : Continuous f) (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) :
    Continuous fun s => ((f s, vec (a s) (b s) (c s)) : SpaceTime) :=
  hf.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> assumption))

/-- **A frame of tangent vectors that is carried along the outer circle comes back with the
opposite orientation.** -/
theorem exists_reversing_frame : ∃ γ u w : ℝ → SpaceTime, Continuous γ ∧ Continuous u ∧
    Continuous w ∧ (∀ s, γ s ∈ kleinSet ∧ u s ∈ tangentConeAt ℝ kleinSet (γ s) ∧
      w s ∈ tangentConeAt ℝ kleinSet (γ s) ∧ LinearIndependent ℝ ![u s, w s]) ∧
    ∃ p, γ p = γ 0 ∧ u p = u 0 ∧ w p = -w 0 := by
  refine ⟨outerCircle, alongCircle, acrossCircle, ?_, ?_, ?_, fun s => ⟨tube_mem_kleinSet s 0, ?_,
    ?_, ?_⟩, 2 * Real.pi, ?_, ?_, ?_⟩
  · unfold outerCircle
    simp only [tube_eq]
    exact continuous_event (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact continuous_event (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact continuous_event (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · refine mem_tangentConeAt_of_hasDerivAt (γ := outerCircle) (fun s => tube_mem_kleinSet s 0) ?_
    have h : outerCircle = fun s => ((3 / 8 * Real.cos s + 1 / 2, vec (3 / 8 * Real.sin s) 0 0) :
        SpaceTime) := by
      funext s
      rw [outerCircle, tube_eq]
      exact event_ext (by norm_num) (by norm_num) (by simp) (by simp)
    rw [h]
    have := hasDerivAt_event (((Real.hasDerivAt_cos s).const_mul (3 / 8)).add_const (1 / 2))
      ((Real.hasDerivAt_sin s).const_mul (3 / 8)) (hasDerivAt_const s 0) (hasDerivAt_const s 0)
    rwa [mul_neg] at this
  · refine mem_tangentConeAt_of_hasDerivAt (γ := fun φ => tube (s, vec φ (1 / 8) 0)) (s := 0)
      (fun φ => tube_mem_kleinSet s φ) ?_
    simp only [tube_eq]
    have := hasDerivAt_event
      (((((Real.hasDerivAt_cos 0).const_mul (1 / 8)).const_add (1 / 4)).mul_const
        (Real.cos s)).add_const (1 / 2))
      ((((Real.hasDerivAt_cos 0).const_mul (1 / 8)).const_add (1 / 4)).mul_const (Real.sin s))
      (((Real.hasDerivAt_sin 0).const_mul (1 / 8)).mul_const (Real.cos (s / 2)))
      (((Real.hasDerivAt_sin 0).const_mul (1 / 8)).mul_const (Real.sin (s / 2)))
    simpa [acrossCircle] using this
  · rw [LinearIndependent.pair_iff]
    intro a b h
    have h0 : a * -(3 / 8 * Real.sin s) + b * 0 = 0 := congrArg Prod.fst h
    have h1 : a * (3 / 8 * Real.cos s) + b * 0 = 0 := congrArg (fun q : SpaceTime => q.2 0) h
    have h2 : a * 0 + b * (1 / 8 * Real.cos (s / 2)) = 0 :=
      congrArg (fun q : SpaceTime => q.2 1) h
    have h3 : a * 0 + b * (1 / 8 * Real.sin (s / 2)) = 0 :=
      congrArg (fun q : SpaceTime => q.2 2) h
    constructor
    · linear_combination 8 / 3 * (Real.cos s * h1 - Real.sin s * h0) -
        a * Real.cos_sq_add_sin_sq s
    · linear_combination 8 * (Real.cos (s / 2) * h2 + Real.sin (s / 2) * h3) -
        b * Real.cos_sq_add_sin_sq (s / 2)
  · rw [outerCircle, outerCircle, tube_eq, tube_eq]
    exact event_ext (by simp) (by simp) (by simp) (by simp)
  · exact event_ext (by simp [alongCircle]) (by simp [alongCircle]) rfl rfl
  · exact event_ext (by simp [acrossCircle]) (by simp [acrossCircle]) (by simp [acrossCircle])
      (by simp [acrossCircle])

/-- **Every continuous field of bilinear forms on the bottle vanishes on two independent tangent
vectors somewhere.** -/
theorem exists_eq_zero_kleinSet {o : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ}
    (ho : ContinuousOn o kleinSet) : ∃ q ∈ kleinSet, ∃ u ∈ tangentConeAt ℝ kleinSet q,
      ∃ w ∈ tangentConeAt ℝ kleinSet q, LinearIndependent ℝ ![u, w] ∧ o q u w = 0 := by
  obtain ⟨γ, u, w, hγ, hu, hw, h, p, e1, e2, e3⟩ := exists_reversing_frame
  have hc : Continuous fun s => o (γ s) (u s) (w s) :=
    ((ho.comp_continuous hγ fun s => (h s).1).clm_apply hu).clm_apply hw
  have hp : o (γ p) (u p) (w p) = -o (γ 0) (u 0) (w 0) := by rw [e1, e2, e3, map_neg]
  obtain ⟨s, hs⟩ : (0 : ℝ) ∈ range fun s => o (γ s) (u s) (w s) := by
    rcases le_total (o (γ 0) (u 0) (w 0)) 0 with h0 | h0
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨0, h0⟩ ⟨p, by rw [hp]; linarith⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨p, by rw [hp]; linarith⟩ ⟨0, h0⟩
  exact ⟨γ s, (h s).1, u s, (h s).2.1, w s, (h s).2.2.1, (h s).2.2.2, hs⟩

/-! ### The round sphere -/

/-- The skew form `ℓ ∧ m` of two linear forms. -/
def wedge (l m : SpaceTime →L[ℝ] ℝ) : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ :=
  l.smulRight m - m.smulRight l

theorem wedge_apply (l m : SpaceTime →L[ℝ] ℝ) (u w : SpaceTime) :
    wedge l m u w = l u * m w - m u * l w := rfl

/-- The time of an event, as a linear form. -/
abbrev timeForm : SpaceTime →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ Space

/-- The area form of the sphere: the volume of the space around it with the radius put in. -/
def areaForm (q : SpaceTime) : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ :=
  (q.1 - 1 / 2) • wedge (coord 0) (coord 1) + q.2 0 • wedge (coord 1) timeForm +
    q.2 1 • wedge timeForm (coord 0)

/-- **A continuous field of skew forms that vanishes on no two independent tangent vectors of the
sphere.** -/
theorem exists_ne_zero_sphereSet : ∃ o : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ,
    ContinuousOn o sphereSet ∧ (∀ q u, o q u u = 0) ∧ ∀ q ∈ sphereSet,
      ∀ u ∈ tangentConeAt ℝ sphereSet q, ∀ w ∈ tangentConeAt ℝ sphereSet q,
        LinearIndependent ℝ ![u, w] → o q u w ≠ 0 := by
  have hc (i : Fin 3) : Continuous fun q : SpaceTime => q.2 i := (coord i).continuous
  refine ⟨areaForm, Continuous.continuousOn ?_, fun q u => ?_, fun q hq u hu w hw hi h => ?_⟩
  · refine continuous_clm_apply.2 fun u => continuous_clm_apply.2 fun w => ?_
    change Continuous fun q : SpaceTime => (q.1 - 1 / 2) * wedge (coord 0) (coord 1) u w +
      q.2 0 * wedge (coord 1) timeForm u w + q.2 1 * wedge timeForm (coord 0) u w
    fun_prop
  · change (q.1 - 1 / 2) * wedge (coord 0) (coord 1) u u + q.2 0 * wedge (coord 1) timeForm u u +
      q.2 1 * wedge timeForm (coord 0) u u = 0
    simp only [wedge_apply]
    ring
  -- tangent vectors are flat and at right angles to the radius
  have tangent {v : SpaceTime} (hv : v ∈ tangentConeAt ℝ sphereSet q) :
      v.2 2 = 0 ∧ (q.1 - 1 / 2) * v.1 + q.2 0 * v.2 0 + q.2 1 * v.2 1 = 0 := by
    have hd (i : Fin 3) : HasFDerivAt (fun q : SpaceTime => q.2 i) (coord i) q :=
      (coord i).hasFDerivAt
    refine ⟨apply_eq_zero_of_mem_tangentConeAt (fun y hy => hy.1) hq (hd 2) hv, ?_⟩
    have h1 := apply_eq_zero_of_mem_tangentConeAt (fun y hy => hy.2) hq
      (((((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const (1 / 2)).pow 2).add ((hd 0).pow 2)).add
        ((hd 1).pow 2)) hv
    simp [coord] at h1
    linear_combination h1 / 2
  obtain ⟨u2, hu'⟩ := tangent hu
  obtain ⟨w2, hw'⟩ := tangent hw
  have hn := hq.2
  replace h : (q.1 - 1 / 2) * (u.2 0 * w.2 1 - u.2 1 * w.2 0) +
      q.2 0 * (u.2 1 * w.1 - u.1 * w.2 1) + q.2 1 * (u.1 * w.2 0 - u.2 0 * w.1) = 0 := by
    have : (q.1 - 1 / 2) * wedge (coord 0) (coord 1) u w + q.2 0 * wedge (coord 1) timeForm u w +
      q.2 1 * wedge timeForm (coord 0) u w = 0 := h
    simp only [wedge_apply] at this
    exact this
  -- so their cross product vanishes
  have c0 : u.2 0 * w.2 1 - u.2 1 * w.2 0 = 0 := by
    linear_combination 16 * (q.1 - 1 / 2) * h -
      16 * (q.2 0 * u.2 1 - q.2 1 * u.2 0) * hw' + 16 * (q.2 0 * w.2 1 - q.2 1 * w.2 0) * hu' -
      16 * (u.2 0 * w.2 1 - u.2 1 * w.2 0) * hn
  have c1 : u.2 1 * w.1 - u.1 * w.2 1 = 0 := by
    linear_combination 16 * q.2 0 * h -
      16 * (q.2 1 * u.1 - (q.1 - 1 / 2) * u.2 1) * hw' +
      16 * (q.2 1 * w.1 - (q.1 - 1 / 2) * w.2 1) * hu' - 16 * (u.2 1 * w.1 - u.1 * w.2 1) * hn
  have c2 : u.1 * w.2 0 - u.2 0 * w.1 = 0 := by
    linear_combination 16 * q.2 1 * h -
      16 * ((q.1 - 1 / 2) * u.2 0 - q.2 0 * u.1) * hw' +
      16 * ((q.1 - 1 / 2) * w.2 0 - q.2 0 * w.1) * hu' - 16 * (u.1 * w.2 0 - u.2 0 * w.1) * hn
  have key (a b : ℝ) (h0 : a * u.1 + b * w.1 = 0) (h1 : a * u.2 0 + b * w.2 0 = 0)
      (h2 : a * u.2 1 + b * w.2 1 = 0) : a = 0 ∧ b = 0 :=
    LinearIndependent.pair_iff.1 hi a b (event_ext h0 h1 h2 (by simp [u2, w2]))
  have e0 := (key w.1 (-u.1) (by ring) (by linear_combination -c2) (by linear_combination c1)).2
  have e1 := (key (w.2 0) (-u.2 0) (by linear_combination c2) (by ring)
    (by linear_combination -c0)).2
  have e2 := (key (w.2 1) (-u.2 1) (by linear_combination -c1) (by linear_combination c0)
    (by ring)).2
  exact one_ne_zero (key 1 0 (by linear_combination -e0) (by linear_combination -e1)
    (by linear_combination -e2)).1

end FurtherNotions.FoamSeams
