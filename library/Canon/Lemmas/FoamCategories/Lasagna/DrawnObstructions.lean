/-
Obstructions to drawing small diagrams on smooth curves.
-/
import Canon.Lemmas.FoamCategories.Lasagna.DrawnCurves
import Canon.Lemmas.Diagram.BlackboardWitness
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Obstructions to drawing

* `FoamCat.DrawnCurves.not_increasing_clockwise`: the clockwise side of a diamond has no increasing
  parameter on the round circle.
* `FoamCat.DrawnCurves.cos_eq_curlParam`: a parameter on a middle segment of the curl takes the
  height of the branch it is on.
* `FoamCat.DrawnCurves.not_isotopic_flip`: the mirror image of the chart of the diamond is not the
  end of an isotopy of the plane.
* `FoamCat.DrawnCurves.stallKnot`: a knot whose projection stops.
-/

open scoped Manifold ContDiff
open Real GlFoam

noncomputable section

namespace FoamCat.DrawnCurves

/-! ### Orientation of the sides -/

/-- The first side of the clockwise diamond has no increasing parameter on the unknot. -/
theorem not_increasing_clockwise (i : Fin 1) (u : ℝ → ℝ) (hc : ContinuousOn u (Set.Icc 0 1))
    (hm : StrictMonoOn u (Set.Icc 0 1))
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, (Knot.unknot i (u s) 0, Knot.unknot i (u s) 1) =
      circleChart (AffineMap.lineMap ((diamond false 1 one_pos).tail (0 : Fin 4))
        ((diamond false 1 one_pos).head (0 : Fin 4)) s)) : False := by
  have hk : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, u s - π / 2 * (1 - s) = k * (2 * π) := by
    intro s hs
    have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have e := circleChart_lineMap 0 hs'
    rw [AffineMap.lineMap_apply_one_sub] at e
    have e' := (h s hs).trans e
    rw [Prod.ext_iff] at e'
    simp [Knot.unknot, Knot.unknotCurve] at e'
    exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq e'.1 e'.2
  have hlt : u 0 < u 1 := hm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  obtain ⟨a, ha⟩ := hk 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨b, hb⟩ := hk 1 ⟨zero_le_one, le_rfl⟩
  have hab : a < b := by
    have : (a : ℝ) * (2 * π) < b * (2 * π) := by
      rw [← ha, ← hb]
      linarith [Real.pi_pos]
    exact_mod_cast lt_of_mul_lt_mul_right this two_pi_pos.le
  obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc zero_le_one
    (f := fun s => u s - π / 2 * (1 - s)) (hc.sub (by fun_prop))
    (show (a : ℝ) * (2 * π) + π ∈ Set.Icc (u 0 - π / 2 * (1 - 0)) (u 1 - π / 2 * (1 - 1)) by
      rw [ha, hb]
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      constructor <;> nlinarith [Real.pi_pos])
  obtain ⟨m, hm'⟩ := hk s hs
  have h2 : (2 * a + 1 : ℤ) = 2 * m := by
    have : ((2 * a + 1 : ℤ) : ℝ) * π = ((2 * m : ℤ) : ℝ) * π := by
      push_cast
      linarith [hsv.symm.trans hm']
    exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero this
  omega

/-! ### Heights at the crossing -/

/-- Off its middle, a crossing segment of the curl is off the origin. -/
theorem sin_curlParam_ne_zero {e : Fin 6} (he : e = 0 ∨ e = 3) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (h : s ≠ 1 / 2) : sin (curlParam e s) ≠ 0 := by
  have h' : π / 2 * (s - 1 / 2) ≠ 0 := mul_ne_zero (by positivity) (sub_ne_zero.2 h)
  have : sin (π / 2 * (s - 1 / 2)) ≠ 0 := fun h0 =>
    h' ((sin_eq_zero_iff_of_lt_of_lt (by nlinarith [Real.pi_pos, hs.1])
      (by nlinarith [Real.pi_pos, hs.2])).1 h0)
  rcases he with rfl | rfl
  · convert this using 2
    simp [curlParam, curlStart, curlLength]
    ring
  · rw [show curlParam 3 s = π / 2 * (s - 1 / 2) + π by
      simp [curlParam, curlStart, curlLength]; ring, sin_add_pi]
    exact neg_ne_zero.2 this

/-- A continuous parameter of the kinked unknot along a middle segment of the curl has the cosine
of the standard one. -/
theorem cos_eq_curlParam (b : Bool) {e : Fin 6} (he : e = 0 ∨ e = 3) (i : Fin 1) (u : ℝ → ℝ)
    (hc : ContinuousOn u (Set.Icc 0 1))
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (Knot.kinkKnot 0 i (u s) 0, Knot.kinkKnot 0 i (u s) 1) =
        curlChart (AffineMap.lineMap ((Witness.curl b 1 one_pos).tail e)
          ((Witness.curl b 1 one_pos).head e) s)) :
    cos (u (1 / 2)) = cos (curlParam e (1 / 2)) := by
  have heq : Set.EqOn (fun s => cos (u s)) (fun s => cos (curlParam e s))
      (Set.Icc 0 1 \ {1 / 2}) := by
    rintro s ⟨hs, hne⟩
    have e' := (h s hs).trans (curlChart_lineMap b e hs)
    rw [Prod.ext_iff] at e'
    simp [Knot.kinkKnot_apply, Knot.kinkKnotCurve] at e'
    rw [e'.1] at e'
    exact mul_left_cancel₀ (sin_curlParam_ne_zero he hs (by simpa using hne)) e'.2
  refine Set.EqOn.of_subset_closure heq (Real.continuous_cos.comp_continuousOn hc)
    (Real.continuous_cos.comp (continuous_curlParam e)).continuousOn Set.sdiff_subset ?_
    ⟨by norm_num, by norm_num⟩
  intro x hx
  rcases eq_or_ne x (1 / 2) with rfl | hne
  · refine closure_mono (s := Set.Ioo (1 / 2 : ℝ) 1) ?_ ?_
    · exact fun y hy => ⟨⟨by linarith [hy.1], hy.2.le⟩, by simpa using hy.1.ne'⟩
    · rw [closure_Ioo (by norm_num)]
      exact ⟨le_rfl, by norm_num⟩
  · exact subset_closure ⟨hx, by simpa using hne⟩

/-! ### The mirror -/

/-- The mirror in the horizontal axis. -/
def flipY : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)

/-- The horizontal part of the chart of the diamond has the sign of its argument. -/
theorem widen_one_sign (x : ℝ) : 0 ≤ widen 1 x * x := by
  have h0 : widen 1 0 = 0 := by simp [widen, clamp]
  rcases le_total 0 x with h | h
  · have := (strictMono_widen (le_refl 0 |>.trans zero_le_one) le_rfl).monotone h
    rw [h0] at this
    positivity
  · have := (strictMono_widen (le_refl 0 |>.trans zero_le_one) le_rfl).monotone h
    rw [h0] at this
    exact mul_nonneg_of_nonpos_of_nonpos this h

/-- The mirror image of the chart of the diamond is not the end of an isotopy of the plane: the
direction of the image of the unit circle would change its winding number. -/
theorem not_isotopic_flip :
    ¬ ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = (circleChart.trans flipY) x := by
  rintro ⟨ψ, hψ⟩
  have hψc : Continuous fun p : ℝ × (ℝ × ℝ) => ψ.toFun p.1 p.2 := ψ.2.1
  let F : ℝ × ℝ → ℂ := fun p => Complex.equivRealProdCLM.symm
    (ψ.toFun p.1 (cos p.2, sin p.2) - ψ.toFun p.1 (0, 0))
  have hne : ∀ p, F p ≠ 0 := fun p h => by
    have h' := sub_eq_zero.1 ((map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective).1 h)
    have := (ψ.toFun p.1).injective h'
    rw [Prod.mk.injEq] at this
    simpa [this.1, this.2] using sin_sq_add_cos_sq p.2
  have hF : Continuous F := Complex.equivRealProdCLM.symm.continuous.comp
    ((hψc.comp (continuous_fst.prodMk (by fun_prop))).sub
      (hψc.comp (continuous_fst.prodMk continuous_const)))
  have hmem : ∀ p, F p / (‖F p‖ : ℂ) ∈ Submonoid.unitSphere ℂ := fun p => by
    simp [Submonoid.unitSphere, hne p]
  let G : C(ℝ × ℝ, Circle) := ⟨fun p => ⟨F p / (‖F p‖ : ℂ), hmem p⟩,
    Continuous.subtype_mk (hF.div (Complex.continuous_ofReal.comp hF.norm) fun p =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne p))) _⟩
  have hG0 : ∀ θ, G (0, θ) = Circle.exp θ := fun θ => by
    have e : F (0, θ) = Complex.exp (θ * Complex.I) := by
      have h0 : ∀ x, ψ.toFun 0 x = x := ψ.2.2
      apply Complex.ext <;>
        simp [F, h0, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    refine Subtype.ext ?_
    show F (0, θ) / (‖F (0, θ)‖ : ℂ) = _
    rw [e, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, Circle.coe_exp]
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts G
    (0, 0) 0 (by rw [hG0])
  have hLp : ∀ p, Circle.exp (L p) = G p := fun p => congrFun hL p
  have hper : ∀ p : ℝ × ℝ, G (p.1, p.2 + 2 * π) = G p := fun p => Subtype.ext (by
    have e : F (p.1, p.2 + 2 * π) = F p := by simp [F, cos_add_two_pi, sin_add_two_pi]
    show F (p.1, p.2 + 2 * π) / (‖F (p.1, p.2 + 2 * π)‖ : ℂ) = F p / (‖F p‖ : ℂ)
    rw [e])
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ p : ℝ × ℝ, L (p.1, p.2 + 2 * π) - L p = n * (2 * π) := by
    have hint : ∀ p : ℝ × ℝ, ∃ n : ℤ, L (p.1, p.2 + 2 * π) - L p = n * (2 * π) := fun p => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hLp _).trans ((hper p).trans (hLp p).symm))
      exact ⟨m, by linarith⟩
    choose k hk using hint
    have hkc : Continuous k := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
      have e : ((↑) : ℤ → ℝ) ∘ k = fun p => (L (p.1, p.2 + 2 * π) - L p) / (2 * π) := by
        funext p
        rw [hk, mul_div_cancel_right₀ _ two_pi_pos.ne', Function.comp]
      rw [e]
      fun_prop
    exact ⟨k (0, 0), fun p => by
      rw [hk, isPreconnected_univ.constant hkc.continuousOn (Set.mem_univ p) (Set.mem_univ (0, 0))]⟩
  have hn1 : (n : ℝ) = 1 := by
    have hc : ∀ θ : ℝ, ∃ m : ℤ, L (0, θ) - θ = m * (2 * π) := fun θ => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hLp (0, θ)).trans (hG0 θ))
      exact ⟨m, by linarith⟩
    choose m hm using hc
    have hmc : Continuous m := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff]
      have e : ((↑) : ℤ → ℝ) ∘ m = fun θ => (L (0, θ) - θ) / (2 * π) := by
        funext θ
        rw [hm, mul_div_cancel_right₀ _ two_pi_pos.ne', Function.comp]
      rw [e]
      fun_prop
    have h1 := hm (0 + 2 * π)
    have h0 := hm 0
    rw [isPreconnected_univ.constant hmc.continuousOn (Set.mem_univ (0 + 2 * π))
      (Set.mem_univ 0)] at h1
    have := hn (0, 0)
    exact mul_right_cancel₀ two_pi_pos.ne' (by linarith)
  -- the lifted direction at time one turns backwards
  obtain ⟨θ, hθ⟩ : ∃ θ, cos (L (1, θ) + θ) = -1 := by
    set w := L (1, 0) + 0 with hw
    obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc two_pi_pos.le
      (f := fun θ => L (1, θ) + θ) (by fun_prop)
      (show π + toIcoDiv two_pi_pos 0 (w - π) • (2 * π) + 2 * π ∈
          Set.Icc (L (1, 0) + 0) (L (1, 2 * π) + 2 * π) by
        have h1 := hn (1, 0)
        rw [zero_add, hn1, one_mul] at h1
        have h2 := self_sub_toIcoDiv_zsmul two_pi_pos 0 (w - π)
        obtain ⟨h3, h4⟩ := toIcoMod_mem_Ico two_pi_pos 0 (w - π)
        constructor <;> linarith [Real.pi_pos])
    refine ⟨θ, ?_⟩
    rw [show L (1, θ) + θ = π + (toIcoDiv two_pi_pos 0 (w - π) + 1) • (2 * π) by
      rw [add_smul, one_smul]; linarith, cos_periodic.zsmul, cos_pi]
  obtain ⟨hx, hy⟩ : 0 ≤ cos (L (1, θ)) * cos θ ∧ sin (L (1, θ)) * sin θ ≤ 0 := by
    have e := congrArg (fun z : Circle => (z : ℂ)) (hLp (1, θ))
    simp only [Circle.coe_exp] at e
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    rw [Complex.exp_ofReal_mul_I_re] at hre
    rw [Complex.exp_ofReal_mul_I_im] at him
    have hv : F (1, θ) = Complex.equivRealProdCLM.symm
        (widen 1 (cos θ), -(circleFactor (cos θ) * sin θ)) := by
      show Complex.equivRealProdCLM.symm (ψ.toFun 1 (cos θ, sin θ) - ψ.toFun 1 (0, 0)) = _
      rw [hψ, hψ]
      simp [flipY, circleChart_apply, widen, clamp]
    have hs : 0 ≤ ‖F (1, θ)‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
    constructor
    · have : cos (L (1, θ)) = widen 1 (cos θ) * ‖F (1, θ)‖⁻¹ := by
        rw [hre]
        show (F (1, θ) / (‖F (1, θ)‖ : ℂ)).re = _
        rw [Complex.div_ofReal_re, hv]
        simp [div_eq_mul_inv]
      rw [this, mul_right_comm]
      exact mul_nonneg (widen_one_sign _) hs
    · have : sin (L (1, θ)) = -(circleFactor (cos θ) * sin θ) * ‖F (1, θ)‖⁻¹ := by
        rw [him]
        show (F (1, θ) / (‖F (1, θ)‖ : ℂ)).im = _
        rw [Complex.div_ofReal_im, hv]
        simp [div_eq_mul_inv]
      rw [this]
      nlinarith [mul_nonneg (mul_nonneg (circleFactor_pos (cos θ)).le hs)
        (mul_self_nonneg (sin θ))]
  have hs0 : sin (L (1, θ) + θ) = 0 := by nlinarith [sin_sq_add_cos_sq (L (1, θ) + θ)]
  have e1 : cos (L (1, θ)) = -cos θ := by
    have := cos_sub (L (1, θ) + θ) θ
    rw [hθ, hs0, add_sub_cancel_right] at this
    linarith
  have e2 : sin (L (1, θ)) = sin θ := by
    have := sin_sub (L (1, θ) + θ) θ
    rw [hθ, hs0, add_sub_cancel_right] at this
    linarith
  rw [e1] at hx
  rw [e2] at hy
  nlinarith [sin_sq_add_cos_sq θ]

/-! ### A projection that stops -/

/-- An increasing parameter of the circle that stops at multiples of `2π`. -/
def stall (t : ℝ) : ℝ := t - sin t

theorem hasDerivAt_stall (t : ℝ) : HasDerivAt stall (1 - cos t) t :=
  (hasDerivAt_id t).sub (hasDerivAt_sin t)

theorem stall_add_two_pi (t : ℝ) : stall (t + 2 * π) = stall t + 2 * π := by
  simp [stall, sin_add_two_pi]
  ring

theorem strictMono_stall : StrictMono stall := by
  intro a b hab
  rcases eq_or_ne (sin ((b - a) / 2) * cos ((b + a) / 2)) 0 with h | h
  · have := sin_sub_sin b a
    simp only [stall]
    nlinarith
  · have h1 : sin b - sin a = 2 * sin ((b - a) / 2) * cos ((b + a) / 2) := sin_sub_sin b a
    have h2 : |sin ((b - a) / 2)| < |(b - a) / 2| := abs_sin_lt_abs (by linarith)
    have h3 : |cos ((b + a) / 2)| ≤ 1 := abs_cos_le_one _
    have h4 : |sin b - sin a| < b - a := by
      rw [h1, abs_mul, abs_mul, abs_two]
      have : |(b - a) / 2| = (b - a) / 2 := abs_of_pos (by linarith)
      nlinarith [abs_nonneg (sin ((b - a) / 2))]
    have := le_abs_self (sin b - sin a)
    simp only [stall]
    linarith

theorem surjective_stall : Function.Surjective stall := by
  refine Continuous.surjective (by unfold stall; fun_prop) ?_ ?_
  · refine Filter.tendsto_atTop_mono (fun x => ?_)
      (Filter.tendsto_atTop_add_const_right _ (-1 : ℝ) Filter.tendsto_id)
    simp only [stall, id_eq]
    linarith [sin_le_one x]
  · refine Filter.tendsto_atBot_mono (fun x => ?_)
      (Filter.tendsto_atBot_add_const_right _ (1 : ℝ) Filter.tendsto_id)
    simp only [stall, id_eq]
    linarith [neg_one_le_sin x]

/-- The inverse of `stall`. -/
def unstall : ℝ ≃o ℝ := (strictMono_stall.orderIsoOfSurjective _ surjective_stall).symm

theorem stall_unstall (x : ℝ) : stall (unstall x) = x :=
  (strictMono_stall.orderIsoOfSurjective _ surjective_stall).apply_symm_apply x

/-- The curve `(cos (t - sin t), sin (t - sin t), sin t)`. -/
def stallCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[cos (stall t), sin (stall t), sin t]

theorem hasDerivAt_stallCurve (t : ℝ) :
    HasDerivAt stallCurve !₂[-sin (stall t) * (1 - cos t), cos (stall t) * (1 - cos t), cos t]
      t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (hasDerivAt_stall t).cos
  · exact (hasDerivAt_stall t).sin
  · exact hasDerivAt_sin t

/-- A knot over the round circle whose projection stops once a turn. -/
def stallKnot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => stallCurve)
    (fun _ => contDiff_euclidean.2 fun i => by
      fin_cases i <;> simp [stallCurve, stall] <;> fun_prop)
    (fun _ t => by simp [stallCurve, stall_add_two_pi, sin_add_two_pi, cos_add_two_pi])
    (fun _ t h => by
      rw [(hasDerivAt_stallCurve t).deriv] at h
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h
      simp at h0 h1 h2
      have := sin_sq_add_cos_sq (stall t)
      simp [h2] at h0 h1
      rw [h0, h1] at this
      norm_num at this)
    (fun i j s t h => by
      obtain ⟨k, hk⟩ := Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq
        (by simpa [stallCurve] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h)
        (by simpa [stallCurve] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h)
      refine ⟨Subsingleton.elim i j, k, ?_⟩
      have : stall s = stall (t + k * (2 * π)) := by
        simp only [stall, sin_add_int_mul_two_pi] at hk ⊢
        linarith
      rw [strictMono_stall.injective this]
      ring)

/-- No plane diagram is the projection of the knot that stops. -/
theorem not_isProjectionOf_stallKnot :
    ¬ ∃ P : Diagram.PlaneDiagram 1, P.IsProjectionOf stallKnot := by
  rintro ⟨P, hP, -⟩
  refine P.deriv_ne_zero 0 0 ?_
  have e : P 0 = fun t => !₂[cos (stall t), sin (stall t)] := by
    funext t
    rw [hP 0 t]
    ext k
    fin_cases k <;> rfl
  have hd : HasDerivAt (fun t => !₂[cos (stall t), sin (stall t)])
      (0 : EuclideanSpace ℝ (Fin 2)) 0 := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · simpa using (hasDerivAt_stall 0).cos
    · simpa using (hasDerivAt_stall 0).sin
  rw [e]
  exact hd.deriv

/-- The knot that stops lies over the chart of the diamond. -/
theorem stallKnot_unstall (i : Fin 1) (e : Fin 4) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (stallKnot i (unstall (circleParam e s)) 0, stallKnot i (unstall (circleParam e s)) 1) =
      circleChart (AffineMap.lineMap ((diamond true 1 one_pos).tail e)
        ((diamond true 1 one_pos).head e) s) := by
  rw [← unknot_circleParam 1 one_pos i e hs]
  show (cos (stall _), sin (stall _)) = (cos _, sin _)
  rw [stall_unstall]

theorem stallKnot_unstall_next (i j : Fin 1) (e e' : Fin 4)
    (h : (diamond true 1 one_pos).tail e' = (diamond true 1 one_pos).head e) :
    stallKnot j (unstall (circleParam e' 0)) = stallKnot i (unstall (circleParam e 1)) := by
  obtain rfl := Subsingleton.elim i j
  obtain ⟨k, hk⟩ := (Knot.unknot.injective (unknot_circleParam_next 1 one_pos i i e e' h)).2
  have : ∀ x, unstall (x + k * (2 * π)) = unstall x + k * (2 * π) := fun x => by
    refine strictMono_stall.injective ?_
    rw [stall_unstall]
    simp only [stall, sin_add_int_mul_two_pi]
    linarith [stall_unstall x, show stall (unstall x) = unstall x - sin (unstall x) from rfl]
  rw [show circleParam e' 0 = circleParam e 1 + k * (2 * π) by linarith, this]
  exact (stallKnot.periodic i).int_mul k _

theorem exists_stallKnot_unstall (i j : Fin 1) (θ : ℝ) :
    ∃ e, ∃ s ∈ Set.Icc (0 : ℝ) 1,
      stallKnot i θ = stallKnot j (unstall (circleParam e s)) := by
  obtain rfl := Subsingleton.elim i j
  obtain ⟨e, s, hs, h⟩ := exists_unknot_circleParam i i (stall θ)
  obtain ⟨k, hk⟩ := (Knot.unknot.injective h).2
  refine ⟨e, s, hs, ?_⟩
  have e' : θ = unstall (circleParam e s) + k * (2 * π) := by
    refine strictMono_stall.injective ?_
    simp only [stall, sin_add_int_mul_two_pi] at hk ⊢
    linarith [stall_unstall (circleParam e s),
      show stall (unstall (circleParam e s)) =
        unstall (circleParam e s) - sin (unstall (circleParam e s)) from rfl]
  rw [e']
  exact (stallKnot.periodic i).int_mul k _

/-! ### A link with a component away from the diagram -/

/-- The plane circles with centres `(3 i, 0, 0)` have a projection. -/
theorem exists_isProjectionOf_unlink (n : ℕ) :
    ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (Knot.unlink n) :=
  ⟨_, Diagram.PlaneDiagram.isProjectionOf_ofLinkInjective _
    (Knot.vertProj_deriv_ne_zero_of_flat _ (Knot.unlink_apply_two n))
    (Knot.sameParam_of_vertProj_eq_of_flat _ (Knot.unlink_apply_two n))⟩

end FoamCat.DrawnCurves

end
