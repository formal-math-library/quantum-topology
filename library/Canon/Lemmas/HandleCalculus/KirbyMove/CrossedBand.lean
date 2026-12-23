/-
A band sum of two dotted circles with a framed circle through the band.
-/
import Canon.Lemmas.HandleCalculus.KirbyMove.DottedSlide
import Canon.Lemmas.HandleCalculus.KirbyMove.ThreeCircles
import Canon.Lemmas.Kirby.SlideLinking

/-!
# A band crossed by a framed circle

The circles `1` and `2` of `HandleCalculus.SlideWitness.circles` with dots, and a framed circle in
the plane `x = 3/2` between them, of radius `1` round `(3/2, 1, 1/2)`: it links neither of them
and passes through the band of the slide of one over the other, and through the disc of the band
sum once.

* `HandleCalculus.CrossedBand.start`, `HandleCalculus.CrossedBand.finish`: before and after.
* `HandleCalculus.CrossedBand.slide_data`: all properties of a dotted slide hold but that the
  band avoids the framed circle.
-/

open scoped Manifold ContDiff
open Metric Real Kirby

noncomputable section

namespace HandleCalculus.CrossedBand

open SlideWitness KirbyDiagram

/-- The disc bundle round the framed circle. -/
def framedBundle (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[3 / 2 + p.2.im / 12, 1 + (1 + p.2.re / 12) * cos p.1, 1 / 2 + (1 + p.2.re / 12) * sin p.1]

/-- The disc bundles. -/
def bundles : Fin 3 → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := ![framedBundle, bundle 1, bundle 2]

theorem contDiff_framedBundle : ContDiff ℝ ∞ framedBundle := by
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℂ => 1 + p.2.re / 12 :=
    contDiff_const.add ((Complex.reCLM.contDiff.comp contDiff_snd).div_const 12)
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact contDiff_const.add ((Complex.imCLM.contDiff.comp contDiff_snd).div_const 12)
  · exact contDiff_const.add (hr.mul (contDiff_cos.comp contDiff_fst))
  · exact contDiff_const.add (hr.mul (contDiff_sin.comp contDiff_fst))

theorem contDiff_bundles (i : Fin 3) : ContDiff ℝ ∞ (bundles i) := by
  fin_cases i
  exacts [contDiff_framedBundle, contDiff_bundle 1, contDiff_bundle 2]

theorem bundles_periodic (i : Fin 3) (t : ℝ) (z : ℂ) :
    bundles i (t + 2 * π, z) = bundles i (t, z) := by
  fin_cases i
  · simp only [bundles, framedBundle, cos_add_two_pi, sin_add_two_pi, Matrix.cons_val_zero,
      Fin.zero_eta]
  · exact bundle_periodic 1 t z
  · exact bundle_periodic 2 t z

theorem framed_invertible (t : ℝ) (z : ℂ) (hz : ‖z‖ < √2) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ framedBundle (t, z) := by
  have hinj : Function.Injective (fderiv ℝ framedBundle (t, z)) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hl : HasDerivAt (fun u : ℝ => ((t, z) : ℝ × ℂ) + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((t, z) : ℝ × ℂ)
    have hline := ((contDiff_framedBundle.differentiable (by simp)
      (t, z)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp))
    rw [hv] at hline
    have hc := Knot.hasDerivAt_euclidean_iff.1 hline
    have ht : HasDerivAt (fun u : ℝ => t + u * v.1) v.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t
    have hr : HasDerivAt (fun u : ℝ => 1 + (z.re + u * v.2.re) / 12) (v.2.re / 12) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).mul_const v.2.re).const_add z.re).div_const
        12).const_add 1
    have e0 := ((hc 0).congr_of_eventuallyEq (.of_eq (funext fun u => by
      simp [framedBundle]))).unique
      (((((hasDerivAt_id (0 : ℝ)).mul_const v.2.im).const_add z.im).div_const 12).const_add (3 / 2))
    have e1 := ((hc 1).congr_of_eventuallyEq (.of_eq (funext fun u => by
      simp [framedBundle]))).unique ((hr.mul ht.cos).const_add 1)
    have e2 := ((hc 2).congr_of_eventuallyEq (.of_eq (funext fun u => by
      simp [framedBundle]))).unique ((hr.mul ht.sin).const_add (1 / 2))
    simp at e0 e1 e2
    set ρ := 1 + z.re / 12
    have hre : v.2.re / 12 = 0 := by
      linear_combination -cos t * e1 - sin t * e2 - (v.2.re / 12) * sin_sq_add_cos_sq t
    have hv1 : ρ * v.1 = 0 := by
      linear_combination sin t * e1 - cos t * e2 - (ρ * v.1) * sin_sq_add_cos_sq t
    have hρ : ρ ≠ 0 := by
      have := abs_lt.1 (abs_re_lt hz)
      simp only [ρ]
      intro h
      linarith
    exact Prod.ext ((mul_eq_zero.1 hv1).resolve_left hρ)
      (Complex.ext (by simpa using hre) (show v.2.im = 0 by linarith))
  exact ⟨((fderiv ℝ framedBundle (t, z) : ℝ × ℂ →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 3)).linearEquivOfInjective hinj (by simp)).toContinuousLinearEquiv, rfl⟩

theorem bundles_invertible (i : Fin 3) (t : ℝ) (z : ℂ) (hz : ‖z‖ < √2) :
    ∃ e : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ (bundles i) (t, z) := by
  fin_cases i
  exacts [framed_invertible t z hz, bundle_invertible 1 t z hz, bundle_invertible 2 t z hz]

theorem framedBundle_ne {i : Fin 3} (hi : i ≠ 0) (s t : ℝ) {z z' : ℂ} (hz : ‖z‖ < √2)
    (hz' : ‖z'‖ < √2) : framedBundle (s, z) ≠ bundle i (t, z') := by
  intro e
  have e0 : 3 / 2 + z.im / 12 = centre i + (radius i + z'.re / 4) * cos t :=
    congrFun (congrArg WithLp.ofLp e) 0
  have h2 : √2 < 71 / 50 := (sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  obtain ⟨a1, a2⟩ := abs_le.1 (Complex.abs_im_le_norm z)
  obtain ⟨b1, b2⟩ := abs_le.1 (Complex.abs_re_le_norm z')
  have hρ := (radial_pos i hz').1
  have := cos_le_one t
  have := neg_one_le_cos t
  fin_cases i
  · exact hi rfl
  · simp [centre, radius] at e0 hρ
    have : (1 + z'.re / 4) * cos t ≤ 1 + z'.re / 4 := mul_le_of_le_one_right hρ.le ‹_›
    linarith
  · simp [centre, radius] at e0 hρ
    have : (3 / 4 + z'.re / 4) * cos t ≥ -(3 / 4 + z'.re / 4) := by nlinarith
    linarith

theorem bundles_injective (i j : Fin 3) (s t : ℝ) (z z' : ℂ) (hz : ‖z‖ < √2) (hz' : ‖z'‖ < √2)
    (h : bundles i (s, z) = bundles j (t, z')) :
    i = j ∧ z = z' ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  have hb : ∀ i, i ≠ 0 → bundles i = bundle i := fun i hi => by
    fin_cases i
    exacts [absurd rfl hi, rfl, rfl]
  rcases eq_or_ne i 0 with rfl | hi <;> rcases eq_or_ne j 0 with rfl | hj
  · change framedBundle (s, z) = framedBundle (t, z') at h
    have h0 : 3 / 2 + z.im / 12 = 3 / 2 + z'.im / 12 := congrFun (congrArg WithLp.ofLp h) 0
    have h1 : 1 + (1 + z.re / 12) * cos s = 1 + (1 + z'.re / 12) * cos t :=
      congrFun (congrArg WithLp.ofLp h) 1
    have h2 : 1 / 2 + (1 + z.re / 12) * sin s = 1 / 2 + (1 + z'.re / 12) * sin t :=
      congrFun (congrArg WithLp.ofLp h) 2
    have hp : ∀ {w : ℂ}, ‖w‖ < √2 → 0 < 1 + w.re / 12 := fun hw => by
      linarith [(abs_lt.1 (abs_re_lt hw)).1]
    have hρ : 1 + z.re / 12 = 1 + z'.re / 12 := by
      refine (sq_eq_sq₀ (hp hz).le (hp hz').le).1 ?_
      calc (1 + z.re / 12) ^ 2
          = ((1 + z.re / 12) * cos s) ^ 2 + ((1 + z.re / 12) * sin s) ^ 2 := by
            linear_combination -(1 + z.re / 12) ^ 2 * sin_sq_add_cos_sq s
        _ = _ := by
            rw [add_left_cancel h1, add_left_cancel h2]
            linear_combination (1 + z'.re / 12) ^ 2 * sin_sq_add_cos_sq t
    refine ⟨rfl, Complex.ext (by linarith) (by linarith), ?_⟩
    rw [← hρ] at h1 h2
    exact exists_int_of_cos_sin (mul_left_cancel₀ (hp hz).ne' (add_left_cancel h1))
      (mul_left_cancel₀ (hp hz).ne' (add_left_cancel h2))
  · rw [hb j hj] at h
    exact absurd h (framedBundle_ne hj s t hz hz')
  · rw [hb i hi] at h
    exact absurd h.symm (framedBundle_ne hi t s hz' hz)
  · rw [hb i hi, hb j hj] at h
    exact bundle_injective i j s t z z' hz hz' h

/-- The curves. -/
def curve (i : Fin 3) (t : ℝ) : EuclideanSpace ℝ (Fin 3) := bundles i (t, 0)

/-- The circles in space. -/
def circles3 : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3 :=
  Knot.Link.ofContDiff curve
    (fun i => (contDiff_bundles i).comp (contDiff_id.prodMk contDiff_const))
    (fun i t => bundles_periodic i t 0)
    (fun i t h => by
      obtain ⟨e, he⟩ := bundles_invertible i t 0 (by simp)
      have hd : HasDerivAt (curve i) (e ((1 : ℝ), (0 : ℂ))) t := by
        have hl : HasDerivAt (fun u : ℝ => ((u, (0 : ℂ)) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ))
        have hf := ((contDiff_bundles i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt
        rw [← he] at hf
        exact hf.comp_hasDerivAt t hl
      rw [hd.deriv] at h
      simpa using congrArg Prod.fst (e.map_eq_zero_iff.1 h))
    (fun i j s t h => by
      obtain ⟨h1, -, h3⟩ := bundles_injective i j s t 0 0 (by simp) (by simp) h
      exact ⟨h1, h3⟩)

/-- The circles in the sphere. -/
def crossed : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 := circles3.toSphere

/-- The tube in space. -/
def crossedTube3 : Knot.Tube circles3 :=
  Knot.Tube.ofThin circles3 bundles contDiff_bundles bundles_periodic (fun _ _ => rfl)
    (ε := √2) (by positivity) bundles_invertible bundles_injective

/-- The tube in the sphere. -/
def crossedTube : Knot.Tube crossed := crossedTube3.toSphere

theorem crossed_of_ne {i : Fin 3} (hi : i ≠ 0) : crossed i = circles i := by
  funext t
  refine congrArg Knot.stereoInv ?_
  fin_cases i
  exacts [absurd rfl hi, bundle_zero 1 t, bundle_zero 2 t]

theorem crossedTube_two (p : ℝ × ℂ) : crossedTube 2 p = tube 2 p := rfl

theorem crossed_zero_apply (t : ℝ) :
    crossed 0 t = Knot.stereoInv !₂[(3 / 2 : ℝ), 1 + cos t, 1 / 2 + sin t] := by
  refine congrArg Knot.stereoInv ?_
  show framedBundle (t, 0) = _
  simp [framedBundle]

theorem isSpanningDisc_crossed {i : Fin 3} (hi : i ≠ 0) :
    IsSpanningDisc crossed i (flatCap i) := by
  obtain ⟨h1, h2, h3, h4⟩ := isSpanningDisc_flatCap i
  exact ⟨h1, h2, h3, fun t => (h4 t).trans (congrFun (crossed_of_ne hi) t).symm⟩

/-- The framed circle misses the flat discs of the dotted ones. -/
theorem crossed_zero_notMem {i : Fin 3} (hi : i ≠ 0) (t : ℝ) :
    crossed 0 t ∉ flatCap i '' closedBall 0 1 := by
  rintro ⟨w, hw, e⟩
  rw [crossed_zero_apply] at e
  have h0 : centre i + radius i * w.re = 3 / 2 :=
    congrFun (congrArg WithLp.ofLp (Knot.stereoInv_injective e)) 0
  obtain ⟨a, b⟩ := abs_le.1 ((Complex.abs_re_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
  fin_cases i
  · exact hi rfl
  · simp [centre, radius] at h0
    linarith
  · simp [centre, radius] at h0
    linarith

/-- The framed circle meets the disc of the band sum only at its centre, at the angle `π`. -/
theorem crossed_meets : crossed 0 π = sumDisc 0 ∧
    ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t, crossed 0 t = sumDisc w → w = 0 := by
  have hl : SlideDisc.lift 0 = 1 / 2 := by
    simp [SlideDisc.lift, smoothTransition, expNegInvGlue]
    norm_num
    rw [← two_mul, div_mul_cancel_right₀ (exp_ne_zero _)]
    norm_num
  have hs : SlideDisc.stretch 0 = 3 / 4 := by
    rw [SlideDisc.stretch_of_nonpos le_rfl, SlideDisc.ease_right le_rfl,
      SlideDisc.middle_of_mem (by simp)]
    norm_num
  have hab : SlideDisc.absc 0 = 3 / 2 := by
    simp [SlideDisc.absc, hl]
    norm_num
  constructor
  · rw [crossed_zero_apply, sumDisc, Function.comp_apply]
    congr 1
    ext j
    fin_cases j <;> simp [SlideDisc.disc, hl, hab]
  · intro w hw t h
    rw [crossed_zero_apply] at h
    have e := Knot.stereoInv_injective h
    have e0 : 3 / 2 = SlideDisc.absc w.re := congrFun (congrArg WithLp.ofLp e) 0
    have e1 : 1 + cos t = w.im * √(SlideDisc.stretch w.re) := congrFun (congrArg WithLp.ofLp e) 1
    have e2 : 1 / 2 + sin t = SlideDisc.lift w.re * (1 - w.re ^ 2 - w.im ^ 2) :=
      congrFun (congrArg WithLp.ofLp e) 2
    have hre : w.re = 0 := SlideDisc.strictMono_absc.injective (e0.symm.trans hab.symm)
    rw [hre, hs] at e1
    rw [hre, hl] at e2
    obtain ⟨a, b⟩ := abs_le.1 ((Complex.abs_im_le_norm w).trans (mem_closedBall_zero_iff.1 hw))
    set q := √(3 / 4 : ℝ)
    have hq : q ^ 2 = 3 / 4 := sq_sqrt (by norm_num)
    have hq0 : 0 < q := sqrt_pos.2 (by norm_num)
    have hq1 : q ≤ 9 / 10 := by nlinarith
    have heq : w.im * (w.im ^ 3 / 4 + 3 / 4 * w.im - 2 * q) = 0 := by
      have hc : cos t = w.im * q - 1 := by linarith
      have hsn : sin t = -(w.im ^ 2) / 2 := by linarith
      have h1 := sin_sq_add_cos_sq t
      rw [hc, hsn] at h1
      linear_combination h1 - w.im ^ 2 * hq
    refine Complex.ext hre ((mul_eq_zero.1 heq).resolve_right fun h' => ?_)
    nlinarith

/-- The framed circle crosses the disc of the band sum transversally. -/
theorem crossed_transverse :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (crossed 0) π (1 : ℝ) ∉
      Set.range (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) sumDisc 0) := by
  intro hmem
  have hg : crossed 0 = Knot.stereoInv ∘ curve 0 := rfl
  have hd : HasDerivAt (curve 0) !₂[(0 : ℝ), 0, -1] π := by
    rw [show curve 0 = fun t => !₂[(3 / 2 : ℝ), 1 + cos t, 1 / 2 + sin t] from funext fun t => by
      show framedBundle (t, 0) = _
      simp [framedBundle], Knot.hasDerivAt_euclidean_iff]
    intro j
    fin_cases j
    · exact hasDerivAt_const π (3 / 2 : ℝ)
    · simpa using (hasDerivAt_cos π).const_add 1
    · simpa using (hasDerivAt_sin π).const_add (1 / 2)
  have hf := SlideDisc.contDiff_disc.differentiable (by simp) (0 : ℂ)
  have hp : curve 0 π = SlideDisc.disc 0 := Knot.stereoInv_injective crossed_meets.1
  obtain ⟨v, hv⟩ : !₂[(0 : ℝ), 0, -1] ∈ Set.range (fderiv ℝ SlideDisc.disc 0) := by
    by_contra htr
    exact hg ▸ ThreeCircles.notMem_range_comp hp
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp))
      (Knot.mfderiv_stereoInv_injective _) hf hd.differentiableAt (by rwa [hd.deriv]) <| hmem
  have hl : HasDerivAt (fun u : ℝ => u • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hline := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  rw [hv] at hline
  have hc := Knot.hasDerivAt_euclidean_iff.1 hline
  obtain ⟨L, hL, hL0⟩ : ∃ L, HasDerivAt SlideDisc.lift L 0 ∧ 0 ≤ L := by
    refine ⟨_, (SlideDisc.contDiff_lift.differentiable (by simp) 0).hasDerivAt,
      Monotone.deriv_nonneg fun a b h => ?_⟩
    exact smoothTransition.monotone (by linarith)
  have hx : HasDerivAt (fun u : ℝ => u * v.re) v.re 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.re
  have hy : HasDerivAt (fun u : ℝ => u * v.im) v.im 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const v.im
  have hlx : HasDerivAt (fun u : ℝ => SlideDisc.lift (u * v.re)) (L * v.re) 0 :=
    hL.comp_of_eq 0 hx (by simp)
  have e0 := ((hc 0).congr_of_eventuallyEq (.of_eq (funext fun u => by
    simp [SlideDisc.disc, SlideDisc.absc]))).unique
    (((hx.const_mul 2).add_const 1).add hlx)
  have e2 := ((hc 2).congr_of_eventuallyEq (.of_eq (funext fun u => by
    simp [SlideDisc.disc]))).unique
    (hlx.mul (((hx.pow 2).const_sub 1).sub (hy.pow 2)))
  simp at e0 e2
  nlinarith

/-- The circles after the band sum. -/
def crossedSum : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 :=
  Knot.Link.ofKnots ![crossed.component 0, sumKnot, crossed.component 2] (by
    have hc : ∀ i j : Fin 3, i ≠ j →
        Disjoint (crossed.component i).carrier (crossed.component j).carrier := by
      intro i j hij
      rw [Knot.Link.carrier_component, Knot.Link.carrier_component, Set.disjoint_left]
      rintro x ⟨s, rfl⟩ ⟨t, ht⟩
      exact hij (crossed.injective ht).1.symm
    have hs : ∀ i : Fin 3, i ≠ 1 → Disjoint sumKnot.carrier (crossed.component i).carrier := by
      intro i hi
      rw [Knot.Link.carrier_component, Kirby.carrier_eq_range_zero, Set.disjoint_left]
      rintro x ⟨s, rfl⟩ ⟨t, ht⟩
      rw [sumKnot_apply] at ht
      have he : Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := by
        simp [Complex.norm_exp_ofReal_mul_I]
      fin_cases i
      · exact Complex.exp_ne_zero _ (crossed_meets.2 _ he t ht)
      · exact hi rfl
      · refine sumDisc_ne_flatCap (Complex.exp (s * Complex.I))
          (w := Complex.exp (t * Complex.I)) (by simp [Complex.norm_exp_ofReal_mul_I]) ?_
        exact ht.symm.trans ((isSpanningDisc_crossed (i := 2) (by decide)).2.2.2 t).symm
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact (hs 0 (by decide)).symm
    · exact hc 0 2 (by decide)
    · exact hs 0 (by decide)
    · exact absurd rfl hab
    · exact hs 2 (by decide)
    · exact hc 2 0 (by decide)
    · exact (hs 2 (by decide)).symm
    · exact absurd rfl hab)

theorem crossedSum_of_ne {i : Fin 3} (hi : i ≠ 1) : crossedSum i = crossed i := by
  fin_cases i
  exacts [rfl, absurd rfl hi, rfl]

/-- Before: the framed circle between two dotted ones. -/
def start : KirbyDiagram :=
  ⟨3, ⟨crossed, fun _ => 0⟩, {(0 : Fin 3)}ᶜ, fun _ _ => rfl, flatCap,
    fun _ hi => isSpanningDisc_crossed hi,
    fun i _ j _ hij => (isSpanningDiscFamily_circles Set.univ).2 i trivial j trivial hij⟩

/-- After the band sum. -/
def finish : KirbyDiagram :=
  ⟨3, ⟨crossedSum, fun _ => 0⟩, {(0 : Fin 3)}ᶜ, fun _ _ => rfl, slidCap, fun i hi => by
      obtain ⟨h1, h2, h3, h4⟩ := (isSpanningDiscFamily_slid Set.univ).1 i trivial
      refine ⟨h1, h2, h3, fun t => (h4 t).trans ?_⟩
      fin_cases i
      · exact absurd rfl hi
      · rfl
      · exact congrFun (crossed_of_ne (i := 2) (by decide)).symm t,
    fun i _ j _ hij => (isSpanningDiscFamily_slid Set.univ).2 i trivial j trivial hij⟩

/-- The data of a dotted slide, all but that the band avoids the framed circle. -/
theorem slide_data :
    (∀ k : Fin 3, k ≠ 1 → crossedSum k = crossed k) ∧
      (crossedTube.corePair 2).sphereLinkingNumber 0 1 = 0 ∧
      IsSpanningDiscFamily crossed {(0 : Fin 3)}ᶜ flatCap ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, band p ∉ crossedTube 2 '' (Set.univ ×ˢ ball (0 : ℂ) 1)) ∧
      (∀ k : Fin 3, k ≠ 0 → ∀ t, crossedTube.parallel 2 0 t ∉ flatCap k '' closedBall 0 1) ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, p.1 ≠ 0 → ∀ k : Fin 3, k ≠ 0 →
        band p ∉ flatCap k '' closedBall 0 1) ∧
      IsBandSum band (crossed.component 1) (crossedTube.parallel 2)
        (crossedSum.component 1) := by
  obtain ⟨-, h2, -, -, h5, h6, h7, h8⟩ := SlideWitness.slide_data Set.univ
  have he : ∀ x, crossedTube 2 x = tube 2 x := crossedTube_two
  have hp : crossedTube.parallel 2 = tube.parallel 2 := Knot.Link.ext fun _ t => he (t, 1)
  have hcp : crossedTube.corePair 2 = tube.corePair 2 := Knot.Link.ext fun _ _ => he _
  have h1 : crossed.component 1 = circles.component 1 :=
    Knot.Link.ext fun _ t => congrFun (crossed_of_ne (i := 1) (by decide)) t
  have h8' : (slid.component 1) = crossedSum.component 1 := Knot.Link.ext fun _ _ => rfl
  refine ⟨fun k hk => crossedSum_of_ne hk, by rw [hcp]; exact h2,
    ⟨fun i hi => isSpanningDisc_crossed hi,
      fun i _ j _ hij => (isSpanningDiscFamily_circles Set.univ).2 i trivial j trivial hij⟩,
    fun p hp' => by rw [Set.image_congr fun x _ => he x]; exact h5 p hp',
    fun k _ t => by rw [hp]; exact h6 k trivial t,
    fun p hp' hne k _ => h7 p hp' hne k trivial, ?_⟩
  rw [h1, hp, ← h8']
  exact h8

end HandleCalculus.CrossedBand
