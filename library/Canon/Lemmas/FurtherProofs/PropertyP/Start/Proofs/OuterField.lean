/-
A field on the three-sphere that turns the angle of a surface exterior next to the surface and the
knot.
-/
import Canon.KnotFloer.Proofs.Fibred.TurningField
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.RegularLevelTube.Fields

/-!
# The outer field of a surface exterior

Next to the knot and next to the Seifert surface a smooth field of the three-sphere turns the
angle of a surface exterior at unit speed, and next to the knot it runs down to the tube at constant
speed.  Away from both nothing is asked, so the angle may have critical points there.

## Main results

* `FurtherProofs.PropertyP.exists_outerField`
-/

noncomputable section

open Set Filter Function Topology Metric Bundle
open Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- The derivative of a function along a curve is the value of its differential at the velocity. -/
theorem mfderiv_velocity {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : N → W} {c : ℝ → N} {d : W}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) f (c 0))
    (hd : HasDerivAt (fun t => f (c t)) d 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, W) f (c 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c 0 (1 : ℝ)) = d := by
  have h := mfderiv_comp (0 : ℝ) hf hc
  rw [show f ∘ c = fun t => f (c t) from rfl, hd.hasFDerivAt.hasMFDerivAt.mfderiv] at h
  exact (congrArg (fun T => T (1 : ℝ)) h).symm.trans (one_smul ℝ d)

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The sine of the angle measured from a unit vector `e`. -/
private def sineFrom (φ : SphereThree → ℂ) (e : ℂ) (y : SphereThree) : ℝ :=
  e.re * (φ y).im - e.im * (φ y).re

private theorem contMDiff_sineFrom (hX : IsSurfaceExterior F τ E φ) (e : ℂ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (sineFrom φ e) :=
  (contMDiff_const.mul (Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff)).sub
    (contMDiff_const.mul (Complex.reCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff))

/-- The rate of the sine is the turn rate times the cosine. -/
private theorem rateAlong_sineFrom (hX : IsSurfaceExterior F τ E φ) (e : ℂ)
    (X : SphereThree → EuclideanSpace ℝ (Fin 3)) {y : SphereThree} (hy : 0 ≤ E.height y) :
    rateAlong X (sineFrom φ e) y = turnRate X φ y * (e.re * (φ y).re + e.im * (φ y).im) := by
  have hre := (Complex.reCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff).mdifferentiableAt
    (n := ∞) (by simp) (x := y)
  have him := (Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff).mdifferentiableAt
    (n := ∞) (by simp) (x := y)
  obtain ⟨hr, hi⟩ :=
    rateAlong_re_im_of_norm_eq_one hX.isSheet.contMDiff (eventually_norm_eq_one hX hy) X
  have hadd := rateAlong_add X (u := fun z => e.re * (φ z).im) (v := fun z => -e.im * (φ z).re)
    (mdifferentiableAt_const.mul him) (mdifferentiableAt_const.mul hre)
  rw [rateAlong_mul X (v := fun z => (φ z).im) mdifferentiableAt_const him,
    rateAlong_mul X (v := fun z => (φ z).re) mdifferentiableAt_const hre,
    rateAlong_const, rateAlong_const] at hadd
  rw [show sineFrom φ e = fun z => e.re * (φ z).im + -e.im * (φ z).re from funext fun z => by
    simp only [sineFrom]; ring, hadd, hr, hi]
  ring

/-- In the tube the angle and the height are independent. -/
private theorem exists_mfderiv_sineFrom_height (hX : IsSurfaceExterior F τ E φ) {x : SphereThree}
    (h0 : 0 ≤ E.height x) (h1 : E.height x < 1) (a b : ℝ) :
    ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (sineFrom φ (φ x)) x v = a ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) E.height x v = b := by
  obtain ⟨z, w, hx, hw1, hw2⟩ := exists_tube_of_height_lt hX h0 h1
  have hw0 : 0 < ‖w‖ := by linarith
  set k : ℝ := b / (2 * ‖w‖ ^ 2) with hk
  let γ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * ((k : ℂ) + a * Complex.I)) * w
  have hγ0 : γ 0 = w := by simp [γ]
  have hγd : DifferentiableAt ℝ γ 0 := by
    simp only [γ]
    exact ((Complex.ofRealCLM.differentiableAt.mul_const _).cexp).mul_const w
  have hγn : ∀ t, ‖γ t‖ = Real.exp (t * k) * ‖w‖ := fun t => by
    rw [norm_mul, Complex.norm_exp]
    simp
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 1 / 2 < ‖γ t‖ ∧ ‖γ t‖ < 2 :=
    hγd.continuousAt.norm.eventually ((isOpen_Ioo (a := (1 / 2 : ℝ)) (b := 2)).mem_nhds
      (show ‖γ 0‖ ∈ Ioo (1 / 2 : ℝ) 2 by rw [hγ0]; exact ⟨by linarith, hw2⟩))
  have hσ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (toSphereThree ∘ τ) :=
    hX.isSeifertFramedTube.1.isLocalDiffeomorph.contMDiff
  have hφx : φ x = w / (‖w‖ : ℂ) := hx ▸ hX.angle_tube z w (by linarith) hw2
  have hn : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hX.isSheet.norm_eq_one x h0, one_pow]
  let c : ℝ → SphereThree := fun t => toSphereThree (τ (z, γ t))
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c 0 :=
    (hσ.mdifferentiableAt (by simp) (x := (z, γ 0))).comp (0 : ℝ)
      (mdifferentiableAt_const.prodMk hγd.mdifferentiableAt)
  have hv : ∀ e, HasDerivAt (fun t => sineFrom φ e (c t)) a 0 →
      HasDerivAt (fun t => E.height (c t)) b 0 →
      ∃ v : TangentSpace (𝓡 3) (c 0), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (sineFrom φ e) (c 0) v = a ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) E.height (c 0) v = b := fun e ha hb =>
    ⟨_, mfderiv_velocity hc ((contMDiff_sineFrom hX _).mdifferentiableAt (by simp)) ha,
      mfderiv_velocity hc (E.isCompactSide.contMDiff.mdifferentiableAt (by simp)) hb⟩
  rw [show c 0 = x by simp only [c, hγ0, hx]] at hv
  refine hv _ ?_ ?_
  · have hd : HasDerivAt (fun t : ℝ => Real.sin (t * a)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).sin
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with t ⟨h2, h3⟩
    have hang : φ (toSphereThree (τ (z, γ t))) = Complex.exp ((t * a : ℝ) * Complex.I) * φ x := by
      rw [hX.angle_tube z _ h2 h3, hφx, hγn, Complex.ofReal_mul, Complex.ofReal_exp]
      have hw' : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw0.ne'
      show Complex.exp ((t : ℂ) * ((k : ℂ) + a * Complex.I)) * w /
        (Complex.exp ((t * k : ℝ) : ℂ) * (‖w‖ : ℂ)) = _
      rw [mul_add, Complex.exp_add, Complex.ofReal_mul]
      field_simp
      push_cast
      ring_nf
    rw [sineFrom, hang, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin (t * a) * hn
  · have hd : HasDerivAt (fun t : ℝ => (Real.exp (t * k) * ‖w‖) ^ 2 - 1) b 0 := by
      refine (((((hasDerivAt_id (0 : ℝ)).mul_const k).exp).mul_const ‖w‖).pow 2).sub_const 1
        |>.congr_deriv ?_
      simp only [id_eq, zero_mul, Real.exp_zero, one_mul, hk]
      field_simp
      simp only [Nat.cast_ofNat]
      ring
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with t ⟨_, h3⟩
    rw [hX.height_tube z _ h3, hγn]

/-- The rates along a multiple of a vector. -/
private theorem rateAlong_combo (u : SphereThree → ℝ) (x : SphereThree) (a b : ℝ)
    (v w : EuclideanSpace ℝ (Fin 3)) :
    rateAlong (fun _ => a • v + b • w) u x =
      a * rateAlong (fun _ => v) u x + b * rateAlong (fun _ => w) u x := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  show L (a • v + b • w) = a * L v + b * L w
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- Near the surface the imaginary part of the angle has a field along which it grows at unit
speed, and the angle is close to one only there. -/
private theorem exists_regular_zone (hX : IsSurfaceExterior F τ E φ) :
    ∃ δ > (0 : ℝ), δ < 1 ∧ ∀ x, 0 ≤ E.height x → 1 - δ ≤ (φ x).re →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0 := by
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff
  have hre : Continuous fun y => (φ y).re :=
    Complex.continuous_re.comp hX.isSheet.contMDiff.continuous
  set C : Set SphereThree := {x | 0 ≤ E.height x} ∩
    {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0}ᶜ
  have hC : IsCompact C := ((isClosed_le continuous_const
    E.isCompactSide.contMDiff.continuous).inter
      (Manifold.isOpen_setOf_mfderiv_ne_zero him).isClosed_compl).isCompact
  have hlt : ∀ x ∈ C, (φ x).re < 1 := fun x hx => by
    have h1 := hX.isSheet.norm_eq_one x hx.1
    refine lt_of_le_of_ne (h1 ▸ Complex.re_le_norm _) fun h => hx.2 (hX.isSheet.regular x hx.1 ?_)
    exact Complex.ext h (by
      have h2 := Complex.normSq_eq_norm_sq (φ x)
      rw [h1, Complex.normSq_apply, h] at h2
      simpa using h2)
  rcases C.eq_empty_or_nonempty with h | h
  · exact ⟨1 / 2, by norm_num, by norm_num, fun x hx _ h0 =>
      (h ▸ (show x ∈ C from ⟨hx, not_not.2 h0⟩) : x ∈ (∅ : Set SphereThree))⟩
  obtain ⟨p, hp, hmax⟩ := hC.exists_isMaxOn h hre.continuousOn
  have h1 := hlt p hp
  refine ⟨min (1 / 2) ((1 - (φ p).re) / 2), lt_min (by norm_num) (by linarith),
    (min_le_left _ _).trans_lt (by norm_num), fun x hx hxδ h0 => ?_⟩
  have h2 : (φ x).re ≤ (φ p).re := hmax (show x ∈ C from ⟨hx, not_not.2 h0⟩)
  linarith [min_le_right (1 / 2 : ℝ) ((1 - (φ p).re) / 2)]

/-- Next to the knot and next to the surface a smooth field turns the angle at unit speed, and
next to the knot it runs down at constant speed. -/
theorem exists_outerField (hX : IsSurfaceExterior F τ E φ) :
    ∃ (V : SphereThree → EuclideanSpace ℝ (Fin 3)) (δ : ℝ), 0 < δ ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) SphereThree)) ∧
      ∀ x, 0 ≤ E.height x →
        (E.height x ≤ 3 / 4 ∨ 1 - δ ≤ (φ x).re → turnRate V φ x = 1) ∧
        (E.height x ≤ 3 / 4 → rateAlong V E.height x = -4) := by
  classical
  obtain ⟨δ, hδ, hδ1, hreg⟩ := exists_regular_zone hX
  let t : ∀ x : SphereThree, Set (TangentSpace (𝓡 3) x) := fun x => {v | 0 ≤ E.height x →
    (E.height x ≤ 3 / 4 ∨ 1 - δ ≤ (φ x).re → turnRate (fun _ => v) φ x = 1) ∧
    (E.height x ≤ 3 / 4 → rateAlong (fun _ => v) E.height x = -4)}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b _ _ hab hx => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hu1 := (hu hx).1 h
      have hv1 := (hv hx).1 h
      simp only [turnRate] at hu1 hv1 ⊢
      erw [rateAlong_combo, rateAlong_combo]
      linear_combination a * hu1 + b * hv1 + hab
    · erw [rateAlong_combo]
      linear_combination a * (hu hx).2 h + b * (hv hx).2 h + (-4) * hab
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : SphereThree → Type _) t ht
    fun x₀ => by
    have hh := E.isCompactSide.contMDiff.continuous
    have hφ := hX.isSheet.contMDiff.continuous
    rcases lt_or_ge (E.height x₀) 0 with h0 | h0
    · exact ⟨_, (isOpen_lt hh continuous_const).mem_nhds h0, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : SphereThree → Type _)).contMDiffOn,
        fun y (hy : E.height y < 0) hy' => absurd hy' (not_le.2 hy)⟩
    rcases le_or_gt (E.height x₀) (3 / 4) with h1 | h1
    · -- next to the knot
      set e := φ x₀
      obtain ⟨U, hU, hZ⟩ := Manifold.exists_local_fields_mfderiv_eq_single
        (f := ![sineFrom φ e, E.height]) (x₀ := x₀)
        (fun l => by
          fin_cases l
          exacts [contMDiff_sineFrom hX e, E.isCompactSide.contMDiff])
        fun w => by
          obtain ⟨v, hv0, hv1⟩ :=
            exists_mfderiv_sineFrom_height hX h0 (by linarith) (w 0) (w 1)
          exact ⟨v, fun l => by fin_cases l <;> assumption⟩
      obtain ⟨Y, hYs, hY⟩ := hZ 0
      obtain ⟨Z, hZs, hZ⟩ := hZ 1
      set c : SphereThree → ℝ := fun y => e.re * (φ y).re + e.im * (φ y).im
      have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ c :=
        (contMDiff_const.mul (Complex.reCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff)).add
          (contMDiff_const.mul (Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff))
      have hc0 : c x₀ = 1 := by
        show e.re * e.re + e.im * e.im = 1
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hX.isSheet.norm_eq_one x₀ h0,
          one_pow]
      refine ⟨U ∩ {y | c y ≠ 0}, inter_mem hU ((isOpen_ne_fun hc.continuous
        continuous_const).mem_nhds (show c x₀ ≠ 0 by rw [hc0]; exact one_ne_zero)),
        fun y => c y • Y y + (-4 : ℝ) • Z y, ?_, fun y ⟨hyU, hyc⟩ hy0 => ?_⟩
      · exact ((hc.contMDiffOn.smul_section hYs).add_section
          (contMDiffOn_const.smul_section hZs)).mono inter_subset_left
      have hr : ∀ u : SphereThree → ℝ, rateAlong (fun _ => c y • Y y + (-4 : ℝ) • Z y) u y =
          c y * rateAlong (fun _ => Y y) u y + -4 * rateAlong (fun _ => Z y) u y := fun u =>
        rateAlong_combo u y _ _ _ _
      have hs := rateAlong_sineFrom hX e (fun _ => c y • Y y + (-4 : ℝ) • Z y) hy0
      rw [hr, show rateAlong (fun _ => Y y) (sineFrom φ e) y = 1 from
          (hY y hyU 0).trans (Pi.single_eq_same _ _),
        show rateAlong (fun _ => Z y) (sineFrom φ e) y = 0 from
          (hZ y hyU 0).trans (Pi.single_eq_of_ne (by decide) _)] at hs
      refine ⟨fun _ => ?_, fun _ => ?_⟩
      · exact mul_right_cancel₀ hyc (hs.symm.trans (by ring))
      · refine (hr E.height).trans ?_
        rw [show rateAlong (fun _ => Y y) E.height y = 0 from
            (hY y hyU 1).trans (Pi.single_eq_of_ne (by decide) _),
          show rateAlong (fun _ => Z y) E.height y = 1 from
            (hZ y hyU 1).trans (Pi.single_eq_same _ _)]
        ring
    rcases le_or_gt (1 - δ) (φ x₀).re with h2 | h2
    · -- next to the surface
      have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
        Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff
      obtain ⟨W, hW, Y, hYs, hY⟩ :=
        Manifold.exists_local_field_mfderiv_eq_one him (hreg x₀ h0 h2)
      have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).re :=
        Complex.reCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff
      refine ⟨W ∩ {y | 3 / 4 < E.height y}, inter_mem hW
        ((isOpen_lt continuous_const hh).mem_nhds h1), fun y => (φ y).re • Y y,
        (hre.contMDiffOn.smul_section hYs).mono inter_subset_left, fun y ⟨hyW, hy⟩ hy0 =>
          ⟨fun _ => ?_, fun h => absurd h (not_le.2 hy)⟩⟩
      obtain ⟨hr, hi⟩ := rateAlong_re_im_of_norm_eq_one hX.isSheet.contMDiff
        (eventually_norm_eq_one hX hy0) (fun _ => Y y)
      have hl : ∀ u : SphereThree → ℝ, rateAlong (fun _ => (φ y).re • Y y) u y =
          (φ y).re * rateAlong (fun _ => Y y) u y := fun u =>
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y).map_smul _ (Y y)
      have h3 : rateAlong (fun _ => Y y) (fun y => (φ y).im) y = 1 := hY y hyW
      have hn : (φ y).re * (φ y).re + (φ y).im * (φ y).im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hX.isSheet.norm_eq_one y hy0,
          one_pow]
      rw [h3] at hi
      show (φ y).re * rateAlong (fun _ => (φ y).re • Y y) (fun y => (φ y).im) y -
        (φ y).im * rateAlong (fun _ => (φ y).re • Y y) (fun y => (φ y).re) y = 1
      rw [hl, hl, h3, hr]
      linear_combination hn - (φ y).im * (φ y).im * hi
    · -- elsewhere
      refine ⟨{y | 3 / 4 < E.height y ∧ (φ y).re < 1 - δ}, ?_, fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : SphereThree → Type _)).contMDiffOn,
        fun y hy hy' => ⟨fun h => ?_, fun h => absurd h (not_le.2 hy.1)⟩⟩
      · exact ((isOpen_lt continuous_const hh).inter
          (isOpen_lt (Complex.continuous_re.comp hφ) continuous_const)).mem_nhds ⟨h1, h2⟩
      · exact (h.elim (not_le.2 hy.1) (not_le.2 hy.2)).elim
  exact ⟨fun x => s x, δ, hδ, s.contMDiff, fun x hx => hs x hx⟩

end FurtherProofs.PropertyP

end
