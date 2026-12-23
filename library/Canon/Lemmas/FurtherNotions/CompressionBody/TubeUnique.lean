/-
Two tubes about one circle in a surface differ by an isotopy near the circle.
-/
import Canon.Lemmas.CassonGordon.Filling.Direction
import Canon.Lemmas.Manifold.BandLift
import Canon.Lemmas.Manifold.GermExtension

/-!
# Tubes about a circle in a surface are unique

Two injective local diffeomorphisms of the cylinder with the same core are carried into each other
near the core by an isotopy of the surface with compact support in any given neighbourhood of the
core, up to an inversion of the circle and an exchange of the sides.  In the coordinates of the
punctured plane the first tube is a germ along the unit circle that has a lift `(A, b)` to the
strip; the straight line from the identity to `(A, b)` is an isotopy of germs, and it extends.

## Main results

* `FurtherNotions.exists_supportedFamily_circleGerm`: germs along the unit circle extend by isotopies.
* `FurtherNotions.exists_diffeotopy_tube`: tubes about one circle are isotopic.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherNotions

/-- The map of the strip onto the punctured plane. -/
private def wrap (p : ℝ × ℝ) : ℂ := Complex.exp (p.2 + p.1 * Complex.I)

private theorem wrap_ne_zero (p : ℝ × ℝ) : wrap p ≠ 0 := Complex.exp_ne_zero _

private theorem norm_wrap (p : ℝ × ℝ) : ‖wrap p‖ = Real.exp p.2 := by
  simp [wrap, Complex.norm_exp]

private theorem log_norm_wrap (p : ℝ × ℝ) : Real.log ‖wrap p‖ = p.2 := by
  rw [norm_wrap, Real.log_exp]

private theorem wrap_add (θ t : ℝ) (k : ℤ) : wrap (θ + k * (2 * Real.pi), t) = wrap (θ, t) := by
  unfold wrap
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

/-- Every point but the centre has polar coordinates near given ones. -/
private theorem wrap_polar {z w : ℂ} {θ t : ℝ} (hz : z = wrap (θ, t)) (hw : w ≠ 0) :
    wrap (θ + (w / z).arg, Real.log ‖w‖) = w := by
  have hz0 : z ≠ 0 := hz ▸ wrap_ne_zero _
  have h1 : ((‖w / z‖ : ℝ) : ℂ) * Complex.exp ((w / z).arg * Complex.I) = w / z :=
    Complex.norm_mul_exp_arg_mul_I _
  have h2 : Complex.exp ((Real.log ‖w‖ : ℝ) : ℂ) = (‖w‖ : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw)]
  have h3 : (‖z‖ : ℂ) * Complex.exp (θ * Complex.I) = z := by
    rw [hz, norm_wrap, wrap, Complex.exp_add, Complex.ofReal_exp]
  unfold wrap
  rw [Complex.exp_add, h2]
  push_cast
  rw [add_mul, Complex.exp_add]
  have h4 : (‖w‖ : ℂ) = ‖w / z‖ * ‖z‖ := by
    rw [← Complex.ofReal_mul, ← norm_mul, div_mul_cancel₀ _ hz0]
  rw [h4]
  calc ((‖w / z‖ : ℝ) : ℂ) * (‖z‖ : ℂ) * (Complex.exp (θ * Complex.I) *
        Complex.exp ((w / z).arg * Complex.I))
      = (((‖w / z‖ : ℝ) : ℂ) * Complex.exp ((w / z).arg * Complex.I)) *
          ((‖z‖ : ℂ) * Complex.exp (θ * Complex.I)) := by ring
    _ = w := by rw [h1, h3, div_mul_cancel₀ _ hz0]

private theorem exists_wrap {z : ℂ} (hz : z ≠ 0) : z = wrap (z.arg, Real.log ‖z‖) := by
  have h := wrap_polar (z := 1) (w := z) (θ := 0) (t := 0) (by simp [wrap]) hz
  rw [div_one, zero_add] at h
  exact h.symm

/-- The differential of the map onto the punctured plane. -/
private theorem hasFDerivAt_wrap (p : ℝ × ℝ) :
    HasFDerivAt wrap (wrap p • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.2 : ℂ) + q.1 * Complex.I)
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ) +
        Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    (Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_snd).add
      ((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).mul_const Complex.I)
  exact h1.cexp

/-- The differential of the map onto the punctured plane, at a vector. -/
private theorem fderiv_wrap_apply (p v : ℝ × ℝ) :
    fderiv ℝ wrap p v = wrap p * (v.2 + v.1 * Complex.I) := by
  rw [(hasFDerivAt_wrap p).fderiv]
  simp
  ring

private theorem exists_fderiv_wrap_eq (p : ℝ × ℝ) (u : ℂ) : ∃ v, fderiv ℝ wrap p v = u := by
  refine ⟨((u / wrap p).im, (u / wrap p).re), ?_⟩
  rw [fderiv_wrap_apply, Complex.re_add_im, mul_div_cancel₀ _ (wrap_ne_zero p)]

private theorem eq_zero_of_fderiv_wrap {p v : ℝ × ℝ} (h : fderiv ℝ wrap p v = 0) : v = 0 := by
  rw [fderiv_wrap_apply, mul_eq_zero, or_iff_right (wrap_ne_zero p)] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  exact Prod.ext h2 h1

section Germ

variable {A b : ℝ × ℝ → ℝ} {a : ℝ}

/-- **Germs along the unit circle.**  Let `(A, b)` be smooth on the strip `|t| < a` and commute
with the translations of the angle, let `b` vanish on the line and let the derivatives of `A` along
the line and of `b` across it be positive.  The germ along the unit circle with the lift `(A, b)`
is the end of an isotopy of the plane with compact support in any given neighbourhood of the
circle. -/
theorem exists_supportedFamily_circleGerm (ha : 0 < a) (hA : ContDiffOn ℝ ∞ A {p | |p.2| < a})
    (hb : ContDiffOn ℝ ∞ b {p | |p.2| < a})
    (hAper : ∀ (θ t : ℝ) (k : ℤ), |t| < a →
      A (θ + k * (2 * Real.pi), t) = A (θ, t) + k * (2 * Real.pi))
    (hbper : ∀ (θ t : ℝ) (k : ℤ), |t| < a → b (θ + k * (2 * Real.pi), t) = b (θ, t))
    (hb0 : ∀ θ, b (θ, 0) = 0) (hAd : ∀ θ, 0 < fderiv ℝ A (θ, 0) (1, 0))
    (hbd : ∀ θ, 0 < fderiv ℝ b (θ, 0) (0, 1)) {O : Set ℂ} (hO : IsOpen O)
    (hcirc : Metric.sphere (0 : ℂ) 1 ⊆ O) :
    ∃ (Θ : ℝ → ℂ → ℂ) (δ : ℝ), Manifold.IsSupportedFamily O Θ ∧ 0 < δ ∧
      ∀ θ t : ℝ, |t| < δ → Θ 1 (Complex.exp (t + θ * Complex.I)) =
        Complex.exp (b (θ, t) + A (θ, t) * Complex.I) := by
  have hS : IsOpen {p : ℝ × ℝ | |p.2| < a} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  set P : ℝ × ℝ → ℂ := fun p => ((b p - p.2 : ℝ) : ℂ) + ((A p - p.1 : ℝ) : ℂ) * Complex.I with hP
  have hPs : ContDiffOn ℝ ∞ P {p | |p.2| < a} :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hb.sub contDiffOn_snd)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.sub contDiffOn_fst)).mul contDiffOn_const)
  have hPper : ∀ (θ t : ℝ) (k : ℤ), |t| < a → P (θ + k * (2 * Real.pi), t) = P (θ, t) :=
    fun θ t k ht => by simp only [hP, hAper θ t k ht, hbper θ t k ht, add_sub_add_right_eq_sub]
  set W : Set ℂ := {z | z ≠ 0 ∧ |Real.log ‖z‖| < a} with hW
  have hWo : IsOpen W := by
    have h1 : ContinuousOn (fun z : ℂ => |Real.log ‖z‖|) {z | z ≠ 0} :=
      (continuous_norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz).abs
    exact h1.isOpen_inter_preimage isOpen_ne isOpen_Iio
  -- the logarithm of the germ over the identity
  set h : ℂ → ℂ := fun z => P (z.arg, Real.log ‖z‖) with hh
  have hwrap : ∀ θ t : ℝ, |t| < a → h (wrap (θ, t)) = P (θ, t) := fun θ t ht => by
    have h1 := exists_wrap (wrap_ne_zero (θ, t))
    rw [log_norm_wrap] at h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 := congrArg Complex.im hk
    simp at h2
    simp only [hh, log_norm_wrap]
    rw [← hPper _ t k ht, ← h2]
  have hhW : ∀ z ∈ W, ContDiffAt ℝ ∞ h z := fun z hz => by
    have hz1 : z = wrap (z.arg, Real.log ‖z‖) := exists_wrap hz.1
    have hev : h =ᶠ[𝓝 z] fun w => P (z.arg + (w / z).arg, Real.log ‖w‖) := by
      filter_upwards [hWo.mem_nhds hz] with w hw
      conv_lhs => rw [← wrap_polar hz1 hw.1]
      exact hwrap _ _ hw.2
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (w / z).arg) z :=
      ContDiffAt.comp z (g := Complex.arg) (f := fun w : ℂ => w / z) (Manifold.contDiffAt_arg
        (by rw [div_self hz.1]; exact Complex.one_mem_slitPlane)) (contDiffAt_id.div_const z)
    have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ‖w‖) z :=
      (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hz.1)).comp z (contDiffAt_norm ℝ hz.1)
    refine ContDiffAt.comp z (g := P) (f := fun w => (z.arg + (w / z).arg, Real.log ‖w‖))
      (hPs.contDiffAt (hS.mem_nhds hz.2)) ((contDiffAt_const.add h1).prodMk h2)
  set f : ℝ → ℂ → ℂ := fun s z => z * Complex.exp (s * h z) with hf
  set Φ : ℝ → ℝ × ℝ → ℝ × ℝ := fun s p => (p.1 + s * (A p - p.1), p.2 + s * (b p - p.2)) with hΦ
  have hfw : ∀ (s θ t : ℝ), |t| < a → f s (wrap (θ, t)) = wrap (Φ s (θ, t)) := fun s θ t ht => by
    simp only [hf, hwrap θ t ht, hP, hΦ]
    unfold wrap
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hfs : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := fun p hp => by
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => h q.2) p := (hhW p.2 hp.2).comp p contDiffAt_snd
    have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (q.1 : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
    exact (contDiffAt_snd.mul (h2.mul h1).cexp).contDiffWithinAt
  have ha0 : |(0 : ℝ)| < a := by simpa using ha
  have hcore : ∀ z ∈ Metric.sphere (0 : ℂ) 1, z = wrap (z.arg, 0) ∧ z ∈ W := fun z hz => by
    have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
    have h2 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
    refine ⟨?_, h2, by rwa [h1, Real.log_one]⟩
    have h3 := exists_wrap h2
    rwa [h1, Real.log_one] at h3
  -- the angles along the core
  have hΦ0 : ∀ s θ, Φ s (θ, 0) = (θ + s * (A (θ, 0) - θ), 0) := fun s θ => by
    simp [hΦ, hb0]
  have hAat : ∀ θ, DifferentiableAt ℝ A (θ, 0) := fun θ =>
    (hA.differentiableOn (by simp)).differentiableAt (hS.mem_nhds ha0)
  have hbat : ∀ θ, DifferentiableAt ℝ b (θ, 0) := fun θ =>
    (hb.differentiableOn (by simp)).differentiableAt (hS.mem_nhds ha0)
  have hmono : ∀ s ∈ Icc (0 : ℝ) 1, StrictMono fun θ => θ + s * (A (θ, 0) - θ) := fun s hs => by
    refine strictMono_of_deriv_pos fun θ => ?_
    have h1 := Circle.hasDerivAt_fst_slice (f := A) (p := (θ, 0)) (hAat θ)
    have h2 : HasDerivAt (fun θ => θ + s * (A (θ, 0) - θ))
        (1 + s * (fderiv ℝ A (θ, 0) (1, 0) - 1)) θ :=
      (hasDerivAt_id θ).add ((h1.sub (hasDerivAt_id θ)).const_mul s)
    rw [h2.deriv]
    rcases lt_or_ge s 1 with h | h
    · nlinarith [mul_nonneg hs.1 (hAd θ).le]
    · rw [le_antisymm hs.2 h]
      linarith [hAd θ]
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) (Metric.sphere 0 1) := fun s hs z hz w hw e => by
    rw [(hcore z hz).1, (hcore w hw).1, hfw s _ _ ha0, hfw s _ _ ha0, hΦ0, hΦ0] at e
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
    have h1 := congrArg Complex.im hk
    simp at h1
    have h2 : z.arg = w.arg + k * (2 * Real.pi) := (hmono s hs).injective (by
      simp only [hAper _ _ _ ha0]
      linear_combination h1)
    rw [(hcore z hz).1, (hcore w hw).1, h2, wrap_add]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.sphere (0 : ℂ) 1,
      Bijective (fderiv ℝ (f s) z) := by
    intro s hs z hz
    obtain ⟨hz1, hzW⟩ := hcore z hz
    set θ := z.arg
    have hfd : DifferentiableAt ℝ (f s) z :=
      (((hfs.contDiffAt ((isOpen_univ.prod hWo).mem_nhds (x := (s, z)) ⟨mem_univ _, hzW⟩)).comp z
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    have hΦd : HasFDerivAt (Φ s) (((ContinuousLinearMap.fst ℝ ℝ ℝ) +
        s • (fderiv ℝ A (θ, 0) - ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ) +
          s • (fderiv ℝ b (θ, 0) - ContinuousLinearMap.snd ℝ ℝ ℝ))) (θ, 0) :=
      (hasFDerivAt_fst.add (((hAat θ).hasFDerivAt.sub hasFDerivAt_fst).const_mul s)).prodMk
        (hasFDerivAt_snd.add (((hbat θ).hasFDerivAt.sub hasFDerivAt_snd).const_mul s))
    have hev : f s ∘ wrap =ᶠ[𝓝 (θ, (0 : ℝ))] wrap ∘ Φ s := by
      filter_upwards [hS.mem_nhds (show ((θ, 0) : ℝ × ℝ) ∈ _ from ha0)] with p hp
      exact hfw s p.1 p.2 hp
    have hchain : ∀ v, fderiv ℝ (f s) z (fderiv ℝ wrap (θ, 0) v) =
        fderiv ℝ wrap (Φ s (θ, 0)) (fderiv ℝ (Φ s) (θ, 0) v) := fun v => by
      have h1 := hev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ (by rw [← hz1]; exact hfd) (hasFDerivAt_wrap _).differentiableAt,
        fderiv_comp _ (hasFDerivAt_wrap _).differentiableAt hΦd.differentiableAt, ← hz1] at h1
      exact congrArg (fun L => L v) h1
    have hb1 : fderiv ℝ b (θ, 0) (1, 0) = 0 := by
      have h := Circle.hasDerivAt_fst_slice (f := b) (p := (θ, 0)) (hbat θ)
      simp only [hb0] at h
      exact h.unique (hasDerivAt_const θ 0)
    have hi : Injective (fderiv ℝ (f s) z) := by
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      obtain ⟨v, rfl⟩ := exists_fderiv_wrap_eq (θ, 0) u
      rw [hchain] at hu
      have h1 := eq_zero_of_fderiv_wrap hu
      rw [hΦd.fderiv] at h1
      have hv : ∀ L : ℝ × ℝ →L[ℝ] ℝ, L v = v.1 * L (1, 0) + v.2 * L (0, 1) := fun L => by
        conv_lhs => rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • ((0, 1) : ℝ × ℝ) by ext <;> simp,
          map_add, map_smul, map_smul]
        rfl
      have h2 : v.2 + s * (fderiv ℝ b (θ, 0) v - v.2) = 0 := congrArg Prod.snd h1
      have h3 : v.1 + s * (fderiv ℝ A (θ, 0) v - v.1) = 0 := congrArg Prod.fst h1
      rw [hv, hb1, mul_zero, zero_add] at h2
      have h4 : v.2 = 0 := by
        have h5 : v.2 * (1 + s * (fderiv ℝ b (θ, 0) (0, 1) - 1)) = 0 := by linear_combination h2
        refine (mul_eq_zero.1 h5).resolve_right (ne_of_gt ?_)
        rcases lt_or_ge s 1 with h | h
        · nlinarith [mul_nonneg hs.1 (hbd θ).le]
        · rw [le_antisymm hs.2 h]
          linarith [hbd θ]
      rw [hv, h4, zero_mul, add_zero] at h3
      have h5 : v.1 = 0 := by
        have h6 : v.1 * (1 + s * (fderiv ℝ A (θ, 0) (1, 0) - 1)) = 0 := by linear_combination h3
        refine (mul_eq_zero.1 h6).resolve_right (ne_of_gt ?_)
        rcases lt_or_ge s 1 with h | h
        · nlinarith [mul_nonneg hs.1 (hAd θ).le]
        · rw [le_antisymm hs.2 h]
          linarith [hAd θ]
      rw [show v = 0 from Prod.ext h5 h4, map_zero]
    exact ⟨hi, LinearMap.injective_iff_surjective.1 (show Injective
      (fderiv ℝ (f s) z : ℂ →ₗ[ℝ] ℂ) from hi)⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hag⟩ := Manifold.exists_supportedFamily_extending
    (isCompact_sphere (0 : ℂ) 1) hWo (fun z hz => (hcore z hz).2) hfs (fun z _ => by simp [hf]) hO
    isOpen_empty (fun _ _ hy => hy.1.elim) hinj hder fun s hs z hz => Or.inl (hcirc (by
      rw [(hcore z hz).1, hfw s _ _ ha0, hΦ0, mem_sphere_zero_iff_norm, norm_wrap, Real.exp_zero]))
  obtain ⟨U, hU, hKU, hUag⟩ := mem_nhdsSet_iff_exists.1 hag
  obtain ⟨δ, hδ, hδU⟩ := Circle.exists_strip_mem (O := wrap ⁻¹' U ∩ {p | |p.2| < a})
    ((hU.preimage (continuous_iff_continuousAt.2 fun p =>
      (hasFDerivAt_wrap p).continuousAt)).inter hS)
    (fun θ => ⟨hKU (by rw [mem_sphere_zero_iff_norm, norm_wrap, Real.exp_zero]), ha0⟩)
    fun θ t k hp => ⟨by
      show wrap _ ∈ U
      rw [wrap_add]
      exact hp.1, hp.2⟩
  refine ⟨Θ, δ, hΘ, hδ, fun θ t ht => ?_⟩
  obtain ⟨h1, h2⟩ := hδU θ t ht.le
  have h3 : Θ 1 (wrap (θ, t)) = f (τ 1) (wrap (θ, t)) := hUag h1 1
  rw [hτ1, hfw _ _ _ h2] at h3
  refine h3.trans ?_
  simp [hΦ, wrap]

end Germ

/-- The punctured plane as a cylinder. -/
private def unwrap (z : ℂ) : Circle × ℝ := (Complex.circleArg z, Real.log ‖z‖)

private theorem unwrap_wrap (θ t : ℝ) : unwrap (wrap (θ, t)) = (Circle.exp θ, t) := by
  refine Prod.ext ?_ (log_norm_wrap _)
  have h : wrap (θ, t) = (Real.exp t : ℂ) * (Circle.exp θ : ℂ) := by
    rw [wrap, Complex.exp_add, Circle.coe_exp, Complex.ofReal_exp]
  show Complex.circleArg _ = _
  rw [h, Complex.circleArg_ofReal_mul_coe (Real.exp_pos t)]

private theorem isLocalDiffeomorphAt_unwrap {z : ℂ} (hz : z ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ unwrap z := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  refine ⟨
    { toFun := unwrap
      invFun := fun p => (Real.exp p.2 : ℂ) * p.1
      source := {z | z ≠ 0}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun p _ => mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
        (Circle.coe_ne_zero _)
      left_inv' := fun w hw => by
        show (Real.exp (Real.log ‖w‖) : ℂ) * Complex.circleArg w = w
        rw [Real.exp_log (norm_pos_iff.2 hw), Complex.norm_mul_circleArg]
      right_inv' := fun p _ => Prod.ext (Complex.circleArg_ofReal_mul_coe (Real.exp_pos _) _)
        (by simp [unwrap, Circle.norm_coe])
      open_source := isOpen_ne
      open_target := isOpen_univ
      contMDiffOn_toFun := fun w hw => (ContMDiffAt.prodMk (Complex.contMDiffAt_circleArg hw)
        ((Real.contDiffAt_log.2 (norm_ne_zero_iff.2 hw)).comp w
          (contDiffAt_norm ℝ hw)).contMDiffAt).contMDiffWithinAt
      contMDiffOn_invFun := (((Real.contDiff_exp.contMDiff.comp contMDiff_snd).smul
        (contMDiff_coe_sphere.comp contMDiff_fst)).congr fun q => by
          simp [Complex.real_smul]).contMDiffOn }, hz, fun _ _ => rfl⟩

private theorem injOn_unwrap : InjOn unwrap {z | z ≠ 0} := fun z hz w hw h => by
  rw [← Complex.norm_mul_circleArg z, ← Complex.norm_mul_circleArg w]
  rw [show Complex.circleArg z = Complex.circleArg w from congrArg Prod.fst h,
    Real.log_injOn_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw) (congrArg Prod.snd h)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S] [T2Space S]

/-- **Tubes about one circle are isotopic.**  Let `c` and `e` be injective local diffeomorphisms of
the cylinder into a Hausdorff manifold with the same core, and let `V` be a neighbourhood of the
core.  A smooth isotopy with compact support in `V` carries `c` near the core to `e` with,
possibly, the circle inverted and the sides exchanged. -/
theorem exists_diffeotopy_tube {c e : Circle × ℝ → S}
    (hc : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) J ∞ c) (hci : Injective c)
    (he : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℝ)) J ∞ e) (hei : Injective e)
    (h : range (fun u => c (u, 0)) = range fun u => e (u, 0)) {V : Set S} (hV : IsOpen V)
    (hcV : ∀ u, c (u, 0) ∈ V) :
    ∃ (D : ℝ → S ≃ₘ⟮J, J⟯ S) (K : Set S) (κ : Circle → Circle) (s δ : ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × S => D p.1 p.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × S => (D p.1).symm p.2) ∧
      (∀ x, D 0 x = x) ∧ IsCompact K ∧ K ⊆ V ∧ (∀ t, ∀ x ∉ K, D t x = x) ∧
      (κ = id ∨ κ = fun u => u⁻¹) ∧ (s = 1 ∨ s = -1) ∧ 0 < δ ∧
      ∀ u x, |x| < δ → D 1 (c (u, x)) = e (κ u, s * x) := by
  obtain ⟨A, b, a, m, ha, hm, hAs, hbs, hAper, hbper, hb0, hAd, hbd, hcA⟩ :=
    Manifold.exists_band_lift hc hci he hei fun z => by
      obtain ⟨z', hz'⟩ := h.subset (mem_range_self z)
      exact ⟨z', hz'.symm⟩
  have hS : IsOpen {p : ℝ × ℝ | |p.2| < a} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have hmem : ∀ θ : ℝ, {p : ℝ × ℝ | |p.2| < a} ∈ 𝓝 (θ, (0 : ℝ)) := fun θ =>
    hS.mem_nhds (by simpa using ha)
  have hm2 : (m : ℝ) * m = 1 := by rcases hm with rfl | rfl <;> norm_num
  -- the sides
  obtain ⟨s, hs, hbs'⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ θ, 0 < s * fderiv ℝ b (θ, 0) (0, 1) := by
    have hcont : Continuous fun θ : ℝ => fderiv ℝ b (θ, 0) (0, 1) :=
      ((hbs.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply
        continuousOn_const).comp_continuous (continuous_id.prodMk continuous_const)
        fun θ => by simpa using ha
    rcases lt_or_gt_of_ne (hbd 0).symm with h | h
    · refine ⟨1, Or.inl rfl, fun θ => ?_⟩
      by_contra hle
      obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := θ) (b := 0) hcont.continuousOn
        (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inl ⟨by linarith [not_lt.1 hle], h.le⟩))
      exact hbd x hx
    · refine ⟨-1, Or.inr rfl, fun θ => ?_⟩
      by_contra hle
      obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := θ) (b := 0) hcont.continuousOn
        (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (Or.inr ⟨h.le, by linarith [not_lt.1 hle]⟩))
      exact hbd x hx
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the inversion of the circle
  obtain ⟨κ, hκ', hκ⟩ : ∃ κ : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle,
      ((κ : Circle → Circle) = id ∨ (κ : Circle → Circle) = fun z => z⁻¹) ∧
      ∀ θ, κ (Circle.exp θ) = Circle.exp (m * θ) := by
    rcases hm with rfl | rfl
    · exact ⟨Diffeomorph.refl _ _ _, Or.inl rfl, fun θ => by simp⟩
    · refine ⟨{ toEquiv := Equiv.inv Circle
                contMDiff_toFun := contMDiff_inv _ _
                contMDiff_invFun := contMDiff_inv _ _ }, Or.inr rfl, fun θ => ?_⟩
      show (Circle.exp θ)⁻¹ = _
      simp [Circle.exp_neg]
  let σ : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
    { toFun := fun x => s * x
      invFun := fun x => s * x
      left_inv := fun x => by linear_combination x * hs2
      right_inv := fun x => by linear_combination x * hs2
      contMDiff_toFun := (contDiff_const.mul contDiff_id).contMDiff
      contMDiff_invFun := (contDiff_const.mul contDiff_id).contMDiff }
  -- the second tube, turned, as a chart of the punctured plane
  set q : ℂ → S := e ∘ (κ.prodCongr σ) ∘ unwrap with hq
  have hqw : ∀ θ t : ℝ, q (wrap (θ, t)) = e (Circle.exp (m * θ), s * t) := fun θ t => by
    show e (κ (unwrap _).1, s * (unwrap _).2) = _
    rw [unwrap_wrap, hκ]
  have hqW : ∀ z ∈ {z : ℂ | z ≠ 0}, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) J ∞ q z := fun z hz =>
    IsLocalDiffeomorphAt.comp J S (isLocalDiffeomorphAt_unwrap hz) (IsLocalDiffeomorphAt.comp J S
      ((κ.prodCongr σ).isLocalDiffeomorph _) (he _))
  have hqi : InjOn q {z | z ≠ 0} := fun z hz w hw e' =>
    injOn_unwrap hz hw ((κ.prodCongr σ).injective (hei e'))
  have hqc : ContinuousOn q {z | z ≠ 0} := fun z hz =>
    (hqW z hz).contMDiffAt.continuousAt.continuousWithinAt
  have hW : IsOpen {z : ℂ | z ≠ 0} := isOpen_ne
  obtain ⟨Θ, δ, hΘ, hδ, hΘ1⟩ := exists_supportedFamily_circleGerm (A := fun p => m * A p)
    (b := fun p => s * b p) ha (contDiffOn_const.mul hAs) (contDiffOn_const.mul hbs)
    (fun θ t k ht => by
      simp only [hAper θ t k ht]
      linear_combination ((k : ℝ) * (2 * Real.pi)) * hm2)
    (fun θ t k ht => by simp only [hbper θ t k ht]) (fun θ => by simp only [hb0, mul_zero])
    (fun θ => by
      rw [fderiv_const_mul ((hAs.differentiableOn (by simp)).differentiableAt (hmem θ))]
      exact hAd θ)
    (fun θ => by
      rw [fderiv_const_mul ((hbs.differentiableOn (by simp)).differentiableAt (hmem θ))]
      exact hbs' θ)
    (hqc.isOpen_inter_preimage hW hV) fun z hz => by
      have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have h2 : z ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
      refine ⟨h2, ?_⟩
      have h3 := exists_wrap h2
      rw [h1, Real.log_one] at h3
      rw [h3, mem_preimage, hqw, mul_zero]
      obtain ⟨u, hu⟩ := h.superset (mem_range_self (Circle.exp (m * z.arg)))
      exact hu ▸ hcV u
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  -- the isotopy of the plane, read in the chart
  have hfam : ∀ {Ψ : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily ({z | z ≠ 0} ∩ q ⁻¹' V) Ψ →
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞
        fun p : ℝ × S => Manifold.implantOn q {z | z ≠ 0} (Ψ p.1) p.2 := fun {Ψ} hΨ => by
    obtain ⟨h1, -, -, C, hC, hCO, hfix⟩ := id hΨ
    exact Manifold.contMDiff_implantOn (h := uncurry Ψ) hW hqW hqi hC
      (hCO.trans inter_subset_left) h1 hfix fun t => (hΨ.mono inter_subset_left).mapsTo t
  have hcomp : ∀ {Ψ Ψ' : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily ({z | z ≠ 0} ∩ q ⁻¹' V) Ψ →
      (∀ t z, Ψ' t (Ψ t z) = z) → ∀ t x, Manifold.implantOn q {z | z ≠ 0} (Ψ' t)
        (Manifold.implantOn q {z | z ≠ 0} (Ψ t) x) = x := fun {Ψ Ψ'} hΨ hi t x => by
    by_cases hx : x ∈ q '' {z | z ≠ 0}
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [Manifold.implantOn_apply hqi _ hz, Manifold.implantOn_apply hqi _
        ((hΨ.mono inter_subset_left).mapsTo t hz), hi]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  let D : ℝ → S ≃ₘ⟮J, J⟯ S := fun t =>
    { toFun := Manifold.implantOn q {z | z ≠ 0} (Θ' t)
      invFun := Manifold.implantOn q {z | z ≠ 0} (Θ t)
      left_inv := hcomp hΘ' (fun t z => (hinv t z).2) t
      right_inv := hcomp hΘ (fun t z => (hinv t z).1) t
      contMDiff_toFun := (hfam hΘ').comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hfam hΘ).comp (contMDiff_const.prodMk contMDiff_id) }
  obtain ⟨-, h0, -, C, hC, hCO, hfix⟩ := id hΘ'
  refine ⟨D, q '' C, κ, s, min δ a, hfam hΘ', hfam hΘ, fun x =>
    Manifold.implantOn_of_notMem_image hqi (C := ∅) (fun z _ => h0 z) (by simp),
    hC.image_of_continuousOn (hqc.mono (hCO.trans inter_subset_left)),
    image_subset_iff.2 fun z hz => (hCO hz).2,
    fun t x hx => Manifold.implantOn_of_notMem_image hqi (hfix t) hx, hκ', hs, lt_min hδ ha,
    fun u x hx => ?_⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hcx : c (Circle.exp θ, x) = q (Θ 1 (wrap (θ, x))) := by
    have h1 : Θ 1 (wrap (θ, x)) = wrap (m * A (θ, x), s * b (θ, x)) :=
      hΘ1 θ x (hx.trans_le (min_le_left _ _))
    rw [h1, hqw, hcA θ x (hx.trans_le (min_le_right _ _)), ← mul_assoc, ← mul_assoc, hm2, hs2,
      one_mul, one_mul]
  show Manifold.implantOn q {z | z ≠ 0} (Θ' 1) (c (Circle.exp θ, x)) = _
  rw [hcx, Manifold.implantOn_apply hqi _ ((hΘ.mono inter_subset_left).mapsTo 1 (wrap_ne_zero _)),
    (hinv 1 _).1, hqw, hκ]

end FurtherNotions
