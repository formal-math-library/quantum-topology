/-
A tube about a torus in four-space whose normal planes turn along both circles.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A torus in four-space with a turning normal plane

The torus of the pairs of unit complex numbers has the logarithms of the absolute values as normal
coordinates.  Turned by the product of the two unit numbers these give a tube about the torus whose
frames turn once along each of the two circles.  The tube is a local diffeomorphism of the product
of two planes, doubly periodic in the first one.  By the disc theorem it may be assumed to be the
identity near a point.

## Main definitions

* `HandleCalculus.Gompf.torusTube`: the tube.

## Main results

* `HandleCalculus.Gompf.torusTube_eq_iff`: the periods.
* `HandleCalculus.Gompf.exists_torusTube`: the tube moved to be the identity near a point.
-/

open Set Function Filter Topology Metric Complex OpenPartialHomeomorph
open scoped ContDiff Real

noncomputable section

namespace HandleCalculus.Gompf

/-- The normal coordinate of the tube about the torus, turned. -/
def torusTurn (p : ℂ × ℂ) : ℂ :=
  exp ((p.1.re + p.1.im) * I) * univUnitBall p.2

/-- The logarithmic coordinates of the tube about the torus. -/
def torusLog (p : ℂ × ℂ) : ℂ × ℂ :=
  ((torusTurn p).re + p.1.im * I, (torusTurn p).im + p.1.re * I)

/-- The tube about the torus: the plane of the first coordinate covers the torus, the second
coordinate is the normal one. -/
def torusTube (p : ℂ × ℂ) : ℂ × ℂ :=
  (exp (torusLog p).1, exp (torusLog p).2)

/-- The coordinates of the tube, from the logarithmic ones. -/
def torusLogInv (q : ℂ × ℂ) : ℂ × ℂ :=
  (q.2.im + q.1.im * I, univUnitBall.symm (exp (-((q.2.im + q.1.im) * I)) * (q.1.re + q.2.re * I)))

theorem torusLogInv_torusLog (p : ℂ × ℂ) : torusLogInv (torusLog p) = p := by
  have h1 : (torusLog p).1.im = p.1.im := by simp [torusLog]
  have h2 : (torusLog p).2.im = p.1.re := by simp [torusLog]
  have h3 : ((torusLog p).1.re + (torusLog p).2.re * I : ℂ) = torusTurn p := by
    simp [torusLog, re_add_im]
  refine Prod.ext ?_ ?_
  · simp [torusLogInv, h1, h2, re_add_im]
  · rw [torusLogInv, h1, h2, h3, torusTurn, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero,
      one_mul]
    exact univUnitBall.left_inv (by simp [univUnitBall])

theorem contDiff_torusTurn : ContDiff ℝ ∞ torusTurn := by
  have h : ContDiff ℝ ∞ (univUnitBall : ℂ → ℂ) := contDiff_univUnitBall
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ((p.1.re + p.1.im) * I : ℂ) :=
    ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_fst)).add
      (ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_fst))).mul contDiff_const
  exact h1.cexp.mul (h.comp contDiff_snd)

theorem contDiff_torusLog : ContDiff ℝ ∞ torusLog := by
  have hr : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.1.re : ℂ) :=
    ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_fst)
  have hi : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.1.im : ℂ) :=
    ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_fst)
  exact ((ofRealCLM.contDiff.comp (reCLM.contDiff.comp contDiff_torusTurn)).add
    (hi.mul contDiff_const)).prodMk
    ((ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_torusTurn)).add
      (hr.mul contDiff_const))

theorem contDiff_torusTube : ContDiff ℝ ∞ torusTube :=
  (contDiff_fst.comp contDiff_torusLog).cexp.prodMk (contDiff_snd.comp contDiff_torusLog).cexp

/-- The inverse coordinates are differentiable where they are used. -/
theorem differentiableAt_torusLogInv (p : ℂ × ℂ) :
    DifferentiableAt ℝ torusLogInv (torusLog p) := by
  have hr : ∀ g : ℂ × ℂ → ℂ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun q => ((g q).re : ℂ) :=
    fun g hg => ofRealCLM.contDiff.comp (reCLM.contDiff.comp hg)
  have hi : ∀ g : ℂ × ℂ → ℂ, ContDiff ℝ ∞ g → ContDiff ℝ ∞ fun q => ((g q).im : ℂ) :=
    fun g hg => ofRealCLM.contDiff.comp (imCLM.contDiff.comp hg)
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ =>
      exp (-((q.2.im + q.1.im) * I)) * (q.1.re + q.2.re * I : ℂ) :=
    (((hi _ contDiff_snd).add (hi _ contDiff_fst)).mul contDiff_const).neg.cexp.mul
      ((hr _ contDiff_fst).add ((hr _ contDiff_snd).mul contDiff_const))
  have h2 : exp (-(((torusLog p).2.im + (torusLog p).1.im) * I)) *
      ((torusLog p).1.re + (torusLog p).2.re * I : ℂ) ∈ ball (0 : ℂ) 1 := by
    have h := congrArg Prod.snd (torusLogInv_torusLog p)
    have h3 : ((torusLog p).1.re + (torusLog p).2.re * I : ℂ) = torusTurn p := by
      simp [torusLog, re_add_im]
    have h4 : ((torusLog p).2.im + (torusLog p).1.im : ℂ) = p.1.re + p.1.im := by simp [torusLog]
    rw [h3, h4, torusTurn, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    exact univUnitBall.map_source (by simp [univUnitBall])
  have h5 : DifferentiableAt ℝ (univUnitBall.symm : ℂ → ℂ) _ :=
    ((contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt (isOpen_ball.mem_nhds h2)).differentiableAt
      (by simp)
  exact (((hi _ contDiff_snd).add ((hi _ contDiff_fst).mul contDiff_const)).differentiable
    (by simp) _).prodMk (h5.comp (torusLog p) (h1.differentiable (by simp) _))

/-- The differential of the tube is bijective. -/
theorem bijective_fderiv_torusTube (p : ℂ × ℂ) : Bijective (fderiv ℝ torusTube p) := by
  have hA := contDiff_torusLog.differentiable (by simp) p
  have hinj : Injective (fderiv ℝ torusLog p) := by
    have h := fderiv_comp p (differentiableAt_torusLogInv p) hA
    have h1 : torusLogInv ∘ torusLog = id := funext torusLogInv_torusLog
    rw [h1, fderiv_id] at h
    exact (Function.LeftInverse.injective (g := fderiv ℝ torusLogInv (torusLog p)) fun v =>
      (congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v) h).symm)
  have hE : Injective (fderiv ℝ torusTube p) := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := torusLog p)).comp p hA.hasFDerivAt).cexp
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := torusLog p)).comp p hA.hasFDerivAt).cexp
    have h : HasFDerivAt torusTube _ p := h1.prodMk h2
    rw [h.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => hinj ?_
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
    rw [map_zero]
    refine Prod.ext ?_ ?_
    · simpa [exp_ne_zero] using hv.1
    · simpa [exp_ne_zero] using hv.2
  exact ⟨hE, (LinearMap.injective_iff_surjective
    (f := (fderiv ℝ torusTube p : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))).1 hE⟩

/-- **The periods of the tube.** -/
theorem torusTube_eq_iff {p q : ℂ × ℂ} : torusTube p = torusTube q ↔
    p.2 = q.2 ∧ ∃ m n : ℤ, p.1 = q.1 + 2 * π * (m + n * I) := by
  have him1 : ∀ p, (torusLog p).1.im = p.1.im := fun p => by simp [torusLog]
  have him2 : ∀ p, (torusLog p).2.im = p.1.re := fun p => by simp [torusLog]
  have hre1 : ∀ p, (torusLog p).1.re = (torusTurn p).re := fun p => by simp [torusLog]
  have hre2 : ∀ p, (torusLog p).2.re = (torusTurn p).im := fun p => by simp [torusLog]
  have hexp : ∀ m n : ℤ, exp (((q.1.re + 2 * π * m) + (q.1.im + 2 * π * n)) * I) =
      exp ((q.1.re + q.1.im) * I) := fun m n => by
    rw [show (((q.1.re + 2 * π * m) + (q.1.im + 2 * π * n)) * I : ℂ) =
      (q.1.re + q.1.im) * I + (m + n : ℤ) * (2 * π * I) by push_cast; ring]
    exact exp_periodic.int_mul (m + n) _
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (congrArg Prod.fst h)
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (congrArg Prod.snd h)
    have hn1 := congrArg im hn
    have hm1 := congrArg im hm
    have hn2 := congrArg re hn
    have hm2 := congrArg re hm
    simp only [add_im, add_re, him1, him2, hre1, hre2] at hn1 hm1 hn2 hm2
    have ha : p.1.im = q.1.im + 2 * π * n := by
      rw [hn1]; simp; ring
    have hb : p.1.re = q.1.re + 2 * π * m := by
      rw [hm1]; simp; ring
    have ht : torusTurn p = torusTurn q := Complex.ext (by simpa using hn2) (by simpa using hm2)
    refine ⟨?_, m, n, ?_⟩
    · rw [torusTurn, torusTurn, ha, hb] at ht
      push_cast at ht
      rw [hexp] at ht
      exact univUnitBall.injOn (by simp [univUnitBall]) (by simp [univUnitBall])
        (mul_left_cancel₀ (exp_ne_zero _) ht)
    · refine Complex.ext ?_ ?_
      · rw [hb]; simp
      · rw [ha]; simp
  · rintro ⟨h2, m, n, h1⟩
    have ha : p.1.im = q.1.im + 2 * π * n := by rw [h1]; simp
    have hb : p.1.re = q.1.re + 2 * π * m := by rw [h1]; simp
    have ht : torusTurn p = torusTurn q := by
      rw [torusTurn, torusTurn, ha, hb, h2]
      push_cast
      rw [hexp]
    refine Prod.ext ?_ ?_
    · refine exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
      rw [torusLog, torusLog, ht, ha]
      push_cast
      ring
    · refine exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩
      rw [torusLog, torusLog, ht, hb]
      push_cast
      ring

/-- The differential of the tube at the origin permutes the four real coordinates. -/
theorem fderiv_torusTube_zero (v : ℂ × ℂ) :
    fderiv ℝ torusTube 0 v = (v.2.re + v.1.im * I, v.2.im + v.1.re * I) := by
  have hu : HasFDerivAt (univUnitBall : ℂ → ℂ) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    have hc : DifferentiableAt ℝ (fun x : ℂ => (√(1 + ‖x‖ ^ 2))⁻¹) 0 := by
      have h1 : DifferentiableAt ℝ (fun x : ℂ => 1 + ‖x‖ ^ 2) 0 :=
        (differentiableAt_const _).add (differentiableAt_id.norm_sq ℝ)
      exact (h1.sqrt (by simp)).inv (by simp)
    have h := hc.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun x => univUnitBall_apply x)
    ext
    simp
  have hr : ∀ {g : ℂ × ℂ → ℂ} {g' : ℂ × ℂ →L[ℝ] ℂ}, HasFDerivAt g g' 0 →
      HasFDerivAt (fun q => ((g q).re : ℂ)) (ofRealCLM.comp (reCLM.comp g')) 0 := fun h =>
    ofRealCLM.hasFDerivAt.comp _ (reCLM.hasFDerivAt.comp _ h)
  have hi : ∀ {g : ℂ × ℂ → ℂ} {g' : ℂ × ℂ →L[ℝ] ℂ}, HasFDerivAt g g' 0 →
      HasFDerivAt (fun q => ((g q).im : ℂ)) (ofRealCLM.comp (imCLM.comp g')) 0 := fun h =>
    ofRealCLM.hasFDerivAt.comp _ (imCLM.hasFDerivAt.comp _ h)
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => p.1) (ContinuousLinearMap.fst ℝ ℂ ℂ) 0 := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => p.2) (ContinuousLinearMap.snd ℝ ℂ ℂ) 0 := hasFDerivAt_snd
  have ht : HasFDerivAt torusTurn (ContinuousLinearMap.snd ℝ ℂ ℂ) 0 := by
    have h := (((hr h1).add (hi h1)).mul_const I).cexp.mul (hu.comp (0 : ℂ × ℂ) h2)
    refine h.congr_fderiv ?_
    ext <;> simp
  have ha := ((hr ht).add ((hi h1).mul_const I)).cexp
  have hb := ((hi ht).add ((hr h1).mul_const I)).cexp
  have h : HasFDerivAt torusTube _ 0 := ha.prodMk hb
  rw [h.fderiv]
  simp [torusTurn, mul_comm I]

/-- The tube preserves the orientation. -/
theorem det_fderiv_torusTube_pos (p : ℂ × ℂ) : 0 < (fderiv ℝ torusTube p).det := by
  have hne : ∀ q, (fderiv ℝ torusTube q).det ≠ 0 := fun q =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ torusTube q : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
      (bijective_fderiv_torusTube q))).ne_zero
  have h0 : 0 < (fderiv ℝ torusTube 0).det := by
    let L : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ := fderiv ℝ torusTube 0
    have h : L ∘ₗ L ∘ₗ L = LinearMap.id :=
      LinearMap.ext fun v => by
        show fderiv ℝ torusTube 0 (fderiv ℝ torusTube 0 (fderiv ℝ torusTube 0 v)) = v
        ext <;> simp [fderiv_torusTube_zero]
    have h1 : LinearMap.det L ^ 3 = 1 := by
      have h2 := congrArg LinearMap.det h
      rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_id] at h2
      rw [← h2]
      ring
    exact (Odd.pow_pos_iff (by decide)).1 (h1 ▸ one_pos)
  have hc : Continuous fun t : ℝ => (fderiv ℝ torusTube (t • p)).det :=
    ContinuousLinearMap.continuous_det.comp ((contDiff_torusTube.continuous_fderiv (by simp)).comp
      (continuous_id.smul continuous_const))
  by_contra hle
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hle, by simpa using h0.le⟩)
  exact hne _ ht

/-- **The tube moved to be the identity near a point.** -/
theorem exists_torusTube : ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ, Manifold.IsSupportedFamily univ Θ ∧
    ∀ᶠ p in 𝓝ˢ (closedBall (0 : ℂ × ℂ) 1), Θ 1 (torusTube p) = p := by
  have hW : IsOpen {p : ℂ × ℂ | |p.1.re| < π ∧ |p.1.im| < π} :=
    (isOpen_lt (continuous_re.comp continuous_fst).abs continuous_const).inter
      (isOpen_lt (continuous_im.comp continuous_fst).abs continuous_const)
  have hsub : closedBall (0 : ℂ × ℂ) 1 ⊆ {p : ℂ × ℂ | |p.1.re| < π ∧ |p.1.im| < π} := fun p hp => by
    have h1 : ‖p.1‖ ≤ 1 := (norm_fst_le p).trans (mem_closedBall_zero_iff.1 hp)
    have hπ := Real.two_le_pi
    exact ⟨((abs_re_le_norm _).trans h1).trans_lt (by linarith),
      ((abs_im_le_norm _).trans h1).trans_lt (by linarith)⟩
  have hinj : InjOn torusTube {p : ℂ × ℂ | |p.1.re| < π ∧ |p.1.im| < π} := fun p hp q hq h => by
    obtain ⟨h2, m, n, h1⟩ := torusTube_eq_iff.1 h
    have hzero : ∀ {a b : ℝ} {k : ℤ}, |a| < π → |b| < π → a = b + 2 * π * k → k = 0 := by
      intro a b k ha hb hab
      have h3 : |(k : ℝ)| < 1 := by
        have h4 : |2 * π * k| < 2 * π := by
          rw [show 2 * π * k = a - b by linarith]
          exact (abs_sub a b).trans_lt (by linarith)
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h4
        nlinarith [Real.pi_pos]
      have h5 : |k| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.1 h5
    have hm : m = 0 := hzero hp.1 hq.1 (by rw [h1]; simp)
    have hn : n = 0 := hzero hp.2 hq.2 (by rw [h1]; simp)
    exact Prod.ext (by rw [h1, hm, hn]; simp) h2
  obtain ⟨Θ, hΘ, h⟩ := Manifold.exists_supportedFamily_eqOn_ball (ψ := torusTube) hW hsub
    contDiff_torusTube.contDiffOn hinj (fun p _ => bijective_fderiv_torusTube p)
    (det_fderiv_torusTube_pos 0)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  exact ⟨Θ', hΘ', h.mono fun p hp => hp ▸ (hinv 1 p).1⟩

end HandleCalculus.Gompf
