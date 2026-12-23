/-
The radial stretching of the ball onto the rounded region without a thin handle.
-/
import Canon.Lemmas.Kirby.ZeroTrace.EdgeFunction

/-!
# Stretching the ball along its rays

In the coordinates `(a, b)` of a handle the ball is `1 ≤ ‖a‖`.  The rays from its centre meet the
rounded region without the thin handle in intervals, so the ball near the attaching region is
stretched along them onto that region.  The stretching is smooth with bijective differential up to
and on the boundary, and the identity away from the attaching region.

## Main definitions

* `Kirby.HandleRounding.stretch`: the stretching.

## Main results

* `Kirby.HandleRounding.contDiffAt_stretch`, `Kirby.HandleRounding.injective_fderiv_stretch`.
* `Kirby.HandleRounding.stretch_mem_ballSide`, `Kirby.HandleRounding.injOn_stretch`,
  `Kirby.HandleRounding.exists_stretch_eq`: it is a bijection.
* `Kirby.HandleRounding.stretch_eq_self`, `Kirby.HandleRounding.stretch_of_norm_eq_one`.
-/

open Set Metric Filter Function
open scoped ContDiff Topology

noncomputable section

namespace Kirby.HandleRounding

/-! ### Stretching one ray -/

/-- The stretching of a ray of length one to the length `e`, the identity up to `9/10`. -/
def growth (e s : ℝ) : ℝ := s * (1 + Real.smoothTransition (10 * s - 9) * (e - 1))

/-- Up to `9/10` nothing is stretched. -/
theorem growth_of_le (e : ℝ) {s : ℝ} (h : s ≤ 9 / 10) : growth e s = s := by
  rw [growth, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero, mul_one]

/-- The end of the ray goes to `e`. -/
theorem growth_one (e : ℝ) : growth e 1 = e := by
  rw [growth, Real.smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- The stretching increases. -/
theorem exists_hasDerivAt_growth_pos {e s : ℝ} (he : 999 / 1000 < e) (h0 : 0 ≤ s)
    (h1 : s ≤ 11 / 10) : ∃ d, 0 < d ∧ HasDerivAt (growth e) d s := by
  have ht : HasDerivAt (fun s : ℝ => Real.smoothTransition (10 * s - 9))
      (deriv Real.smoothTransition (10 * s - 9) * 10) s := by
    have h : HasDerivAt (fun s : ℝ => 10 * s - 9) 10 s := by
      simpa using ((hasDerivAt_id s).const_mul 10).sub_const 9
    exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp s h
  refine ⟨_, ?_, (hasDerivAt_id s).mul ((ht.mul_const (e - 1)).const_add 1)⟩
  have h2 : 0 ≤ deriv Real.smoothTransition (10 * s - 9) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h3 := Real.deriv_smoothTransition_le_two (10 * s - 9)
  have h4 := Real.smoothTransition.nonneg (10 * s - 9)
  have h5 := Real.smoothTransition.le_one (10 * s - 9)
  have h6 : Real.smoothTransition (10 * s - 9) +
      s * (deriv Real.smoothTransition (10 * s - 9) * 10) ≤ 23 := by nlinarith
  have h7 : 0 ≤ Real.smoothTransition (10 * s - 9) +
      s * (deriv Real.smoothTransition (10 * s - 9) * 10) := by positivity
  simp only [id_eq, one_mul]
  linarith [mul_nonneg (show 0 ≤ e - 999 / 1000 by linarith) h7]

/-- The stretching increases strictly. -/
theorem strictMonoOn_growth {e : ℝ} (he : 999 / 1000 < e) : StrictMonoOn (growth e) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨d, -, hd⟩ := exists_hasDerivAt_growth_pos he hs.1 (hs.2.trans (by norm_num))
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Icc] at hs
    obtain ⟨d, h0, hd⟩ := exists_hasDerivAt_growth_pos he hs.1.le (hs.2.le.trans (by norm_num))
    rwa [hd.deriv]

/-- The stretched ray reaches every distance up to `e`. -/
theorem exists_growth_eq {e t : ℝ} (he : 999 / 1000 < e) (h1 : 3 / 4 < t) (h2 : t ≤ e) :
    ∃ s, 3 / 4 < s ∧ s ≤ 1 ∧ growth e s = t := by
  have hc : ContinuousOn (growth e) (Icc (3 / 4) 1) := fun s hs => by
    obtain ⟨d, -, hd⟩ := exists_hasDerivAt_growth_pos he (le_trans (by norm_num) hs.1)
      (hs.2.trans (by norm_num))
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨s, hs, e'⟩ := intermediate_value_Ioc (by norm_num) hc
    (show t ∈ Ioc (growth e (3 / 4)) (growth e 1) by
      rw [growth_of_le e (by norm_num), growth_one]
      exact ⟨h1, h2⟩)
  exact ⟨s, hs.1, hs.2, e'⟩

/-! ### Ray coordinates -/

/-- The reflection of the punctured disc of radius `2` in the unit circle that sends the norm `x`
to `2 - x`. -/
def mirror (a : ℂ) : ℂ := ((2 - ‖a‖) * ‖a‖⁻¹) • a

/-- The norm after the reflection. -/
theorem norm_mirror {a : ℂ} (h0 : a ≠ 0) (h2 : ‖a‖ ≤ 2) : ‖mirror a‖ = 2 - ‖a‖ := by
  have h : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 h0
  rw [mirror, norm_smul, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 h2) (by positivity)),
    inv_mul_cancel_right₀ h]

/-- The reflection is an involution. -/
theorem mirror_mirror {a : ℂ} (h0 : a ≠ 0) (h2 : ‖a‖ < 2) : mirror (mirror a) = a := by
  have h : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h' : 2 - ‖a‖ ≠ 0 := (sub_pos.2 h2).ne'
  rw [mirror, norm_mirror h0 h2.le, mirror, smul_smul]
  convert! one_smul ℝ a using 2
  field_simp
  ring

/-- The reflection is smooth. -/
theorem contDiffAt_mirror {a : ℂ} (h0 : a ≠ 0) : ContDiffAt ℝ ∞ mirror a := by
  have hn := contDiffAt_norm ℝ h0 (n := ∞)
  exact ((contDiffAt_const.sub hn).mul (hn.inv (norm_ne_zero_iff.2 h0))).smul contDiffAt_id

/-- The ray coordinates of a point of the handle: the first has the distance from the centre of the
ball as norm, the second is the direction. -/
def toRay (q : ℂ × ℂ) : ℂ × ℂ := (mirror q.1, (2 - ‖q.1‖)⁻¹ • q.2)

/-- The point of the handle with the given ray coordinates. -/
def ofRay (p : ℂ × ℂ) : ℂ × ℂ := (mirror p.1, ‖p.1‖ • p.2)

/-- The punctured disc of radius `2` times the plane. -/
def rayDomain : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ ‖p.1‖ < 2}

/-- The domain is open. -/
theorem isOpen_rayDomain : IsOpen rayDomain :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_lt continuous_fst.norm continuous_const)

/-- The ray coordinates lie in the domain. -/
theorem toRay_mem {q : ℂ × ℂ} (h : q ∈ rayDomain) : toRay q ∈ rayDomain := by
  have hn := norm_mirror h.1 h.2.le
  exact ⟨norm_pos_iff.1 (by rw [toRay, hn]; exact sub_pos.2 h.2), by
    rw [toRay, hn]
    linarith [norm_pos_iff.2 h.1]⟩

/-- The point with given ray coordinates lies in the domain. -/
theorem ofRay_mem {p : ℂ × ℂ} (h : p ∈ rayDomain) : ofRay p ∈ rayDomain := toRay_mem h

/-- The ray coordinates determine the point. -/
theorem ofRay_toRay {q : ℂ × ℂ} (h : q ∈ rayDomain) : ofRay (toRay q) = q := by
  refine Prod.ext (mirror_mirror h.1 h.2) ?_
  show ‖mirror q.1‖ • (2 - ‖q.1‖)⁻¹ • q.2 = q.2
  rw [norm_mirror h.1 h.2.le, smul_inv_smul₀ (sub_pos.2 h.2).ne']

/-- The point determines the ray coordinates. -/
theorem toRay_ofRay {p : ℂ × ℂ} (h : p ∈ rayDomain) : toRay (ofRay p) = p := by
  refine Prod.ext (mirror_mirror h.1 h.2) ?_
  show (2 - ‖mirror p.1‖)⁻¹ • ‖p.1‖ • p.2 = p.2
  rw [norm_mirror h.1 h.2.le, sub_sub_cancel, inv_smul_smul₀ (norm_ne_zero_iff.2 h.1)]

/-- The ray coordinates are smooth. -/
theorem contDiffAt_toRay {q : ℂ × ℂ} (h : q ∈ rayDomain) : ContDiffAt ℝ ∞ toRay q :=
  ((contDiffAt_mirror h.1).comp q contDiffAt_fst).prodMk
    (((contDiffAt_const.sub (contDiffAt_norm_fst h.1)).inv (sub_pos.2 h.2).ne').smul contDiffAt_snd)

/-- The point is smooth in the ray coordinates. -/
theorem contDiffAt_ofRay {p : ℂ × ℂ} (h : p ∈ rayDomain) : ContDiffAt ℝ ∞ ofRay p :=
  ((contDiffAt_mirror h.1).comp p contDiffAt_fst).prodMk
    ((contDiffAt_norm_fst h.1).smul contDiffAt_snd)

/-- A smooth map with a smooth left inverse has injective differential. -/
theorem injective_fderiv_of_leftInverse {f g : ℂ × ℂ → ℂ × ℂ} {q : ℂ × ℂ}
    (hf : ContDiffAt ℝ ∞ f q) (hg : ContDiffAt ℝ ∞ g (f q)) (h : g ∘ f =ᶠ[𝓝 q] id) :
    Injective (fderiv ℝ f q) := by
  have hid := ((hg.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_id q).congr_of_eventuallyEq h)
  exact LeftInverse.injective (g := fderiv ℝ g (f q)) fun v =>
    congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v) hid

/-- The ray coordinates have injective differential. -/
theorem injective_fderiv_toRay {q : ℂ × ℂ} (h : q ∈ rayDomain) : Injective (fderiv ℝ toRay q) :=
  injective_fderiv_of_leftInverse (contDiffAt_toRay h) (contDiffAt_ofRay (toRay_mem h))
    (eventually_of_mem (isOpen_rayDomain.mem_nhds h) fun _ => ofRay_toRay)

/-- The inverse of the ray coordinates has injective differential. -/
theorem injective_fderiv_ofRay {p : ℂ × ℂ} (h : p ∈ rayDomain) : Injective (fderiv ℝ ofRay p) :=
  injective_fderiv_of_leftInverse (contDiffAt_ofRay h) (contDiffAt_toRay (ofRay_mem h))
    (eventually_of_mem (isOpen_rayDomain.mem_nhds h) fun _ => toRay_ofRay)

/-! ### The stretching -/

/-- The factor by which a point is moved along its ray. -/
def rayFactor (p : ℂ × ℂ) : ℝ :=
  1 + Real.smoothTransition (10 * ‖p.1‖ - 9) * (edge p.2 - 1)

/-- The stretching in ray coordinates. -/
def stretchRay (p : ℂ × ℂ) : ℂ × ℂ := (rayFactor p • p.1, p.2)

/-- The stretching of the ball onto the rounded region without the thin handle. -/
def stretch (q : ℂ × ℂ) : ℂ × ℂ := ofRay (stretchRay (toRay q))

/-- The factor is positive. -/
theorem rayFactor_pos (p : ℂ × ℂ) : 0 < rayFactor p := by
  have h1 := Real.smoothTransition.nonneg (10 * ‖p.1‖ - 9)
  have h2 := Real.smoothTransition.le_one (10 * ‖p.1‖ - 9)
  rw [rayFactor]
  nlinarith [lt_edge p.2]

/-- The norm of the first ray coordinate grows. -/
theorem norm_stretchRay_fst (p : ℂ × ℂ) :
    ‖(stretchRay p).1‖ = growth (edge p.2) ‖p.1‖ := by
  rw [stretchRay, norm_smul, Real.norm_of_nonneg (rayFactor_pos p).le, growth, rayFactor, mul_comm]

/-- Points at the distance at most `11/10` from the centre stay in the domain. -/
theorem stretchRay_mem {p : ℂ × ℂ} (h0 : p.1 ≠ 0) (h1 : ‖p.1‖ ≤ 11 / 10) :
    stretchRay p ∈ rayDomain := by
  refine ⟨smul_ne_zero (rayFactor_pos p).ne' h0, ?_⟩
  have h2 := Real.smoothTransition.nonneg (10 * ‖p.1‖ - 9)
  have h3 := Real.smoothTransition.le_one (10 * ‖p.1‖ - 9)
  have h4 : rayFactor p ≤ 7 / 4 := by
    rw [rayFactor]
    nlinarith [(edge_mem p.2).2]
  rw [stretchRay, norm_smul, Real.norm_of_nonneg (rayFactor_pos p).le]
  calc rayFactor p * ‖p.1‖ ≤ 7 / 4 * (11 / 10) := mul_le_mul h4 h1 (norm_nonneg _) (by norm_num)
    _ < 2 := by norm_num

/-- The factor is smooth off the centre. -/
theorem contDiffAt_rayFactor {p : ℂ × ℂ} (h0 : p.1 ≠ 0) : ContDiffAt ℝ ∞ rayFactor p :=
  contDiffAt_const.add ((Real.smoothTransition.contDiff.contDiffAt.comp p
    ((contDiffAt_const.mul (contDiffAt_norm_fst h0)).sub contDiffAt_const)).mul
      ((contDiff_edge.contDiffAt.comp p contDiffAt_snd).sub contDiffAt_const))

/-- In ray coordinates the stretching is smooth off the centre. -/
theorem contDiffAt_stretchRay {p : ℂ × ℂ} (h0 : p.1 ≠ 0) : ContDiffAt ℝ ∞ stretchRay p :=
  ((contDiffAt_rayFactor h0).smul contDiffAt_fst).prodMk contDiffAt_snd

/-- In ray coordinates the stretching has injective differential. -/
theorem injective_fderiv_stretchRay {p : ℂ × ℂ} (h0 : p.1 ≠ 0) (h1 : ‖p.1‖ ≤ 11 / 10) :
    Injective (fderiv ℝ stretchRay p) := by
  have hk := (contDiffAt_rayFactor h0).differentiableAt (by simp)
  refine (DualHandles.bijective_fderiv_scaleFst hk (rayFactor_pos p).ne' ?_).1
  have hn : 0 < ‖p.1‖ := norm_pos_iff.2 h0
  have hline : HasDerivAt (fun c : ℝ => (c • p.1, p.2)) (p.1, (0 : ℂ)) 1 :=
    (HasDerivAt.prodMk ((hasDerivAt_id' (1 : ℝ)).smul_const p.1)
      (hasDerivAt_const (1 : ℝ) p.2)).congr_deriv (by rw [one_smul])
  have hl := ((hasDerivAt_id' (1 : ℝ)).mul
    (hk.hasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hline (by simp))).mul_const ‖p.1‖
  obtain ⟨d, hd0, hd⟩ := exists_hasDerivAt_growth_pos (lt_edge p.2) hn.le h1
  have hg : HasDerivAt (fun c : ℝ => growth (edge p.2) (c * ‖p.1‖)) (d * ‖p.1‖) 1 := by
    have h : HasDerivAt (fun c : ℝ => c * ‖p.1‖) ‖p.1‖ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖p.1‖
    exact hd.comp_of_eq (1 : ℝ) h (one_mul _).symm
  have he := hl.unique (hg.congr_of_eventuallyEq (by
    filter_upwards [Ioi_mem_nhds (zero_lt_one (α := ℝ))] with c hc
    show c * rayFactor (c • p.1, p.2) * ‖p.1‖ = growth (edge p.2) (c * ‖p.1‖)
    rw [rayFactor, growth, norm_smul, Real.norm_of_nonneg (le_of_lt hc)]
    ring))
  simp only [one_mul, one_smul, Prod.mk.eta, comp_apply] at he
  intro hz
  rw [hz, zero_mul] at he
  exact (mul_pos hd0 hn).ne he

/-- The first ray coordinate of a point of the handle. -/
theorem norm_toRay_fst {q : ℂ × ℂ} (h : q ∈ rayDomain) : ‖(toRay q).1‖ = 2 - ‖q.1‖ :=
  norm_mirror h.1 h.2.le

/-- The stretching is smooth on the ball and a little beyond. -/
theorem contDiffAt_stretch {q : ℂ × ℂ} (h1 : 9 / 10 ≤ ‖q.1‖) (h2 : ‖q.1‖ < 2) :
    ContDiffAt ℝ ∞ stretch q := by
  have hq : q ∈ rayDomain := ⟨norm_pos_iff.1 (by linarith), h2⟩
  have h0 := (toRay_mem hq).1
  exact (contDiffAt_ofRay (stretchRay_mem h0 (by rw [norm_toRay_fst hq]; linarith))).comp q
    ((contDiffAt_stretchRay h0).comp q (contDiffAt_toRay hq))

/-- The stretching has injective differential on the ball and a little beyond. -/
theorem injective_fderiv_stretch {q : ℂ × ℂ} (h1 : 9 / 10 ≤ ‖q.1‖) (h2 : ‖q.1‖ < 2) :
    Injective (fderiv ℝ stretch q) := by
  have hq : q ∈ rayDomain := ⟨norm_pos_iff.1 (by linarith), h2⟩
  have h0 := (toRay_mem hq).1
  have h3 : ‖(toRay q).1‖ ≤ 11 / 10 := by rw [norm_toRay_fst hq]; linarith
  have hR := (contDiffAt_toRay hq).differentiableAt (by simp)
  have hS := (contDiffAt_stretchRay h0).differentiableAt (by simp)
  have hO := (contDiffAt_ofRay (stretchRay_mem h0 h3)).differentiableAt (by simp)
  rw [show stretch = ofRay ∘ stretchRay ∘ toRay from rfl,
    fderiv_comp q hO (hS.comp q hR), fderiv_comp q hS hR]
  exact (injective_fderiv_ofRay (stretchRay_mem h0 h3)).comp
    ((injective_fderiv_stretchRay h0 h3).comp (injective_fderiv_toRay hq))

/-- The ray coordinates after the stretching. -/
theorem toRay_stretch {q : ℂ × ℂ} (h1 : 1 ≤ ‖q.1‖) (h2 : ‖q.1‖ < 2) :
    toRay (stretch q) = stretchRay (toRay q) := by
  have hq : q ∈ rayDomain := ⟨norm_pos_iff.1 (by linarith), h2⟩
  exact toRay_ofRay (stretchRay_mem (toRay_mem hq).1 (by rw [norm_toRay_fst hq]; linarith))

/-- The norm of the first coordinate after the stretching. -/
theorem norm_stretch_fst {q : ℂ × ℂ} (h1 : 1 ≤ ‖q.1‖) (h2 : ‖q.1‖ < 2) :
    ‖(stretch q).1‖ = 2 - growth (edge ((2 - ‖q.1‖)⁻¹ • q.2)) (2 - ‖q.1‖) := by
  have hq : q ∈ rayDomain := ⟨norm_pos_iff.1 (by linarith), h2⟩
  have h := stretchRay_mem (toRay_mem hq).1 (by rw [norm_toRay_fst hq]; linarith)
  rw [stretch, ofRay, norm_mirror h.1 h.2.le, norm_stretchRay_fst, norm_toRay_fst hq, toRay]

/-- The distance from the centre after the stretching lies between `3/4` and the edge. -/
theorem growth_mem {e s : ℝ} (he : 999 / 1000 < e) (h1 : 3 / 4 < s) (h2 : s ≤ 1) :
    growth e s ∈ Ioc (3 / 4) e := by
  have hm := strictMonoOn_growth he
  constructor
  · have := hm ⟨by norm_num, by norm_num⟩ ⟨by linarith, h2⟩ h1
    rwa [growth_of_le e (by norm_num)] at this
  · have := hm.monotoneOn ⟨by linarith, h2⟩ ⟨zero_le_one, le_rfl⟩ h2
    rwa [growth_one] at this

/-- The stretching carries the ball near the handle into the region without the thin handle. -/
theorem stretch_mem_ballSide {q : ℂ × ℂ} (h1 : 1 ≤ ‖q.1‖) (h2 : ‖q.1‖ < 5 / 4) :
    stretch q ∈ ballSide := by
  set β := (2 - ‖q.1‖)⁻¹ • q.2 with hβ
  obtain ⟨h3, h4⟩ := growth_mem (lt_edge β) (show 3 / 4 < 2 - ‖q.1‖ by linarith) (by linarith)
  have hn := norm_stretch_fst h1 (by linarith)
  have h5 := (edge_mem β).2
  have hr : (2 - ‖(stretch q).1‖)⁻¹ • (stretch q).2 = β :=
    congrArg Prod.snd (toRay_stretch h1 (by linarith))
  rw [mem_ballSide_iff (by rw [hn]; linarith) (by rw [hn]; linarith), hr, hn, sub_sub_cancel]
  exact h4

/-- Away from the attaching region nothing moves. -/
theorem stretch_eq_self {q : ℂ × ℂ} (h1 : 1 ≤ ‖q.1‖) (h2 : ‖q.1‖ < 2)
    (h : 11 / 10 ≤ ‖q.1‖ ∨ 11 / 10 ≤ ‖q.2‖) : stretch q = q := by
  have hq : q ∈ rayDomain := ⟨norm_pos_iff.1 (by linarith), h2⟩
  have hk : rayFactor (toRay q) = 1 := by
    rw [rayFactor, norm_toRay_fst hq]
    rcases h with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    · have h3 : 0 < 2 - ‖q.1‖ := sub_pos.2 h2
      have h4 : 1 ≤ (2 - ‖q.1‖)⁻¹ := (one_le_inv₀ h3).2 (by linarith)
      have h5 : 101 / 100 ≤ ‖(toRay q).2‖ := by
        rw [toRay, norm_smul, Real.norm_of_nonneg (by linarith)]
        nlinarith
      rw [edge_eq_one h5, sub_self, mul_zero, add_zero]
  rw [stretch, stretchRay, hk, one_smul]
  exact ofRay_toRay hq

/-- The stretching is injective on the ball near the handle. -/
theorem injOn_stretch : InjOn stretch {q | 1 ≤ ‖q.1‖ ∧ ‖q.1‖ < 5 / 4} := by
  intro q ⟨h1, h2⟩ q' ⟨h1', h2'⟩ e
  have hq : q ∈ rayDomain := ⟨norm_pos_iff.1 (by linarith), by linarith⟩
  have hq' : q' ∈ rayDomain := ⟨norm_pos_iff.1 (by linarith), by linarith⟩
  have e1 : stretchRay (toRay q) = stretchRay (toRay q') := by
    rw [← toRay_stretch h1 (by linarith), e, toRay_stretch h1' (by linarith)]
  have e2 : (toRay q).2 = (toRay q').2 := (Prod.ext_iff.1 e1).2
  have e3 : ‖(toRay q).1‖ = ‖(toRay q').1‖ := by
    have h := congrArg (fun p : ℂ × ℂ => ‖p.1‖) e1
    simp only [norm_stretchRay_fst, e2] at h
    exact (strictMonoOn_growth (lt_edge _)).injOn
      ⟨norm_nonneg _, by rw [norm_toRay_fst hq]; linarith⟩
      ⟨norm_nonneg _, by rw [norm_toRay_fst hq']; linarith⟩ h
  have e4 : toRay q = toRay q' := by
    refine Prod.ext (smul_right_injective ℂ (rayFactor_pos (toRay q')).ne' ?_) e2
    have h := congrArg Prod.fst e1
    have hk : rayFactor (toRay q) = rayFactor (toRay q') := by rw [rayFactor, rayFactor, e2, e3]
    simpa only [stretchRay, hk] using h
  rw [← ofRay_toRay hq, e4, ofRay_toRay hq']

/-- The stretching reaches every point of the region without the thin handle. -/
theorem exists_stretch_eq {q : ℂ × ℂ} (hq : q ∈ ballSide) :
    ∃ q', 1 ≤ ‖q'.1‖ ∧ ‖q'.1‖ < 5 / 4 ∧ stretch q' = q := by
  have h1 := lt_norm_of_mem_ballSide hq
  have h2 := hq.1.1
  have hd : q ∈ rayDomain := ⟨norm_pos_iff.1 (by linarith), by linarith⟩
  obtain ⟨s, hs1, hs2, hs⟩ := exists_growth_eq (lt_edge ((2 - ‖q.1‖)⁻¹ • q.2))
    (show 3 / 4 < 2 - ‖q.1‖ by linarith) ((mem_ballSide_iff h1.le h2).1 hq)
  have h3 : 0 < 2 - ‖q.1‖ := by linarith
  set p : ℂ × ℂ := ((s / (2 - ‖q.1‖)) • (toRay q).1, (toRay q).2) with hp
  have hn : ‖p.1‖ = s := by
    rw [hp, norm_smul, norm_toRay_fst hd, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ h3.ne']
  have hpd : p ∈ rayDomain := ⟨norm_pos_iff.1 (by linarith), by linarith⟩
  have hn' : ‖(ofRay p).1‖ = 2 - s := by rw [ofRay, norm_mirror hpd.1 hpd.2.le, hn]
  refine ⟨ofRay p, by linarith, by linarith, ?_⟩
  rw [stretch, toRay_ofRay hpd]
  have hk : rayFactor p * s = 2 - ‖q.1‖ := by
    rw [← hs, growth, rayFactor, hn, mul_comm]
    rfl
  have h4 : stretchRay p = toRay q := by
    refine Prod.ext ?_ rfl
    show rayFactor p • (s / (2 - ‖q.1‖)) • (toRay q).1 = (toRay q).1
    rw [smul_smul, ← mul_div_assoc, hk, div_self h3.ne', one_smul]
  rw [h4, ofRay_toRay hd]

/-- The stretching of the attaching region. -/
theorem stretch_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (β : ℂ) :
    stretch (u, β) = ((2 - edge β) • u, edge β • β) := by
  have hE : 0 < edge β := lt_trans (by norm_num) (lt_edge β)
  have h1 : toRay (u, β) = (u, β) := by
    refine Prod.ext ?_ ?_
    · show ((2 - ‖u‖) * ‖u‖⁻¹) • u = u
      rw [hu]
      norm_num
    · show (2 - ‖u‖)⁻¹ • β = β
      rw [hu]
      norm_num
  have h2 : stretchRay (u, β) = (edge β • u, β) := by
    refine Prod.ext ?_ rfl
    show rayFactor (u, β) • u = edge β • u
    rw [rayFactor, hu, Real.smoothTransition.one_of_one_le (by norm_num)]
    ring_nf
  have hn : ‖edge β • u‖ = edge β := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hE.le]
  rw [stretch, h1, h2]
  refine Prod.ext ?_ ?_
  · show ((2 - ‖edge β • u‖) * ‖edge β • u‖⁻¹) • edge β • u = (2 - edge β) • u
    rw [hn, smul_smul, inv_mul_cancel_right₀ hE.ne']
  · show ‖edge β • u‖ • β = edge β • β
    rw [hn]

end Kirby.HandleRounding

end
