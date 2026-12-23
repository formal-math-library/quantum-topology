/-
Moving a small round sphere onto the born sphere, with its framing.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Arc
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Born.Profile
import Canon.Lemmas.Manifold.FieldTurn

/-!
# From a small sphere to the born sphere

The born sphere is star-shaped about `(0, 1/2)`: a ray from this point meets it once and
transversally.  The radial isotopy takes a small round sphere of the slice onto it, and keeps the
plane `w = 0`.  A second isotopy, fixed on the born sphere, turns the image of a multiple of
`(0, I)` into the vector which the coordinates of the handle take to `(0, I)`.

## Main results

* `Lasagna.BornSphere.exists_blowUp`: the radial isotopy.
* `Lasagna.BornSphere.exists_bornMove`: both isotopies, with the positive bases.
-/

open scoped ContDiff Topology
open Set Metric Filter Function

noncomputable section

namespace Lasagna.BornSphere

open LevelSheet

/-- The middle point inside the born sphere. -/
def bornCentre : Slice := (0, 1 / 2)

/-- The distance from the middle point in the Euclidean norm. -/
def centreDist (q : Slice) : ℝ :=
  Real.sqrt (q.1.re ^ 2 + q.1.im ^ 2 + (q.2 - 1 / 2) ^ 2)

/-- The central projection to the round sphere of radius `ρ`. -/
def sphereProj (ρ : ℝ) (q : Slice) : Slice :=
  bornCentre + (ρ / centreDist q) • (q - bornCentre)

variable {r ρ : ℝ}

/-- On the born sphere the depth is the height of the arc. -/
theorem bornBend_eq_cos {q : Slice} (hq : q ∈ bornSet r) :
    bornBend (bornDepth r q.1) = Real.cos (Real.pi * |q.2 - 1 / 2|) := by
  rw [sub_eq_zero.1 hq.1, ← Real.cos_pi_div_two_sub]
  rcases le_total q.2 (1 / 2) with h | h
  · rw [abs_of_nonpos (by linarith)]
    congr 1
    ring
  · rw [abs_of_nonneg (by linarith), ← Real.cos_neg]
    congr 1
    ring

/-- The middle point is off the born sphere. -/
theorem centreDist_pos (hr : r ∈ Ioo (0 : ℝ) 1) {q : Slice} (hq : q ∈ bornSet r) :
    0 < centreDist q := by
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) fun h => ?_)
  have e := hq.1
  have h1 : q.1 = 0 := Complex.ext
    (by rw [Complex.zero_re]; nlinarith [sq_nonneg q.1.im, sq_nonneg (q.2 - 1 / 2)])
    (by rw [Complex.zero_im]; nlinarith [sq_nonneg q.1.re, sq_nonneg (q.2 - 1 / 2)])
  have h2 : q.2 = 1 / 2 := by nlinarith [sq_nonneg q.1.im, sq_nonneg q.1.re]
  rw [bornLevel, h1, h2, bornBend_eq_zero (by linarith [bornDepth_neg hr (w := 0) (by simp)]),
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at e
  norm_num at e

/-- A ray from the middle point meets the born sphere at most once. -/
theorem eq_of_ray (hr : r ∈ Ioo (0 : ℝ) 1) {q q' : Slice} (hq : q ∈ bornSet r)
    (hq' : q' ∈ bornSet r) {a : ℝ} (ha : 0 < a) (he : q' - bornCentre = a • (q - bornCentre)) :
    q' = q := by
  wlog h1 : 1 ≤ a generalizing q q' a
  · exact (this hq' hq (inv_pos.2 ha) (by rw [he, inv_smul_smul₀ ha.ne'])
      ((one_le_inv₀ ha).2 (not_le.1 h1).le)).symm
  have hw : q'.1 = a • q.1 := by simpa [bornCentre] using congrArg Prod.fst he
  have hs : q'.2 - 1 / 2 = a * (q.2 - 1 / 2) := by
    simpa [bornCentre] using congrArg Prod.snd he
  have hn : ‖q'.1‖ = a * ‖q.1‖ := by rw [hw, norm_smul, Real.norm_of_nonneg ha.le]
  have hd : bornDepth r q.1 ≤ bornDepth r q'.1 := by
    unfold bornDepth
    have : (2 - ‖q'.1‖) / r ≤ (2 - ‖q.1‖) / r :=
      div_le_div_of_nonneg_right (by nlinarith [norm_nonneg q.1]) hr.1.le
    linarith
  have hm := monotone_bornBend hd
  rw [bornBend_eq_cos hq, bornBend_eq_cos hq', hs, abs_mul, abs_of_pos ha] at hm
  rcases eq_or_lt_of_le h1 with rfl | h1
  · exact sub_left_inj.1 (he.trans (one_smul ℝ (q - bornCentre)))
  rcases eq_or_ne q.2 (1 / 2) with hb | hb
  · have hb' : q'.2 = 1 / 2 := by simpa [hb, sub_eq_zero] using hs
    have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
      rw [show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have e1 := depth_eq_one_of_zero hq.1 (by rw [hb, hsin])
    have e2 := depth_eq_one_of_zero hq'.1 (by rw [hb', hsin])
    have e3 : ‖q'.1‖ = ‖q.1‖ := by
      rw [← e1] at e2
      unfold bornDepth at e2
      field_simp [hr.1.ne'] at e2
      linarith
    have e4 : ‖q.1‖ = 0 := by nlinarith
    rw [norm_eq_zero] at e4
    have := centreDist_pos hr hq
    simp [centreDist, e4, hb] at this
  · refine absurd hm (not_le.2 (Real.strictAntiOn_cos ⟨by positivity, ?_⟩ ⟨by positivity, ?_⟩ ?_))
    · have : |q.2 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
      nlinarith [Real.pi_pos]
    · have : |q'.2 - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hq'.2.1], by linarith [hq'.2.2]⟩
      rw [hs, abs_mul, abs_of_pos ha] at this
      nlinarith [Real.pi_pos]
    · exact mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (abs_pos.2 (sub_ne_zero.2 hb)) h1)
        Real.pi_pos

/-- Every ray from the middle point meets the born sphere. -/
theorem exists_ray (hr : r ∈ Ioo (0 : ℝ) 1) {d : Slice} (hd : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ bornCentre + t • d ∈ bornSet r := by
  let g : ℝ → ℝ := fun t => bornLevel r (bornCentre + t • d)
  have hg : Continuous g := (contDiff_bornLevel hr).continuous.comp (by fun_prop)
  have hg0 : g 0 = -1 := by
    simp only [g, zero_smul, add_zero, bornLevel, bornCentre]
    rw [bornBend_eq_zero (by linarith [bornDepth_neg hr (w := 0) (by simp)]),
      show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two, zero_sub]
  obtain ⟨T, hT, hT1, hT2⟩ : ∃ T > 0, 0 ≤ g T ∧ T * |d.2| ≤ 1 / 2 := by
    rcases eq_or_ne d.2 0 with hb | hb
    · have ha : 0 < ‖d.1‖ := norm_pos_iff.2 fun h => hd (Prod.ext h hb)
      refine ⟨2 / ‖d.1‖, by positivity, ?_, by simp [hb]⟩
      have e : bornDepth r ((2 / ‖d.1‖) • d.1) = 4 := by
        rw [bornDepth, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ ha.ne']
        simp
      simp only [g, bornLevel, bornCentre, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, hb, zero_add, smul_zero, add_zero, e]
      rw [bornBend_eq_self (by norm_num)]
      linarith [Real.sin_le_one (Real.pi * (1 / 2))]
    · have hb' := abs_pos.2 hb
      refine ⟨1 / (2 * |d.2|), by positivity, ?_, le_of_eq (by field_simp)⟩
      have e : Real.sin (Real.pi * (1 / 2 + 1 / (2 * |d.2|) * d.2)) = 0 := by
        rcases lt_or_gt_of_ne hb with h | h
        · rw [abs_of_neg h, show 1 / 2 + 1 / (2 * -d.2) * d.2 = 0 by field_simp; ring, mul_zero,
            Real.sin_zero]
        · rw [abs_of_pos h, show 1 / 2 + 1 / (2 * d.2) * d.2 = 1 by field_simp; ring, mul_one,
            Real.sin_pi]
      simp only [g, bornLevel, bornCentre, Prod.snd_add, Prod.smul_snd, smul_eq_mul, e, sub_zero]
      exact bornBend_nonneg _
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hT.le hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g 0) (g T) from ⟨by linarith, hT1⟩)
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => by
    rw [← h, hg0] at hgt
    norm_num at hgt
  have hb : |t * d.2| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos ht0]
    exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans hT2
  rw [abs_le] at hb
  exact ⟨t, ht0, hgt, by simp [bornCentre]; linarith, by simp [bornCentre]; linarith⟩

/-- The rays are transverse to the born sphere, outwards. -/
theorem fderiv_bornLevel_ray_pos (hr : r ∈ Ioo (0 : ℝ) 1) {q : Slice} (hq : q ∈ bornSet r) :
    0 < fderiv ℝ (bornLevel r) q (q - bornCentre) := by
  have hrad : 0 ≤ fderiv ℝ (bornLevel r) q (q.1, 0) := by
    rcases eq_or_ne q.1 0 with h | h
    · rw [h, show ((0 : ℂ), (0 : ℝ)) = (0 : Slice) from rfl, map_zero]
    · rw [fderiv_bornLevel_radial hr h]
      exact mul_nonneg monotone_bornBend.deriv_nonneg (by have := hr.1; positivity)
  have e : q - bornCentre = (q.1, 0) + (q.2 - 1 / 2) • ((0 : ℂ), (1 : ℝ)) := by
    ext <;> simp [bornCentre]
  rw [e, map_add, map_smul, fderiv_bornLevel_arc hr, smul_eq_mul]
  set b := q.2 - 1 / 2 with hb
  rw [show Real.pi * q.2 = Real.pi * b + Real.pi / 2 by rw [hb]; ring, Real.cos_add_pi_div_two,
    neg_mul, neg_neg]
  rcases lt_trichotomy b 0 with h | h | h
  · have hs := Real.sin_neg_of_neg_of_neg_pi_lt (x := Real.pi * b)
      (mul_neg_of_pos_of_neg Real.pi_pos h) (by nlinarith [Real.pi_pos, hq.2.1])
    have := mul_pos (neg_pos.2 h) (mul_pos (neg_pos.2 hs) Real.pi_pos)
    linarith
  · have hd : bornDepth r q.1 = 1 := depth_eq_one_of_zero hq.1 (by
      rw [show q.2 = 1 / 2 by linarith [hb, h], show Real.pi * (1 / 2) = Real.pi / 2 by ring,
        Real.sin_pi_div_two])
    have hq1 : q.1 ≠ 0 := fun e0 => by
      have := bornDepth_neg hr (w := q.1) (by simp [e0])
      linarith
    rw [fderiv_bornLevel_radial hr hq1, h, zero_mul, add_zero, hd]
    exact mul_pos (deriv_bornBend_pos (by norm_num))
      (mul_pos (div_pos (by norm_num) hr.1) (norm_pos_iff.2 hq1))
  · have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h)
      (by nlinarith [Real.pi_pos, hq.2.2])
    have := mul_pos h (mul_pos hs Real.pi_pos)
    linarith

/-- The derivative of the inverse distance. -/
theorem hasFDerivAt_div_centreDist {q : Slice} (hq : 0 < centreDist q) :
    ∃ D : Slice →L[ℝ] ℝ, HasFDerivAt (fun p => ρ / centreDist p) D q ∧
      ∀ u : Slice, D u = -(ρ * (q.1.re * u.1.re + q.1.im * u.1.im + (q.2 - 1 / 2) * u.2) /
        centreDist q ^ 3) := by
  have hre := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt (x := q)
  have him := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt (x := q)
  have hb := ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt (x := q)).sub_const (1 / 2)
  have h := (((hre.pow 2).add (him.pow 2)).add (hb.pow 2)).sqrt (Real.sqrt_pos.1 hq).ne'
  have h' : HasFDerivAt centreDist _ q := h
  refine ⟨_, ((hasFDerivAt_inv hq.ne').comp q h').const_mul ρ, fun u => ?_⟩
  simp only [Pi.add_apply]
  rw [show Real.sqrt ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q ^ 2 +
    (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) q ^ 2 +
    ((ContinuousLinearMap.snd ℝ ℂ ℝ) q - 1 / 2) ^ 2) = centreDist q from rfl]
  simp
  field_simp
  ring

theorem sphereProj_mem (hρ : 0 < ρ) {q : Slice} (hq : 0 < centreDist q) :
    ‖(sphereProj ρ q).1‖ ^ 2 + ((sphereProj ρ q).2 - 1 / 2) ^ 2 = ρ ^ 2 := by
  have h := Real.sq_sqrt (x := q.1.re ^ 2 + q.1.im ^ 2 + (q.2 - 1 / 2) ^ 2) (by positivity)
  rw [← centreDist] at h
  simp only [sphereProj, bornCentre, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg
      (div_pos hρ hq).le, smul_eq_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply]
  field_simp
  linear_combination -4 * ρ ^ 2 * h

/-- The projection of a line tangent to the round sphere starts with the speed of the line. -/
theorem hasDerivAt_sphereProj (hρ : 0 < ρ) {y u : Slice}
    (hy : ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2)
    (hu : y.1.re * u.1.re + y.1.im * u.1.im + (y.2 - 1 / 2) * u.2 = 0) :
    centreDist y = ρ ∧ HasDerivAt (fun t : ℝ => sphereProj ρ (y + t • u)) u 0 := by
  have hc : centreDist y = ρ := by
    rw [centreDist, ← Real.sqrt_sq hρ.le, ← hy, Complex.sq_norm, Complex.normSq_apply]
    congr 1
    ring
  refine ⟨hc, ?_⟩
  obtain ⟨D, hD, hDu⟩ := hasFDerivAt_div_centreDist (ρ := ρ) (hc ▸ hρ : 0 < centreDist y)
  have hl : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
  have h := ((hD.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).smul
    (hl.sub_const bornCentre)).const_add bornCentre
  refine h.congr_deriv ?_
  simp [hDu, hc, hρ.ne']
  left
  rw [← one_div]
  exact hu

/-- Every point of the round sphere is the projection of a point of the born sphere. -/
theorem exists_sphereProj_eq (hr : r ∈ Ioo (0 : ℝ) 1) (hρ : 0 < ρ) {y : Slice}
    (hy : ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2) : ∃ q ∈ bornSet r, sphereProj ρ q = y := by
  have hd : y - bornCentre ≠ 0 := fun h => by
    rw [sub_eq_zero] at h
    rw [h, bornCentre, norm_zero] at hy
    nlinarith [pow_pos hρ 2]
  obtain ⟨t, ht, hq⟩ := exists_ray hr hd
  refine ⟨_, hq, ?_⟩
  have e : centreDist (bornCentre + t • (y - bornCentre)) = t * ρ := by
    rw [centreDist, ← Real.sqrt_sq (show 0 ≤ t * ρ by positivity)]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply] at hy
    simp [bornCentre]
    linear_combination t ^ 2 * hy
  rw [sphereProj, e, add_sub_cancel_left, smul_smul,
    show ρ / (t * ρ) * t = 1 by field_simp, one_smul, add_sub_cancel]

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m} {δ η : ℝ}

/-- The differential of the coordinates along the arc and the rays. -/
theorem fderiv_arcTube_apply (ζ v : ℂ) :
    fderiv ℝ (arcTube k i) ζ v =
      (((v.re * (copyRadius (k.2 i) - copyRadius (k.1 i)) + v.im : ℝ) : ℂ) +
        ((arcHeight k i ζ.re + ζ.im) * (Real.pi * v.re) : ℝ) * Complex.I) *
          Complex.exp ((Real.pi * ζ.re : ℝ) * Complex.I) := by
  have hre := Complex.reCLM.hasFDerivAt (x := ζ)
  have him := Complex.imCLM.hasFDerivAt (x := ζ)
  have hq := ((((hre.const_sub 1).mul_const (copyRadius (k.1 i))).add
    (hre.mul_const (copyRadius (k.2 i)))).add him)
  have he := ((Complex.ofRealCLM.hasFDerivAt.comp ζ (hre.const_mul Real.pi)).mul_const
    Complex.I).cexp
  have h : HasFDerivAt (arcTube k i) _ ζ := (Complex.ofRealCLM.hasFDerivAt.comp ζ hq).mul he
  rw [h.fderiv]
  simp [arcHeight]
  ring

/-- **The radial isotopy** from a small round sphere onto the born sphere. -/
theorem exists_blowUp (hr : r ∈ Ioo (0 : ℝ) 1) (hbox : IsArcBox k i δ η)
    (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ Θ : ℝ → ℂ × ℂ → ℂ × ℂ,
      Manifold.IsSupportedFamily (ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ η) Θ ∧
      (∀ t q, (Θ t q).1 = 0 ↔ q.1 = 0) ∧
      ∀ q ∈ bornSet r, Θ 1 (lift (sphereProj ρ q)) = lift q ∧
        fderiv ℝ (Θ 1) (lift (sphereProj ρ q)) (0, Complex.I) =
          (centreDist q / ρ) • ((0 : ℂ), Complex.I) ∧
        ∀ u : Slice, q.1.re * u.1.re + q.1.im * u.1.im + (q.2 - 1 / 2) * u.2 = 0 →
          fderiv ℝ (Θ 1) (lift (sphereProj ρ q)) (lift u) = lift ((centreDist q / ρ) •
            (u - (fderiv ℝ (bornLevel r) q u / fderiv ℝ (bornLevel r) q (q - bornCentre)) •
              (q - bornCentre))) := by
  set O : Set (ℂ × ℂ) := ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ η
  let P : ℂ × ℂ →L[ℝ] Slice := (ContinuousLinearMap.id ℝ ℂ).prodMap Complex.reCLM
  have hP : ∀ q, P (lift q) = q := fun q => by simp [P, lift_apply]
  let ψ : Slice → ℝ := fun q => ρ / centreDist q + bornLevel r q
  set C := lift bornCentre with hC
  let f : ℝ → ℂ × ℂ → ℂ × ℂ := fun s x => C + ((1 - s) + s * ψ (P x)) • (x - C)
  set D : Set (ℂ × ℂ) := {x | centreDist (P x) ≠ 0}
  have hcd : Continuous centreDist := by
    unfold centreDist
    fun_prop
  have hD : IsOpen D := isOpen_ne_fun (hcd.comp P.continuous) continuous_const
  have hψ : ContDiffOn ℝ ∞ (ψ ∘ P) D := fun x hx => by
    have hs : ContDiffAt ℝ ∞ centreDist (P x) := by
      refine ContDiffAt.sqrt ?_ fun h => hx ?_
      · exact ((((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
          ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).add
          ((contDiff_snd.sub contDiff_const).pow 2)).contDiffAt
      · exact Real.sqrt_eq_zero'.2 (le_of_eq h)
    exact (((contDiffAt_const.div hs hx).add (contDiff_bornLevel hr).contDiffAt).comp x
      P.contDiff.contDiffAt).contDiffWithinAt
  set W : Set (ℂ × ℂ) := D ∩ (ψ ∘ P) ⁻¹' Ioi 0
  have hW : IsOpen W := hψ.continuousOn.isOpen_inter_preimage hD isOpen_Ioi
  have hψB : ∀ q ∈ bornSet r, ψ q = ρ / centreDist q := fun q hq => by simp [ψ, hq.1]
  have hKW : lift '' bornSet r ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    have h0 := centreDist_pos hr hq
    refine ⟨?_, ?_⟩
    · simpa [D, hP] using h0.ne'
    · simpa [hP, hψB q hq] using div_pos hρ.1 h0
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ W, 0 < (1 - s) + s * ψ (P x) := fun s hs x hx => by
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h]
    · have : 0 < ψ (P x) := hx.2
      have := hs.2
      positivity
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    contDiffOn_const.add (((contDiff_const.sub contDiff_fst).contDiffOn.add
      (contDiff_fst.contDiffOn.mul (hψ.comp contDiff_snd.contDiffOn fun x hx => hx.2.1))).smul
        (contDiff_snd.sub contDiff_const).contDiffOn)
  have hfd : ∀ s, ∀ q ∈ bornSet r, ∃ Dψ : Slice →L[ℝ] ℝ,
      (∀ u, Dψ u = -(ρ * (q.1.re * u.1.re + q.1.im * u.1.im + (q.2 - 1 / 2) * u.2) /
        centreDist q ^ 3) + fderiv ℝ (bornLevel r) q u) ∧
      ∀ v, fderiv ℝ (f s) (lift q) v =
        ((1 - s) + s * (ρ / centreDist q)) • v + (s * Dψ (P v)) • lift (q - bornCentre) := by
    intro s q hq
    obtain ⟨D₁, hD₁, hD₁e⟩ := hasFDerivAt_div_centreDist (ρ := ρ) (centreDist_pos hr hq)
    have h := hD₁.add ((contDiff_bornLevel hr).differentiable (by simp) q).hasFDerivAt
    refine ⟨D₁ + fderiv ℝ (bornLevel r) q, fun u => by rw [add_apply, hD₁e], fun v => ?_⟩
    rw [← hP q] at h
    have h1 := ((h.comp (lift q) P.hasFDerivAt).const_mul s).const_add (1 - s)
    have h2 := (h1.smul ((hasFDerivAt_id (lift q)).sub_const C)).const_add C
    have h3 : HasFDerivAt (f s) _ (lift q) := h2
    rw [h3.fderiv]
    simp [hP, hC, hq.1, mul_add]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ lift '' bornSet r, Bijective (fderiv ℝ (f s) x) := by
    rintro s hs _ ⟨q, hq, rfl⟩
    obtain ⟨Dψ, hDψ, hfe⟩ := hfd s q hq
    have hi : Injective (fderiv ℝ (f s) (lift q)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      rw [hfe, add_eq_zero_iff_eq_neg, ← neg_smul] at hv
      have hL := centreDist_pos hr hq
      have hφ' := hφ s hs _ (hKW (mem_image_of_mem _ hq))
      rw [hP, hψB q hq] at hφ'
      set a := (1 - s) + s * (ρ / centreDist q)
      set b := -(s * Dψ (P v)) with hb
      have hv' : v = (b / a) • lift (q - bornCentre) := by
        rw [div_eq_inv_mul, mul_smul, ← hv, inv_smul_smul₀ hφ'.ne']
      have hc : centreDist q ^ 2 =
          q.1.re * q.1.re + q.1.im * q.1.im + (q.2 - 1 / 2) * (q.2 - 1 / 2) := by
        rw [centreDist, Real.sq_sqrt (by positivity)]
        ring
      have hD0 : Dψ (q - bornCentre) =
          -(ρ / centreDist q) + fderiv ℝ (bornLevel r) q (q - bornCentre) := by
        have hd1 : (q - bornCentre).1 = q.1 := by simp [bornCentre]
        have hd2 : (q - bornCentre).2 = q.2 - 1 / 2 := rfl
        rw [hDψ, hd1, hd2, ← hc]
        field_simp
      rw [hv', map_smul, hP, map_smul, smul_eq_mul, hD0] at hb
      have hpos : 0 < (1 - s) + s * fderiv ℝ (bornLevel r) q (q - bornCentre) := by
        rcases eq_or_lt_of_le hs.1 with h | h
        · simp [← h]
        · have := fderiv_bornLevel_ray_pos hr hq
          have := hs.2
          positivity
      have hb0 : b / a * ((1 - s) + s * fderiv ℝ (bornLevel r) q (q - bornCentre)) = 0 := by
        have ha' : b / a * a = b := div_mul_cancel₀ _ hφ'.ne'
        linear_combination ha' + hb
      rw [hv', (mul_eq_zero.1 hb0).resolve_right hpos.ne', zero_smul]
    exact ⟨hi, LinearMap.surjective_of_injective
      (f := (fderiv ℝ (f s) (lift q) : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)) hi⟩
  have hfB : ∀ s, ∀ q ∈ bornSet r, f s (lift q) =
      lift (bornCentre + ((1 - s) + s * (ρ / centreDist q)) • (q - bornCentre)) := fun s q hq => by
    simp [f, hP, hψB q hq, hC]
  have hconv : Convex ℝ O := (convex_ball _ _).prod
    (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm))
  have hSO : ∀ y : Slice, ‖y.1‖ < 2 - r / 2 → y.2 ∈ Icc (0 : ℝ) 1 → lift y ∈ O := fun y h1 h2 => by
    refine ⟨mem_ball_zero_iff.2 h1, ?_, ?_⟩
    · simp only [lift_apply, mem_preimage, Complex.ofReal_re]
      exact ⟨by linarith [hbox.pos, h2.1], by linarith [hbox.pos, h2.2]⟩
    · simp [lift_apply, hbox.thick_pos]
  have hinO : ∀ q ∈ bornSet r, lift q ∈ O ∧ lift (sphereProj ρ q) ∈ O := fun q hq => by
    refine ⟨hSO q ?_ hq.2, hSO _ ?_ ?_⟩
    · have h := (mem_of_bornLevel_eq_zero hq.1 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩).2
      linarith [norm_le_of_bornDepth_le hr.1 h, hr.1]
    all_goals have h := sphereProj_mem hρ.1 (centreDist_pos hr hq)
    · nlinarith [norm_nonneg (sphereProj ρ q).1, hr.2, hρ.1, hρ.2,
        sq_nonneg ((sphereProj ρ q).2 - 1 / 2)]
    · constructor <;> nlinarith [sq_nonneg ‖(sphereProj ρ q).1‖, hρ.1, hρ.2]
  obtain ⟨Θ, τ, hΘ, -, hΘA, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_keeping ((isCompact_bornSet hr).image lift.continuous)
      hW hKW hf (fun x _ => by simp [f]) (isOpen_ball.prod (isOpen_arcBox δ η)) isOpen_empty
      (fun _ x hx => hx.1.elim)
      (fun s hs => by
        rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ e
        rw [hfB s q hq, hfB s q' hq'] at e
        have h1 := hφ s hs _ (hKW (mem_image_of_mem _ hq))
        have h2 := hφ s hs _ (hKW (mem_image_of_mem _ hq'))
        rw [hP, hψB q hq] at h1
        rw [hP, hψB q' hq'] at h2
        refine congrArg lift (eq_of_ray hr hq hq' (div_pos h1 h2) ?_).symm
        rw [div_eq_inv_mul, mul_smul, add_left_cancel (lift_injective e), inv_smul_smul₀ h2.ne'])
      hder
      (by
        rintro s hs _ ⟨q, hq, rfl⟩
        left
        have e : f s (lift q) = lift q + s • (lift (sphereProj ρ q) - lift q) := by
          rw [hfB s q hq, sphereProj]
          simp only [map_add, map_sub, map_smul]
          module
        rw [e]
        exact hconv.add_smul_sub_mem (hinO q hq).1 (hinO q hq).2 hs)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hkeep := hΘA (LinearMap.ker (LinearMap.fst ℝ ℂ ℂ)) fun s hs x hx => by
    have hne := (hφ s hs x hx).ne'
    simp [f, hC, lift_apply, bornCentre]
    intro h
    exact absurd (by exact_mod_cast h) hne
  refine ⟨Θ', hΘ', fun t x => ?_, fun q hq => ?_⟩
  · have h := hkeep t (Θ' t x)
    simp only [(hinv t x).2, LinearMap.mem_ker, LinearMap.fst_apply] at h
    exact h.symm
  have h1 : Θ 1 (lift q) = lift (sphereProj ρ q) := by
    rw [(mem_nhdsSet_iff_forall.1 hag (lift q) (mem_image_of_mem _ hq) |> mem_of_mem_nhds) 1, hτ1,
      hfB 1 q hq, sphereProj]
    simp
  have heq : Θ 1 =ᶠ[𝓝 (lift q)] f 1 := by
    filter_upwards [hag.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hq))] with x hx
    rw [hx 1, hτ1]
  obtain ⟨Dψ, hDψ, hfe⟩ := hfd 1 q hq
  have hback : ∀ v, fderiv ℝ (Θ' 1) (lift (sphereProj ρ q)) (fderiv ℝ (f 1) (lift q) v) = v := by
    intro v
    have hc := fderiv_comp (lift q) ((hΘ'.contDiff 1).differentiable (by simp) (Θ 1 (lift q)))
      ((hΘ.contDiff 1).differentiable (by simp) (lift q))
    rw [show Θ' 1 ∘ Θ 1 = id from funext fun y => (hinv 1 y).1, fderiv_id, h1, heq.fderiv_eq] at hc
    exact (congrArg (· v) hc).symm
  refine ⟨by rw [← h1, (hinv 1 _).1], ?_, fun u hu => ?_⟩
  · have hL := centreDist_pos hr hq
    have e : fderiv ℝ (f 1) (lift q) ((centreDist q / ρ) • ((0 : ℂ), Complex.I)) =
        ((0 : ℂ), Complex.I) := by
      rw [map_smul, hfe, show P ((0 : ℂ), Complex.I) = 0 by ext <;> simp [P], map_zero]
      simp only [sub_self, zero_add, one_mul, zero_smul, add_zero, smul_smul,
        div_mul_div_cancel₀ hρ.1.ne', div_self hL.ne', one_smul]
    conv_lhs => rw [← e]
    exact hback _
  · have hL := centreDist_pos hr hq
    have hd := fderiv_bornLevel_ray_pos hr hq
    set β := fderiv ℝ (bornLevel r) q u / fderiv ℝ (bornLevel r) q (q - bornCentre)
    set u' := (centreDist q / ρ) • (u - β • (q - bornCentre))
    have hc : centreDist q ^ 2 =
          q.1.re * q.1.re + q.1.im * q.1.im + (q.2 - 1 / 2) * (q.2 - 1 / 2) := by
      rw [centreDist, Real.sq_sqrt (by positivity)]
      ring
    have e2 : Dψ u' = β := by
      have hG : fderiv ℝ (bornLevel r) q u' = 0 := by
        rw [map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hd.ne',
          sub_self, mul_zero]
      have hi : q.1.re * u'.1.re + q.1.im * u'.1.im + (q.2 - 1 / 2) * u'.2 =
          -(centreDist q / ρ * (β * centreDist q ^ 2)) := by
        simp [u', bornCentre]
        linear_combination (centreDist q / ρ) * hu + (centreDist q / ρ * β) * hc
      rw [hDψ, hG, hi, add_zero]
      field_simp [hρ.1.ne', hL.ne']
    have e : fderiv ℝ (f 1) (lift q) (lift u') = lift u := by
      rw [hfe, hP, e2, sub_self, zero_add, one_mul, one_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      have hk : ρ / centreDist q * (centreDist q / ρ) = 1 := by
        field_simp [hρ.1.ne', hL.ne']
      simp only [u', smul_smul, hk, one_smul, sub_add_cancel]
    conv_lhs => rw [← e]
    exact hback _

/-- **The move onto the born sphere**: a radial isotopy keeping the plane `w = 0`, then one fixed
on the born sphere; together they take the round sphere onto the born sphere, a nonzero multiple
of `(0, I)` along it to the field which the coordinates take to `(0, I)`, and outward bases to
positive bases.  Along the sphere the move is radial. -/
theorem exists_bornMove (hr : r ∈ Ioo (0 : ℝ) 1) (hbox : IsArcBox k i δ η)
    (hρ : ρ ∈ Ioo (0 : ℝ) (1 / 2)) {μ : Slice → ℝ} (hμ : ContDiff ℝ ∞ μ)
    (hμ0 : ∀ y : Slice, ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2 → μ y ≠ 0) :
    ∃ Θa Θb : ℝ → ℂ × ℂ → ℂ × ℂ,
      Manifold.IsSupportedFamily (ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ η) Θa ∧
      Manifold.IsSupportedFamily (ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ η) Θb ∧
      (∀ t q, (Θa t q).1 = 0 ↔ q.1 = 0) ∧
      (∀ t, ∀ p ∈ lift '' bornSet r, Θb t p = p) ∧
      (Θb 1 ∘ Θa 1) '' (lift '' {y : Slice | ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2}) =
        lift '' bornSet r ∧
      ∀ y : Slice, ‖y.1‖ ^ 2 + (y.2 - 1 / 2) ^ 2 = ρ ^ 2 →
        (∃ t : ℝ, 0 < t ∧ bornCentre + t • (y - bornCentre) ∈ bornSet r ∧
          (Θb 1 ∘ Θa 1) (lift y) = lift (bornCentre + t • (y - bornCentre))) ∧
        fderiv ℝ (fun x : ℂ × ℂ => (x.1, arcTube k i x.2)) ((Θb 1 ∘ Θa 1) (lift y))
            (fderiv ℝ (Θb 1 ∘ Θa 1) (lift y) (0, (μ y : ℂ) * Complex.I)) = (0, Complex.I) ∧
        ∀ u v : Slice, y.1.re * u.1.re + y.1.im * u.1.im + (y.2 - 1 / 2) * u.2 = 0 →
          y.1.re * v.1.re + y.1.im * v.1.im + (y.2 - 1 / 2) * v.2 = 0 →
          0 < sliceDet (y - bornCentre) u v →
          ∃ q ∈ bornSet r, (Θb 1 ∘ Θa 1) (lift y) = lift q ∧ ∃ u' v' : Slice,
            fderiv ℝ (Θb 1 ∘ Θa 1) (lift y) (lift u) = lift u' ∧
            fderiv ℝ (Θb 1 ∘ Θa 1) (lift y) (lift v) = lift v' ∧
            fderiv ℝ (bornLevel r) q u' = 0 ∧ fderiv ℝ (bornLevel r) q v' = 0 ∧
            ∀ n, 0 < fderiv ℝ (bornLevel r) q n → 0 < sliceDet n u' v' := by
  obtain ⟨Θa, hΘa, hkeep, hblow⟩ := exists_blowUp hr hbox hρ
  set O : Set (ℂ × ℂ) := ball (0 : ℂ) (2 - r / 2) ×ˢ arcBox δ η
  set P : ℂ × ℂ →L[ℝ] Slice := (ContinuousLinearMap.id ℝ ℂ).prodMap Complex.reCLM
  have hP : ∀ q, P (lift q) = q := fun q => by simp [P, lift_apply]
  set W : Set (ℂ × ℂ) := {x | 0 < centreDist (P x)} ∩
    ({x | 0 < fderiv ℝ (bornLevel r) (P x) (P x - bornCentre)} ∩
      {x | 0 < arcHeight k i x.2.re + x.2.im})
  have hG1 : ContDiff ℝ ∞ fun x => fderiv ℝ (bornLevel r) (P x) (P x - bornCentre) :=
    (((contDiff_bornLevel hr).fderiv_right le_rfl).comp P.contDiff).clm_apply
      (P.contDiff.sub contDiff_const)
  have hhgt : ContDiff ℝ ∞ fun x : ℂ × ℂ => arcHeight k i x.2.re + x.2.im := by
    unfold arcHeight
    exact (((contDiff_const.sub (Complex.reCLM.contDiff.comp contDiff_snd)).mul contDiff_const).add
      ((Complex.reCLM.contDiff.comp contDiff_snd).mul contDiff_const)).add
        (Complex.imCLM.contDiff.comp contDiff_snd)
  have hcd : Continuous centreDist := by
    unfold centreDist
    fun_prop
  have hW : IsOpen W := (isOpen_lt continuous_const (hcd.comp P.continuous)).inter
    ((isOpen_lt continuous_const hG1.continuous).inter (isOpen_lt continuous_const hhgt.continuous))
  have hPW : lift '' bornSet r ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    simp only [W, mem_inter_iff, Set.mem_ofPred_eq, hP]
    refine ⟨centreDist_pos hr hq, fderiv_bornLevel_ray_pos hr hq, ?_⟩
    simpa [lift_apply] using (arcHeight_mem_Ioo k i hq.2).1
  have hPO : lift '' bornSet r ⊆ O := by
    rintro _ ⟨q, hq, rfl⟩
    rw [← (hblow q hq).1, hΘa.mem_iff]
    have h := sphereProj_mem hρ.1 (centreDist_pos hr hq)
    refine ⟨mem_ball_zero_iff.2 ?_, ?_, ?_⟩
    · simp only [lift_apply]
      nlinarith [norm_nonneg (sphereProj ρ q).1, hr.2, hρ.1, hρ.2,
        sq_nonneg ((sphereProj ρ q).2 - 1 / 2)]
    · simp only [lift_apply, mem_preimage, Complex.ofReal_re]
      constructor <;> nlinarith [sq_nonneg ‖(sphereProj ρ q).1‖, hρ.1, hρ.2, hbox.pos]
    · simp [lift_apply, hbox.thick_pos]
  -- the field to reach
  let a : ℂ × ℂ → ℝ := fun x =>
    Real.cos (Real.pi * x.2.re) / (Real.pi * (arcHeight k i x.2.re + x.2.im))
  let N₁ : ℂ × ℂ → ℂ × ℂ := fun x => (0, (a x : ℂ) + ((Real.sin (Real.pi * x.2.re) -
    a x * (copyRadius (k.2 i) - copyRadius (k.1 i)) : ℝ) : ℂ) * Complex.I)
  let N₀ : ℂ × ℂ → ℂ × ℂ := fun x =>
    (μ (sphereProj ρ (P x)) * (centreDist (P x) / ρ)) • ((0 : ℂ), Complex.I)
  let ν₁ : ℂ × ℂ → ℂ × ℂ := fun x =>
    (fderiv ℝ (bornLevel r) (P x) (P x - bornCentre))⁻¹ • lift (P x - bornCentre)
  let N : ℝ → ℂ × ℂ → ℂ × ℂ := fun s x =>
    (1 - s) • N₀ x + s • N₁ x - (s * (1 - s)) • ν₁ x
  have hre2 : ContDiff ℝ ∞ fun x : ℂ × ℂ => Real.pi * x.2.re :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)
  have ha : ContDiffOn ℝ ∞ a W :=
    (Real.contDiff_cos.comp hre2).contDiffOn.div (contDiff_const.mul hhgt).contDiffOn
      fun x hx => (mul_pos Real.pi_pos hx.2.2).ne'
  have hN₁ : ContDiffOn ℝ ∞ N₁ W :=
    contDiffOn_const.prodMk ((Complex.ofRealCLM.contDiff.comp_contDiffOn ha).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn ((Real.contDiff_sin.comp hre2).contDiffOn.sub
        (ha.mul contDiffOn_const))).mul contDiffOn_const))
  have hdist : ContDiffOn ℝ ∞ (fun x => centreDist (P x)) W := fun x hx => by
    refine (ContDiffAt.comp (g := centreDist) x ?_ P.contDiff.contDiffAt).contDiffWithinAt
    exact ((((Complex.reCLM.contDiff.comp contDiff_fst).pow 2).add
      ((Complex.imCLM.contDiff.comp contDiff_fst).pow 2)).add
      ((contDiff_snd.sub contDiff_const).pow 2)).contDiffAt.sqrt (Real.sqrt_pos.1 hx.1).ne'
  have hN₀ : ContDiffOn ℝ ∞ N₀ W :=
    ((hμ.comp_contDiffOn (contDiffOn_const.add
      ((contDiffOn_const.div hdist fun x hx => hx.1.ne').smul
      (P.contDiff.sub contDiff_const).contDiffOn))).mul (hdist.div_const ρ)).smul contDiffOn_const
  have hν₁ : ContDiffOn ℝ ∞ ν₁ W := (hG1.contDiffOn.inv fun x hx => hx.2.1.ne').smul
    (lift.contDiff.comp (P.contDiff.sub contDiff_const)).contDiffOn
  have hN : ContDiffOn ℝ ∞ (uncurry N) (univ ×ˢ W) := by
    have hs := contDiff_snd.contDiffOn (𝕜 := ℝ) (n := ∞) (s := (univ ×ˢ W : Set (ℝ × (ℂ × ℂ))))
    exact (((contDiff_const.sub contDiff_fst).contDiffOn.smul
      (hN₀.comp hs fun x hx => hx.2)).add (contDiff_fst.contDiffOn.smul
        (hN₁.comp hs fun x hx => hx.2))).sub ((contDiff_fst.mul
          (contDiff_const.sub contDiff_fst)).contDiffOn.smul (hν₁.comp hs fun x hx => hx.2))
  have hF₁ : ∀ x v, fderiv ℝ (fun x => bornLevel r (P x)) x v =
      fderiv ℝ (bornLevel r) (P x) (P v) := fun x v => by
    show fderiv ℝ (bornLevel r ∘ P) x v = _
    rw [fderiv_comp x ((contDiff_bornLevel hr).differentiable (by simp) _) P.differentiableAt,
      P.fderiv]
    rfl
  have hF₂ : ∀ x v : ℂ × ℂ, fderiv ℝ (fun x : ℂ × ℂ => x.2.im) x v = v.2.im := fun x v => by
    rw [(Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.fderiv (x := x)
      (f := fun x : ℂ × ℂ => x.2.im)]
    rfl
  obtain ⟨Θb, hΘb, hfix, hturn⟩ := Manifold.exists_supportedFamily_turning
    (O := O) (isOpen_ball.prod (isOpen_arcBox δ η)) ((isCompact_bornSet hr).image lift.continuous)
    hPO hW hPW (F₁ := fun x => bornLevel r (P x)) (F₂ := fun x => x.2.im)
    (ν₁ := ν₁) (ν₂ := fun _ => ((0 : ℂ), Complex.I))
    ((contDiff_bornLevel hr).comp P.contDiff).contDiffOn
    (Complex.imCLM.contDiff.comp contDiff_snd).contDiffOn hν₁ contDiffOn_const
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨by rw [hP]; exact hq.1, by simp [lift_apply]⟩)
    (by
      rintro _ ⟨q, hq, rfl⟩
      simp only [hF₁, hF₂, hP, ν₁, map_smul]
      exact ⟨inv_mul_cancel₀ (fderiv_bornLevel_ray_pos hr hq).ne', by simp [lift_apply]⟩)
    (by
      rintro _ ⟨q, hq, rfl⟩
      simp only [hF₁, hF₂]
      exact ⟨by rw [show P ((0 : ℂ), Complex.I) = 0 by ext <;> simp [P], map_zero], by simp⟩)
    (N := N) hN
    (by
      rintro s hs _ ⟨q, hq, rfl⟩
      simp only [hF₁, hF₂]
      have hν : P (ν₁ (lift q)) = (fderiv ℝ (bornLevel r) q (q - bornCentre))⁻¹ •
          (q - bornCentre) := by simp only [ν₁, map_smul, hP]
      have hh := (arcHeight_mem_Ioo k i hq.2).1
      have hne0 := hμ0 _ (sphereProj_mem hρ.1 (centreDist_pos hr hq))
      have e₁ : fderiv ℝ (bornLevel r) q (P (N s (lift q))) =
          -(s * (Real.cos (Real.pi * q.2) ^ 2 / arcHeight k i q.2)) - s * (1 - s) := by
        have h0 : P (N₀ (lift q)) = 0 := by
          simp only [N₀, map_smul]
          ext <;> simp [P]
        have h1 : P (N₁ (lift q)) = a (lift q) • ((0 : ℂ), (1 : ℝ)) := by
          ext <;> simp [P, N₁, -Complex.ofReal_sin, -Complex.ofReal_mul]
        have e : P (N s (lift q)) = (s * a (lift q)) • ((0 : ℂ), (1 : ℝ)) -
            (s * (1 - s) * (fderiv ℝ (bornLevel r) q (q - bornCentre))⁻¹) • (q - bornCentre) := by
          show P ((1 - s) • N₀ (lift q) + s • N₁ (lift q) - (s * (1 - s)) • ν₁ (lift q)) = _
          generalize N₀ (lift q) = n₀, N₁ (lift q) = n₁, ν₁ (lift q) = n₂ at h0 h1 hν ⊢
          rw [map_sub, map_add, map_smul, map_smul, map_smul, h0, h1, hν, smul_zero, zero_add,
            smul_smul, smul_smul]
        rw [e, map_sub, map_smul, map_smul, fderiv_bornLevel_arc hr, smul_eq_mul, smul_eq_mul,
          mul_assoc (s * (1 - s)), inv_mul_cancel₀ (fderiv_bornLevel_ray_pos hr hq).ne', mul_one]
        simp [a, lift_apply]
        field_simp
      have e₂ : (N s (lift q)).2.im =
          (1 - s) * (μ (sphereProj ρ q) * (centreDist q / ρ)) +
            s * (Real.sin (Real.pi * q.2) -
              a (lift q) * (copyRadius (k.2 i) - copyRadius (k.1 i))) := by
        simp only [N, N₀, N₁, ν₁, hP]
        simp [lift_apply, -Complex.ofReal_sin, -Complex.ofReal_mul]
      rw [hP, e₁, e₂]
      rcases eq_or_lt_of_le hs.1 with hs0 | hs0
      · right
        simp only [← hs0, sub_zero, one_mul, zero_mul, add_zero]
        exact mul_ne_zero hne0 (div_pos (centreDist_pos hr hq) hρ.1).ne'
      rcases eq_or_lt_of_le hs.2 with hs1 | hs1
      · rcases eq_or_ne (Real.cos (Real.pi * q.2)) 0 with hc | hc
        · right
          have hsin := Real.sin_sq_add_cos_sq (Real.pi * q.2)
          rw [hc] at hsin
          simp only [hs1, sub_self, zero_mul, zero_add, one_mul, a, lift_apply,
            Complex.ofReal_re, hc, zero_div, sub_zero]
          intro h
          rw [h] at hsin
          norm_num at hsin
        · left
          simp only [hs1, sub_self, mul_zero, sub_zero, one_mul]
          exact neg_ne_zero.2 (div_ne_zero (pow_ne_zero 2 hc) hh.ne')
      · left
        have : 0 < s * (1 - s) := mul_pos hs0 (sub_pos.2 hs1)
        have : 0 ≤ s * (Real.cos (Real.pi * q.2) ^ 2 / arcHeight k i q.2) := by positivity
        linarith)
  have hΦ : ∀ q ∈ bornSet r, (Θb 1 ∘ Θa 1) (lift (sphereProj ρ q)) = lift q := fun q hq => by
    simp only [comp_apply, (hblow q hq).1, hfix 1 _ (mem_image_of_mem _ hq)]
  refine ⟨Θa, Θb, hΘa, hΘb, hkeep, hfix, ?_, fun y hy => ?_⟩
  · ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨q, hq, rfl⟩ := exists_sphereProj_eq hr hρ.1 hy
      exact ⟨q, hq, (hΦ q hq).symm⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨_, ⟨_, sphereProj_mem hρ.1 (centreDist_pos hr hq), rfl⟩, hΦ q hq⟩
  obtain ⟨q, hq, rfl⟩ := exists_sphereProj_eq hr hρ.1 hy
  have hchain : ∀ v, fderiv ℝ (Θb 1 ∘ Θa 1) (lift (sphereProj ρ q)) v =
      fderiv ℝ (Θb 1) (lift q) (fderiv ℝ (Θa 1) (lift (sphereProj ρ q)) v) := fun v => by
    rw [fderiv_comp _ ((hΘb.contDiff 1).differentiable (by simp) _)
      ((hΘa.contDiff 1).differentiable (by simp) _), (hblow q hq).1]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have hL := centreDist_pos hr hq
    have e : bornCentre + (centreDist q / ρ) • (sphereProj ρ q - bornCentre) = q := by
      rw [sphereProj, add_sub_cancel_left, smul_smul,
        show centreDist q / ρ * (ρ / centreDist q) = 1 by field_simp [hρ.1.ne', hL.ne'],
        one_smul, add_sub_cancel]
    exact ⟨centreDist q / ρ, div_pos hL hρ.1, by rwa [e], by rw [e]; exact hΦ q hq⟩
  · have e : ((0 : ℂ), (μ (sphereProj ρ q) : ℂ) * Complex.I) =
        μ (sphereProj ρ q) • ((0 : ℂ), Complex.I) := by ext <;> simp
    rw [hchain, hΦ q hq, e, map_smul, (hblow q hq).2.1, smul_smul]
    have hN0 : N 0 (lift q) =
        (μ (sphereProj ρ q) * (centreDist q / ρ)) • ((0 : ℂ), Complex.I) := by simp [N, N₀, hP]
    rw [← hN0, hturn _ (mem_image_of_mem _ hq), show N 1 (lift q) = N₁ (lift q) by simp [N]]
    have hJd : HasFDerivAt (fun x : ℂ × ℂ => (x.1, arcTube k i x.2))
        ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod ((fderiv ℝ (arcTube k i) (lift q).2).comp
          (ContinuousLinearMap.snd ℝ ℂ ℂ))) (lift q) :=
      hasFDerivAt_fst.prodMk
        (((contDiff_arcTube k i).differentiable (by simp) _).hasFDerivAt.comp (lift q)
          hasFDerivAt_snd)
    rw [hJd.fderiv, ContinuousLinearMap.prod_apply]
    refine Prod.ext (by simp [N₁]) ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', fderiv_arcTube_apply,
      lift_apply, Complex.ofReal_re, Complex.ofReal_im, add_zero, N₁, a]
    have hh := (arcHeight_mem_Ioo k i hq.2).1
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have htrig := Real.sin_sq_add_cos_sq (Real.pi * q.2)
    generalize Real.cos (Real.pi * q.2) = c, Real.sin (Real.pi * q.2) = s at *
    apply Complex.ext
    · simp [-Complex.ofReal_mul, -Complex.ofReal_div]
      field_simp
      ring
    · simp [-Complex.ofReal_mul, -Complex.ofReal_div]
      field_simp
      linear_combination htrig
  · intro u v hu hv hdet
    have hL := centreDist_pos hr hq
    have hk : 0 < ρ / centreDist q := div_pos hρ.1 hL
    have htan : ∀ w : Slice, (sphereProj ρ q).1.re * w.1.re + (sphereProj ρ q).1.im * w.1.im +
        ((sphereProj ρ q).2 - 1 / 2) * w.2 = 0 →
        q.1.re * w.1.re + q.1.im * w.1.im + (q.2 - 1 / 2) * w.2 = 0 := fun w hw => by
      simp [sphereProj, bornCentre] at hw
      refine (mul_eq_zero.1 (show ρ / centreDist q * _ = 0 from ?_)).resolve_left hk.ne'
      linear_combination hw
    have hd := fderiv_bornLevel_ray_pos hr hq
    set u' := (centreDist q / ρ) • (u - (fderiv ℝ (bornLevel r) q u /
      fderiv ℝ (bornLevel r) q (q - bornCentre)) • (q - bornCentre)) with hu'
    set v' := (centreDist q / ρ) • (v - (fderiv ℝ (bornLevel r) q v /
      fderiv ℝ (bornLevel r) q (q - bornCentre)) • (q - bornCentre)) with hv'
    have hu0 : fderiv ℝ (bornLevel r) q u' = 0 := by
      rw [hu', map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hd.ne',
        sub_self, mul_zero]
    have hv0 : fderiv ℝ (bornLevel r) q v' = 0 := by
      rw [hv', map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hd.ne',
        sub_self, mul_zero]
    -- the second isotopy fixes the born sphere, so also its tangent planes
    have hy' := sphereProj_mem hρ.1 hL
    have hkey : ∀ w : Slice, (sphereProj ρ q).1.re * w.1.re + (sphereProj ρ q).1.im * w.1.im +
        ((sphereProj ρ q).2 - 1 / 2) * w.2 = 0 →
        fderiv ℝ (Θb 1) (lift q) (fderiv ℝ (Θa 1) (lift (sphereProj ρ q)) (lift w)) =
          fderiv ℝ (Θa 1) (lift (sphereProj ρ q)) (lift w) := fun w hw => by
      obtain ⟨hcy, hγ⟩ := hasDerivAt_sphereProj hρ.1 hy' hw
      have h0 : sphereProj ρ (sphereProj ρ q + (0 : ℝ) • w) = sphereProj ρ q := by
        rw [zero_smul, add_zero, sphereProj, hcy, div_self hρ.1.ne', one_smul, add_sub_cancel]
      have hl := lift.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
      have h1 := ((hΘa.contDiff 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hl (congrArg lift h0).symm
      have hb : HasFDerivAt (Θb 1) (fderiv ℝ (Θb 1) (lift q)) (lift q) :=
        ((hΘb.contDiff 1).differentiable (by simp) _).hasFDerivAt
      have h2 := hb.comp_hasDerivAt_of_eq (0 : ℝ) h1
        (by simp only [comp_apply, h0, (hblow q hq).1])
      refine (h2.congr_of_eventuallyEq ?_).unique h1 |>.trans rfl
      have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < centreDist (sphereProj ρ q + t • w) :=
        ((hcd.comp (by fun_prop : Continuous fun t : ℝ => sphereProj ρ q + t • w)).tendsto
          0).eventually (lt_mem_nhds (by simp [hcy, hρ.1]))
      filter_upwards [hpos] with t ht
      obtain ⟨q', hq', e'⟩ := exists_sphereProj_eq hr hρ.1 (sphereProj_mem hρ.1 ht)
      simp only [comp_apply, ← e', (hblow q' hq').1, hfix 1 _ (mem_image_of_mem _ hq')]
    refine ⟨q, hq, hΦ q hq, u', v', ?_, ?_, hu0, hv0, ?_⟩
    · rw [hchain, hkey u hu, (hblow q hq).2.2 u (htan u hu), ← hu']
    · rw [hchain, hkey v hv, (hblow q hq).2.2 v (htan v hv), ← hv']
    · rw [sliceDet_pos_iff hd hu0 hv0]
      have e : sliceDet (q - bornCentre) u' v' =
          (centreDist q / ρ) ^ 3 * sliceDet (sphereProj ρ q - bornCentre) u v := by
        rw [hu', hv', sphereProj, add_sub_cancel_left]
        generalize q - bornCentre = d, fderiv ℝ (bornLevel r) q u / _ = β,
          fderiv ℝ (bornLevel r) q v / _ = γ
        simp [sliceDet_apply]
        field_simp [hρ.1.ne', hL.ne']
        ring
      rw [e]
      have := hρ.1
      positivity

end Lasagna.BornSphere

end
