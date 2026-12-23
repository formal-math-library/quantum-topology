import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.BallMotion
import Canon.Other.Proofs.Lemmas.Analysis.PlaneSmale

/-!
# Motions of the ball which fix a cap

A diffeomorphism of space which keeps the closed unit ball and is the identity on the cap of the
sphere above the height `a` is moved, fixing everything near a higher cap, to a map which is the
identity near the sphere.  Seen from the pole the map of the sphere is a compactly supported
diffeomorphism of the plane; an isotopy of it is shrunk into a disc and followed on the cones of
the round spheres, and what is left is straightened.

## Main definitions and results

* `HandleCalculus.Gamma4.IsBallMotionFixing A h`: a motion of the ball fixing `A` throughout;
* `HandleCalculus.Gamma4.exists_coneLift`: planar isotopies followed on the round spheres;
* `HandleCalculus.Gamma4.exists_ballMotionFixing_eventuallyEq_id`: the normal form.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace HandleCalculus.Gamma4

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The last member of a compactly supported isotopy from the identity all of whose members keep
the closed unit ball and fix the set `A` pointwise. -/
def IsBallMotionFixing (A : Set E3) (h : E3 → E3) : Prop :=
  ∃ Φ : ℝ → (E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3),
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × E3 => Φ p.1 p.2) ∧
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × E3 => (Φ p.1).symm p.2) ∧
    (∀ x, Φ 0 x = x) ∧ ⇑(Φ 1) = h ∧ (∃ K, IsCompact K ∧ ∀ t, ∀ x ∉ K, Φ t x = x) ∧
    (∀ t, Φ t '' closedBall 0 1 = closedBall 0 1) ∧ ∀ t, ∀ x ∈ A, Φ t x = x

/-- A motion fixing a set is a motion of the ball. -/
theorem IsBallMotionFixing.isBallMotion {A : Set E3} {h : E3 → E3}
    (hh : IsBallMotionFixing A h) : IsBallMotion h := by
  obtain ⟨Φ, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := hh
  exact ⟨Φ, h₁, h₂, h₃, h₄, h₅, h₆⟩

/-- Composites of motions fixing a set fix the set. -/
theorem IsBallMotionFixing.comp {A : Set E3} {g h : E3 → E3} (hg : IsBallMotionFixing A g)
    (hh : IsBallMotionFixing A h) : IsBallMotionFixing A (g ∘ h) := by
  obtain ⟨Φ, hΦ, hΦ', hΦ0, rfl, ⟨K, hK, hΦK⟩, hΦD, hΦA⟩ := hg
  obtain ⟨Ψ, hΨ, hΨ', hΨ0, rfl, ⟨L, hL, hΨL⟩, hΨD, hΨA⟩ := hh
  refine ⟨fun t => (Ψ t).trans (Φ t), hΦ.comp (contMDiff_fst.prodMk hΨ),
    hΨ'.comp (contMDiff_fst.prodMk hΦ'), fun x => ?_, rfl, ⟨K ∪ L, hK.union hL, fun t x hx => ?_⟩,
    fun t => ?_, fun t x hx => ?_⟩
  · change Φ 0 (Ψ 0 x) = x
    rw [hΨ0, hΦ0]
  · change Φ t (Ψ t x) = x
    rw [mem_union, not_or] at hx
    rw [hΨL t x hx.2, hΦK t x hx.1]
  · change (fun x => Φ t (Ψ t x)) '' closedBall 0 1 = _
    rw [← image_image (Φ t) (Ψ t), hΨD, hΦD]
  · change Φ t (Ψ t x) = x
    rw [hΨA t x hx, hΦA t x hx]

/-- The coordinate of the direction of a vector, seen from the pole. -/
def coneCoord (x : E3) : ℂ :=
  ((x 0 / (‖x‖ - x 2) : ℝ) : ℂ) + ((x 1 / (‖x‖ - x 2) : ℝ) : ℂ) * Complex.I

/-- The vector of length `r` in the direction of a given coordinate. -/
def coneLift (r : ℝ) (z : ℂ) : E3 :=
  (r / (Complex.normSq z + 1)) • WithLp.toLp 2 ![2 * z.re, 2 * z.im, Complex.normSq z - 1]

private theorem norm_sq_eq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

private theorem coneLift_apply (r : ℝ) (z : ℂ) :
    coneLift r z 0 = r / (Complex.normSq z + 1) * (2 * z.re) ∧
      coneLift r z 1 = r / (Complex.normSq z + 1) * (2 * z.im) ∧
      coneLift r z 2 = r / (Complex.normSq z + 1) * (Complex.normSq z - 1) := by
  simp [coneLift]

/-- The lift has the given length. -/
theorem norm_coneLift {r : ℝ} (hr : 0 ≤ r) (z : ℂ) : ‖coneLift r z‖ = r := by
  refine (pow_left_inj₀ (norm_nonneg _) hr two_ne_zero).1 ?_
  have hn : 0 < Complex.normSq z + 1 := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) one_pos
  rw [norm_sq_eq, (coneLift_apply r z).1, (coneLift_apply r z).2.1, (coneLift_apply r z).2.2]
  field_simp
  rw [Complex.normSq_apply]
  ring

/-- The real part of the coordinate. -/
theorem coneCoord_re (x : E3) : (coneCoord x).re = x 0 / (‖x‖ - x 2) := by
  simp only [coneCoord, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]

/-- The imaginary part of the coordinate. -/
theorem coneCoord_im (x : E3) : (coneCoord x).im = x 1 / (‖x‖ - x 2) := by
  simp only [coneCoord, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]

/-- The square of the modulus of the coordinate. -/
theorem normSq_coneCoord {x : E3} (hx : x 2 < ‖x‖) :
    Complex.normSq (coneCoord x) = (‖x‖ + x 2) / (‖x‖ - x 2) := by
  have hd : 0 < ‖x‖ - x 2 := sub_pos.2 hx
  rw [Complex.normSq_apply, coneCoord_re, coneCoord_im]
  field_simp
  linarith [norm_sq_eq x]

/-- The coordinate of a lift is the given one. -/
theorem coneCoord_coneLift {r : ℝ} (hr : 0 < r) (z : ℂ) : coneCoord (coneLift r z) = z := by
  have hn : 0 < Complex.normSq z + 1 := add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) one_pos
  obtain ⟨h0, h1, h2⟩ := coneLift_apply r z
  have hd : r - r / (Complex.normSq z + 1) * (Complex.normSq z - 1) =
      r / (Complex.normSq z + 1) * 2 := by
    field_simp
    ring
  refine Complex.ext ?_ ?_
  · rw [coneCoord_re, norm_coneLift hr.le, h0, h2, hd]
    field_simp
  · rw [coneCoord_im, norm_coneLift hr.le, h1, h2, hd]
    field_simp

/-- The difference of the length and the last coordinate is not negative. -/
theorem apply_two_le_norm (x : E3) : x 2 ≤ ‖x‖ := by
  nlinarith [norm_sq_eq x, norm_nonneg x, sq_nonneg (x 0), sq_nonneg (x 1)]

/-- Off the ray of the pole a vector is the lift of its coordinate. -/
theorem coneLift_coneCoord {x : E3} (hx : x 2 < ‖x‖) : coneLift ‖x‖ (coneCoord x) = x := by
  have hd : 0 < ‖x‖ - x 2 := sub_pos.2 hx
  have hre := coneCoord_re x
  have him := coneCoord_im x
  have hn := normSq_coneCoord hx
  have hx0 : ‖x‖ ≠ 0 := fun h => by
    have := norm_eq_zero.1 h
    simp [this] at hx
  have hs : Complex.normSq (coneCoord x) + 1 = 2 * ‖x‖ / (‖x‖ - x 2) := by
    rw [hn]
    field_simp
    ring
  obtain ⟨h0, h1, h2⟩ := coneLift_apply ‖x‖ (coneCoord x)
  ext i
  fin_cases i
  · show coneLift ‖x‖ (coneCoord x) 0 = x 0
    rw [h0, hs, hre]
    field_simp
  · show coneLift ‖x‖ (coneCoord x) 1 = x 1
    rw [h1, hs, him]
    field_simp
  · show coneLift ‖x‖ (coneCoord x) 2 = x 2
    rw [h2, hs, hn]
    field_simp
    ring

/-- A coordinate of large modulus belongs to a vector near the ray of the pole. -/
theorem le_apply_two_of_le_normSq {x : E3} (hx : x 2 < ‖x‖) {b : ℝ} (hb : b < 1)
    (h : (1 + b) / (1 - b) ≤ Complex.normSq (coneCoord x)) : b * ‖x‖ ≤ x 2 := by
  have hd : 0 < ‖x‖ - x 2 := sub_pos.2 hx
  have hn := normSq_coneCoord hx
  rw [hn, div_le_div_iff₀ (sub_pos.2 hb) hd] at h
  linarith

/-- A compactly supported diffeomorphism of the plane supported in a disc is joined to the
identity inside that disc. -/
theorem exists_isotopy_in_disc {f fi : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hfi : ContDiff ℝ ∞ fi)
    (hl : LeftInverse fi f) {R : ℝ} (hR : 0 < R) (hfR : ∀ z : ℂ, R ≤ ‖z‖ → f z = z) :
    ∃ H Hi : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => H p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => Hi p.1 p.2) ∧ (∀ t z, Hi t (H t z) = z) ∧
      (∀ t z, H t (Hi t z) = z) ∧ (∀ z, H 0 z = z) ∧ H 1 = f ∧
      ∀ t (z : ℂ), R ≤ ‖z‖ → H t z = z := by
  obtain ⟨G, Gi, hG, hGi, hGiG, hGGi, hG0, hG1, L, hL, hGL⟩ :=
    Canon.exists_isotopy_to_compactlySupported hf hfi hl (isCompact_closedBall (0 : ℂ) R)
      fun z hz => hfR z (by
        rw [mem_closedBall_zero_iff, not_le] at hz
        exact hz.le)
  obtain ⟨M₀, hM₀⟩ := hL.isBounded.subset_closedBall 0
  set M := max M₀ R + 1
  have hM : 0 < M := by linarith [le_max_right M₀ R]
  have hRM : R < M := by linarith [le_max_right M₀ R]
  set s₀ := R / M
  have hs₀ : 0 < s₀ := div_pos hR hM
  have hs₁ : s₀ ≤ 1 := (div_le_one hM).2 hRM.le
  let μ : ℝ → ℝ := fun t => Real.smoothTransition (2 * t)
  let ν : ℝ → ℝ := fun t => s₀ + (1 - s₀) * Real.smoothTransition (2 * t - 1)
  have hμ : ContDiff ℝ ∞ μ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hν : ContDiff ℝ ∞ ν := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hνpos : ∀ t, 0 < ν t := fun t => add_pos_of_pos_of_nonneg hs₀
    (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))
  have hνle : ∀ t, ν t ≤ 1 := fun t => by
    have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (2 * t - 1))
      (show 0 ≤ 1 - s₀ by linarith)
    show s₀ + _ ≤ 1
    linarith
  let tr : (ℝ → ℂ → ℂ) → ℝ → ℂ → ℂ := fun W t z =>
    (ν t : ℂ) * W (μ t) (((ν t)⁻¹ : ℝ) * z)
  have htr : ∀ W : ℝ → ℂ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℂ => W p.1 p.2) →
      ContDiff ℝ ∞ fun p : ℝ × ℂ => tr W p.1 p.2 := fun W hW =>
    (Complex.ofRealCLM.contDiff.comp (hν.comp contDiff_fst)).mul
      (hW.comp ((hμ.comp contDiff_fst).prodMk ((Complex.ofRealCLM.contDiff.comp
        ((hν.comp contDiff_fst).inv fun p => (hνpos p.1).ne')).mul contDiff_snd)))
  have hinv : ∀ (W W' : ℝ → ℂ → ℂ), (∀ t z, W' t (W t z) = z) →
      ∀ t z, tr W' t (tr W t z) = z := fun W W' h t z => by
    have h0 : (ν t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hνpos t).ne'
    simp only [tr, Complex.ofReal_inv]
    rw [← mul_assoc ((ν t : ℂ))⁻¹, inv_mul_cancel₀ h0, one_mul, h, ← mul_assoc,
      mul_inv_cancel₀ h0, one_mul]
  refine ⟨tr G, tr Gi, htr G hG, htr Gi hGi, hinv G Gi hGiG, hinv Gi G hGGi, fun z => ?_,
    funext fun z => ?_, fun t z hz => ?_⟩
  · simp only [tr, μ, mul_zero, Real.smoothTransition.zero, hG0, Complex.ofReal_inv]
    rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hνpos 0).ne'), one_mul]
  · have h1 : ν 1 = 1 := by
      show s₀ + (1 - s₀) * Real.smoothTransition (2 * 1 - 1) = 1
      rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 - 1 by norm_num)]
      ring
    have h2 : μ 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp [tr, h1, h2, hG1]
  · have hfix : G (μ t) (((ν t)⁻¹ : ℝ) * z) = ((ν t)⁻¹ : ℝ) * z := by
      have hnorm : ‖(((ν t)⁻¹ : ℝ) : ℂ) * z‖ = ‖z‖ / ν t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hνpos t)).le,
          inv_mul_eq_div]
      rcases le_or_gt t (1 / 2) with ht | ht
      · refine hGL _ _ fun hmem => ?_
        have h1 : ν t = s₀ := by
          simp [ν, Real.smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith)]
        have h2 := mem_closedBall_zero_iff.1 (hM₀ hmem)
        rw [hnorm, h1, div_le_iff₀ hs₀] at h2
        have : M₀ * s₀ < M * s₀ :=
          mul_lt_mul_of_pos_right (by linarith [le_max_left M₀ R]) hs₀
        rw [show M * s₀ = R from mul_div_cancel₀ R hM.ne'] at this
        linarith
      · rw [show μ t = 1 from Real.smoothTransition.one_of_one_le (by linarith), hG1]
        refine hfR _ (hnorm.symm ▸ (hz.trans ?_))
        exact (le_div_iff₀ (hνpos t)).2 (mul_le_of_le_one_right (norm_nonneg z) (hνle t))
    simp only [tr]
    rw [hfix, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hνpos t).ne'), one_mul]

/-- A lift lies off the ray of the pole. -/
theorem coneLift_apply_two_lt {r : ℝ} (hr : 0 < r) (z : ℂ) :
    coneLift r z 2 < ‖coneLift r z‖ := by
  have hn : 0 < Complex.normSq z + 1 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) one_pos
  rw [norm_coneLift hr.le, (coneLift_apply r z).2.2, div_mul_eq_mul_div, div_lt_iff₀ hn]
  nlinarith

/-- The lift is smooth. -/
theorem contDiff_coneLift : ContDiff ℝ ∞ fun q : ℝ × ℂ => coneLift q.1 q.2 := by
  have hq : ContDiff ℝ ∞ fun q : ℝ × ℂ => Complex.normSq q.2 := by
    simp only [Complex.normSq_apply]
    exact ((Complex.reCLM.contDiff.comp contDiff_snd).mul
      (Complex.reCLM.contDiff.comp contDiff_snd)).add
      ((Complex.imCLM.contDiff.comp contDiff_snd).mul (Complex.imCLM.contDiff.comp contDiff_snd))
  refine (contDiff_fst.div (hq.add contDiff_const) fun q =>
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg q.2) one_pos).ne').smul ?_
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)
  · exact contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_snd)
  · exact hq.sub contDiff_const

/-- The coordinate is smooth off the ray of the pole. -/
theorem contDiffAt_coneCoord {x : E3} (hx : x 2 < ‖x‖) : ContDiffAt ℝ ∞ coneCoord x := by
  have hx0 : x ≠ 0 := fun h => by simp [h] at hx
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun y : E3 => y i) x := fun i =>
    (contDiff_euclidean.1 (contDiff_id (n := ∞)) i).contDiffAt
  have hden := (contDiffAt_norm ℝ hx0).sub (hc 2)
  have hdiv : ∀ i, ContDiffAt ℝ ∞ (fun y : E3 => ((y i / (‖y‖ - y 2) : ℝ) : ℂ)) x := fun i =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp x ((hc i).div hden (sub_pos.2 hx).ne')
  exact (hdiv 0).add ((hdiv 1).mul contDiffAt_const)

/-- The height of the cap cut out by the disc of radius `R` in the coordinate. -/
def capHeight (R : ℝ) : ℝ := (R ^ 2 - 1) / (R ^ 2 + 1)

/-- The height is less than one. -/
theorem capHeight_lt_one (R : ℝ) : capHeight R < 1 :=
  (div_lt_one (by positivity)).2 (by linarith)

/-- Over the cap the coordinate has modulus at least the radius. -/
theorem le_norm_coneCoord {R : ℝ} (hR : 0 ≤ R) {x : E3} (hx : x 2 < ‖x‖)
    (h : capHeight R * ‖x‖ ≤ x 2) : R ≤ ‖coneCoord x‖ := by
  refine (pow_le_pow_iff_left₀ hR (norm_nonneg _) two_ne_zero).1 ?_
  rw [← Complex.normSq_eq_norm_sq, normSq_coneCoord hx, le_div_iff₀ (sub_pos.2 hx)]
  rw [capHeight, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  linarith

/-- Isotopies of the plane with support in a disc, depending on a parameter, are followed on the
round spheres near the unit one: this gives diffeomorphisms of space which keep the length and fix
the cone over the cap outside the disc. -/
theorem exists_coneLift {G Gi : ℝ → ℝ → ℂ → ℂ}
    (hG : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℂ => G q.1.1 q.1.2 q.2)
    (hGi : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℂ => Gi q.1.1 q.1.2 q.2)
    (hl : ∀ s p z, Gi s p (G s p z) = z) (hr : ∀ s p z, G s p (Gi s p z) = z)
    (h0 : ∀ p z, G 0 p z = z) {R : ℝ} (hR : 0 ≤ R) (hfar : ∀ s p z, R ≤ ‖z‖ → G s p z = z) :
    ∃ Ψ : ℝ → E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3, ContDiff ℝ ∞ (fun q : ℝ × E3 => Ψ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × E3 => (Ψ q.1).symm q.2) ∧ (∀ p x, ‖Ψ p x‖ = ‖x‖) ∧
      (∀ p x, 3 ≤ ‖x‖ → Ψ p x = x) ∧ (∀ p x, capHeight R * ‖x‖ ≤ x 2 → Ψ p x = x) ∧
      (∀ p, (∀ s z, G s p z = z) → ∀ x, Ψ p x = x) ∧
      ∀ p, ∀ x ∈ sphere (0 : E3) 1, x 2 < 1 → Ψ p x = coneLift 1 (G 1 p (coneCoord x)) := by
  have hfar' : ∀ s p z, R ≤ ‖z‖ → Gi s p z = z := fun s p z hz => by
    conv_lhs => rw [← hfar s p z hz]
    exact hl s p z
  have h0' : ∀ p z, Gi 0 p z = z := fun p z => by
    conv_lhs => rw [← h0 p z]
    exact hl 0 p z
  let ρ : ℝ → ℝ := fun r => Real.smoothTransition (4 * r - 1) * Real.smoothTransition (3 - r)
  have hρ : ContDiff ℝ ∞ ρ :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  let cone : (ℝ → ℝ → ℂ → ℂ) → ℝ → E3 → E3 := fun W p x =>
    if x 2 < ‖x‖ then coneLift ‖x‖ (W (ρ ‖x‖) p (coneCoord x)) else x
  have hcone_id : ∀ (W : ℝ → ℝ → ℂ → ℂ) p x,
      (x 2 < ‖x‖ → W (ρ ‖x‖) p (coneCoord x) = coneCoord x) → cone W p x = x := fun W p x h => by
    by_cases hx : x 2 < ‖x‖
    · simp only [cone, if_pos hx, h hx, coneLift_coneCoord hx]
    · exact if_neg hx
  have hnorm : ∀ W p x, ‖cone W p x‖ = ‖x‖ := fun W p x => by
    by_cases hx : x 2 < ‖x‖
    · simp only [cone, if_pos hx, norm_coneLift (norm_nonneg x)]
    · simp only [cone, if_neg hx]
  have hsm : ∀ (W : ℝ → ℝ → ℂ → ℂ), ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => W q.1.1 q.1.2 q.2) →
      (∀ p z, W 0 p z = z) → (∀ s p z, R ≤ ‖z‖ → W s p z = z) →
      ContDiff ℝ ∞ fun q : ℝ × E3 => cone W q.1 q.2 := fun W hW hW0 hWR => by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    rcases lt_or_ge (q.2 2) ‖q.2‖ with hq | hq
    · have hq0 : q.2 ≠ 0 := fun h => by simp [h] at hq
      have hn : ContDiffAt ℝ ∞ (fun u : ℝ × E3 => ‖u.2‖) q :=
        (contDiffAt_norm ℝ hq0).comp q contDiffAt_snd
      have hz : ContDiffAt ℝ ∞ (fun u : ℝ × E3 => W (ρ ‖u.2‖) u.1 (coneCoord u.2)) q :=
        hW.contDiffAt.comp q (((hρ.contDiffAt.comp q hn).prodMk contDiffAt_fst).prodMk
          ((contDiffAt_coneCoord hq).comp q contDiffAt_snd))
      refine (contDiff_coneLift.contDiffAt.comp q (hn.prodMk hz)).congr_of_eventuallyEq ?_
      have hev : IsOpen {u : ℝ × E3 | u.2 2 < ‖u.2‖} :=
        isOpen_lt ((contDiff_euclidean.1 (contDiff_id (n := ∞)) 2).continuous.comp continuous_snd)
          (continuous_norm.comp continuous_snd)
      filter_upwards [hev.mem_nhds hq] with u hu
      exact if_pos hu
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      rcases eq_or_ne q.2 0 with hq0 | hq0
      · filter_upwards [(continuous_snd.continuousAt (x := q)).preimage_mem_nhds (ball_mem_nhds q.2
          (show (0 : ℝ) < 1 / 4 by norm_num))] with u hu
        have hu' : dist u.2 q.2 < 1 / 4 := hu
        rw [hq0, dist_zero_right] at hu'
        refine hcone_id W _ _ fun _ => ?_
        rw [show ρ ‖u.2‖ = 0 by
          simp [ρ, Real.smoothTransition.zero_of_nonpos (show 4 * ‖u.2‖ - 1 ≤ 0 by linarith)], hW0]
      · have hev : IsOpen {u : ℝ × E3 | capHeight R * ‖u.2‖ < u.2 2} :=
          isOpen_lt (continuous_const.mul (continuous_norm.comp continuous_snd))
            ((contDiff_euclidean.1 (contDiff_id (n := ∞)) 2).continuous.comp continuous_snd)
        filter_upwards [hev.mem_nhds (lt_of_lt_of_le
          (mul_lt_of_lt_one_left (norm_pos_iff.2 hq0) (capHeight_lt_one R)) hq)] with u hu
        exact hcone_id W _ _ fun hx => hWR _ _ _ (le_norm_coneCoord hR hx (le_of_lt hu))
  have hinv : ∀ (W W' : ℝ → ℝ → ℂ → ℂ), (∀ s p z, W' s p (W s p z) = z) →
      ∀ p x, cone W' p (cone W p x) = x := fun W W' h p x => by
    by_cases hx : x 2 < ‖x‖
    · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h => by simp [h] at hx
      simp only [cone, if_pos hx]
      rw [if_pos (coneLift_apply_two_lt hx0 _), norm_coneLift hx0.le, coneCoord_coneLift hx0, h,
        coneLift_coneCoord hx]
    · simp only [cone, if_neg hx]
  have hs := hsm G hG h0 hfar
  have hs' := hsm Gi hGi h0' hfar'
  refine ⟨fun p => ⟨⟨cone G p, cone Gi p, hinv G Gi hl p, hinv Gi G hr p⟩,
      (hs.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
      (hs'.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, hs, hs', hnorm G,
    fun p x hx => hcone_id G p x fun _ => ?_,
    fun p x hx => hcone_id G p x fun hx' => hfar _ _ _ (le_norm_coneCoord hR hx' hx),
    fun p hp x => hcone_id G p x fun _ => hp _ _, fun p x hx hx2 => ?_⟩
  · rw [show ρ ‖x‖ = 0 by
      simp [ρ, Real.smoothTransition.zero_of_nonpos (show 3 - ‖x‖ ≤ 0 by linarith)], h0]
  · have hn := mem_sphere_zero_iff_norm.1 hx
    show cone G p x = _
    have hρ1 : ρ 1 = 1 := by
      show Real.smoothTransition (4 * 1 - 1) * Real.smoothTransition (3 - 1) = 1
      rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 4 * 1 - 1 by norm_num),
        Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 - 1 by norm_num), one_mul]
    simp only [cone, hn, if_pos hx2, hρ1]

/-- A diffeomorphism keeping the ball and fixing the cap above `a` is followed by a motion,
fixed on the cone over a higher cap, to a map fixing the sphere. -/
theorem exists_ballMotionFixing_fix_sphere (Q : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3)
    (hQ : Q '' closedBall 0 1 = closedBall 0 1) {a b : ℝ} (hab : a < b) (hb : b < 1) (hb0 : -1 < b)
    (hfix : ∀ x ∈ sphere (0 : E3) 1, a < x 2 → Q x = x) :
    ∃ h, IsBallMotionFixing {x | b * ‖x‖ ≤ x 2} h ∧ ∀ x ∈ sphere (0 : E3) 1, h (Q x) = x := by
  have hS := image_sphere_of_image_closedBall Q hQ
  have hS' : ∀ x ∈ sphere (0 : E3) 1, Q.symm x ∈ sphere (0 : E3) 1 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hS.ge hx
    rwa [Q.symm_apply_apply]
  have hfix' : ∀ x ∈ sphere (0 : E3) 1, a < x 2 → Q.symm x = x := fun x hx hxa => by
    conv_lhs => rw [← hfix x hx hxa]
    exact Q.symm_apply_apply x
  -- the map of the plane seen from the pole
  let pl : (E3 → E3) → ℂ → ℂ := fun W z => coneCoord (W (coneLift 1 z))
  have hmem : ∀ z, coneLift 1 z ∈ sphere (0 : E3) 1 := fun z =>
    mem_sphere_zero_iff_norm.2 (norm_coneLift zero_le_one z)
  -- a point of the sphere off the pole stays off it
  have hoff : ∀ (W : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3), (∀ x ∈ sphere (0 : E3) 1, W x ∈ sphere (0 : E3) 1) →
      (∀ x ∈ sphere (0 : E3) 1, a < x 2 → W x = x) →
      ∀ z, W (coneLift 1 z) 2 < ‖W (coneLift 1 z)‖ := fun W hW hWfix z => by
    refine lt_of_le_of_ne (apply_two_le_norm _) fun h => ?_
    rw [mem_sphere_zero_iff_norm.1 (hW _ (hmem z))] at h
    have hy : W (coneLift 1 z) = W (W (coneLift 1 z)) :=
      (hWfix _ (hW _ (hmem z)) (by rw [h]; linarith)).symm
    have := coneLift_apply_two_lt one_pos z
    rw [W.injective hy, h, mem_sphere_zero_iff_norm.1 (hW _ (hmem z))] at this
    exact lt_irrefl _ this
  have hQS : ∀ x ∈ sphere (0 : E3) 1, Q x ∈ sphere (0 : E3) 1 := fun x hx =>
    hS.le (mem_image_of_mem Q hx)
  have hplsm : ∀ (W : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3), (∀ z, W (coneLift 1 z) 2 < ‖W (coneLift 1 z)‖) →
      ContDiff ℝ ∞ (pl W) := fun W hW => contDiff_iff_contDiffAt.2 fun z =>
    ContDiffAt.comp z (g := coneCoord) (f := fun w => W (coneLift 1 w))
      (contDiffAt_coneCoord (hW z))
      (W.contMDiff.contDiff.comp
        (contDiff_coneLift.comp (contDiff_const.prodMk contDiff_id))).contDiffAt
  have hl : LeftInverse (pl Q.symm) (pl Q) := fun z => by
    show coneCoord (Q.symm (coneLift 1 (coneCoord (Q (coneLift 1 z))))) = z
    have h := coneLift_coneCoord (hoff Q hQS hfix z)
    rw [mem_sphere_zero_iff_norm.1 (hQS _ (hmem z))] at h
    rw [h, Q.symm_apply_apply, coneCoord_coneLift one_pos]
  set R := Real.sqrt ((1 + b) / (1 - b))
  have hq : 0 < (1 + b) / (1 - b) := div_pos (by linarith) (by linarith)
  have hfar : ∀ z : ℂ, R ≤ ‖z‖ → pl Q z = z := fun z hz => by
    have h2 : b ≤ coneLift 1 z 2 := by
      have := le_apply_two_of_le_normSq (coneLift_apply_two_lt one_pos z) hb (by
        rw [coneCoord_coneLift one_pos, Complex.normSq_eq_norm_sq, ← Real.sq_sqrt hq.le]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2)
      rwa [norm_coneLift zero_le_one, mul_one] at this
    show coneCoord (Q (coneLift 1 z)) = z
    rw [hfix _ (hmem z) (by linarith), coneCoord_coneLift one_pos]
  obtain ⟨H, Hi, hH, hHi, hHiH, hHHi, hH0, hH1, hHR⟩ :=
    exists_isotopy_in_disc (hplsm Q (hoff Q hQS hfix)) (hplsm Q.symm (hoff Q.symm hS' hfix')) hl
      (Real.sqrt_pos.2 hq) hfar
  -- following it on the cones
  obtain ⟨Φ, hΦ, hΦ', hn, hout, hcap, hid, hS1⟩ := exists_coneLift
    (G := fun s t z => H (s * t) z) (Gi := fun s t z => Hi (s * t) z)
    (hH.comp ((contDiff_fst.fst.mul contDiff_fst.snd).prodMk contDiff_snd))
    (hHi.comp ((contDiff_fst.fst.mul contDiff_fst.snd).prodMk contDiff_snd))
    (fun s t z => hHiH _ z) (fun s t z => hHHi _ z) (fun t z => by simp [hH0])
    (Real.sqrt_nonneg _) fun s t z hz => hHR _ z hz
  have hRb : capHeight R = b := by
    rw [capHeight, Real.sq_sqrt hq.le]
    field_simp [show 1 - b ≠ 0 by linarith]
    ring
  rw [hRb] at hcap
  have hΦ0 : ∀ x, Φ 0 x = x := hid 0 fun s z => by simp [hH0]
  have h1 : ∀ x ∈ sphere (0 : E3) 1, Φ 1 x = Q x := fun x hx => by
    have hn := mem_sphere_zero_iff_norm.1 hx
    by_cases hx2 : x 2 < 1
    · rw [hS1 1 x hx hx2, mul_one, hH1]
      show coneLift 1 (coneCoord (Q (coneLift 1 (coneCoord x)))) = Q x
      have hc := coneLift_coneCoord (hn.symm ▸ hx2 : x 2 < ‖x‖)
      rw [hn] at hc
      have hy := coneLift_coneCoord (hoff Q hQS hfix (coneCoord x))
      rw [hc, mem_sphere_zero_iff_norm.1 (hQS _ hx)] at hy
      rw [hc, hy]
    · rw [hcap 1 x (by rw [hn, mul_one]; linarith [not_lt.1 hx2]),
        hfix x hx (by linarith [not_lt.1 hx2])]
  have hsymm : ∀ t x, ‖(Φ t).symm x‖ = ‖x‖ := fun t x => by
    rw [← hn t ((Φ t).symm x), (Φ t).apply_symm_apply]
  have hcm : ∀ {g : ℝ × E3 → E3}, ContDiff ℝ ∞ g →
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ g := fun {g} hg => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hg.contMDiff
  refine ⟨(Φ 1).symm, ⟨fun t => (Φ t).symm, hcm hΦ', hcm hΦ, fun x => ?_, rfl,
    ⟨closedBall 0 3, isCompact_closedBall _ _, fun t x hx => ?_⟩, fun t => ?_, fun t x hx => ?_⟩,
    fun x hx => by rw [← h1 x hx, (Φ 1).symm_apply_apply]⟩
  · conv_lhs => rw [← hΦ0 x]
    exact (Φ 0).symm_apply_apply x
  · rw [mem_closedBall_zero_iff, not_le] at hx
    conv_lhs => rw [← hout t x hx.le]
    exact (Φ t).symm_apply_apply x
  · refine subset_antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
      ⟨Φ t x, ?_, (Φ t).symm_apply_apply x⟩
    · show (Φ t).symm x ∈ closedBall (0 : E3) 1
      rw [mem_closedBall_zero_iff, hsymm]
      exact mem_closedBall_zero_iff.1 hx
    · rw [mem_closedBall_zero_iff, hn]
      exact mem_closedBall_zero_iff.1 hx
  · conv_lhs => rw [← hcap t x hx]
    exact (Φ t).symm_apply_apply x

/-- A map keeping the ball, the identity near a compact set `A` inside the cone over a cap and
on a larger cap, is followed by a motion fixing `A` to the identity near the sphere and `A`. -/
theorem exists_ballMotionFixing_eventuallyEq_id (Q : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3)
    (hQ : Q '' closedBall 0 1 = closedBall 0 1) {a b : ℝ} (hab : a < b) (hb : b < 1) (hb0 : -1 < b)
    (hfix : ∀ x ∈ sphere (0 : E3) 1, a < x 2 → Q x = x)
    {A : Set E3} (hA : IsCompact A) (hAb : ∀ x ∈ A, b * ‖x‖ < x 2)
    (hQA : ∀ᶠ x in 𝓝ˢ A, Q x = x) :
    ∃ h, IsBallMotionFixing A h ∧ ∀ᶠ x in 𝓝ˢ (sphere (0 : E3) 1 ∪ A), h (Q x) = x := by
  obtain ⟨h₁, hh₁, hfix₁⟩ := exists_ballMotionFixing_fix_sphere Q hQ hab hb hb0 hfix
  obtain ⟨φ, rfl⟩ := hh₁.isBallMotion.exists_diffeomorph
  let k := Q.trans φ
  have hcone : IsOpen {x : E3 | b * ‖x‖ < x 2} :=
    isOpen_lt (continuous_const.mul continuous_norm)
      (contDiff_euclidean.1 (contDiff_id (n := ∞)) 2).continuous
  have hm₁ : IsBallMotionFixing A φ := by
    obtain ⟨Φ, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hh₁
    exact ⟨Φ, h₁, h₂, h₃, h₄, h₅, h₆, fun t x hx => h₇ t x (hAb x hx).le⟩
  obtain ⟨Φ₁, -, -, -, hΦ₁, -, hΦ₁D, hΦ₁A⟩ := hh₁
  have hkA : ∀ᶠ x in 𝓝ˢ A, k x = x := by
    filter_upwards [hQA, hcone.mem_nhdsSet.2 hAb] with x hx hxb
    show φ (Q x) = x
    rw [hx, ← hΦ₁]
    exact hΦ₁A 1 x (le_of_lt (show b * ‖x‖ < x 2 from hxb))
  have hkD : k '' closedBall 0 1 = closedBall 0 1 := by
    show (fun x => φ (Q x)) '' closedBall 0 1 = _
    rw [← image_image (g := φ) (f := Q), hQ, ← hΦ₁]
    exact hΦ₁D 1
  have hinj : ∀ y, Injective (fderiv ℝ k y) := fun y => by
    rw [← mfderiv_eq_fderiv]
    exact (k.mfderivToContinuousLinearEquiv (by simp) y).injective
  have hkid : ∀ x ∈ sphere (0 : E3) 1 ∪ A, k x = x := fun x hx =>
    hx.elim (hfix₁ x) fun h => hkA.self_of_nhdsSet x h
  obtain ⟨Φ, hΦ, hΦ', hΦ0, ⟨C, hC, -, hΦC⟩, hΦK, hev⟩ := exists_straighten_near
    k.contMDiff.contDiff ((isCompact_sphere (0 : E3) 1).union hA) hkid
    (fun x hx s hs => by
      rcases hx with hx | hx
      · exact injective_segment_of_fix_sphere k.contMDiff.contDiff hinj hfix₁
          (fun y hy => mem_closedBall_zero_iff.1
            (hkD.le (mem_image_of_mem k (mem_closedBall_zero_iff.2 hy.le)))) hx hs
      · have he : (k : E3 → E3) =ᶠ[𝓝 x] id := hkA.filter_mono (nhds_le_nhdsSet hx)
        rw [he.fderiv_eq,
          fderiv_id, ← add_smul, sub_add_cancel, one_smul]
        exact injective_id)
    isOpen_univ (subset_univ _)
  exact ⟨Φ 1 ∘ φ, IsBallMotionFixing.comp ⟨Φ, hΦ, hΦ', hΦ0, rfl, ⟨C, hC, hΦC⟩,
    image_closedBall_of_fix_sphere hΦ hΦ' hΦ0 fun t x hx => hΦK t x (.inl hx),
    fun t x hx => hΦK t x (.inr hx)⟩ hm₁, hev⟩

end HandleCalculus.Gamma4
