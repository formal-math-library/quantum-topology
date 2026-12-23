/-
Fields on open books with an explicit page that push the page to the binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.RadialField
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.TubeDrift
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.MovedBook
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.SlabDisc

/-!
# Leg fields

An open book with an explicit page has a field that pushes this page to the binding.  Off the tubes
it is the contact field of the imaginary part of the book function, and in the tubes it is radial,
up to a thin collar.

## Main results

* `FurtherProofs.ContactClass.exists_legField`: the field.
-/

open Set Function ContactClass Manifold3 GaugeAnalysis.ContactExistence FarFloer.Contact
open scoped Manifold ContDiff ComplexConjugate Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- A power that is steep near one. -/
theorem exists_steep_pow {δ : ℝ} (hδ : 0 < δ) (K : ℝ) : ∃ (N : ℕ) (ρ : ℝ), 1 / 2 ≤ ρ ∧ ρ < 1 ∧
    ∀ r : ℝ, 0 < r → 0 < δ * (N * r ^ (N - 1)) ∧ (ρ ≤ r → K < δ * (N * r ^ (N - 1))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (2 * K / δ))
  obtain ⟨h1, h2⟩ := max_lt_iff.1 hN
  have h0 : (0 : ℝ) < N := one_pos.trans h1
  have h3 : 1 / (2 * N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  refine ⟨N, 1 + -(1 / (2 * N)), by linarith, by linarith [show 0 < 1 / (2 * N : ℝ) by positivity],
    fun r hr => ⟨by positivity, fun hρ => ?_⟩⟩
  have h4 : 1 / 2 ≤ r ^ (N - 1) := by
    refine le_trans ?_ ((one_add_mul_le_pow (a := -(1 / (2 * N : ℝ))) (by linarith) (N - 1)).trans
      (pow_le_pow_left₀ (by linarith) hρ (N - 1)))
    have h5 : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
    have h6 : (N : ℝ) * (1 / (2 * N)) = 1 / 2 := by field_simp
    have := mul_le_mul_of_nonneg_right h5 (show 0 ≤ 1 / (2 * N : ℝ) by positivity)
    linarith
  rw [div_lt_iff₀ hδ] at h2
  have := mul_le_mul_of_nonneg_left h4 (mul_pos hδ h0).le
  nlinarith

/-- The differential of the radial map on the negative axis. -/
theorem exists_fderiv_radialMap_neg {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
    ∀ b : ℂ, fderiv ℝ radialMap (-(r : ℂ)) b = ⟨a * b.re, c * b.im⟩ := by
  have hr : -(r : ℂ) ≠ 0 := neg_ne_zero.2 (Complex.ofReal_ne_zero.2 h0.ne')
  have hn : ‖-(r : ℂ)‖ = r := by simp [h0.le]
  obtain ⟨a, -, ha, h2⟩ := exists_fderiv_radialMap_self hr
  have h3 := fderiv_radialMap_rotate (-(r : ℂ))
  rw [radialMap, hn] at h3
  refine ⟨a, radialWeight r / r, ha (by rwa [hn]), div_pos (radialWeight_pos h0) h0, fun b => ?_⟩
  rw [show b = (-b.re / r) • (-(r : ℂ)) + (-b.im / r) • (Complex.I * -(r : ℂ)) by
    apply Complex.ext <;> simp <;> field_simp, map_add, map_smul, map_smul, h2, h3]
  apply Complex.ext <;> simp <;> field_simp

/-- Along the radial field the radial map falls in proportion to its value. -/
theorem exists_fderiv_radialMap_eq_neg_mul : ∃ C : ℝ, ∀ w : ℂ, ‖w‖ < 1 → ∃ ν : ℝ, 0 < ν ∧ ν ≤ C ∧
    fderiv ℝ radialMap w (-w) = -(ν * radialMap w) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (contDiff_radialMap.continuous_fderiv (by simp)).continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C + 1, fun w hw => ?_⟩
  rcases eq_or_ne w 0 with rfl | h0
  · exact ⟨1, one_pos, by linarith, by simp [radialMap]⟩
  have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
  have hw' := radialWeight_pos hn
  obtain ⟨a, ha0, ha, h1⟩ := exists_fderiv_radialMap_self h0
  have h2 : a ≤ C := by
    have h3 := (fderiv ℝ radialMap w).le_of_opNorm_le (hC w (by simpa using hw.le)) w
    rw [h1, norm_smul, Real.norm_of_nonneg ha0] at h3
    exact le_of_mul_le_mul_right h3 hn
  have h3 : ‖w‖ ≤ radialWeight ‖w‖ := by
    have := Real.smoothTransition.nonneg (2 * ‖w‖ - 1)
    rw [radialWeight]
    nlinarith
  refine ⟨a * (‖w‖ / radialWeight ‖w‖), mul_pos (ha hw) (div_pos hn hw'), ?_, ?_⟩
  · have := mul_le_of_le_one_right ha0 ((div_le_one hw').2 h3)
    linarith
  · rw [map_neg, h1, radialMap]
    have h4 : (radialWeight ‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw'.ne'
    have h5 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn.ne'
    simp only [Complex.real_smul]
    push_cast
    field_simp

/-- Below one the weight is less than one. -/
theorem radialWeight_lt_one {r : ℝ} (h : r < 1) : radialWeight r < 1 := by
  have := Real.smoothTransition.lt_one_of_lt_one (show 2 * r - 1 < 1 by linarith)
  rw [radialWeight]
  nlinarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- The book function is small only near the core. -/
theorem exists_tube_eq_of_norm_lt (h : IsBookPage o π T H j B lam φ) {ρ : ℝ} (hρ : 0 < ρ) {x : M}
    (hx : ‖bookFunction π T x‖ < radialWeight ρ) : ∃ i p, ‖p.2‖ < ρ ∧ T i p = x := by
  by_cases hT : x ∈ T.closedTube
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hT
    refine ⟨i, p, ?_, rfl⟩
    by_contra! hp
    have h0 : 0 < ‖p.2‖ := hρ.trans_le hp
    rw [bookFunction_apply, radialMap, norm_smul, Real.norm_of_nonneg
      (div_nonneg (radialWeight_pos h0).le h0.le), div_mul_cancel₀ _ h0.ne'] at hx
    exact hx.not_ge (radialWeight_mono hp)
  · rw [bookFunction_of_notMem h.angle_tube hT, (h.isOpenBook.1 x fun hb => hT ?_).2.1] at hx
    · exact absurd (radialWeight_mono (le_max_left ρ 1))
        (hx.trans_eq' (radialWeight_of_one_le (le_max_right ρ 1)).symm).not_ge
    · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hb
      exact mem_iUnion.2 ⟨i, (s, 0), ⟨mem_univ _, by simp⟩, T.core i s⟩

/-- **The leg field.**  Along it the imaginary part of the book function keeps its zeros and the
absolute value falls on the page of angle `π`.  Near the binding it is radial, in the half tubes it
drifts little along the binding, and far from the binding, on this page, it is a multiple of the
Liouville field. -/
theorem exists_legField [T2Space M] [CompactSpace M] [Nonempty P]
    (h : IsBookPage o π T H j B lam φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (V : (x : M) → TangentSpace (𝓡 3) x) (μ : M → ℝ) (c K : ℝ) (N : ℕ),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, |μ x| ≤ K) ∧ 0 < c ∧
      (∀ x, (dC (bookFunction π T) x (V x)).im = μ x * (bookFunction π T x).im) ∧
      (∀ x, bookFunction π T x ≠ -1 → (bookFunction π T x).re < 0 →
        0 < (dC (bookFunction π T) x (V x)).re) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 / 4 →
        V (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), -p.2)) ∧
      (∀ i (t r : ℝ), 0 < r → r < 1 → ∃ a b : ℝ, V (T i (t, -(r : ℂ))) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(r : ℂ)) (a, (b : ℂ)) ∧ 0 < b ∧
          |a| < δ * (N * r ^ (N - 1)) * b) ∧
      ∀ x, bookFunction π T x = -1 →
        ∀ w : TangentSpace (𝓡 2) (pageCoord π H j φ (-Complex.I) x),
          Manifold.extDeriv (𝓡 2) lam (pageCoord π H j φ (-Complex.I) x)
            ![mfderiv (𝓡 3) (𝓡 2) (pageCoord π H j φ (-Complex.I)) x (V x), w] =
            c * lam (pageCoord π H j φ (-Complex.I) x) ![w] := by
  have hF := ContactClass.contMDiff_bookFunction (fun x hx => (h.isOpenBook.1 x hx).1) h.angle_tube
  obtain ⟨α, C, hα, hα', hpos, hrot, hW⟩ := h.exists_isSlabChart
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => -1 * bookFunction π T y :=
    ((ContinuousLinearMap.mul ℝ ℂ) (-1)).contMDiff.comp hF
  obtain ⟨m, f, hf⟩ := exists_isContactField hα (contMDiff_im hG)
  obtain ⟨W, hWs, hWT⟩ := exists_radialField T
  -- the collar
  obtain ⟨K₀, hK₀⟩ := exists_abs_le_of_apply_eq_zero (isContactForm_iff.1 hα).1 T hpos
  obtain ⟨N, ρ, hρ, hρ1, hN⟩ := exists_steep_pow hδ K₀
  have hw1 := radialWeight_lt_one hρ1
  have hw0 : 1 / 2 ≤ radialWeight ρ := (radialWeight_of_le le_rfl).ge.trans (radialWeight_mono hρ)
  let χ : M → ℝ := fun x => Real.smoothTransition ((1 + radialWeight ρ ^ 2 -
    2 * ((bookFunction π T x).re ^ 2 + (bookFunction π T x).im ^ 2)) / (1 - radialWeight ρ ^ 2))
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ := Real.smoothTransition.contDiff.contMDiff.comp
    ((contMDiff_const.sub (contMDiff_const.mul
      (((contMDiff_re hF).pow 2).add ((contMDiff_im hF).pow 2)))).div_const _)
  have hn : ∀ x, (bookFunction π T x).re ^ 2 + (bookFunction π T x).im ^ 2 =
      ‖bookFunction π T x‖ ^ 2 := fun x => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hw2 : 0 < 1 - radialWeight ρ ^ 2 := by nlinarith
  have hχ0 : ∀ x, 1 ≤ ‖bookFunction π T x‖ → χ x = 0 := fun x hx => by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hw2.le)
    rw [hn]
    nlinarith
  have hχ1 : ∀ x, ‖bookFunction π T x‖ ≤ radialWeight ρ → χ x = 1 := fun x hx => by
    refine Real.smoothTransition.one_of_one_le ((one_le_div hw2).2 ?_)
    rw [hn]
    nlinarith [norm_nonneg (bookFunction π T x)]
  -- the book function along the two fields
  have him : ∀ x (v : TangentSpace (𝓡 3) x), (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
      (fun y => (-1 * bookFunction π T y).im) x v) = -(dC (bookFunction π T) x v).im :=
    fun x v => by
      rw [← Complex.neg_im, ← neg_one_mul (dC _ x v), ← dC_const_mul hF, ← differential_im_apply hG,
        Manifold.differential_apply ((contMDiff_im hG).mdifferentiable (by simp) x)]
  have hfi : ∀ x, (dC (bookFunction π T) x (f x)).im = m x * (bookFunction π T x).im := fun x => by
    have h1 := hf.extDeriv_add x (f x)
    have h2 := him x (f x)
    rw [(Manifold.extDeriv (𝓡 3) α x).map_eq_zero_of_eq ![f x, f x] (i := 0) (j := 1) rfl (by simp),
      zero_add, hf.apply_eq, h2, neg_one_mul, Complex.neg_im] at h1
    linarith
  have hfr : ∀ x, bookFunction π T x ≠ -1 → (bookFunction π T x).re < 0 →
      0 < (dC (bookFunction π T) x (f x)).re := fun x h1 h2 => by
    have h3 := re_dC_bookFunction_neg h.isOpenBook hα hα' h.preservesOrientation h.angle_tube hpos
      hrot (u := -1) (by simp) hf (x := x) (by rwa [neg_one_mul, ne_eq, neg_eq_iff_eq_neg])
      fun h3 => by
        rw [neg_one_mul, neg_inj] at h3
        norm_num [h3] at h2
    rwa [dC_const_mul hF, neg_one_mul, Complex.neg_re, neg_lt_zero] at h3
  obtain ⟨K₁, hK₁⟩ := exists_fderiv_radialMap_eq_neg_mul
  have hWd : ∀ x, ‖bookFunction π T x‖ < 1 → ∃ ν : ℝ, 0 < ν ∧ ν ≤ K₁ ∧
      dC (bookFunction π T) x (W x) = -(ν * bookFunction π T x) := fun x hx => by
    obtain ⟨i, p, hp, rfl⟩ := exists_tube_eq_of_norm_lt h one_pos
      (hx.trans_eq (radialWeight_of_one_le le_rfl).symm)
    obtain ⟨ν, h1, h2, h3⟩ := hK₁ p.2 hp
    refine ⟨ν, h1, h2, ?_⟩
    rw [hWT i p hp.le, bookFunction_apply, ← h3]
    exact mfderiv_bookFunction_apply (fun x hx => (h.isOpenBook.1 x hx).1) h.angle_tube i p
      ((0 : ℝ), -p.2)
  choose! ν hν0 hνK hν using hWd
  have hlin : ∀ x (a b : ℝ) (v w : TangentSpace (𝓡 3) x), dC (bookFunction π T) x (a • v + b • w) =
      a * dC (bookFunction π T) x v + b * dC (bookFunction π T) x w := fun x a b v w => by
    unfold dC
    rw [map_add, map_smul, map_smul]
    exact congrArg₂ (· + ·) Complex.real_smul Complex.real_smul
  let V : (x : M) → TangentSpace (𝓡 3) x := fun x => (1 - χ x) • f x + χ x • W x
  have hV : ∀ x, dC (bookFunction π T) x (V x) = ((1 - χ x : ℝ) : ℂ) *
      dC (bookFunction π T) x (f x) - (χ x * ν x : ℝ) * bookFunction π T x := fun x => by
    rw [hlin]
    rcases lt_or_ge ‖bookFunction π T x‖ 1 with hx | hx
    · rw [hν x hx]
      push_cast
      ring
    · rw [hχ0 x hx]
      simp
  have hχ2 : ∀ x, 0 ≤ χ x := fun x => Real.smoothTransition.nonneg _
  have hχ3 : ∀ x, χ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have hconv : ∀ x {A B : ℝ}, 0 < A → 0 < B → 0 < (1 - χ x) * A + χ x * B := fun x A B hA hB => by
    rcases (hχ2 x).eq_or_lt with h1 | h1
    · simpa [← h1] using hA
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hχ3 x)) hA.le) (mul_pos h1 hB)
  obtain ⟨K₂, hK₂⟩ := (isCompact_range hf.contMDiff_multiplier.continuous).isBounded.exists_norm_le
  refine ⟨V, fun x => (1 - χ x) * m x - χ x * ν x, C⁻¹, K₂ + K₁, N,
    ((contMDiff_const.sub hχ).smul_section hf.contMDiff_field).add_section (hχ.smul_section hWs),
    fun x => ?_, inv_pos.2 hW.pos, fun x => ?_, fun x h1 h2 => ?_, fun i p hp => ?_,
    fun i t r h0 h1 => ?_, fun x hx w => ?_⟩
  · have h1 := abs_le.1 (hK₂ (m x) (mem_range_self x))
    obtain ⟨ν', h2, h3, -⟩ := hK₁ 0 (by simp)
    have h4 := hχ2 x
    have h5 := hχ3 x
    show |(1 - χ x) * m x - χ x * ν x| ≤ _
    rcases lt_or_ge ‖bookFunction π T x‖ 1 with hx | hx
    · have h6 := hν0 x hx
      have h7 := hνK x hx
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · rw [hχ0 x hx, zero_mul, sub_zero, sub_zero, one_mul]
      exact (hK₂ (m x) (mem_range_self x)).trans (by linarith)
  · rw [hV, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hfi]
    ring
  · rw [hV, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rcases lt_or_ge ‖bookFunction π T x‖ 1 with hx | hx
    · have h3 := hconv x (hfr x h1 h2) (mul_pos (hν0 x hx) (neg_pos.2 h2))
      linarith
    · rw [hχ0 x hx]
      simpa using hfr x h1 h2
  · have h1 : χ (T i p) = 1 := hχ1 _ (by
      rw [bookFunction_apply, radialMap_of_le (by linarith)]
      linarith)
    show (1 - χ (T i p)) • f (T i p) + χ (T i p) • W (T i p) = _
    rw [h1, sub_self, zero_smul, one_smul, zero_add, hWT i p (by linarith)]
  · set y := T i (t, -(r : ℂ)) with hy
    obtain ⟨⟨a, b⟩, hab⟩ := (T.mfderiv_self_bijective i (t, -(r : ℂ))).2 (f y)
    obtain ⟨a', c', ha', hc', hrad⟩ := exists_fderiv_radialMap_neg h0 h1
    have hFy : bookFunction π T y = ((-radialWeight r : ℝ) : ℂ) := by
      rw [hy, bookFunction_apply, radialMap, norm_neg, Complex.norm_of_nonneg h0.le,
        Complex.real_smul]
      have := Complex.ofReal_ne_zero.2 h0.ne'
      push_cast
      field_simp
    have hd : dC (bookFunction π T) y (f y) = ⟨a' * b.re, c' * b.im⟩ := by
      rw [← hrad, ← hab]
      exact mfderiv_bookFunction_apply (fun x hx => (h.isOpenBook.1 x hx).1) h.angle_tube i _ (a, b)
    have hb : b = (b.re : ℂ) := by
      have h2 := hfi y
      rw [hd, hFy, Complex.ofReal_im, mul_zero] at h2
      exact Complex.ext rfl ((mul_eq_zero.1 h2).resolve_left hc'.ne')
    have hb' : 0 < b.re := by
      have h2 := hfr y (fun h3 => ?_) ?_
      · rw [hd] at h2
        exact pos_of_mul_pos_right h2 ha'.le
      · rw [hFy] at h3
        have h4 : -radialWeight r = -1 := by exact_mod_cast h3
        linarith [radialWeight_lt_one h1]
      · rw [hFy]
        simpa using radialWeight_pos h0
    have hK := hK₀ i (t, -(r : ℂ)) (by simpa [abs_of_pos h0] using h1.le) a b.re (by
      rw [← hb, hab]
      refine (hf.apply_eq y).trans ?_
      rw [hFy]
      simp)
    rw [abs_of_pos hb'] at hK
    obtain ⟨g0, g1⟩ := hN r h0
    refine ⟨(1 - χ y) * a, (1 - χ y) * b.re + χ y * r, ?_, hconv y hb' h0, ?_⟩
    · show (1 - χ y) • f y + χ y • W y = _
      rw [hWT i _ (by simpa [abs_of_pos h0] using h1.le), ← hab]
      let D : ℝ × ℂ →L[ℝ] Space3 := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, -(r : ℂ))
      show (1 - χ y) • D (a, b) + χ y • D (0, - -(r : ℂ)) = D _
      rw [← map_smul, ← map_smul, ← map_add, hb]
      congr 1
      simp
    · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (hχ3 y))]
      rcases le_or_gt ρ r with h2 | h2
      · have h3 := hconv y (mul_pos (sub_pos.2 (g1 h2)) hb') (mul_pos g0 h0)
        have h4 := mul_le_mul_of_nonneg_left hK (sub_nonneg.2 (hχ3 y))
        linarith
      · rw [hχ1 y ?_]
        · simpa using mul_pos g0 h0
        · rw [hFy, Complex.norm_real, norm_neg, Real.norm_of_nonneg (radialWeight_pos h0).le]
          exact radialWeight_mono h2.le
  · have h1 : χ x = 0 := hχ0 x (by rw [hx]; norm_num)
    have h2 : V x = f x := by
      show (1 - χ x) • f x + χ x • W x = _
      rw [h1, sub_zero, zero_smul, one_smul, add_zero]
    obtain ⟨h3, -⟩ := h.mem_of_bookFunction_eq (x := x) (s := 0) (by simpa using hx) (by norm_num)
      ⟨by linarith [Real.pi_pos], by positivity⟩
    rw [h2]
    refine hW.extDeriv_contactField hα h.isLiouville.isSmoothForm hf h3 (fun v => ?_) w
    obtain ⟨-, hxL, h4⟩ := h.notMem_of_norm_eq_one (x := x) (by rw [hx]; simp)
    obtain ⟨r, hr⟩ := exists_dC_bookFunction_eq_add h.isOpenBook h.angle_tube hxL v
    have h5 := h.isOpenBook.1 x hxL
    rw [him, hr, mfderiv_seamAngle h5.1 h5.2.1 (neg_I_mul_mem_slitPlane_of_lt h5.2.1 h3.2), ← h4,
      hx]
    simp

end FurtherProofs.ContactClass
