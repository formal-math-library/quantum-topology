/-
Coefficients on the closed disc in the coordinate that puts a puncture at infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BentCoefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedBy
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Turn

/-!
# Closed coefficients turned about

The coordinate `(a - z)⁻¹` puts the point `a` at infinity and infinity at zero.  Coefficients on the
closed disc that are near operators with one end at all ends of a problem are so in this coordinate,
too, for the problem turned about.

## Main result

* `KnotContact.exists_isClosedBy_turned`

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open LinkCoordinates (turnedPoint sub_inv_mem_upperHalf)
open ScaledHalfPlane (scale scale_cap scale_cap_le)

variable {T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)} {C : EndOperator} {ν : ℝ}

/-- The coefficients in the coordinate `(a - z)⁻¹`, for coefficients that are those of `C` at the
scale `ν` far out. -/
private def turnedBy (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) (C : EndOperator)
    (ν a : ℝ) : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec) :=
  (Function.update (fun s => T.1 (a - s⁻¹)) 0 (C.frame 0),
    Function.update (fun z => ((starRingEnd ℂ) z ^ 2)⁻¹ • T.2 (a - z⁻¹)) 0
      (ν⁻¹ • C.potential 0))

private theorem turnedBy_fst {a s : ℝ} (hs : s ≠ 0) :
    (turnedBy T C ν a).1 s = T.1 (a - s⁻¹) := by
  simp [turnedBy, hs]

private theorem turnedBy_snd {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    (turnedBy T C ν a).2 z = ((starRingEnd ℂ) z ^ 2)⁻¹ • T.2 (a - z⁻¹) := by
  simp [turnedBy, hz]

private theorem turnedBy_fst_zero {a : ℝ} : (turnedBy T C ν a).1 0 = C.frame 0 := by
  simp [turnedBy]

private theorem turnedBy_snd_zero {a : ℝ} :
    (turnedBy T C ν a).2 0 = ν⁻¹ • C.potential 0 := by
  simp [turnedBy]

/-- Far out in the old coordinate is near zero in the new one. -/
private theorem eventually_turned (hν : 0 < ν) (a : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 0, 1 - a * z ≠ 0 ∧ (z ≠ 0 → 1 ≤ ν * ‖a - z⁻¹‖) := by
  have h1 : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < ν * ‖1 - a * z‖ :=
    (continuous_norm.continuousAt.eventually_lt (by fun_prop) (by simpa))
  filter_upwards [h1] with z hz
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h, norm_zero, mul_zero] at hz
    exact hz.not_ge (norm_nonneg z)
  · have h2 : (a - z⁻¹ : ℂ) = -((1 - a * z) / z) := by field_simp; ring
    rw [h2, norm_neg, norm_div, mul_div_assoc', one_le_div (norm_pos_iff.2 h)]
    exact hz.le

/-- The boundary condition is smooth in the new coordinate. -/
private theorem contDiff_turnedBy (hT : ContDiff ℝ ∞ T.1) (hC : ContDiff ℝ ∞ C.frame) (hν : 0 < ν)
    (h : ∀ s : ℝ, 1 ≤ ν * |s| → T.1 s = C.frame (-1 / (ν * s))) (a : ℝ) :
    ContDiff ℝ ∞ (turnedBy T C ν a).1 := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  rcases eq_or_ne s 0 with rfl | hs
  · have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => C.frame (s / (ν * (1 - a * s)))) 0 := by
      refine hC.contDiffAt.comp _ (contDiffAt_id.div (by fun_prop) (by simpa using hν.ne'))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).eventually
      (eventually_turned hν a)] with s hs
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [turnedBy_fst_zero, zero_div]
    · have h2 : 1 - a * s ≠ 0 := by exact_mod_cast hs.1
      have h3 := hs.2 (Complex.ofReal_ne_zero.2 hs0)
      rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
      rw [turnedBy_fst hs0, h _ h3]
      congr 1
      have h4 : a - s⁻¹ = -((1 - a * s) / s) := by field_simp; ring
      rw [h4]
      field_simp
  · have h1 : ContDiffAt ℝ ∞ (fun s : ℝ => T.1 (a - s⁻¹)) s :=
      hT.contDiffAt.comp _ (contDiffAt_const.sub (contDiffAt_inv _ hs))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hs] with u hu using turnedBy_fst hu

/-- The coordinate `z / (1 + s * z)` keeps the half plane. -/
private theorem div_mem_upperHalf {z : ℂ} (hz : z ∈ upperHalf) (s : ℝ) :
    z / (1 + s * z) ∈ upperHalf := by
  rcases eq_or_ne z 0 with rfl | h0
  · simpa using hz
  · have h1 : z / (1 + s * z) = invert (-s - z⁻¹) := by
      rw [invert, show (-s - z⁻¹ : ℂ) = -((1 + s * z) / z) by field_simp; ring, neg_div_neg_eq,
        one_div_div]
    rw [h1]
    exact invert_mem_upperHalf (by simpa using sub_inv_mem_upperHalf (-s) hz)

private theorem real_smul_eq (c : ℝ) (A : Vec →L[ℝ] Vec) : c • A = (c : ℂ) • A :=
  (algebraMap_smul ℂ c A).symm

/-- The term of order zero is smooth in the new coordinate. -/
private theorem contDiffOn_turnedBy (hT : ContDiffOn ℝ ∞ T.2 upperHalf)
    (hC : ContDiffOn ℝ ∞ C.potential upperHalf) (hν : 0 < ν)
    (h : ∀ z ∈ upperHalf, 1 ≤ ν * ‖z‖ → T.2 z = ν • invertForm C.potential (ν * z)) (a : ℝ) :
    ContDiffOn ℝ ∞ (turnedBy T C ν a).2 upperHalf := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν.ne'
  intro z hz
  rcases eq_or_ne z 0 with rfl | hz0
  · have h1 : ContDiffWithinAt ℝ ∞ (fun z : ℂ => ν⁻¹ • ((starRingEnd ℂ) (1 - a * z) ^ 2)⁻¹ •
        C.potential ((ν⁻¹ : ℝ) * (z / (1 - a * z)))) upperHalf 0 := by
      have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => (1 - a * z : ℂ)) 0 := by fun_prop
      refine ContDiffWithinAt.const_smul _ (ContDiffWithinAt.smul (((Complex.conjCLE.contDiff
        |>.contDiffAt.comp _ h2).pow 2).inv (by simp)).contDiffWithinAt
          (ContDiffWithinAt.comp (t := upperHalf) _ ?_ ((contDiffAt_const.mul
            (contDiffAt_id.mul (h2.inv (by simp)))).contDiffWithinAt) fun z hz => ?_))
      · rw [show ((ν⁻¹ : ℝ) * (0 / (1 - a * 0)) : ℂ) = 0 by simp]
        exact hC 0 hz
      · have h3 := div_mem_upperHalf hz (-a)
        rw [Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] at h3
        show 0 ≤ ((ν⁻¹ : ℝ) * (z / (1 - a * z)) : ℂ).im
        rw [Complex.im_ofReal_mul]
        exact mul_nonneg (inv_pos.2 hν).le h3
    refine h1.congr_of_eventuallyEq ?_ (by simp [turnedBy_snd_zero])
    filter_upwards [nhdsWithin_le_nhds (eventually_turned hν a), self_mem_nhdsWithin] with z hz hz'
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [turnedBy_snd_zero]
    · have h3 : (ν * (a - z⁻¹) : ℂ) = -(ν * (1 - a * z) / z) := by field_simp; ring
      have h4 : invert (ν * (a - z⁻¹)) = (ν⁻¹ : ℝ) * (z / (1 - a * z)) := by
        rw [h3, invert, neg_div_neg_eq, one_div_div]
        push_cast
        field_simp
      have h5 : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 hz0
      have h6 : (starRingEnd ℂ) (1 - a * z) ≠ 0 := (map_ne_zero _).2 hz.1
      rw [turnedBy_snd hz0, h _ (sub_inv_mem_upperHalf a hz') (hz.2 hz0), invertForm, h4, h3]
      simp only [real_smul_eq, smul_smul, map_neg, map_div₀, map_mul, Complex.conj_ofReal]
      congr 1
      push_cast
      field_simp
  · have h1 : ContDiffOn ℝ ∞ (fun z : ℂ => T.2 (a + z)) upperHalf :=
      hT.comp (by fun_prop) fun z hz => by simpa [upperHalf] using hz
    refine (contDiffWithinAt_invertForm h1 hz hz0).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (eventually_ne_nhds hz0)] with u hu
      rw [turnedBy_snd hu, invertForm, invert, neg_div, one_div, sub_eq_add_neg]
    · rw [turnedBy_snd hz0, invertForm, invert, neg_div, one_div, sub_eq_add_neg]

/-- About a puncture the new coordinate is bent. -/
private theorem zoom_turnedBy {a y lam : ℝ} (hy : y ≠ 0) :
    (∀ s : ℝ, 1 + y * lam * s ≠ 0 → ((turnedBy T C ν a).zoom y (y ^ 2 * lam)).1 s =
      ((T.zoom (a - y⁻¹) lam).bent (y * lam)).1 s) ∧
    ∀ z : ℂ, 1 + (y * lam : ℝ) * z ≠ 0 → ((turnedBy T C ν a).zoom y (y ^ 2 * lam)).2 z =
      ((T.zoom (a - y⁻¹) lam).bent (y * lam)).2 z := by
  refine ⟨fun s hs => ?_, fun z hz => ?_⟩
  · have h1 : y + y ^ 2 * lam * s = y * (1 + y * lam * s) := by ring
    change (turnedBy T C ν a).1 (y + y ^ 2 * lam * s) =
      T.1 (a - y⁻¹ + lam * (s / (1 + y * lam * s)))
    rw [turnedBy_fst (h1 ▸ mul_ne_zero hy hs), h1]
    refine congrArg T.1 ?_
    field_simp
    ring
  · have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy
    have h1 : (y + (y ^ 2 * lam : ℝ) * z : ℂ) = y * (1 + (y * lam : ℝ) * z) := by
      push_cast
      ring
    change (y ^ 2 * lam) • (turnedBy T C ν a).2 (y + (y ^ 2 * lam : ℝ) * z) =
      ((starRingEnd ℂ) (1 + (y * lam : ℝ) * z) ^ 2)⁻¹ •
        lam • T.2 ((a - y⁻¹ : ℝ) + lam * (z / (1 + (y * lam : ℝ) * z)))
    rw [turnedBy_snd (h1 ▸ mul_ne_zero hy' hz), h1]
    have h2 : (a - (y * (1 + (y * lam : ℝ) * z))⁻¹ : ℂ) =
        (a - y⁻¹ : ℝ) + lam * (z / (1 + (y * lam : ℝ) * z)) := by
      push_cast at hz ⊢
      field_simp
      ring
    have h3 : (starRingEnd ℂ) (1 + (y * lam : ℝ) * z) ≠ 0 := (map_ne_zero _).2 hz
    rw [h2, map_mul, Complex.conj_ofReal]
    simp only [real_smul_eq, smul_smul]
    congr 1
    push_cast at h3 ⊢
    field_simp

/-- About infinity the new coordinate is bent, too. -/
private theorem zoom_turnedBy_zero {a : ℝ} (hν : ν ≠ 0) :
    (∀ s : ℝ, 1 + -a * ν * s ≠ 0 → ((turnedBy T C ν a).zoom 0 ν).1 s =
      (((turnedBy T C ν 0).zoom 0 ν).bent (-a * ν)).1 s) ∧
    ∀ z : ℂ, 1 + (-a * ν : ℝ) * z ≠ 0 → ((turnedBy T C ν a).zoom 0 ν).2 z =
      (((turnedBy T C ν 0).zoom 0 ν).bent (-a * ν)).2 z := by
  refine ⟨fun s hs => ?_, fun z hz => ?_⟩
  · change (turnedBy T C ν a).1 (0 + ν * s) =
      (turnedBy T C ν 0).1 (0 + ν * (s / (1 + -a * ν * s)))
    rcases eq_or_ne s 0 with rfl | h0
    · simp [turnedBy_fst_zero]
    rw [zero_add, zero_add, turnedBy_fst (mul_ne_zero hν h0),
      turnedBy_fst (mul_ne_zero hν (div_ne_zero h0 hs))]
    refine congrArg T.1 ?_
    field_simp
    ring
  · have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν
    change ν • (turnedBy T C ν a).2 ((0 : ℝ) + ν * z) =
      ((starRingEnd ℂ) (1 + (-a * ν : ℝ) * z) ^ 2)⁻¹ •
        ν • (turnedBy T C ν 0).2 ((0 : ℝ) + ν * (z / (1 + (-a * ν : ℝ) * z)))
    rw [Complex.ofReal_zero, zero_add, zero_add]
    rcases eq_or_ne z 0 with rfl | h0
    · simp [turnedBy_snd_zero]
    have h2 : ((0 : ℝ) - (ν * (z / (1 + (-a * ν : ℝ) * z)))⁻¹ : ℂ) = a - (ν * z)⁻¹ := by
      push_cast at hz ⊢
      field_simp
      ring
    have h3 : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 h0
    have h4 : (starRingEnd ℂ) (1 + (-a * ν : ℝ) * z) ≠ 0 := (map_ne_zero _).2 hz
    rw [turnedBy_snd (mul_ne_zero hν' h0), turnedBy_snd (mul_ne_zero hν' (div_ne_zero h0 hz)), h2]
    generalize 1 + (-a * ν : ℝ) * z = w at h4
    simp only [real_smul_eq, smul_smul, map_mul, map_div₀ _ z, Complex.conj_ofReal]
    congr 1
    field_simp

/-- Nearness off zero. -/
private theorem IsNearBy.congr_ne {d : ℂ → ℝ} {O : Set ℂ} {η : ℝ}
    {T T' S S' : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)} (h : IsNearBy d O η T T')
    (hO : 0 ∉ O) (h1 : ∀ s : ℝ, s ≠ 0 → S.1 s = T.1 s ∧ S'.1 s = T'.1 s)
    (h2 : ∀ z : ℂ, z ≠ 0 → S.2 z = T.2 z ∧ S'.2 z = T'.2 z) : IsNearBy d O η S S' := by
  have h0 {z : ℂ} (hz : z ∈ O) : z ≠ 0 := fun h => hO (h ▸ hz)
  have h0' {s : ℝ} (hs : (s : ℂ) ∈ O) : s ≠ 0 := Complex.ofReal_ne_zero.1 (h0 hs)
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
  · rw [(h1 s (h0' hs)).1, (h1 s (h0' hs)).2]
    exact h.frame s hs
  · have h3 := eventually_ne_nhds (h0' hs)
    rw [EventuallyEq.deriv_eq (h3.mono fun x hx => (h1 x hx).1),
      EventuallyEq.deriv_eq (h3.mono fun x hx => (h1 x hx).2)]
    exact h.deriv s hs
  · rw [(h2 z (h0 hz.1)).1, (h2 z (h0 hz.1)).2]
    exact h.potential z hz

/-- The coordinate at infinity of the coordinate about a point is the new coordinate. -/
private theorem turnedBy_eq_far {a lam : ℝ} (hl : lam ≠ 0) :
    (∀ s : ℝ, s ≠ 0 → (turnedBy T C ν a).1 s = ((T.zoom a lam).far lam).1 s) ∧
    ∀ z : ℂ, z ≠ 0 → (turnedBy T C ν a).2 z = ((T.zoom a lam).far lam).2 z := by
  have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
  refine ⟨fun s hs => ?_, fun z hz => ?_⟩
  · rw [turnedBy_fst hs]
    refine congrArg T.1 ?_
    field_simp
    ring
  · have h1 : (a + lam * invert (lam * z) : ℂ) = a - z⁻¹ := by
      rw [invert]
      field_simp
      ring
    change _ = lam • ((starRingEnd ℂ) (lam * z) ^ 2)⁻¹ • lam • T.2 (a + lam * invert (lam * z))
    have h2 : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 hz
    rw [turnedBy_snd hz, h1, map_mul, Complex.conj_ofReal]
    simp only [real_smul_eq, smul_smul]
    congr 1
    field_simp

/-- Near infinity the coefficients are those of `C` in the coordinate at infinity. -/
private theorem isNearBy_top {κ η : ℝ} (hν : 0 < ν) (hη : 0 ≤ η)
    (h1 : ∀ s : ℝ, 1 ≤ ν * |s| → T.1 s = C.frame (-1 / (ν * s)))
    (h2 : ∀ z ∈ upperHalf, 1 ≤ ν * ‖z‖ → T.2 z = ν • invertForm C.potential (ν * z))
    (hN : IsNearBy (‖·‖) {z | 1 ≤ κ * ‖z‖} η (Coefficients.far (C.frame, C.potential) ν) T) :
    IsNearBy (scale {-Complex.I}) {z | ν * ‖z‖ ≤ κ} (2 * η) (C.frame, C.potential)
      ((turnedBy T C ν 0).zoom 0 ν) := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν.ne'
  have e1 {s : ℝ} (hs : s ≠ 0) : ((turnedBy T C ν 0).zoom 0 ν).1 s = (T.far ν).1 s := by
    change (turnedBy T C ν 0).1 (0 + ν * s) = T.1 (-1 / (ν * s))
    rw [zero_add, turnedBy_fst (mul_ne_zero hν.ne' hs), zero_sub, neg_div, one_div]
  have e2 {z : ℂ} (hz : z ≠ 0) : ((turnedBy T C ν 0).zoom 0 ν).2 z = (T.far ν).2 z := by
    change ν • (turnedBy T C ν 0).2 ((0 : ℝ) + ν * z) = ν • invertForm T.2 (ν * z)
    rw [Complex.ofReal_zero, zero_add, turnedBy_snd (mul_ne_zero hν' hz), invertForm, invert,
      Complex.ofReal_zero, zero_sub, neg_div, one_div]
  have e3 {s : ℝ} (hs : s ≠ 0) :
      ((Coefficients.far (C.frame, C.potential) ν).far ν).1 s = C.frame s := by
    refine congrArg C.frame ?_
    have := hν.ne'
    field_simp
  have e4 {z : ℂ} (hz : z ≠ 0) :
      ((Coefficients.far (C.frame, C.potential) ν).far ν).2 z = C.potential z := by
    change ν • ((starRingEnd ℂ) (ν * z) ^ 2)⁻¹ • ν • ((starRingEnd ℂ) (ν * invert (ν * z)) ^ 2)⁻¹ •
      C.potential (invert (ν * invert (ν * z))) = _
    have h3 : ν * invert (ν * z) = invert z := by
      rw [invert, invert]
      field_simp
    have h4 : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 hz
    rw [h3, invert_invert hz, invert, map_mul, map_div₀, Complex.conj_ofReal]
    simp only [real_smul_eq, smul_smul, map_neg, map_one]
    refine (congrArg (· • _) ?_).trans (one_smul ℂ _)
    field_simp
  have h3 : IsNearBy (scale {-Complex.I}) {z | ‖z‖ < 1} (2 * η) (C.frame, C.potential)
      ((turnedBy T C ν 0).zoom 0 ν) := by
    refine (IsNearBy.refl (by positivity)).congr_ball (r := 1) (fun z hz => hz) (fun s hs => ?_)
      fun z hz hz1 => ?_
    · rcases eq_or_ne s 0 with rfl | h0
      · change (turnedBy T C ν 0).1 (0 + ν * 0) = _
        rw [zero_add, mul_zero, turnedBy_fst_zero]
      · rw [e1 h0]
        refine (h1 _ ?_).trans (e3 h0)
        have h4 := abs_pos.2 h0
        rw [abs_div, abs_neg, abs_one, abs_mul, abs_of_pos hν]
        field_simp
        exact hs.le
    · rcases eq_or_ne z 0 with rfl | h0
      · change ν • (turnedBy T C ν 0).2 ((0 : ℝ) + ν * 0) = _
        rw [Complex.ofReal_zero, zero_add, mul_zero, turnedBy_snd_zero, smul_inv_smul₀ hν.ne']
      · rw [e2 h0]
        refine (congrArg (fun A : Vec →L[ℝ] Vec => ν • ((starRingEnd ℂ) (ν * z) ^ 2)⁻¹ • A)
          (h2 _ (invert_mem_upperHalf ?_) ?_)).trans (e4 h0)
        · rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
          exact mul_nonneg hν.le hz
        · have h4 := norm_pos_iff.2 h0
          rw [norm_invert, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le]
          field_simp
          exact hz1.le
  have h4 : IsNearBy (‖·‖) {z | z ≠ 0 ∧ 1 ≤ κ * ‖invert (ν * z)‖} η (C.frame, C.potential)
      ((turnedBy T C ν 0).zoom 0 ν) :=
    (hN.far hν).congr_ne (fun h => h.1 rfl) (fun s hs => ⟨(e3 hs).symm, e1 hs⟩) fun z hz =>
      ⟨(e4 hz).symm, e2 hz⟩
  refine (h3.union (h4.mono (O' := {z | 1 ≤ ‖z‖ ∧ ν * ‖z‖ ≤ κ}) ?_ one_le_two hη le_rfl
    fun z hz => scale_cap_le hz.1)).mono (fun z hz => ?_) le_rfl (by positivity) (one_mul _).le
      fun z _ => (one_mul _).ge
  · rintro z ⟨hz, hz'⟩
    have h5 : 0 < ‖z‖ := one_pos.trans_le hz
    refine ⟨norm_pos_iff.1 h5, ?_⟩
    rw [norm_invert, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le, ← div_eq_mul_inv,
      one_le_div (by positivity)]
    exact hz'
  · exact (lt_or_ge ‖z‖ 1).imp id fun h => ⟨h, hz⟩

/-- The scales of the ends in the new coordinate. -/
private abbrev turnedScale {m : ℕ} (x lam : Fin (m + 1) → ℝ) (ν : ℝ) : Fin (m + 1) → ℝ :=
  Fin.snoc (fun i : Fin m => ((x 0 - x i.succ)⁻¹) ^ 2 * lam i.succ) ν

/-- Points away from the ends in the new coordinate are away from the ends in the old one. -/
private theorem away_of_turned {m : ℕ} {x lam : Fin (m + 1) → ℝ} {R : ℝ} (hR : 0 < R)
    (hx : ∀ i : Fin m, x 0 - x i.succ ≠ 0) (hl : ∀ i, 0 < lam i) (hν : 0 < ν)
    (h0 : 2 * R * ν * |x 0| ≤ 1) (h1 : ∀ i : Fin m, 2 * R * lam i.succ * |(x 0 - x i.succ)⁻¹| ≤ 1)
    {z : ℂ} (hz : ∀ i, 2 * R * turnedScale x lam ν i ≤ ‖z - turnedPoint x i‖)
    (hz' : 2 * R * (lam 0 * ‖z‖) ≤ 1) :
    z ≠ 0 ∧ (∀ i, R * lam i ≤ ‖x 0 - z⁻¹ - x i‖) ∧ R * (ν * ‖x 0 - z⁻¹‖) ≤ 1 := by
  have h2 : 2 * R * ν ≤ ‖z‖ := by simpa using hz (Fin.last m)
  have h3 : 0 < ‖z‖ := (by positivity : 0 < 2 * R * ν).trans_le h2
  have h4 : z ≠ 0 := norm_pos_iff.1 h3
  refine ⟨h4, fun i => ?_, ?_⟩
  · induction i using Fin.cases with
    | zero =>
      rw [sub_sub_cancel_left, norm_neg, norm_inv, ← one_div, le_div_iff₀ h3]
      linarith [mul_pos (mul_pos hR (hl 0)) h3]
    | succ i =>
      have h5 := hz i.castSucc
      rw [turnedScale, turnedPoint, Fin.snoc_castSucc, Fin.snoc_castSucc] at h5
      replace h1 := h1 i
      set y := (x 0 - x i.succ)⁻¹ with hy
      have hy0 : y ≠ 0 := inv_ne_zero (hx i)
      have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy0
      have hy1 : 0 < |y| := abs_pos.2 hy0
      have e : (x 0 - z⁻¹ - x i.succ : ℂ) = (z - y) / (y * z) := by
        have h6 : (x 0 - x i.succ : ℂ) = (y : ℂ)⁻¹ := by
          rw [hy]
          push_cast
          rw [inv_inv]
        rw [sub_right_comm, h6]
        field_simp
      rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ (by positivity)]
      have h6 := mul_pos hR (hl i.succ)
      rcases le_or_gt ‖z‖ (2 * |y|) with h7 | h7
      · have h8 := mul_le_mul_of_nonneg_left h7 (mul_pos h6 hy1).le
        nlinarith [sq_abs y]
      · have h8 := norm_sub_norm_le z y
        rw [Complex.norm_real, Real.norm_eq_abs] at h8
        have h9 := mul_le_mul_of_nonneg_right h1 h3.le
        linarith
  · have h5 := norm_sub_le (x 0 : ℂ) z⁻¹
    rw [Complex.norm_real, Real.norm_eq_abs, norm_inv] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (mul_pos hR hν).le
    have h7 : R * ν * ‖z‖⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h3]
      linarith
    linarith

private theorem norm_le_scale {z : ℂ} (hz : z ∈ upperHalf) : ‖z‖ ≤ scale {-Complex.I} z := by
  have h0 : 0 ≤ z.im := hz
  rw [scale_cap, Complex.norm_def, Complex.norm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
  nlinarith

/-- There is a positive lower bound of finitely many positive numbers. -/
private theorem exists_pos_le {m : ℕ} {f : Fin m → ℝ} {b : ℝ} (hf : ∀ i, 0 < f i) (hb : 0 < b) :
    ∃ r > 0, r ≤ b ∧ ∀ i, r ≤ f i := by
  obtain ⟨r, hr, h⟩ := Pi.exists_forall_pos_add_lt (x := 0) (y := f) hf
  exact ⟨min b r, lt_min hb hr, min_le_left _ _, fun i =>
    (min_le_right _ _).trans (by simpa using (h i).le)⟩

/-- Coefficients that are bent near zero are near the operator at the new scale. -/
private theorem isNearBy_of_bent {η η₀ η₁ ε c κ K μ μ' s : ℝ}
    {S : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)}
    (h : ∀ (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) (s L : ℝ),
      ContDiff ℝ ∞ T.1 → |s| * (L + 1) ≤ ε →
        IsNearBy (scale {-Complex.I}) {z | ‖z‖ ≤ L} η₀ (C.frame, C.potential) T →
          IsNearBy (scale {-Complex.I}) {z | ‖z‖ ≤ L / 2} η (C.frame, C.potential) (T.bent s))
    (hT : ContDiff ℝ ∞ T.1) (hμ : 0 < μ) (hκ : 0 < κ) (hs : |s| ≤ K * μ) (hε : K * (κ + μ) ≤ ε)
    (hK : K * (κ + μ) < 1) (hc : 0 < c) (hμ' : 2 * c * μ ≤ μ') (hη : 0 ≤ η) (hη₁ : 0 ≤ η₁)
    (hη₀ : η₁ ≤ η₀)
    (hN : IsNearBy (scale {-Complex.I}) {z | μ * ‖z‖ ≤ κ} η₁ (C.frame, C.potential) T)
    (h1 : ∀ u : ℝ, 1 + s * u ≠ 0 → S.1 u = (T.bent s).1 u)
    (h2 : ∀ z : ℂ, 1 + s * z ≠ 0 → S.2 z = (T.bent s).2 z) :
    IsNearBy (scale {-Complex.I}) {z | μ' * ‖z‖ ≤ c * κ} η (C.frame, C.potential) S := by
  have hL : |s| * (κ / μ + 1) ≤ K * (κ + μ) :=
    (mul_le_mul_of_nonneg_right hs (by positivity)).trans_eq (by field_simp)
  have h3 {z : ℂ} (hz : ‖z‖ < κ / μ + 1) : 1 + s * z ≠ 0 := fun h0 => by
    have h4 := congrArg norm (eq_neg_of_add_eq_zero_right h0)
    rw [norm_neg, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h4
    linarith [mul_le_mul_of_nonneg_left hz.le (abs_nonneg s)]
  refine ((h T s (κ / μ) hT (hL.trans hε) (hN.mono (fun z hz => (le_div_iff₀' hμ).1 hz) le_rfl hη₁
    ((one_mul _).trans_le hη₀) fun z _ => (one_mul _).ge)).congr_ball (r := κ / μ + 1)
      (fun z hz => ?_) (fun u hu => h1 u ?_) fun z _ hz => h2 z (h3 hz)).mono (fun z hz => ?_)
        le_rfl hη (one_mul _).le fun z _ => (one_mul _).ge
  · have h4 : 0 < κ / μ := div_pos hκ hμ
    have h5 : ‖z‖ ≤ κ / μ / 2 := hz
    linarith
  · exact_mod_cast h3 (z := u) (by simpa using hu)
  · show ‖z‖ ≤ κ / μ / 2
    have h4 : μ' * ‖z‖ ≤ c * κ := hz
    rw [div_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ hc
    linarith [mul_le_mul_of_nonneg_right hμ' (norm_nonneg z)]

variable {m a : ℕ} {x : Fin (m + 1) → ℝ} {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
  {B B' : ℂ → Vec →L[ℝ] Vec} {r r' : Vec} {ψ ψ' : Fin a → ℂ → Vec} {C' : EndOperator}
  {E : Fin (m + 1) → EndOperator} {v : Fin (m + 1) → Vec} {v' : Vec}

/-- **Closed coefficients turned about.** -/
theorem exists_isClosedBy_turned (hx : StrictMono x) (hE : ∀ i, (E i).IsCap (v i))
    (hC' : C'.IsCap v')
    (hF' : ∀ s : ℝ, (∀ i, s ≠ turnedPoint x i) → F' s = F (x 0 - s⁻¹))
    (hB' : ∀ z ∈ puncturedHalf (turnedPoint x),
      B' z = ((starRingEnd ℂ) z ^ 2)⁻¹ • B (x 0 - z⁻¹)) :
    ∃ c > 0, ∀ η > 0, ∃ η' > 0, ∃ κ₀ > 0, ∀ κ ∈ Ioc (0 : ℝ) κ₀, ∀ R ≥ 1, ∃ t > 0,
      ∀ (lam : Fin (m + 1) → ℝ) (ν : ℝ)
        (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
        (∀ i, lam i ∈ Ioo 0 t) → ν ∈ Ioo 0 t →
        (⟨m + 1, x, F, B, r, a, ψ⟩ : DiscProblem).IsClosedBy E C' lam ν R κ η' T →
        (∀ s : ℝ, |s| ≤ 1 → T.1 (x 0 + lam 0 * s) = (E 0).frame s) →
        (∀ z ∈ upperHalf, ‖z‖ ≤ 1 → lam 0 • T.2 (x 0 + lam 0 * z) = (E 0).potential z) →
        ∃ T' : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec),
          (⟨m + 1, turnedPoint x, F', B', r', a, ψ'⟩ : DiscProblem).IsClosedBy
            (Fin.snoc (fun i => E i.succ) C') (E 0)
            (Fin.snoc (fun i : Fin m => ((x 0 - x i.succ)⁻¹) ^ 2 * lam i.succ) ν) (lam 0) (2 * R)
            (c * κ) η T' ∧
          (∀ s : ℝ, s ≠ 0 → T'.1 s = T.1 (x 0 - s⁻¹)) ∧
          ∀ z ∈ upperHalf, z ≠ 0 → T'.2 z = ((starRingEnd ℂ) z ^ 2)⁻¹ • T.2 (x 0 - z⁻¹) := by
  have hx0 (i : Fin m) : x 0 - x i.succ ≠ 0 := (sub_neg.2 (hx (Fin.succ_pos i))).ne
  have hy0 (i : Fin m) : (x 0 - x i.succ)⁻¹ ≠ 0 := inv_ne_zero (hx0 i)
  obtain ⟨c, hc, hc1, hc2⟩ := exists_pos_le (f := fun i : Fin m => ((x 0 - x i.succ)⁻¹) ^ 2 / 2)
    (b := 1 / 2) (fun i => by have := hy0 i; positivity) (by norm_num)
  refine ⟨c, hc, fun η hη => ?_⟩
  choose η₁ hη₁ ε₁ hε₁ h₁ using fun i : Fin m => (hE i.succ).exists_isNearBy_bent hη
  obtain ⟨η₂, hη₂, ε₂, hε₂, h₂⟩ := hC'.exists_isNearBy_bent hη
  obtain ⟨η', hη', hη3, hη4⟩ := exists_pos_le hη₁ (lt_min hη (half_pos hη₂))
  obtain ⟨δ, hδ, hδ3, hδ4⟩ := exists_pos_le hε₁ (lt_min one_half_pos hε₂)
  have hη1 : η' ≤ η := hη3.trans (min_le_left _ _)
  have hη2 : 2 * η' ≤ η₂ := by linarith [hη3.trans (min_le_right _ _)]
  have hδ1 : δ < 1 := by linarith [hδ3.trans (min_le_left _ _)]
  have hδ2 : δ ≤ ε₂ := hδ3.trans (min_le_right _ _)
  obtain ⟨K, hK, hK0, hK1⟩ : ∃ K > 0, |x 0| ≤ K ∧ ∀ i : Fin m, |(x 0 - x i.succ)⁻¹| ≤ K := by
    have h1 : 0 ≤ ∑ i : Fin m, |(x 0 - x i.succ)⁻¹| := by positivity
    refine ⟨1 + |x 0| + ∑ i : Fin m, |(x 0 - x i.succ)⁻¹|, by positivity, by linarith, fun i => ?_⟩
    have h2 := Finset.single_le_sum (f := fun i : Fin m => |(x 0 - x i.succ)⁻¹|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [abs_nonneg (x 0)]
  refine ⟨η', hη', δ / (2 * K), by positivity, fun κ hκ R hR =>
    ⟨min (δ / (2 * K)) (1 / (2 * R * K)), by positivity, fun lam ν T hl hν h hF hB =>
      ⟨turnedBy T C' ν (x 0), ?_, fun s hs => turnedBy_fst hs, fun z _ hz => turnedBy_snd hz⟩⟩⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have ht {u y : ℝ} (hu : u ∈ Ioo 0 (min (δ / (2 * K)) (1 / (2 * R * K)))) (hy : |y| ≤ K) :
      K * (κ + u) ≤ δ ∧ 2 * R * u * |y| ≤ 1 := by
    have h1 := hκ.2
    have h2 := hu.2.le.trans (min_le_left _ _)
    have h3 := hu.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1 h2 h3
    have h4 := mul_le_mul_of_nonneg_left hy (mul_pos hR0 hu.1).le
    constructor <;> linarith
  have haway {z : ℂ} (hz : ∀ i, 2 * R * turnedScale x lam ν i ≤ ‖z - turnedPoint x i‖)
      (hz' : 2 * R * (lam 0 * ‖z‖) ≤ 1) :=
    away_of_turned hR0 hx0 (fun i => (hl i).1) hν.1 (ht hν hK0).2
      (fun i => (ht (hl i.succ) (hK1 i)).2) hz hz'
  have hne {z : ℂ} (hz : ∀ i, 2 * R * turnedScale x lam ν i ≤ ‖z - turnedPoint x i‖) (i) :
      z ≠ turnedPoint x i := fun h1 => by
    have h2 := hz i
    rw [h1, sub_self, norm_zero] at h2
    refine h2.not_gt (mul_pos (by positivity) ?_)
    induction i using Fin.lastCases with
    | last => simpa using hν.1
    | cast i =>
      have := (hl i.succ).1
      have := hy0 i
      rw [turnedScale, Fin.snoc_castSucc]
      positivity
  refine ⟨contDiff_turnedBy h.contDiff hC'.isFramed.1 hν.1 h.frame_far _,
    contDiffOn_turnedBy h.contDiffOn hC'.isFramed.2.2.1 hν.1 h.potential_far _,
    fun s hs hs' => ?_, fun z hz hz1 hz2 => ?_, fun i => ?_, fun s hs => ?_, fun z hz hz1 => ?_, ?_⟩
  · have h1 (i) : 2 * R * turnedScale x lam ν i ≤ ‖(s - turnedPoint x i : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact hs i
    obtain ⟨h2, h3, h4⟩ := haway h1 (by simpa using hs')
    rw [turnedBy_fst (Complex.ofReal_ne_zero.1 h2)]
    refine (h.frame_eq _ (fun i => ?_) ?_).trans (hF' s fun i => ?_).symm
    · have h5 := h3 i
      rwa [← Complex.ofReal_inv, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real]
        at h5
    · rwa [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real] at h4
    · exact Complex.ofReal_injective.ne_iff.1 (hne h1 i)
  · obtain ⟨h2, h3, h4⟩ := haway hz1 hz2
    rw [turnedBy_snd h2, h.potential_eq _ (sub_inv_mem_upperHalf (x 0) hz) h3 h4]
    exact (hB' z ⟨hz, hne hz1⟩).symm
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      have h1 := zoom_turnedBy_zero (T := T) (C := C') (a := x 0) hν.1.ne'
      have h2 := ht hν hK0
      refine isNearBy_of_bent (K := K) h₂ (Coefficients.contDiff_zoom (contDiff_turnedBy h.contDiff
        hC'.isFramed.1 hν.1 h.frame_far 0) 0 ν) hν.1 hκ.1 ?_ (h2.1.trans hδ2) (h2.1.trans_lt hδ1)
          hc ?_ hη.le (by positivity) hη2 (isNearBy_top hν.1 hη'.le h.frame_far h.potential_far
            h.near_far) h1.1 h1.2
      · rw [abs_mul, abs_neg, abs_of_pos hν.1]
        exact mul_le_mul_of_nonneg_right hK0 hν.1.le
      · exact mul_le_of_le_one_left hν.1.le (by linarith)
    | cast i =>
      simp only [Fin.snoc_castSucc]
      have h1 := zoom_turnedBy (T := T) (C := C') (ν := ν) (a := x 0) (lam := lam i.succ) (hy0 i)
      rw [inv_inv, sub_sub_cancel] at h1
      have h2 := ht (hl i.succ) (hK1 i)
      refine isNearBy_of_bent (K := K) (h₁ i) (Coefficients.contDiff_zoom h.contDiff _ _)
        (hl i.succ).1 hκ.1 ?_ (h2.1.trans (hδ4 i)) (h2.1.trans_lt hδ1) hc ?_ hη.le hη'.le (hη4 i)
          (h.near_end i.succ) h1.1 h1.2
      · rw [abs_mul, abs_of_pos (hl i.succ).1]
        exact mul_le_mul_of_nonneg_right (hK1 i) (hl i.succ).1.le
      · exact mul_le_mul_of_nonneg_right (by linarith [hc2 i]) (hl i.succ).1.le
  · have h1 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    refine ((turnedBy_eq_far (hl 0).1.ne').1 s h1).trans (hF _ ?_)
    have h2 : 1 ≤ lam 0 * |s| := hs
    rw [abs_div, abs_neg, abs_one, abs_mul, abs_of_pos (hl 0).1]
    exact div_le_one_of_le₀ h2 (by positivity)
  · have h1 : z ≠ 0 := by
      rintro rfl
      norm_num at hz1
    refine ((turnedBy_eq_far (hl 0).1.ne').2 z h1).trans (congrArg (fun A : Vec →L[ℝ] Vec =>
      lam 0 • ((starRingEnd ℂ) (lam 0 * z) ^ 2)⁻¹ • A) (hB _ (invert_mem_upperHalf ?_) ?_))
    · rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
      exact mul_nonneg (hl 0).1.le hz
    · rw [norm_invert, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hl 0).1.le]
      exact inv_le_one_of_one_le₀ hz1
  · have h1 := (((h.near_end 0).mono_inter (d' := (‖·‖)) inter_subset_left le_rfl hη'.le
      ((one_mul _).trans_le hη1) fun z hz => (norm_le_scale hz.2).trans_eq (one_mul _).symm).far
        (hl 0).1).congr_ne (S := Coefficients.far ((E 0).frame, (E 0).potential) (lam 0))
          (S' := turnedBy T C' ν (x 0)) (fun h => h.1 rfl)
            (fun s hs => ⟨rfl, (turnedBy_eq_far (hl 0).1.ne').1 s hs⟩) fun z hz =>
              ⟨rfl, (turnedBy_eq_far (hl 0).1.ne').2 z hz⟩
    refine h1.mono (fun z hz => ?_) le_rfl hη.le (one_mul _).le fun z _ => (one_mul _).ge
    have h2 : 1 ≤ c * κ * ‖z‖ := hz
    have h3 : z ≠ 0 := by
      rintro rfl
      norm_num at h2
    have h4 := norm_pos_iff.2 h3
    refine ⟨h3, ?_⟩
    show lam 0 * ‖invert (lam 0 * z)‖ ≤ κ
    rw [norm_invert, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hl 0).1.le, mul_inv,
      mul_inv_cancel_left₀ (hl 0).1.ne', inv_le_iff_one_le_mul₀ h4]
    nlinarith [mul_pos hκ.1 h4]

end KnotContact

end
