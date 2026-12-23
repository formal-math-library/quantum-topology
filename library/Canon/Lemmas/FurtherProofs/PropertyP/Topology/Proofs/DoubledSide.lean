/-
The double of a side outside which a map to the circle turns.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Proofs.Rates
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Sheets
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Context
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TurnRate

/-!
# The double of a side

Let `E` turn outside a side and let it be folded at an angle from `-1` that is not too small.  The
double contains two copies of the side, and outside them minus the square of its map to the circle
turns.  A copy of a piece in the side has two lifts, of opposite signs.

## Main results

* `FurtherProofs.PropertyP.TurnsOutside.double`
* `FurtherProofs.PropertyP.IsMappedCopy.double`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {E : N → ℂ} {r : ℝ}

/-- An angle is a positive multiple of its sine. -/
theorem exists_pos_mul_sin {u : ℝ} (hu : |u| < Real.pi) : ∃ c > 0, c * Real.sin u = u := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hu
  rcases lt_trichotomy u 0 with h | rfl | h
  · have h3 := Real.sin_neg_of_neg_of_neg_pi_lt h h1
    exact ⟨u / Real.sin u, div_pos_of_neg_of_neg h h3, div_mul_cancel₀ _ h3.ne⟩
  · exact ⟨1, one_pos, by simp⟩
  · have h3 := Real.sin_pos_of_pos_of_lt_pi h h2
    exact ⟨u / Real.sin u, div_pos h h3, div_mul_cancel₀ _ h3.ne'⟩

/-- Minus the square of the map of a double to the circle.  Its imaginary part has the sign of that
of `E`, times the height. -/
theorem IsFold.neg_angle_sq (H : IsFold 3 E r) (p : H.Double) :
    (-H.angle p ^ 2).re = (2 * arg (-E (H.proj p)) ^ 2 - r ^ 2) / r ^ 2 ∧
      ∃ c > 0, (-H.angle p ^ 2).im = c * (H.height p * (E (H.proj p)).im) := by
  have h1 := H.mem_Ioo.1.ne'
  have h2 := H.height_sq p
  obtain ⟨c, hc, hcu⟩ := exists_pos_mul_sin ((H.abs_arg_le p).trans_lt H.mem_Ioo.2)
  rw [sin_arg_neg (H.norm_eq_one _)] at hcu
  refine ⟨?_, 2 * c / r ^ 2, div_pos (mul_pos two_pos hc) (pow_pos H.mem_Ioo.1 2), ?_⟩
  · simp only [angle, neg_re, sq, mul_re]
    field_simp
    linear_combination -h2
  · simp only [angle, neg_im, sq, mul_im, ← hcu]
    field_simp
    ring

/-- Rates along a multiple of a vector. -/
theorem rates_of_eq_smul {X Y : N → EuclideanSpace ℝ (Fin 3)} {x : N} {c : ℝ} (hX : X x = c • Y x) :
    (∀ u : N → ℝ, rateAlong X u x = c * rateAlong Y u x) ∧
      ∀ F : N → ℂ, turnRate X F x = c * turnRate Y F x := by
  have h1 : ∀ u : N → ℝ, rateAlong X u x = c * rateAlong Y u x := fun u => by
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
    exact (congrArg D hX).trans (D.map_smul c (Y x))
  refine ⟨h1, fun F => ?_⟩
  rw [turnRate, turnRate, h1, h1]
  ring

/-- On the side the angle from `-1` is less than the angle of the fold by a factor. -/
theorem TurnsOutside.two_mul_arg_sq_lt (hT : TurnsOutside h E) (hr : Real.pi ≤ √2 * r) {x : N}
    (hx : 0 ≤ h x) : 2 * arg (-E x) ^ 2 < r ^ 2 := by
  have h1 : |arg (-E x)| < Real.pi / 2 :=
    abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simpa using hT.re_neg x hx))
  have h2 := pow_lt_pow_left₀ (h1.trans_le (div_le_div_of_nonneg_right hr two_pos.le))
    (abs_nonneg _) two_ne_zero
  rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt two_pos.le] at h2
  linarith

variable [IsManifold (𝓡 3) ∞ N]

/-- **The double of a side.** Outside the two copies of the side minus the square of the map of the
double to the circle turns. -/
theorem TurnsOutside.double [T2Space N] [CompactSpace N] (hT : TurnsOutside h E) (H : IsFold 3 E r)
    (hr : Real.pi ≤ √2 * r) :
    TurnsOutside (fun y => h (H.proj y)) fun y => -H.angle y ^ 2 := by
  have hr2 : 0 < r ^ 2 := pow_pos H.mem_Ioo.1 2
  have hne : ∀ p : H.Double, 0 ≤ h (H.proj p) → H.height p ≠ 0 := fun p hp h0 => by
    have h1 := H.height_sq p
    rw [h0] at h1
    nlinarith [hT.two_mul_arg_sq_lt hr hp]
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => h (H.proj y) :=
    hT.isCompactSide.contMDiff.comp H.regularZero.contMDiff_proj
  refine ⟨⟨hh, fun p hp hd => ?_, (isClosed_le continuous_const hh.continuous).isCompact⟩,
    (contDiff_id.pow 2).neg.contMDiff.comp H.contMDiff_angle, fun p => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) H.proj p
    refine hT.isCompactSide.regular _ hp (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := (LinearMap.injective_iff_surjective (f := P.toLinearMap)).1
      (H.regularZero.injective_mfderiv_proj (hne p hp.ge)) v
    have h1 := mfderiv_comp p (hT.isCompactSide.contMDiff.mdifferentiableAt (by simp))
      (H.regularZero.contMDiff_proj.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ p)
    exact (DFunLike.congr_fun h1 w).symm.trans (DFunLike.congr_fun hd w)
  · rw [norm_neg, norm_pow, H.norm_angle, one_pow]
  · rw [(H.neg_angle_sq p).1]
    exact div_neg_of_neg_of_pos (sub_neg.2 (hT.two_mul_arg_sq_lt hr hp)) hr2
  · obtain ⟨v, hv, hvh⟩ := hT.exists_turn _ hp
    obtain ⟨Z, hZ, hZp⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 3) (H.proj p) v
    obtain ⟨h1, h2⟩ := rates_of_eq_smul (X := Z) (Y := fun _ => v) (c := 1)
      (hZp.trans (one_smul ℝ v).symm)
    obtain ⟨c, hc, hcu⟩ := (H.neg_angle_sq p).2
    let Y : H.Double → EuclideanSpace ℝ (Fin 3) := H.field hZ
    obtain ⟨h3, h4⟩ := rates_of_eq_smul (X := fun _ => c • Y p) (Y := Y) (x := p) rfl
    refine ⟨c • Y p, ?_, fun h0 => ?_⟩
    · have h5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) H.angle p :=
        H.contMDiff_angle.mdifferentiableAt (by simp)
      have h6 : turnRate Y (fun y => -H.angle y ^ 2) p =
          2 * turnRate (fun _ => v) E (H.proj p) := by
        simp only [sq]
        rw [turnRate_neg, turnRate_mul h5 h5 (H.norm_angle p) (H.norm_angle p),
          H.turnRate_field hZ, h2]
        ring
      rw [h4, h6]
      positivity
    · rw [hcu, h3, H.rateAlong_field hZ (hT.isCompactSide.contMDiff.mdifferentiableAt (by simp)),
        h1, one_mul, hvh h0]

/-- **The copies of a piece in the double.** A copy of a piece has two lifts, of opposite signs, and
these are all points over it. -/
theorem IsMappedCopy.double {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {P : Piece M}
    {W : TopologicalSpace.Opens M} {j : W → N} {a : ℝ} (hP : IsMappedCopy P W j a h E)
    (hT : TurnsOutside h E) (H : IsFold 3 E r) (hr : Real.pi ≤ √2 * r) :
    ∃ (W' : TopologicalSpace.Opens M) (hW : W' ≤ W) (i i' : W' → H.Double),
      (∀ x, H.proj (i x) = j ⟨x, hW x.2⟩) ∧ (∀ x, H.proj (i' x) = j ⟨x, hW x.2⟩) ∧
      IsMappedCopy P W' i a (fun y => h (H.proj y)) (fun y => -H.angle y ^ 2) ∧
      IsMappedCopy P W' i' (-a) (fun y => h (H.proj y)) (fun y => -H.angle y ^ 2) ∧
      ∀ y, H.proj y ∈ j '' {x | (x : M) ∈ P.side} → y ∈ range i ∪ range i' := by
  have hj := hP.isLocalDiffeomorph.contMDiff.continuous
  -- the part of the neighbourhood over which there are two sheets
  let W' : TopologicalSpace.Opens M :=
    ⟨(↑) '' {x : W | Real.cos r < -(E (j x)).re}, W.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _
      (isOpen_lt continuous_const (continuous_re.comp (H.contMDiff.continuous.comp hj)).neg)⟩
  have hW : W' ≤ W := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  let ι : W' → N := j ∘ fun x => ⟨x, hW x.2⟩
  have hlt : ∀ x : N, |arg (-E x)| < r ↔ Real.cos r < -(E x).re := fun x => by
    rw [← cos_arg_neg (H.norm_eq_one x), ← Real.cos_abs (arg (-E x)),
      Real.strictAntiOn_cos.lt_iff_gt (Ioo_subset_Icc_self H.mem_Ioo)
        ⟨abs_nonneg _, abs_arg_le_pi _⟩]
  have hι : ∀ w, |arg (-E (ι w))| < r := by
    rintro ⟨_, x, hx, rfl⟩
    exact (hlt _).2 hx
  have hιs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι := fun w => IsLocalDiffeomorphAt.comp (𝓡 3) N
    (Manifold.isLocalDiffeomorph_codRestrict_opens (Manifold.isLocalDiffeomorph_subtype_val W') W
      (fun x => hW x.2) w) (hP.isLocalDiffeomorph _)
  have hιi : Injective ι := fun w w' hw => by
    have h1 : (⟨w, hW w.2⟩ : W) = ⟨w', hW w'.2⟩ := hP.injective hw
    exact Subtype.ext (congrArg (fun x : W => (x : M)) h1)
  have hside : ∀ x : W, (x : M) ∈ P.side → |arg (-E (j x))| < r := fun x hx => by
    refine abs_lt_of_sq_lt_sq ?_ H.mem_Ioo.1.le
    nlinarith [hT.two_mul_arg_sq_lt hr ((hP.nonneg_iff x).2 hx)]
  have hcopy : ∀ (k : W' → H.Double) (b : ℝ), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ k →
      (∀ w, H.proj (k w) = ι w) → b ^ 2 = 1 → (∀ w, 0 < b * H.height (k w)) →
      IsMappedCopy P W' k (b * a) (fun y => h (H.proj y)) fun y => -H.angle y ^ 2 :=
    fun k b hk hkι hb hkb => by
      refine ⟨fun x hx => ⟨⟨x, hP.side_subset hx⟩, (hlt _).1 (hside _ hx), rfl⟩,
        hk, fun w w' h => hιi ?_, by rw [mul_pow, hb, hP.sq_eq_one, one_mul],
        fun x => ?_, fun x hx => ?_⟩
      · rw [← hkι, ← hkι, h]
      · rw [hkι]
        exact hP.nonneg_iff _
      · obtain ⟨c, hc, hcu⟩ := (H.neg_angle_sq (k x)).2
        obtain ⟨h1, h2⟩ := hP.sign_iff ⟨x, hW x.2⟩ hx
        have h3 := mul_pos hc (hkb x)
        have h4 : b * a * (c * (H.height (k x) * (E (ι x)).im)) =
            c * (b * H.height (k x)) * (a * (E (ι x)).im) := by ring
        refine ⟨h1.trans ?_, h2.trans ?_⟩
        · rw [hcu, hkι, h4]
          exact (smul_neg_iff_of_pos_left h3).symm
        · rw [hcu, hkι, mul_eq_zero_iff_left hc.ne', mul_eq_zero_iff_left fun h0 => ?_]
          · rfl
          · simpa [h0] using hkb x
  have hup := H.height_lift_pos hι
  refine ⟨W', hW, H.lift hι, fun w => H.regularZero.reflection (H.lift hι w), fun _ => rfl,
    fun _ => rfl, ?_, ?_, fun y hy => ?_⟩
  · have h1 := hcopy (H.lift hι) 1 (H.isLocalDiffeomorph_lift hι hιs) (fun _ => rfl) (one_pow 2)
      fun w => (one_mul (H.height _)).symm ▸ hup w
    rwa [one_mul] at h1
  · have h1 := hcopy (fun w => H.regularZero.reflection (H.lift hι w)) (-1)
      (fun w => IsLocalDiffeomorphAt.comp (𝓡 3) H.Double (H.isLocalDiffeomorph_lift hι hιs w)
        (H.regularZero.reflection.isLocalDiffeomorph _)) (fun _ => rfl) (by norm_num) fun w => by
          rw [neg_one_mul]
          exact (neg_neg (H.height (H.lift hι w))).symm ▸ hup w
    rwa [neg_one_mul] at h1
  · obtain ⟨x, hx, hxy⟩ := hy
    have h1 : |arg (-E (H.proj y))| < r := hxy ▸ hside x hx
    let w : W' := ⟨x, x, (hlt _).1 (hside x hx), rfl⟩
    have h2 : H.height y ≠ 0 := fun h0 => by
      have h3 := H.height_sq y
      rw [h0, ← sq_abs (arg _)] at h3
      nlinarith [pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero]
    rcases h2.lt_or_gt with h3 | h3
    · refine Or.inr ⟨w, ?_⟩
      have h4 := H.lift_eq hι (p := H.regularZero.reflection y) (neg_pos.2 h3) (w := w) hxy
      exact (congrArg H.regularZero.reflection h4).trans (H.regularZero.reflection.left_inv y)
    · exact Or.inl ⟨w, H.lift_eq hι h3 hxy⟩

end FurtherProofs.PropertyP
