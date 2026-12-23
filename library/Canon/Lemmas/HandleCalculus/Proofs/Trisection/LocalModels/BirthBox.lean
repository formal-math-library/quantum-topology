/-
Small slopes and shrinking for the block of a birth of indices one and two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.ModelField
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.BirthBlock
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.CollarBox

/-!
# The block of a birth in a box

The model walls of a birth of indices one and two are regular for small slopes, uniformly in the
shift `ε`, and space shrinks onto a box in the coordinates of the birth keeping the linear walls
and fixing the change.

## Main definitions and results

* `HandleCalculus.Trisect.exists_isRegular_birthDefect`: regular walls for small slopes;
* `HandleCalculus.Trisect.birthShrink`: the shrinking.
-/

noncomputable section

open Set Filter Function Metric Canon Trisection.SphereTrisection HandleCalculus.SphereExample
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open _root_.HandleCalculus.BirthModel

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem flat_birthPoint (ε : ℝ) (x : E4) :
    BirthModel.flat (morseSign 1) (birthPoint ε x) = x 2 := by
  rw [birthPoint, ← flatCoord_apply_zero, Homeomorph.apply_symm_apply]
  simp

theorem birthPoint_apply_succ (ε : ℝ) (x : E4) (i : Fin 3) :
    birthPoint ε x i.succ = ![x 1, x 0, x 3 + ε] i := by
  rw [birthPoint, flatCoord_symm_apply_succ]
  fin_cases i <;> simp

/-- The coordinates of the birth as a diffeomorphism. -/
def birthCoords (ε : ℝ) : E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ BirthModel.Space 3 where
  toFun := birthPoint ε
  invFun := birthParam ε
  left_inv := birthParam_birthPoint ε
  right_inv := birthPoint_birthParam ε
  contMDiff_toFun := (contDiff_birthPoint.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  contMDiff_invFun := by
    refine (contDiff_piLp' 2 fun i => ?_).contMDiff
    have := contDiff_flat (morseSign (n := 3) 1)
    fin_cases i <;> simp [birthParam] <;> fun_prop

theorem transSq_birthPoint (ε : ℝ) (x : E4) :
    transSq (birthPoint ε x) = x 0 ^ 2 + x 1 ^ 2 + (x 3 + ε) ^ 2 := by
  simp only [transSq, Fin.sum_univ_three, birthPoint_apply_succ]
  simp
  ring

theorem birthDefect_eq_zero_of_norm_birthPoint {ε : ℝ} {x : E4}
    (h : 2048 ≤ ‖birthPoint ε x‖ ^ 2) :
    birthDefect ε x = 0 := by
  rw [birthDefect, height_zero_eq_flat _ h, flat_birthPoint, sub_self]

/-- The third coordinate shortened a thousand times. -/
def birthScale : E4 ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => !₂[x 0, x 1, x 2 / 1000, x 3]
      invFun := fun x => !₂[x 0, x 1, 1000 * x 2, x 3]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [add_div]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_div_assoc]
      left_inv := fun x => by ext i; fin_cases i <;> simp; ring
      right_inv := fun x => by ext i; fin_cases i <;> simp }

theorem norm_birthScale_sq (x : E4) :
    ‖birthScale x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + (x 2 / 1000) ^ 2 + x 3 ^ 2 := by
  simp [birthScale, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- The change lives where the shrinking is the identity. -/
theorem norm_birthScale_le {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) {x : E4}
    (hx : birthDefect ε x ≠ 0) : ‖birthScale x‖ ≤ 46 := by
  have h := not_le.1 fun h => hx (birthDefect_eq_zero_of_norm_birthPoint h)
  rw [norm_sq_eq, transSq_birthPoint] at h
  set u := birthPoint ε x 0
  have hf := flat_birthPoint ε x
  rw [BirthModel.flat] at hf
  have ht := abs_le.1 (abs_transForm_le (morseSign_sq (m := 3) 1) (birthPoint ε x))
  rw [transSq_birthPoint] at ht
  obtain ⟨hε0, hε1⟩ := hε
  set q := x 0 ^ 2 + x 1 ^ 2 + (x 3 + ε) ^ 2
  have hu : |u| ≤ 46 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    (by norm_num)
  have hw : |x 3 + ε| ≤ 46 := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg u]) (by norm_num)
  have h2 : |x 2| ≤ 707 * |u| + 2048 := by
    have h3 : |u ^ 3 / 3 + u| ≤ 707 * |u| := by
      rw [show u ^ 3 / 3 + u = u * (u ^ 2 / 3 + 1) by ring, abs_mul, mul_comm (707 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg u)
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_abs u, abs_nonneg u]
    rw [← hf]
    exact (abs_add_le _ _).trans (add_le_add h3 (abs_le.2 ⟨by linarith [sq_nonneg u],
      by linarith [sq_nonneg u]⟩))
  have h4 : (x 2 / 1000) ^ 2 ≤ u ^ 2 + 9 := by
    have h5 : |x 2 / 1000| ≤ 0.707 * |u| + 2.048 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000), div_le_iff₀ (by norm_num)]
      linarith
    have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
    rw [sq_abs] at h6
    nlinarith [sq_nonneg (|u| - 2.9), sq_abs u]
  have h7 : x 3 ^ 2 ≤ (x 3 + ε) ^ 2 + 47 := by
    nlinarith [abs_le.1 hw]
  have hn := norm_birthScale_sq x
  nlinarith [norm_nonneg (birthScale x)]

/-- Space shrunk onto the box. -/
def birthShrink (x : E4) : E4 := birthScale.symm (softShrink 92 ((92 : ℝ)⁻¹ • birthScale x))

theorem birthScale_birthShrink (x : E4) :
    birthScale (birthShrink x) = softShrink 92 ((92 : ℝ)⁻¹ • birthScale x) :=
  birthScale.apply_symm_apply _

/-- The shrinking multiplies each point by a positive number. -/
theorem exists_birthShrink_factor (x : E4) : ∃ s : ℝ, 0 < s ∧ birthShrink x = s • x :=
  ⟨softFactor 92 ((92 : ℝ)⁻¹ • birthScale x) * (92 : ℝ)⁻¹,
    mul_pos (softFactor_pos (by norm_num) _) (by norm_num),
    by rw [birthShrink, softShrink, smul_smul, map_smul, birthScale.symm_apply_apply]⟩

theorem injective_birthShrink : Injective birthShrink := fun _ _ h =>
  birthScale.injective (smul_right_injective E4 (inv_ne_zero (by norm_num : (92 : ℝ) ≠ 0))
    (softShrink_injective (by norm_num) (birthScale.symm.injective h)))

theorem isLocalDiffeomorph_birthShrink : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ birthShrink := fun x => by
  show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
    (birthScale.symm ∘ softShrink 92 ∘ ((92 : ℝ)⁻¹ • ·) ∘ birthScale) x
  exact (((birthScale.toDiffeomorph.isLocalDiffeomorph x).comp _ _
    ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := E4)
      (Units.mk0 (92 : ℝ)⁻¹ (by norm_num))).toDiffeomorph.isLocalDiffeomorph _)).comp _ _
    (isLocalDiffeomorph_softShrink (by norm_num) _)).comp _ _
    (birthScale.symm.toDiffeomorph.isLocalDiffeomorph _)

theorem birthShrink_eq {x : E4} (hx : ‖birthScale x‖ ≤ 46) : birthShrink x = x := by
  have h : ‖(92 : ℝ)⁻¹ • birthScale x‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), inv_mul_le_iff₀ (by norm_num)]
    linarith
  rw [birthShrink, softShrink, softFactor_eq 92 h, smul_smul, mul_inv_cancel₀ (by norm_num),
    one_smul, birthScale.symm_apply_apply]

/-- Where the change meets the shrunk space it is at a fixed point. -/
theorem birthShrink_eq_of_birthDefect {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) {x : E4}
    (hx : birthDefect ε x ≠ 0 ∨ birthDefect ε (birthShrink x) ≠ 0) : birthShrink x = x := by
  rcases hx with h | h
  · exact birthShrink_eq (norm_birthScale_le hε h)
  · exact injective_birthShrink (birthShrink_eq (norm_birthScale_le hε h))

theorem birthDefect_birthShrink {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) (x : E4) :
    birthDefect ε (birthShrink x) = birthDefect ε x := by
  by_cases h : birthDefect ε x ≠ 0 ∨ birthDefect ε (birthShrink x) ≠ 0
  · rw [birthShrink_eq_of_birthDefect hε h]
  · push Not at h
    rw [h.1, h.2]

/-- The shrunk space lies in the region of the chart. -/
theorem birthPoint_birthShrink_mem {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) (x : E4) :
    |birthPoint ε (birthShrink x) 0| ≤ 68 ∧
      transSq (birthPoint ε (birthShrink x)) ≤ 93 ^ 2 ∧
      birthPoint ε (birthShrink x) ∈ closedBall 0 128 := by
  set z := birthShrink x
  have hz : ‖birthScale z‖ < 92 :=
    birthScale_birthShrink x ▸ norm_softShrink_lt (by norm_num) _
  have hn := norm_birthScale_sq z
  have hlt : z 0 ^ 2 + z 1 ^ 2 + (z 2 / 1000) ^ 2 + z 3 ^ 2 < 92 ^ 2 := by
    nlinarith [norm_nonneg (birthScale z)]
  obtain ⟨hε0, hε1⟩ := hε
  have h3 : |z 3| ≤ 92 := abs_le_of_sq_le_sq
    (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2 / 1000)]) (by norm_num)
  have h2 : |z 2| ≤ 92000 := by
    have h : |z 2 / 1000| ≤ 92 := abs_le_of_sq_le_sq
      (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 3)]) (by norm_num)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000), div_le_iff₀ (by norm_num)] at h
    linarith
  have hq : transSq (birthPoint ε z) ≤ 93 ^ 2 := by
    rw [transSq_birthPoint]
    nlinarith [abs_le.1 h3, sq_nonneg (z 2 / 1000)]
  have hf := flat_birthPoint ε z
  rw [BirthModel.flat] at hf
  have ht := abs_le.1 (abs_transForm_le (morseSign_sq (m := 3) 1) (birthPoint ε z))
  set u := birthPoint ε z 0
  have hu : |u| ≤ 68 := by
    by_contra! hc
    rcases le_abs.1 hc.le with hc' | hc' <;>
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 68) hc' 3, abs_le.1 h2]
  refine ⟨hu, hq, mem_closedBall_zero_iff.2 ((pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num)
    two_ne_zero).1 ?_)⟩
  rw [norm_sq_eq]
  nlinarith [sq_abs u, abs_nonneg u]

/-- Each direction of the model gives one of the changed function, with the same last entry. -/
theorem exists_direction_eq (ε : ℝ) (x : E4) (w : BirthModel.Space 3) :
    ∃ v : E4, v 3 = w 3 ∧ v 2 + fderiv ℝ (birthDefect ε) x v =
      fderiv ℝ (BirthModel.height (morseSign 1) 0) (birthPoint ε x) w := by
  choose v hv3 hv using exists_direction ε x
  have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Fin.sum_univ_four]
    fin_cases j <;> simp
  refine ⟨∑ i, w i • v i, ?_, ?_⟩
  · simp [Fin.sum_univ_four, hv3]
  conv_rhs => rw [hw]
  simp [← hv, mul_add, Finset.sum_add_distrib]

/-- **Regular walls for small slopes**, uniformly for small `ε`. -/
theorem exists_isRegular_birthDefect :
    ∃ b₁ : ℝ, 0 < b₁ ∧ ∀ ε ∈ Icc (0 : ℝ) b₁, ∀ b ∈ Ioc (0 : ℝ) b₁,
      (modelWalls b (birthDefect ε)).IsRegular := by
  set s : Fin 3 → ℝ := morseSign 1
  have hs : ∀ i, s i ^ 2 = 1 := morseSign_sq 1
  set H := BirthModel.height s 0
  have hH : Continuous (fderiv ℝ H) := (contDiff_height s 0).continuous_fderiv (by simp)
  set V : BirthModel.Space 3 → BirthModel.Space 3 := axisField s
  have hV : Continuous V := (contDiff_axisField s).continuous
  set e₃ : BirthModel.Space 3 := EuclideanSpace.single 3 1
  set K : Set (BirthModel.Space 3) := {y | ‖y‖ ≤ 47 ∧ |H y| ≤ 1 / 3}
  have hK : IsCompact K := (isCompact_closedBall (0 : BirthModel.Space 3) 47).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le (contDiff_height s 0).continuous.abs continuous_const))
    fun y hy => mem_closedBall_zero_iff.2 hy.1
  have haxis : ∀ u : ℝ, u = 1 ∨ u = -1 → axisPoint 3 u ∉ K := by
    rintro u hu ⟨hn, hh⟩
    have hu2 : u ^ 2 = 1 := sq_eq_one_iff.2 hu
    have hnorm : ‖axisPoint 3 u‖ ^ 2 ≤ 1024 := by
      rw [norm_sq_eq]
      simp [transSq, hu2]
    have e : H (axisPoint 3 u) = u ^ 3 / 3 - u := by
      simp [H, height, coeff, cutoff_eq_one hnorm, transForm]
      ring
    rw [e] at hh
    rcases hu with rfl | rfl <;> norm_num at hh
  obtain ⟨m, hm, hmK⟩ := hK.exists_forall_le' (a := 0) (f := fun y => fderiv ℝ H y (V y))
    (hH.clm_apply hV).continuousOn fun y hy => fderiv_height_axisField_pos hs
      (fun e => haxis 1 (.inl rfl) (e ▸ hy)) (fun e => haxis (-1) (.inr rfl) (e ▸ hy))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hH.clm_apply continuous_const).continuousOn
    (f := fun y => fderiv ℝ H y e₃)
  set C' := |C| + 1
  have hC' : 0 < C' := by positivity
  refine ⟨min (1 / 200) (min (m / (2 * C')) (m / 200)),
    lt_min (by norm_num) (lt_min (by positivity) (by positivity)), fun ε hε b hb => ?_⟩
  obtain ⟨hε0, hε'⟩ := hε
  obtain ⟨hb0, hb'⟩ := hb
  rw [le_min_iff, le_min_iff] at hε' hb'
  obtain ⟨hεa, hεC, hεm⟩ := hε'
  obtain ⟨hba, hbC, hbm⟩ := hb'
  have hVn : ∀ y : BirthModel.Space 3, V y 3 = y 3 := fun y => by
    have := axisField_apply_succ s y 2
    simpa [V, s, morseSign] using this
  have hout : ∀ x, 47 < ‖birthPoint ε x‖ → fderiv ℝ (birthDefect ε) x = 0 := fun x hx => by
    have hev : birthDefect ε =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [((birthCoords ε).continuous.norm.tendsto x).eventually
        (eventually_gt_nhds hx)] with z hz
      exact birthDefect_eq_zero_of_norm_birthPoint
        (by nlinarith [show 47 < ‖birthPoint ε z‖ from hz])
    rw [hev.fderiv_eq]
    simp
  have hw : ∀ x, birthPoint ε x 3 = x 3 + ε := fun x => by simpa using birthPoint_apply_succ ε x 2
  have hHx : ∀ x, H (birthPoint ε x) = x 2 + birthDefect ε x := fun x => by
    simp only [birthDefect, H, s]; ring
  have hside : ∀ t : ℝ, |t| = b → ∀ x, x 2 + birthDefect ε x + t * x 3 = 0 →
      ∃ v, v 2 + fderiv ℝ (birthDefect ε) x v + t * v 3 ≠ 0 := fun t ht x hx => by
    rcases lt_or_ge 47 ‖birthPoint ε x‖ with hbig | hsm
    · exact ⟨EuclideanSpace.single 2 1, by simp [hout x hbig]⟩
    obtain ⟨v, hv3, hv⟩ := exists_direction_eq ε x (V (birthPoint ε x))
    refine ⟨v, ne_of_gt ?_⟩
    have hy3 : |birthPoint ε x 3| ≤ 47 :=
      ((Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le _ 3)).trans hsm
    have hx3 : |x 3| ≤ 48 := by
      rw [hw] at hy3
      rw [abs_le] at hy3 ⊢
      constructor <;> linarith
    have hK' : birthPoint ε x ∈ K := by
      refine ⟨hsm, ?_⟩
      rw [hHx, show x 2 + birthDefect ε x = -(t * x 3) by linarith, abs_neg, abs_mul, ht]
      nlinarith [abs_nonneg (x 3)]
    have h1 := hmK _ hK'
    rw [hv, hv3, hVn]
    have h2 : |t * birthPoint ε x 3| ≤ m / 2 := by
      rw [abs_mul, ht]
      nlinarith [abs_nonneg (birthPoint ε x 3)]
    linarith [(abs_le.1 h2).1]
  refine isRegular_modelWalls hb0 (contDiff_birthDefect_const ε)
    (fun x hx _ => hside b (abs_of_pos hb0) x hx) (fun x hx _ => ?_) fun x hx hx3 => ?_
  · obtain ⟨v, hv⟩ := hside (-b) (by rw [abs_neg, abs_of_pos hb0]) x (by linarith)
    exact ⟨v, fun e => hv (by linarith)⟩
  rcases lt_or_ge 47 ‖birthPoint ε x‖ with hbig | hsm
  · exact ⟨EuclideanSpace.single 2 1, by simp, by simp [hout x hbig]⟩
  set y := birthPoint ε x
  obtain ⟨v, hv3, hv⟩ := exists_direction_eq ε x (V y - ε • e₃)
  have hy3 : y 3 = ε := by rw [hw, hx3, zero_add]
  refine ⟨v, ?_, ne_of_gt ?_⟩
  · rw [hv3]
    simp [e₃, hVn, hy3]
  have hK' : y ∈ K := ⟨hsm, by rw [hHx, hx, abs_zero]; norm_num⟩
  have h1 := hmK _ hK'
  have h2 := abs_le.1 ((Real.norm_eq_abs _).symm.le.trans (hC y hK'))
  rw [hv, map_sub, map_smul, smul_eq_mul]
  have h5 : ε * C' ≤ m / 2 := by rw [le_div_iff₀ (by positivity)] at hεC; linarith
  nlinarith [le_abs_self C, neg_abs_le C, mul_le_mul_of_nonneg_left
    (show fderiv ℝ H y e₃ ≤ C' by linarith [le_abs_self C]) hε0]

end HandleCalculus.Trisect

end
