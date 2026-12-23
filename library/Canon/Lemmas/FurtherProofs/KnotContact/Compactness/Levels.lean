/-
The discs of the setting of a cobordism lie in one of its levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitAction
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackCurves

/-!
# The levels of a cobordism

In the setting of a cobordism the action of the cylinder over an upper chord is its length times a
number that is greater than all factors by which the diffeomorphism stretches covectors.  So for the
lower target this cylinder has a smaller action, and the cylinder over a lower chord has a greater
one for the upper target.  Hence a disc in the lower end has lower chords alone, one in the upper
end has upper chords alone, and one between them has an upper chord at infinity and lower chords at
its punctures.

## Main results

* `KnotContact.Compactness.IsEndDisc.level_ends`: the ends of a disc, whatever their signs.
* `KnotContact.Compactness.IsEndDisc.level`: discs with one positive end.
-/

open Set MeasureTheory Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact.Compactness

variable {R : ℝ} {T : Target} {V : ℂ → Phase}

section Cylinder

variable {x : Phase} {ℓ a : ℝ} {z : ℂ} (ψ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)

/-- The strip over a segment of the flow is homogeneous. -/
theorem flowStrip_mul (x : Phase) (ℓ : ℝ) (ha : 0 < a) (hz : z ≠ 0) :
    flowStrip x ℓ 1 0 (a * z) = scaleFibre (a ^ (ℓ / Real.pi)) (flowStrip x ℓ 1 0 z) := by
  have h1 : halfLog (a * z) = Real.log a + halfLog z := by
    rw [halfLog, halfLog, mul_left_comm, Complex.log_ofReal_mul ha (by simpa using hz), add_assoc]
  simp only [flowStrip, Complex.ofReal_zero, sub_zero, h1, flowLine, scaleFibre]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [one_mul, smul_smul]
    rw [Complex.add_re, Complex.ofReal_re, mul_add, Real.exp_add, Real.rpow_def_of_pos ha,
      mul_comm (Real.log a)]

/-- The velocity of the strip along half circles. -/
theorem fderiv_flowStrip_mul_I (hz : z ∈ upperHalf) (hz0 : z ≠ 0) :
    fderiv ℝ (flowStrip x ℓ a 0) z (z * Complex.I) = ((ℓ / Real.pi) • x.2, 0) := by
  have h3 : HasDerivAt (fun w : ℂ => halfLog (w - (0 : ℝ))) z⁻¹ z := by
    simpa using hasDerivAt_halfLog hz hz0
  have h4 := (hasFDerivAt_flowLine (x := x) (L := ℓ) (a := a) (halfLog (z - (0 : ℝ)))).comp z
    (h3.hasFDerivAt.restrictScalars ℝ)
  have h5 : (z * Complex.I) • z⁻¹ = Complex.I := by
    rw [smul_eq_mul]
    field_simp
  refine (congrArg (fun D : ℂ →L[ℝ] Phase => D (z * Complex.I)) h4.fderiv).trans
    ((congrArg (flowLineDeriv x ℓ a (halfLog (z - (0 : ℝ)))) h5).trans ?_)
  simp [flowLineDeriv]

/-- On the unit half circle the covectors of the strip are those of the segment. -/
theorem flowStrip_exp_mul_I_snd {t : ℝ} (ht : t ∈ Icc 0 Real.pi) :
    (flowStrip x ℓ 1 0 (Complex.exp (t * Complex.I))).2 = x.2 := by
  have h := flowStrip_exp (x := x) (L := ℓ) (a := 1) (b := 0) (w := t * Complex.I)
    (by simpa using ht.1) (by simpa using ht.2)
  rw [Complex.ofReal_zero, zero_add] at h
  rw [h]
  simp

/-- The action of a strip that is moved by a diffeomorphism of space. -/
theorem halfAction_cotangentLift (hx : ‖x.2‖ = 1)
    (hV : ∀ z ∈ upperHalf, z ≠ 0 → V z = cotangentLift ψ (flowStrip x ℓ 1 0 z)) (S : Target) :
    S.halfAction V 0 1 =
      ∫ t in (0 : ℝ)..Real.pi, S.weight (V (Complex.exp (t * Complex.I))) * (ℓ / Real.pi) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le Real.pi_pos.le] at ht
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
  set z := Complex.exp (t * Complex.I) with hzt
  have hz : z ∈ upperHalf := by simpa using halfCircle_mem zero_le_one ht 0
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have h1 : V =ᶠ[𝓝[upperHalf] z] cotangentLift ψ ∘ flowStrip x ℓ 1 0 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hz0)]
      with y hy hy0 using hV y hy hy0
  have h2 : DifferentiableAt ℝ (flowStrip x ℓ 1 0) z :=
    (contDiffAt_flowStrip hz (by simpa using hz0)).differentiableAt (by simp)
  have h3 := (contDiff_cotangentLift ψ).differentiable (by simp) (flowStrip x ℓ 1 0 z)
  rw [h1.fderivWithin_eq (hV z hz hz0), fderivWithin_eq_fderiv (s := upperHalf)
    (uniqueDiffWithinAt_upper hz) (h3.comp z h2), fderiv_comp z h3 h2,
    ContinuousLinearMap.comp_apply, fderiv_flowStrip_mul_I hz hz0, Target.form]
  congr 1
  rw [hV z hz hz0, inner_cotangentLift, flowStrip_exp_mul_I_snd ht, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hx, one_pow, mul_one]

end Cylinder

section Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) {κ : ℝ}

/-- The diffeomorphism of a cobordism stretches covectors by less than `ratio`. -/
theorem norm_cotangentLift_lt {x : Phase} (hx : x.2 ≠ 0) :
    ‖(cotangentLift C.map x).2‖ < C.ratio * ‖x.2‖ := by
  have hx' := norm_pos_iff.2 hx
  have h1 := C.lift_lt (scaleFibre ‖x.2‖⁻¹ x) (norm_smul_inv_norm (𝕜 := ℝ) hx).le
  rw [cotangentLift_scaleFibre, scaleFibre, norm_smul, norm_inv, norm_norm,
    inv_mul_lt_iff₀ hx', mul_comm] at h1
  exact h1

theorem norm_cylinderStart {L : Set Phase} (c : Chord L × Bool) : ‖(cylinderStart c).2‖ = 1 :=
  c.1.norm_start

/-- The cylinder over an upper chord has not the action of the chord for the lower target. -/
theorem halfAction_lower_ne (hκ : C.ratio < κ)
    {c : Chord (conormalCone K₁ ∪ fibreCone p₁) × Bool} (hc : 0 < (chordCylinders _).action c) :
    Target.halfAction ⟨J₀, fun x => ‖x.2‖⁻¹⟩ ((cobordismCylinders C κ).map (.inr c)) 0 1 ≠
      (cobordismCylinders C κ).action (.inr c) := by
  have h1 := halfAction_cotangentLift C.map.symm (norm_cylinderStart c)
    (V := (cobordismCylinders C κ).map (.inr c)) (ℓ := (chordCylinders _).action c)
    (fun z _ _ => congrArg (cotangentLift C.map.symm) (chordCylinders_map c z))
    ⟨J₀, fun x => ‖x.2‖⁻¹⟩
  have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi)
    (C := C.ratio * ((chordCylinders _).action c / Real.pi)) (f := fun t : ℝ =>
      ‖((cobordismCylinders C κ).map (.inr c) (Complex.exp (t * Complex.I))).2‖⁻¹ *
        ((chordCylinders _).action c / Real.pi)) fun t ht => ?_
  · rw [h1]
    refine ne_of_lt (((le_abs_self _).trans h3).trans_lt ?_)
    rw [sub_zero, abs_of_pos Real.pi_pos, mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
    exact mul_lt_mul_of_pos_right hκ hc
  · have ht' : t ∈ Icc 0 Real.pi := by
      rw [uIoc_of_le Real.pi_pos.le] at ht
      exact ⟨ht.1.le, ht.2⟩
    have h4 : (cobordismCylinders C κ).map (.inr c) (Complex.exp (t * Complex.I)) =
        cotangentLift C.map.symm (flowStrip (cylinderStart c) ((chordCylinders _).action c) 1 0
          (Complex.exp (t * Complex.I))) :=
      congrArg (cotangentLift C.map.symm) (chordCylinders_map c _)
    have h5 := flowStrip_exp_mul_I_snd (x := cylinderStart c) (ℓ := (chordCylinders _).action c) ht'
    have h6 : ((cobordismCylinders C κ).map (.inr c) (Complex.exp (t * Complex.I))).2 ≠ 0 := by
      rw [h4]
      exact cotangentLift_snd_ne_zero _ (by rw [h5]; exact unit_ne_zero (norm_cylinderStart c))
    have h7 := norm_cotangentLift_lt C h6
    rw [h4, cotangentLift_apply_symm, h5, norm_cylinderStart, ← h4] at h7
    have h8 := norm_pos_iff.2 h6
    have h9 : 0 ≤ (chordCylinders _).action c / Real.pi := by positivity
    rw [norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg h9]
    exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ h8).2 h7.le) h9

/-- The cylinder over a lower chord has not the action of the chord for the upper target. -/
theorem halfAction_upper_ne (hκ : C.ratio < κ)
    {c : Chord (conormalCone K₀ ∪ fibreCone p₀) × Bool} (hc : 0 < (chordCylinders _).action c) :
    Target.halfAction (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ)
      ((cobordismCylinders C κ).map (.inl c)) 0 1 ≠ (cobordismCylinders C κ).action (.inl c) := by
  have hℓ : 0 < (chordCylinders _).action c / Real.pi := div_pos hc Real.pi_pos
  have h1 := halfAction_cotangentLift (Diffeomorph.refl 𝓘(ℝ, Space) Space ∞) (norm_cylinderStart c)
    (V := (cobordismCylinders C κ).map (.inl c)) (ℓ := (chordCylinders _).action c)
    (fun z _ _ => (chordCylinders_map c z).trans (congrFun cotangentLift_id _).symm)
    (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ)
  have hr : 0 < C.ratio := (norm_nonneg _).trans_lt (C.lift_lt 0 (by simp))
  rw [h1]
  intro h2
  have h3 : ∀ t ∈ Icc 0 Real.pi, κ / C.ratio * ((chordCylinders _).action c / Real.pi) ≤
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ).weight
        ((cobordismCylinders C κ).map (.inl c) (Complex.exp (t * Complex.I))) *
          ((chordCylinders _).action c / Real.pi) := fun t ht => by
    refine mul_le_mul_of_nonneg_right ?_ hℓ.le
    have h4 : ((cobordismCylinders C κ).map (.inl c) (Complex.exp (t * Complex.I))).2 =
        (cylinderStart c).2 :=
      (congrArg Prod.snd (chordCylinders_map c _)).trans (flowStrip_exp_mul_I_snd ht)
    have h5 := C.lift_lt ((cobordismCylinders C κ).map (.inl c) (Complex.exp (t * Complex.I)))
      (by rw [h4, norm_cylinderStart])
    have h6 := norm_pos_iff.2 (cotangentLift_snd_ne_zero C.map
      (x := (cobordismCylinders C κ).map (.inl c) (Complex.exp (t * Complex.I)))
      (by rw [h4]; exact unit_ne_zero (norm_cylinderStart c)))
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ h6 h5.le) (hr.trans hκ).le
  have h4 : (cobordismCylinders C κ).action (.inl c) = (chordCylinders _).action c := rfl
  have h5 := intervalIntegral.integral_mono_on (μ := volume) Real.pi_pos.le
    intervalIntegrable_const
    (by_contra fun h => ?_) h3
  · rw [h2, h4, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_left_comm,
      mul_div_cancel₀ _ Real.pi_ne_zero] at h5
    have h6 := (one_lt_div hr).2 hκ
    nlinarith
  · rw [intervalIntegral.integral_undef h, h4] at h2
    exact hc.ne h2

theorem snd_eq_false_of_action_pos {L : Set Phase} {c : Chord L × Bool}
    (hc : 0 < (chordCylinders L).action c) : c.2 = false := by
  obtain ⟨c, _ | _⟩ := c
  · rfl
  · exact absurd hc (neg_neg_of_pos c.length_pos).not_gt

/-- The covectors of a cylinder with positive action grow with a positive power. -/
theorem exists_pos_map_mul (hκ : 0 < κ) {i} (hi : 0 < (cobordismCylinders C κ).action i) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
      (cobordismCylinders C κ).map i (a * z) =
        scaleFibre (a ^ μ) ((cobordismCylinders C κ).map i z) := by
  have key : ∀ {L : Set Phase} (c : Chord L × Bool) (a : ℝ), 0 < a → ∀ z : ℂ, z ≠ 0 →
      (chordCylinders L).map c (a * z) =
        scaleFibre (a ^ ((chordCylinders L).action c / Real.pi)) ((chordCylinders L).map c z) :=
    fun c a ha z hz => by rw [chordCylinders_map, chordCylinders_map, flowStrip_mul _ _ ha hz]
  obtain c | c := i
  · exact ⟨(chordCylinders _).action c / Real.pi, div_pos hi Real.pi_pos,
      fun a ha z _ hz0 => key c a ha z hz0⟩
  · refine ⟨(chordCylinders _).action c / Real.pi,
      div_pos (pos_of_mul_pos_right hi hκ.le) Real.pi_pos, fun a ha z _ hz0 => ?_⟩
    exact (congrArg (cotangentLift C.map.symm) (key c a ha z hz0)).trans
      (cotangentLift_scaleFibre _ _ _)

variable {C}

/-- **Levels of the ends of a disc** of the setting of a cobordism: in the lower end all chords are
lower ones, in the upper end they are upper ones, and between them the chord at infinity is an upper
one if its action is positive, and the chords at the punctures with positive actions are lower
ones. -/
theorem IsEndDisc.level_ends {ι : Type*} {f : Phase → ℝ} {κ' : ℝ}
    (h : IsSetting (cobordismTargets C f κ') (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ')) (hκ : C.ratio < κ') {A₀ A₁ : Set Phase}
    (hf : Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ') A₀ A₁)
    (hT : T ∈ cobordismTargets C f κ') {b : ι → ℝ} {c} {e : ι → _} {w : ℂ → Phase}
    (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ') b c e w) :
    (T.IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ →
      (0 < (cobordismCylinders C κ').action c → ∃ a, c = .inl (a, false)) ∧
      ∀ i, 0 < (cobordismCylinders C κ').action (e i) → ∃ a, e i = .inl (a, false)) ∧
    (T.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ') →
      (0 < (cobordismCylinders C κ').action c → ∃ a, c = .inr (a, false)) ∧
      ∀ i, 0 < (cobordismCylinders C κ').action (e i) → ∃ a, e i = .inr (a, false)) ∧
    ∀ s : ℝ, 0 < s → T.IsSame (Target.scale ⟨C.acs, f⟩ s) →
      (0 < (cobordismCylinders C κ').action c → ∃ a, c = .inr (a, false)) ∧
      ∀ i, 0 < (cobordismCylinders C κ').action (e i) → ∃ a, e i = .inl (a, false) := by
  obtain ⟨-, Z, e', hZ, he', hE⟩ := hw
  have hκ0 : 0 < κ' := ((norm_nonneg _).trans_lt (C.lift_lt 0 (by simp))).trans hκ
  set T₀ : Target := ⟨J₀, fun x => ‖x.2‖⁻¹⟩ with hT₀
  set T₁ : Target := Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ' with hT₁
  have hS₀ : ContDiffOn ℝ ∞ T₀.weight punctured :=
    h.isFamily.contDiffOn_weight T₀ (.inl (.refl _))
  have hS₁ : ContDiffOn ℝ ∞ T₁.weight punctured :=
    h.isFamily.contDiffOn_weight T₁ (.inr (.inl (.refl _)))
  have hinv : ∀ c : ℝ, 0 < c → ∀ p : Space, c * ‖c • p‖⁻¹ = ‖p‖⁻¹ := fun c hc p => by
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_inv, mul_inv_cancel_left₀ hc.ne']
  have hc₀ : ∀ c > 0, ∀ y ∈ punctured, c * T₀.weight (scaleFibre c y) = T₀.weight y :=
    fun c hc y _ => hinv c hc y.2
  have hc₁ : ∀ c > 0, ∀ y ∈ punctured, c * T₁.weight (scaleFibre c y) = T₁.weight y := by
    intro c hc y _
    change c * (κ' * ‖(cotangentLift C.map (scaleFibre c y)).2‖⁻¹) = κ' * _
    rw [cotangentLift_scaleFibre, mul_left_comm]
    exact congrArg _ (hinv c hc _)
  have hlow : ∀ i, 0 < (cobordismCylinders C κ').action i →
      T₀.halfAction ((cobordismCylinders C κ').map i) 0 1 = (cobordismCylinders C κ').action i →
        ∃ a, i = .inl (a, false) := by
    rintro (⟨a, β⟩ | i) hi h1
    · exact ⟨a, congrArg _ (Prod.ext rfl (snd_eq_false_of_action_pos hi))⟩
    · exact absurd h1 (halfAction_lower_ne C hκ (pos_of_mul_pos_right hi hκ0.le))
  have hup : ∀ i, 0 < (cobordismCylinders C κ').action i →
      T₁.halfAction ((cobordismCylinders C κ').map i) 0 1 = (cobordismCylinders C κ').action i →
        ∃ a, i = .inr (a, false) := by
    rintro (i | ⟨a, β⟩) hi h1
    · exact absurd h1 (halfAction_upper_ne C hκ hi)
    · exact ⟨a, congrArg _ (Prod.ext rfl (snd_eq_false_of_action_pos
        (pos_of_mul_pos_right hi hκ0.le)))⟩
  have hbZ : ∀ i, b i ∈ Z := fun i => by
    have h1 := mem_range_self (f := b) i
    rwa [hZ] at h1
  have htop : ∀ {S : Target} {ρ : ℝ}, ContDiffOn ℝ ∞ S.weight punctured →
      (∀ c > 0, ∀ y ∈ punctured, c * S.weight (scaleFibre c y) = S.weight y) →
      (∀ y ∈ punctured, ρ ≤ ‖y.2‖ → T.weight y = S.weight y) →
      0 < (cobordismCylinders C κ').action c →
      S.halfAction ((cobordismCylinders C κ').map c) 0 1 = (cobordismCylinders C κ').action c :=
    fun hS hSc hTS hc => by
      obtain ⟨μ, hμ, hμ'⟩ := exists_pos_map_mul C hκ0 hc
      exact hE.halfAction_top h hT hS hSc hμ hμ' hTS
  have hend : ∀ {S : Target} {ρ : ℝ}, ContDiffOn ℝ ∞ S.weight punctured →
      (∀ c > 0, ∀ y ∈ punctured, c * S.weight (scaleFibre c y) = S.weight y) → 0 < ρ →
      (∀ y ∈ punctured, ‖y.2‖ ≤ ρ → T.weight y = S.weight y) → ∀ i,
      0 < (cobordismCylinders C κ').action (e i) →
      S.halfAction ((cobordismCylinders C κ').map (e i)) 0 1 =
        (cobordismCylinders C κ').action (e i) := fun hS hSc hρ hTS i he => by
    obtain ⟨μ, hμ, hμ'⟩ := exists_pos_map_mul C hκ0 he
    rw [← he' i] at hμ' ⊢
    exact hE.halfAction_end h hT hS hSc hμ (hbZ i) hμ' hρ hTS
  refine ⟨fun hT => ⟨fun hc => hlow c hc (htop (ρ := 0) hS₀ hc₀ (fun y hy _ => hT.2 hy) hc),
      fun i he => hlow _ he (hend hS₀ hc₀ one_pos (fun y hy _ => hT.2 hy) i he)⟩,
    fun hT => ⟨fun hc => hup c hc (htop (ρ := 0) hS₁ hc₁ (fun y hy _ => hT.2 hy) hc),
      fun i he => hup _ he (hend hS₁ hc₁ one_pos (fun y hy _ => hT.2 hy) i he)⟩, fun s hs hT => ?_⟩
  obtain ⟨r, r', hr, hrr⟩ := hf.exists_size
  have hsn : ∀ y : Phase, ‖(scaleFibre s y).2‖ = s * ‖y.2‖ := fun y => by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hs.le]
  refine ⟨fun hc => hup c hc (htop (ρ := r' / s) hS₁ hc₁ (fun y hy h1 => ?_) hc),
    fun i he => hlow _ he (hend hS₀ hc₀ (div_pos hr hs) (fun y hy h1 => ?_) i he)⟩
  · rw [hT.2 hy, ← hc₁ s hs y hy]
    refine congrArg (s * ·) (hf.upper.2 ((hrr _ (smul_ne_zero hs.ne' hy)).2 ?_))
    rwa [hsn, ← div_le_iff₀' hs]
  · rw [hT.2 hy, ← hc₀ s hs y hy]
    refine congrArg (s * ·) (hf.lower.2 ((hrr _ (smul_ne_zero hs.ne' hy)).1 ?_))
    rwa [hsn, ← le_div_iff₀' hs]

/-- **Levels.**  A disc of the setting of a cobordism with one positive end lies in the lower end,
with lower chords alone, in the upper end, with upper chords alone, or, up to a scaling, between
them, with an upper chord at infinity and lower chords at the punctures. -/
theorem IsEndDisc.level {ι : Type*} {f : Phase → ℝ} {κ' : ℝ}
    (h : IsSetting (cobordismTargets C f κ') (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ')) (hκ : C.ratio < κ') {A₀ A₁ : Set Phase}
    (hf : Target.IsTwoEnded ⟨C.acs, f⟩ ⟨J₀, fun x => ‖x.2‖⁻¹⟩
      (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ') A₀ A₁)
    (hT : T ∈ cobordismTargets C f κ') {b : ι → ℝ} {c} {e : ι → _} {w : ℂ → Phase}
    (hw : IsEndDisc T (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ') b c e w)
    (hc : 0 < (cobordismCylinders C κ').action c)
    (he : ∀ i, 0 < (cobordismCylinders C κ').action (e i)) :
    (T.IsSame ⟨J₀, fun x => ‖x.2‖⁻¹⟩ ∧ (∃ a, c = .inl (a, false)) ∧
      ∀ i, ∃ a, e i = .inl (a, false)) ∨
    (T.IsSame (Target.pullBack ⟨J₁, fun x => ‖x.2‖⁻¹⟩ C.map κ') ∧ (∃ a, c = .inr (a, false)) ∧
      ∀ i, ∃ a, e i = .inr (a, false)) ∨
    (∃ s : ℝ, 0 < s ∧ T.IsSame (Target.scale ⟨C.acs, f⟩ s)) ∧ (∃ a, c = .inr (a, false)) ∧
      ∀ i, ∃ a, e i = .inl (a, false) := by
  obtain ⟨h₀, h₁, h₂⟩ := hw.level_ends h hκ hf hT
  rcases hT with hT | hT | ⟨s, hs, hT⟩
  · exact .inl ⟨hT, (h₀ hT).1 hc, fun i => (h₀ hT).2 i (he i)⟩
  · exact .inr (.inl ⟨hT, (h₁ hT).1 hc, fun i => (h₁ hT).2 i (he i)⟩)
  · exact .inr (.inr ⟨⟨s, hs, hT⟩, (h₂ s hs hT).1 hc, fun i => (h₂ s hs hT).2 i (he i)⟩)

end Cobordism

end KnotContact.Compactness
