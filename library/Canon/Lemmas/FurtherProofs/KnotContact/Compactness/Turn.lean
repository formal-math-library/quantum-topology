/-
Discs with cylinders at their ends, turned about: a puncture becomes infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs

/-!
# Discs turned about

The half plane is turned about by `z ↦ b - z⁻¹`, which carries infinity to the real point `b`.  So
a disc with cylinders at its ends becomes a disc whose end at infinity is that at the puncture `b`,
and whose end at the origin is the former end at infinity.  These two cylinders are turned about
too, and their actions change sign; the other ends stay.

## Main results

* `KnotContact.Compactness.halfAction_comp`: actions of half circles in another parametrisation.
* `KnotContact.Compactness.HasCylinderEnds.turn`, `KnotContact.Compactness.IsEndDisc.turn`: discs
  turned about.
-/

open Set Filter Topology MeasureTheory Metric Bornology
open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target}
  {w : ℂ → Phase} {c : ι}

/-- A cylinder has near values at points with quotient near one. -/
theorem IsSetting.tendsto_relDist_map (h : IsSetting 𝒯 L R V) (i : ι) {α : Type*} {l : Filter α}
    {f g : α → ℂ} (hf : ∀ᶠ x in l, f x ∈ upperHalf) (hg : ∀ᶠ x in l, g x ∈ upperHalf ∧ g x ≠ 0)
    (hfg : Tendsto (fun x => f x / g x) l (𝓝 1)) :
    Tendsto (fun x => relDist (V.map i (f x)) (V.map i (g x))) l (𝓝 0) := by
  obtain ⟨κ, hκ⟩ := h.map_mul i
  let K : Set ℂ := {z | 1 / 2 ≤ ‖z‖} ∩ (closedBall 0 2 ∩ upperHalf)
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right isClosed_upperHalf).inter_left
    (isClosed_le continuous_const continuous_norm)
  have hK0 : ∀ z ∈ K, z ≠ 0 := fun z hz h0 => by
    have := hz.1
    rw [h0, mem_ofPred_eq, norm_zero] at this
    linarith
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun z => hε.trans_le (relDist_nonneg _ _),
    fun ε hε => ?_⟩
  obtain ⟨δ, hδ, H⟩ := exists_forall_relDist_le hK ((h.continuousOn_map i).mono fun z hz =>
    ⟨hK0 z hz, hz.2.2⟩) (fun z hz => h.map_snd_ne_zero i hz.2.2 (hK0 z hz)) (half_pos hε)
  filter_upwards [hf, hg, hfg (ball_mem_nhds _ (lt_min hδ one_half_pos))] with x hfx hgx hx
  have hr : 0 < ‖g x‖ := norm_pos_iff.2 hgx.2
  have hm : ∀ y ∈ upperHalf, y / (‖g x‖ : ℂ) ∈ upperHalf := fun y hy => by
    rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
    exact div_nonneg hy hr.le
  have h2 : ‖g x / (‖g x‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hr.ne']
  have hd : ‖f x / ‖g x‖ - g x / ‖g x‖‖ < min δ (1 / 2) := by
    rw [mem_preimage, mem_ball, dist_eq_norm] at hx
    rw [← sub_div, norm_div, Complex.norm_real, norm_norm, ← norm_div, sub_div, div_self hgx.2]
    exact hx
  have h3 := norm_sub_norm_le (g x / (‖g x‖ : ℂ)) (f x / ‖g x‖)
  have h4 := norm_sub_norm_le (f x / ‖g x‖) (g x / (‖g x‖ : ℂ))
  rw [norm_sub_rev] at h3
  have h5 := hd.trans_le (min_le_right _ _)
  have hzK : g x / (‖g x‖ : ℂ) ∈ K := ⟨by rw [mem_ofPred_eq, h2]; norm_num, by
    rw [mem_closedBall_zero_iff, h2]; norm_num, hm _ hgx.1⟩
  have hbzK : f x / (‖g x‖ : ℂ) ∈ K := ⟨by rw [mem_ofPred_eq]; linarith, by
    rw [mem_closedBall_zero_iff]; linarith, hm _ hfx⟩
  have h6 := H _ hzK _ hbzK (by rw [dist_eq_norm]; exact hd.trans_le (min_le_left _ _))
  have h7 : ∀ y ∈ upperHalf, y / (‖g x‖ : ℂ) ∈ K → V.map i y =
      scaleFibre (‖g x‖ ^ κ) (V.map i (y / ‖g x‖)) := fun y hy hy' => by
    rw [← hκ _ hr _ (hm y hy) (hK0 _ hy'), mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
  rw [h7 _ hgx.1 hzK, h7 _ hfx hbzK, relDist_scaleFibre (Real.rpow_pos_of_pos hr κ)]
  exact h6.trans_lt (half_lt_self hε)

/-- Maps near a cylinder are near it in other coordinates with quotient near one. -/
theorem IsSetting.tendsto_relDist_of_div (h : IsSetting 𝒯 L R V) {i : ι} {α : Type*} {l : Filter α}
    {f g : α → ℂ} {W : α → Phase} {s : ℝ} (hs : 0 < s)
    (H : Tendsto (fun x => relDist (W x) (scaleFibre s (V.map i (f x)))) l (𝓝 0))
    (hf : ∀ᶠ x in l, f x ∈ upperHalf ∧ f x ≠ 0) (hg : ∀ᶠ x in l, g x ∈ upperHalf ∧ g x ≠ 0)
    (hfg : Tendsto (fun x => f x / g x) l (𝓝 1)) :
    Tendsto (fun x => relDist (W x) (scaleFibre s (V.map i (g x)))) l (𝓝 0) := by
  have h1 := h.tendsto_relDist_map i (hf.mono fun _ => And.left) hg hfg
  have h2 := (H.mul (h1.const_add 1)).add h1
  rw [zero_mul, zero_add] at h2
  refine squeeze_zero' (.of_forall fun _ => relDist_nonneg _ _) ?_ h2
  filter_upwards [hf, hg] with x hfx hgx
  have h3 := relDist_le (y := scaleFibre s (V.map i (f x))) (z := scaleFibre s (V.map i (g x)))
    (smul_ne_zero hs.ne' (h.map_snd_ne_zero i hfx.1 hfx.2))
    (smul_ne_zero hs.ne' (h.map_snd_ne_zero i hgx.1 hgx.2)) (W x)
  rwa [relDist_scaleFibre hs] at h3

/-- **The action of a half circle** in another parametrisation. -/
theorem halfAction_comp {D D' : Set ℂ} (hw : IsCurve T.acs L upperHalf D w)
    (hT : ContinuousOn T.weight punctured) (hD' : IsOpen D') {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ D') (hm : MapsTo φ (D' ∩ upperHalf) (D ∩ upperHalf)) {x r y ρ : ℝ}
    (hr : 0 ≤ r) (hD : ∀ t : ℝ, x + r * Complex.exp (t * Complex.I) ∈ D') {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ)
    (h : ∀ t : ℝ, φ (x + r * Complex.exp (t * Complex.I)) = y + ρ * Complex.exp (θ t * Complex.I)) :
    T.halfAction (w ∘ φ) x r = ∫ t in θ 0..θ Real.pi,
      T.form (w (y + ρ * Complex.exp (t * Complex.I)))
        (fderivWithin ℝ w upperHalf (y + ρ * Complex.exp (t * Complex.I))
          (ρ * Complex.exp (t * Complex.I) * Complex.I)) := by
  have hu : UniqueDiffOn ℝ upperHalf := fun z hz => uniqueDiffWithinAt_upper hz
  set q : ℝ → ℂ := fun t => y + ρ * Complex.exp (t * Complex.I) with hq
  have hmem : ∀ t ∈ Icc 0 Real.pi, x + r * Complex.exp (t * Complex.I) ∈ D' ∩ upperHalf :=
    fun t ht => ⟨hD t, halfCircle_mem hr ht x⟩
  have hexp : ∀ (a b t : ℝ), HasDerivAt (fun t : ℝ => (a : ℂ) + b * Complex.exp (t * Complex.I))
      (b * Complex.exp (t * Complex.I) * Complex.I) t := fun a b t => by
    simpa [mul_assoc] using
      ((((hasDerivAt_id (t : ℂ)).mul_const Complex.I).cexp.comp_ofReal).const_mul (b : ℂ)).const_add
        (a : ℂ)
  have key : ∀ t ∈ Icc 0 Real.pi, fderivWithin ℝ (w ∘ φ) upperHalf
      (x + r * Complex.exp (t * Complex.I)) (r * Complex.exp (t * Complex.I) * Complex.I) =
        deriv θ t • fderivWithin ℝ w upperHalf (q (θ t))
          (ρ * Complex.exp (θ t * Complex.I) * Complex.I) := fun t ht => by
    rw [fderivWithin_comp_apply hw.contDiffOn hw.isOpen hu
      hD' hφ hm (hmem t ht), h t, ← map_smul]
    congr 1
    have h1 := (hφ.differentiableAt (hD'.mem_nhds (hD t))).hasDerivAt.comp_of_eq t (hexp x r t) rfl
    have h2 := (hexp y ρ (θ t)).scomp t (hθ.differentiable one_ne_zero t).hasDerivAt
    rw [show φ ∘ (fun t : ℝ => (x : ℂ) + r * Complex.exp (t * Complex.I)) =
      (fun t : ℝ => (y : ℂ) + ρ * Complex.exp (t * Complex.I)) ∘ θ from funext h] at h1
    exact h1.unique h2
  have hq' : MapsTo q (θ '' uIcc 0 Real.pi) (D ∩ upperHalf) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [uIcc_of_le Real.pi_pos.le] at ht
    show (y + ρ * Complex.exp (θ t * Complex.I) : ℂ) ∈ D ∩ upperHalf
    rw [← h t]
    exact hm (hmem t ht)
  have hqc : Continuous q := by fun_prop
  have hdw : ContinuousOn (fderivWithin ℝ w upperHalf) (D ∩ upperHalf) := by
    refine (hw.contDiffOn.continuousOn_fderivWithin (inter_comm _ _ ▸ hu.inter hw.isOpen)
      (by simp)).congr fun z hz => ?_
    rw [inter_comm, fderivWithin_inter (hw.isOpen.mem_nhds hz.1)]
  have hg : ContinuousOn (fun t : ℝ => T.form (w (q t)) (fderivWithin ℝ w upperHalf (q t)
      (ρ * Complex.exp (t * Complex.I) * Complex.I))) (θ '' uIcc 0 Real.pi) := by
    have h1 := hw.contDiffOn.continuousOn.comp hqc.continuousOn hq'
    exact (hT.comp h1 fun t ht => hw.mapsTo (hq' ht)).mul (h1.snd.inner ((hdw.comp
      hqc.continuousOn hq').clm_apply (by fun_prop)).fst)
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun t _ =>
    (hθ.differentiable one_ne_zero t).hasDerivAt) (hθ.continuous_deriv le_rfl).continuousOn hg]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le Real.pi_pos.le] at ht
  have h3 : (w ∘ φ) (x + r * Complex.exp (t * Complex.I)) = w (q (θ t)) := congrArg w (h t)
  rw [key t ht, h3]
  simp only [Target.form, Function.comp_apply, Prod.smul_fst, inner_smul_right]
  ring


/-- The half circles about the origin after the turn `z ↦ b - z⁻¹`. -/
theorem halfAction_turn_zero {D D' : Set ℂ} (hw : IsCurve T.acs L upperHalf D w)
    (hT : ContinuousOn T.weight punctured) (hD' : IsOpen D') {b r : ℝ}
    (hφ : DifferentiableOn ℂ (fun z : ℂ => b - z⁻¹) D')
    (hm : MapsTo (fun z : ℂ => b - z⁻¹) (D' ∩ upperHalf) (D ∩ upperHalf)) (hr : 0 < r)
    (hD : ∀ z : ℂ, ‖z‖ = r → z ∈ D') :
    T.halfAction (fun z => w (b - z⁻¹)) 0 r = -T.halfAction w b r⁻¹ := by
  have h1 := halfAction_comp (x := 0) (y := b) (ρ := r⁻¹) (θ := fun t => Real.pi - t) hw hT hD' hφ
    hm hr.le (fun t => hD _ (by simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]))
    (contDiff_const.sub contDiff_id) fun t => by
      have : Complex.exp ((Real.pi - t : ℝ) * Complex.I) = -(Complex.exp (t * Complex.I))⁻¹ := by
        rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, neg_div, one_div]
      rw [this, Complex.ofReal_zero, zero_add, mul_inv, Complex.ofReal_inv]
      ring
  rw [sub_zero, sub_self, intervalIntegral.integral_symm] at h1
  exact h1

theorem exp_two_mul_arctan (s : ℝ) :
    Complex.exp ((2 * Real.arctan s : ℝ) * Complex.I) * (1 - s * Complex.I) =
      1 + s * Complex.I := by
  have h0 : 0 < 1 + s ^ 2 := by positivity
  have h1 : Complex.exp (Real.arctan s * Complex.I) = (1 + s * Complex.I) / √(1 + s ^ 2) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_arctan,
      Real.sin_arctan]
    push_cast
    ring
  have h2 : ((2 * Real.arctan s : ℝ) : ℂ) * Complex.I = (2 : ℕ) * (Real.arctan s * Complex.I) := by
    push_cast
    ring
  have h3 : (1 + s ^ 2 : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [h2, Complex.exp_nat_mul, h1, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt h0.le]
  push_cast
  field_simp
  linear_combination (-(1 + s * Complex.I) * s ^ 2) * Complex.I_sq

/-- The half circles about other points after the turn `z ↦ b - z⁻¹`. -/
theorem halfAction_turn {D D' : Set ℂ} (hw : IsCurve T.acs L upperHalf D w)
    (hT : ContinuousOn T.weight punctured) (hD' : IsOpen D') {b β r : ℝ}
    (hφ : DifferentiableOn ℂ (fun z : ℂ => b - z⁻¹) D')
    (hm : MapsTo (fun z : ℂ => b - z⁻¹) (D' ∩ upperHalf) (D ∩ upperHalf)) (hr : 0 < r)
    (hrβ : r < |β|) (hD : ∀ z : ℂ, ‖z - β‖ = r → z ∈ D') :
    T.halfAction (fun z => w (b - z⁻¹)) β r =
      T.halfAction w (b - β / (β ^ 2 - r ^ 2)) (r / (β ^ 2 - r ^ 2)) := by
  have hβ : 0 < β ^ 2 - r ^ 2 := by
    rw [sub_pos, ← sq_abs β]
    gcongr
  have hc : ∀ t, β + r * Real.cos t ≠ 0 := fun t h0 => by
    have h1 : |β| = r * |Real.cos t| := by
      rw [eq_neg_of_add_eq_zero_left h0, abs_neg, abs_mul, abs_of_pos hr]
    nlinarith [Real.abs_cos_le_one t]
  have h1 := halfAction_comp (x := β) (y := b - β / (β ^ 2 - r ^ 2)) (ρ := r / (β ^ 2 - r ^ 2))
    (θ := fun t => t - 2 * Real.arctan (r * Real.sin t / (β + r * Real.cos t))) hw hT hD' hφ hm
    hr.le (fun t => hD _ (by simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]))
    (contDiff_id.sub (contDiff_const.mul ((contDiff_const.mul Real.contDiff_sin).div
      (contDiff_const.add (contDiff_const.mul Real.contDiff_cos)) hc).arctan)) fun t => ?_
  · simp only [Real.sin_zero, Real.sin_pi, mul_zero, zero_div, Real.arctan_zero, sub_zero] at h1
    exact h1
  · have h2 := exp_two_mul_arctan (r * Real.sin t / (β + r * Real.cos t))
    have h3 : (β + r * Complex.cos t : ℂ) ≠ 0 := by exact_mod_cast hc t
    have h4 : (β ^ 2 - r ^ 2 : ℂ) ≠ 0 := by exact_mod_cast hβ.ne'
    have h5 : Complex.exp (t * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have h6 : (β + r * Complex.exp (t * Complex.I) : ℂ) ≠ 0 := fun h0 => hrβ.ne' <| by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, eq_neg_of_add_eq_zero_left h0]
      simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
    have h7 : Complex.exp ((2 * Real.arctan (r * Real.sin t / (β + r * Real.cos t)) : ℝ) *
        Complex.I) * (β + r * (Complex.exp (t * Complex.I))⁻¹) =
          β + r * Complex.exp (t * Complex.I) := by
      rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I (-t), Complex.exp_mul_I t,
        Complex.cos_neg, Complex.sin_neg]
      push_cast at h2 ⊢
      field_simp at h2
      linear_combination h2
    have h8 : (β + r * (Complex.exp (t * Complex.I))⁻¹ : ℂ) ≠ 0 := fun h0 => h6 <| by
      rw [← h7, h0, mul_zero]
    rw [Complex.ofReal_sub t, sub_mul, Complex.exp_sub, eq_div_of_mul_eq h8 h7]
    push_cast
    field_simp
    ring


section

variable {Z : Finset ℝ} {e : ℝ → ι}

/-- The action of a half circle is at most that of another one around it, if there are no punctures
between them. -/
theorem HasCylinderEnds.halfAction_le (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) {x p r s : ℝ} (hs : 0 < s) (hr : |p - x| + s < r)
    (ha : ∀ a ∈ Z, |a - p| < s ∨ r < |a - x|) : T.halfAction w p s ≤ T.halfAction w x r := by
  have h1 : ∀ a b : ℝ, ‖(a : ℂ) - b‖ = |a - b| := fun a b => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa using (h.isFamily.energy_eq h.isLagrangianCone hT hw.toIsCurve (κ := Unit) (x := x)
    (r := r) (p := fun _ => p) (s := fun _ => s) ((add_nonneg (abs_nonneg _) hs.le).trans_lt hr)
    (fun _ => hs) (fun _ => hr) (fun i j hij => (hij rfl).elim) fun z hz a haZ hza =>
      (ha a haZ).elim (fun h2 => hz.1.2 <| mem_iUnion.2 ⟨(), by
        rwa [hza, mem_ball, dist_eq_norm, h1]⟩) fun h2 => h2.not_ge <| by
          have := hz.1.1
          rwa [hza, mem_closedBall, dist_eq_norm, h1] at this).1

/-- **A disc turned about.**  A puncture and infinity change their places. -/
theorem HasCylinderEnds.turn (h : IsSetting 𝒯 L R V) {flip : ι → ι}
    (hflip : ∀ i, ∀ z ∈ upperHalf, z ≠ 0 → V.map (flip i) z = V.map i (-z⁻¹))
    (haction : ∀ i, V.action (flip i) = -V.action i) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) {b : ℝ} (hb : b ∈ Z) :
    HasCylinderEnds T L R V (Z.image fun x => (b - x)⁻¹) (flip (e b))
      (fun y => if y = 0 then flip c else e (b - y⁻¹)) fun z => w (b - z⁻¹) := by
  have him : ∀ z : ℂ, (b - z⁻¹).im = z.im / Complex.normSq z := fun z => by
    rw [Complex.sub_im, Complex.ofReal_im, Complex.inv_im, neg_div]
    ring
  have hup : ∀ z ∈ upperHalf, (b - z⁻¹ : ℂ) ∈ upperHalf := fun z (hz : 0 ≤ z.im) =>
    (div_nonneg hz (Complex.normSq_nonneg z)).trans_eq (him z).symm
  have hneg : ∀ z ∈ upperHalf, -z⁻¹ ∈ upperHalf := fun z (hz : 0 ≤ z.im) => by
    have := div_nonneg hz (Complex.normSq_nonneg z)
    rwa [upperHalf, mem_ofPred_eq, Complex.neg_im, Complex.inv_im, neg_div, neg_neg]
  set D' : Set ℂ := {z | ∀ y ∈ Z.image fun x => (b - x)⁻¹, z ≠ (y : ℂ)} with hD'
  have h0 : ∀ z ∈ D', z ≠ 0 := fun z hz => by
    simpa using hz _ (Finset.mem_image_of_mem _ hb)
  have hDo : IsOpen D' := by
    simpa [hD', ofPred_forall] using (Z.image fun x => (b - x)⁻¹).finite_toSet.isOpen_biInter
      fun y _ => isOpen_ne (x := (y : ℂ))
  have hφ : DifferentiableOn ℂ (fun z : ℂ => b - z⁻¹) D' := fun z hz =>
    ((differentiableAt_inv (h0 z hz)).const_sub _).differentiableWithinAt
  have hm : ∀ z ∈ D', ∀ a ∈ Z, (b - z⁻¹ : ℂ) ≠ a := fun z hz a ha h1 => hz _
    (Finset.mem_image_of_mem _ ha) <| by
      rw [Complex.ofReal_inv, Complex.ofReal_sub, ← h1, sub_sub_cancel, inv_inv]
  have hm' : MapsTo (fun z : ℂ => b - z⁻¹) (D' ∩ upperHalf)
      ({z | ∀ a ∈ Z, z ≠ (a : ℂ)} ∩ upperHalf) := fun z hz => ⟨hm z hz.1, hup z hz.2⟩
  have hTw := (h.isFamily.contDiffOn_weight T hT).continuousOn
  refine ⟨hw.toIsBoundedCurve.comp (h.isFamily.apply_apply T hT)
    (fun z hz => uniqueDiffWithinAt_upper hz) hDo hφ hm' fun z hz => ⟨hm z hz.1, ?_⟩,
      ?_, ?_, ?_, ?_⟩
  · rw [frontier_upperHalf] at hz ⊢
    exact (him z).trans (by rw [hz.2, zero_div])
  · obtain ⟨s, hs, H⟩ := hw.ends b hb
    refine ⟨s, hs, ?_⟩
    have h1 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ≠ 0 ∧ z ∈ upperHalf :=
      (tendsto_id.eventually_ne_cobounded 0 |>.filter_mono inf_le_left).and
        (mem_inf_of_right (mem_principal_self upperHalf))
    have h2 : Tendsto (fun z : ℂ => b - z⁻¹) (cobounded ℂ ⊓ 𝓟 upperHalf)
        (𝓝[upperHalf \ {(b : ℂ)}] b) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, h1.mono fun z hz => ⟨hup z hz.2, by simpa using hz.1⟩⟩
      simpa using (tendsto_inv₀_cobounded.mono_left inf_le_left).const_sub (b : ℂ)
    refine (H.comp h2).congr' (h1.mono fun z hz => ?_)
    simp only [hflip _ z hz.2 hz.1, Function.comp_apply, sub_sub_cancel_left]
  · have h1 : ∀ᶠ r : ℝ in atTop, ∀ y ∈ Z.image fun x => (b - x)⁻¹, |y| < r :=
      (eventually_all_finset _).2 fun y _ => eventually_gt_atTop _
    have h2 := ((hw.ends_action b hb).comp tendsto_inv_atTop_nhdsGT_zero).neg
    rw [← haction] at h2
    refine h2.congr' ?_
    filter_upwards [h1, eventually_gt_atTop 0] with r h1 hr
    refine (halfAction_turn_zero hw.toIsCurve hTw hDo hφ hm' hr fun z hz y hy hzy => ?_).symm
    rw [hzy, Complex.norm_real] at hz
    exact (h1 y hy).ne hz
  · refine Finset.forall_mem_image.2 fun x hx => ?_
    split_ifs with hxb
    · obtain ⟨s, hs, H⟩ := hw.top
      refine ⟨s, hs, ?_⟩
      rw [hxb, Complex.ofReal_zero]
      have h1 : ∀ᶠ z : ℂ in 𝓝[upperHalf \ {0}] 0, z ∈ upperHalf ∧ z ≠ 0 := self_mem_nhdsWithin
      have h2 : Tendsto (fun z : ℂ => b - z⁻¹) (𝓝[upperHalf \ {0}] 0)
          (cobounded ℂ ⊓ 𝓟 upperHalf) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (h1.mono fun z hz => hup z hz.1)⟩
        have := (tendsto_const_add_cobounded (b : ℂ)).comp
          (tendsto_neg_cobounded.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ)))
        exact (this.mono_left (nhdsWithin_mono _ fun z hz => hz.2)).congr fun z =>
          (sub_eq_add_neg _ _).symm
      have h3 := h.tendsto_relDist_of_div (g := fun z => -z⁻¹) hs (H.comp h2)
        ((h2.eventually (tendsto_id.eventually_ne_cobounded 0 |>.filter_mono inf_le_left)).and
          (h1.mono fun z hz => hup z hz.1) |>.mono fun z hz => hz.symm)
        (h1.mono fun z hz => ⟨hneg z hz.1, neg_ne_zero.2 (inv_ne_zero hz.2)⟩) ?_
      · refine h3.congr' (h1.mono fun z hz => ?_)
        simp only [hflip _ z hz.1 hz.2, sub_zero]
      · have h4 : Tendsto (fun z : ℂ => 1 - b * z) (𝓝[upperHalf \ {0}] 0) (𝓝 1) := by
          refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
          simpa using (by fun_prop : Continuous fun z : ℂ => 1 - b * z).tendsto 0
        refine h4.congr' (h1.mono fun z hz => ?_)
        have := hz.2
        field_simp
        ring
    · obtain ⟨s, hs, H⟩ := hw.ends x hx
      obtain ⟨κ, hκ⟩ := h.map_mul (e x)
      set β : ℝ := (b - x)⁻¹ with hβ
      have hβC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hxb
      have hbx : b - β⁻¹ = x := by rw [hβ, inv_inv, sub_sub_cancel]
      have hx' : (x : ℂ) = b - (β : ℂ)⁻¹ := by exact_mod_cast hbx.symm
      have ha : 0 < (β ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_ne_zero hxb)
      refine ⟨s * ((β ^ 2)⁻¹) ^ κ, by positivity, ?_⟩
      have h1 : ∀ᶠ z : ℂ in 𝓝[upperHalf \ {(β : ℂ)}] β, (z - β ∈ upperHalf ∧ z - β ≠ 0) ∧
          z ∈ upperHalf ∧ z ≠ 0 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds hβC)]
          with z hz hz0
        exact ⟨⟨by simpa [upperHalf] using hz.1, sub_ne_zero.2 hz.2⟩, hz.1, hz0⟩
      have h2 : Tendsto (fun z : ℂ => b - z⁻¹) (𝓝[upperHalf \ {(β : ℂ)}] β)
          (𝓝[upperHalf \ {(x : ℂ)}] x) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, h1.mono fun z hz => ⟨hup z hz.2.1, fun h3 => ?_⟩⟩
        · rw [hx']
          exact ((tendsto_inv₀ hβC).const_sub _).mono_left nhdsWithin_le_nhds
        · rw [mem_singleton_iff, hx', sub_right_inj, inv_inj] at h3
          exact sub_ne_zero.1 hz.1.2 h3
      have h3 := h.tendsto_relDist_of_div (f := fun z : ℂ => b - z⁻¹ - x)
        (g := fun z : ℂ => ((β ^ 2)⁻¹ : ℝ) * (z - β)) hs (H.comp h2) ?_
        (h1.mono fun z hz => ⟨?_, mul_ne_zero (Complex.ofReal_ne_zero.2 ha.ne') hz.1.2⟩) ?_
      · rw [hbx]
        refine h3.congr' (h1.mono fun z hz => ?_)
        simp only [hκ _ ha _ hz.1.1 hz.1.2, scaleFibre_scaleFibre]
      · refine (h2.eventually self_mem_nhdsWithin).mono fun z hz => ⟨?_, sub_ne_zero.2 hz.2⟩
        simpa [upperHalf] using hz.1
      · exact (mul_nonneg ha.le hz.1.1).trans_eq (Complex.im_ofReal_mul _ _).symm
      · have h4 : Tendsto (fun z : ℂ => β / z) (𝓝[upperHalf \ {(β : ℂ)}] β) (𝓝 1) := by
          rw [← div_self hβC]
          exact (tendsto_const_nhds.div tendsto_id hβC).mono_left nhdsWithin_le_nhds
        refine h4.congr' (h1.mono fun z hz => ?_)
        have h5 := hz.1.2
        have h6 := hz.2.2
        rw [hx']
        push_cast
        field_simp
        ring
  · have h1 : ∀ β : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z : ℂ, ‖z - β‖ = r → z ∈ D' := fun β => by
      have : ∀ y : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0, ‖(y - β : ℂ)‖ ≠ r := fun y => by
        obtain h2 | h2 := eq_or_ne ‖(y - β : ℂ)‖ 0
        · exact h2 ▸ eventually_mem_nhdsWithin.mono fun r hr => ne_of_lt hr
        · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h2.symm)] with r hr using hr.symm
      filter_upwards [(eventually_all_finset (Z.image fun x => (b - x)⁻¹)).2 fun y _ => this y]
        with r hr z hz y hy hzy
      exact hr y hy (hzy ▸ hz)
    refine Finset.forall_mem_image.2 fun x hx => ?_
    split_ifs with hxb
    · rw [hxb, haction]
      refine ((hw.tendsto_halfAction h hT b).comp tendsto_inv_nhdsGT_zero).neg.congr' ?_
      filter_upwards [h1 0, self_mem_nhdsWithin] with r h1 hr
      exact (halfAction_turn_zero hw.toIsCurve hTw hDo hφ hm' hr fun z hz => h1 z (by simpa)).symm
    · set β : ℝ := (b - x)⁻¹ with hβ
      have hbx : b - β⁻¹ = x := by rw [hβ, inv_inv, sub_sub_cancel]
      rw [hbx]
      have hβ0 : 0 < |β| := abs_pos.2 hxb
      have h2 : Tendsto (fun r => r / (β ^ 2 - r ^ 2)) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun r => r / (β ^ 2 - r ^ 2)) (𝓝 0) (𝓝 (0 / (β ^ 2 - 0 ^ 2))) :=
            tendsto_id.div ((tendsto_id.pow 2).const_sub _) (by simpa using hxb)
          rw [zero_div] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hβ0)] with r hr hr'
          refine mem_Ioi.2 (div_pos hr (sub_pos.2 ?_))
          rw [← sq_abs β]
          exact pow_lt_pow_left₀ hr' (le_of_lt hr) two_ne_zero
      have h3 : ∀ q > 0, Tendsto (fun r => T.halfAction w x (q * (r / (β ^ 2 - r ^ 2)))) (𝓝[>] 0)
          (𝓝 (V.action (e x))) := fun q hq => by
        refine (hw.ends_action x hx).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · simpa using (tendsto_nhds_of_tendsto_nhdsWithin h2).const_mul q
        · exact (tendsto_nhdsWithin_iff.1 h2).2.mono fun r hr => mul_pos hq hr
      have h4 : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ a ∈ Z, a ≠ x → ρ < |a - x| / 3 :=
        (eventually_all_finset Z).2 fun a _ => eventually_imp_distrib_left.2 fun hax =>
          nhdsWithin_le_nhds (gt_mem_nhds (by have := abs_pos.2 (sub_ne_zero.2 hax); positivity))
      have h5 : ∀ᶠ r : ℝ in 𝓝[>] 0, r < |β| / 2 := nhdsWithin_le_nhds (gt_mem_nhds (half_pos hβ0))
      have key : ∀ᶠ r : ℝ in 𝓝[>] 0, T.halfAction w x (1 / 2 * (r / (β ^ 2 - r ^ 2))) ≤
          T.halfAction (fun z => w (b - z⁻¹)) β r ∧ T.halfAction (fun z => w (b - z⁻¹)) β r ≤
            T.halfAction w x (2 * (r / (β ^ 2 - r ^ 2))) := by
        filter_upwards [h1 β, self_mem_nhdsWithin, h5, h2.eventually h4,
          h2.eventually self_mem_nhdsWithin] with r h1 hr h5 h4 h6
        rw [halfAction_turn hw.toIsCurve hTw hDo hφ hm' hr (by linarith) h1]
        have h7 : β ^ 2 - r ^ 2 ≠ 0 := fun h0 => by
          rw [h0, div_zero] at h6
          exact lt_irrefl _ h6
        set ρ := r / (β ^ 2 - r ^ 2) with hρ
        have h8 : |b - β / (β ^ 2 - r ^ 2) - x| < 1 / 2 * ρ := by
          have : b - β / (β ^ 2 - r ^ 2) - x = -(r / β * ρ) := by
            rw [← hbx, hρ]
            field_simp
            ring
          rw [this, abs_neg, abs_mul, abs_of_pos h6, abs_div, abs_of_pos hr]
          exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hβ0).2 (by linarith)) h6
        refine ⟨hw.halfAction_le h hT (by positivity) ?_ fun a ha => ?_,
          hw.halfAction_le h hT h6 (by linarith) fun a ha => ?_⟩
        · rw [abs_sub_comm]
          linarith
        · obtain rfl | hax := eq_or_ne a x
          · exact .inl (by simpa using h6)
          · exact .inr (by linarith [h4 a ha hax, abs_sub_le a (b - β / (β ^ 2 - r ^ 2)) x])
        · obtain rfl | hax := eq_or_ne a x
          · exact .inl (by rw [abs_sub_comm]; linarith)
          · exact .inr (by linarith [h4 a ha hax])
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (h3 (1 / 2) one_half_pos) (h3 2 two_pos)
        (key.mono fun _ => And.left) (key.mono fun _ => And.right)

end

/-- **A disc with listed punctures turned about.** -/
theorem IsEndDisc.turn {κ : Type*} (h : IsSetting 𝒯 L R V) {flip : ι → ι}
    (hflip : ∀ i, ∀ z ∈ upperHalf, z ≠ 0 → V.map (flip i) z = V.map i (-z⁻¹))
    (haction : ∀ i, V.action (flip i) = -V.action i) [DecidableEq κ] {T : Target} (hT : T ∈ 𝒯)
    {b : κ → ℝ} {e : κ → ι} (hw : IsEndDisc T L R V b c e w) (i₀ : κ) :
    IsEndDisc T L R V (fun i => (b i₀ - b i)⁻¹) (flip (e i₀))
      (fun i => if i = i₀ then flip c else e i) fun z => w (b i₀ - z⁻¹) := by
  obtain ⟨hb, Z, e', hZ, he, hw⟩ := hw
  refine ⟨fun i j hij => hb (sub_right_injective (inv_injective hij)), _, _, ?_, fun i => ?_,
    he i₀ ▸ hw.turn h hflip haction hT (Finset.mem_coe.1 (hZ ▸ mem_range_self i₀))⟩
  · rw [Finset.coe_image, ← hZ, ← range_comp]
    rfl
  · simp only [inv_eq_zero, sub_eq_zero, hb.eq_iff, eq_comm (a := i₀), inv_inv, sub_sub_cancel, he]

end KnotContact.Compactness
