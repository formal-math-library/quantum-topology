/-
Discs with cylinders at their ends: Stokes, and changes of coordinates.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AffineCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Stokes

/-!
# Discs with cylinders at their ends

By Stokes the actions of a disc at its punctures add up to at most the action at infinity, and a
disc for which they are equal has no energy.  In affine coordinates and with its covectors scaled a
disc is a disc again.

## Main results

* `KnotContact.Compactness.HasCylinderEnds.sum_action_le`: the actions of the ends of a disc.
* `KnotContact.Compactness.HasCylinderEnds.density_eq_zero`: discs without energy.
* `KnotContact.Compactness.HasCylinderEnds.comp_affine`,
  `KnotContact.Compactness.IsEndDisc.comp_affine`: discs in affine coordinates.
-/

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target}
  {c : ι} {w : ℂ → Phase}

section

variable {Z : Finset ℝ} {e : ℝ → ι}

/-- **The energy of a disc** between a large half circle and small ones about its punctures. -/
theorem HasCylinderEnds.eventually_energy_eq (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) :
    ∀ᶠ q : ℝ × ℝ in atTop ×ˢ 𝓝[>] 0,
      ∑ a ∈ Z, T.halfAction w a q.2 ≤ T.halfAction w 0 q.1 ∧
        T.energy upperHalf (ball 0 q.1 \ ⋃ a : Z, closedBall ((a : ℝ) : ℂ) q.2) w =
          ENNReal.ofReal (T.halfAction w 0 q.1 - ∑ a ∈ Z, T.halfAction w a q.2) := by
  have h1 : ∀ᶠ q : ℝ × ℝ in atTop ×ˢ 𝓝[>] 0, ∀ a ∈ Z, |a| + 1 < q.1 :=
    tendsto_fst.eventually <| (eventually_all_finset Z).2 fun a _ => eventually_gt_atTop _
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → s + s < |a - b| :=
    (eventually_all_finset Z).2 fun a _ => (eventually_all_finset Z).2 fun b _ => by
      obtain rfl | hab := eq_or_ne a b
      · exact .of_forall fun _ h => absurd rfl h
      · have : 0 < |a - b| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hab))
        filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds this)] with s hs _
        linarith
  filter_upwards [h1, tendsto_snd.eventually h2, tendsto_fst.eventually (eventually_gt_atTop 0),
    tendsto_snd.eventually self_mem_nhdsWithin,
    tendsto_snd.eventually (nhdsWithin_le_nhds (gt_mem_nhds one_pos))] with q h1 h2 h3 h4 h5
  have := h.isFamily.energy_eq h.isLagrangianCone hT hw.toIsCurve (κ := Z) (x := 0) (r := q.1)
    (p := fun a => a) (s := fun _ => q.2) h3 (fun _ => h4)
    (fun a => by rw [sub_zero]; linarith [h1 a a.2]) (fun a b hab => h2 a a.2 b b.2
      fun h => hab (Subtype.ext h)) fun z hz a ha hza => hz.1.2 <| mem_iUnion.2 ⟨⟨a, ha⟩, by
        rw [hza]; exact mem_ball_self h4⟩
  simpa only [Complex.ofReal_zero, Finset.sum_coe_sort Z fun a => T.halfAction w a q.2] using this

theorem HasCylinderEnds.tendsto_energy (hw : HasCylinderEnds T L R V Z c e w) :
    Tendsto (fun q : ℝ × ℝ => T.halfAction w 0 q.1 - ∑ a ∈ Z, T.halfAction w a q.2)
      (atTop ×ˢ 𝓝[>] 0) (𝓝 (V.action c - ∑ a ∈ Z, V.action (e a))) :=
  (hw.top_action.comp tendsto_fst).sub <| tendsto_finsetSum _ fun a ha =>
    (hw.ends_action a ha).comp tendsto_snd

/-- **Stokes for discs.**  The actions at the punctures add up to at most the action at infinity. -/
theorem HasCylinderEnds.sum_action_le (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) : ∑ a ∈ Z, V.action (e a) ≤ V.action c :=
  sub_nonneg.1 <| ge_of_tendsto hw.tendsto_energy <|
    (hw.eventually_energy_eq h hT).mono fun _ h => sub_nonneg.2 h.1

/-- A disc whose actions at the punctures add up to the action at infinity has no energy. -/
theorem HasCylinderEnds.density_eq_zero (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) (he : ∑ a ∈ Z, V.action (e a) = V.action c) {z : ℂ}
    (hz : z ∈ upperHalf) (hzZ : ∀ a ∈ Z, z ≠ (a : ℂ)) : T.density upperHalf w z = 0 := by
  refine h.isFamily.density_eq_zero (T := fun _ => T) (u := fun _ => w) hT
    ⟨tendstoSmoothlyOn_const _ _ _, tendstoSmoothlyOn_const _ _ _⟩ hw.toIsCurve
    (fun _ => uniqueDiffWithinAt_upper) upperHalf_subset_closure isClosed_upperHalf.measurableSet
    (tendstoSmoothlyOn_const _ _ _) (fun z hz => ?_) z ⟨hzZ, hz⟩
  obtain ⟨r, hr, hrZ⟩ := Metric.isOpen_iff.1 hw.isOpen z hz.1
  refine ⟨r / 2, half_pos hr, tendsto_const_nhds_iff.2 ?_⟩
  have h0 := hw.tendsto_energy
  rw [he, sub_self] at h0
  have h1 := ENNReal.tendsto_ofReal h0
  rw [ENNReal.ofReal_zero] at h1
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto h1 ?_)
  filter_upwards [hw.eventually_energy_eq h hT,
    tendsto_fst.eventually (eventually_gt_atTop (‖z‖ + r)),
    tendsto_snd.eventually (nhdsWithin_le_nhds (gt_mem_nhds (half_pos hr)))] with q h2 h3 h4
  rw [← h2.2]
  refine lintegral_mono_set (inter_subset_inter_left _ fun y hy => ⟨?_, ?_⟩)
  · rw [mem_ball_zero_iff]
    rw [mem_ball, dist_eq_norm] at hy
    linarith [norm_le_norm_add_norm_sub' y z]
  · rw [mem_iUnion]
    rintro ⟨a, ha⟩
    refine hrZ ?_ a.1 a.2 rfl
    rw [mem_ball]
    rw [mem_closedBall] at ha
    rw [mem_ball] at hy
    linarith [dist_triangle_left (a : ℂ) z y]

/-- Far out a cylinder and its translate along the real line are close. -/
theorem IsSetting.tendsto_relDist_add (h : IsSetting 𝒯 L R V) (i : ι) (b : ℝ) :
    Tendsto (fun z => relDist (V.map i (b + z)) (V.map i z)) (cobounded ℂ ⊓ 𝓟 upperHalf)
      (𝓝 0) := by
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
  have h1 : ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 upperHalf, |b| / min δ (1 / 2) < ‖z‖ :=
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop _).filter_mono inf_le_left
  filter_upwards [h1, mem_inf_of_right (mem_principal_self upperHalf)] with z h1 hz
  have hr : 0 < ‖z‖ := (div_nonneg (abs_nonneg b) (le_min hδ.le (by norm_num))).trans_lt h1
  have hm : ∀ y ∈ upperHalf, y / (‖z‖ : ℂ) ∈ upperHalf := fun y hy => by
    rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
    exact div_nonneg hy hr.le
  have hbz : (b : ℂ) + z ∈ upperHalf := by simpa [upperHalf] using hz
  have hd : ‖(b + z) / ‖z‖ - z / ‖z‖‖ < min δ (1 / 2) := by
    rw [← sub_div, add_sub_cancel_right, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, norm_norm, div_lt_iff₀ hr]
    rwa [div_lt_iff₀' (lt_min hδ (by norm_num))] at h1
  have h2 : ‖z / (‖z‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hr.ne']
  have h3 := norm_sub_norm_le (z / (‖z‖ : ℂ)) ((b + z) / ‖z‖)
  have h4 := norm_sub_norm_le ((b + z) / ‖z‖) (z / (‖z‖ : ℂ))
  rw [norm_sub_rev] at h3
  have h5 := hd.trans_le (min_le_right _ _)
  have hzK : z / (‖z‖ : ℂ) ∈ K := ⟨by rw [mem_ofPred_eq, h2]; norm_num, by
    rw [mem_closedBall_zero_iff, h2]; norm_num, hm z hz⟩
  have hbzK : (b + z) / (‖z‖ : ℂ) ∈ K := ⟨by rw [mem_ofPred_eq]; linarith, by
    rw [mem_closedBall_zero_iff]; linarith, hm _ hbz⟩
  have h6 := H _ hzK _ hbzK (by rw [dist_eq_norm]; exact hd.trans_le (min_le_left _ _))
  have h7 : ∀ y ∈ upperHalf, y / (‖z‖ : ℂ) ∈ K → V.map i y =
      scaleFibre (‖z‖ ^ κ) (V.map i (y / ‖z‖)) := fun y hy hy' => by
    rw [← hκ _ hr _ (hm y hy) (hK0 _ hy'), mul_div_cancel₀ _ (by exact_mod_cast hr.ne')]
  rw [h7 z hz hzK, h7 _ hbz hbzK, relDist_scaleFibre (Real.rpow_pos_of_pos hr κ)]
  exact h6.trans_lt (half_lt_self hε)

/-- The half circles about any point see the action at infinity. -/
theorem HasCylinderEnds.tendsto_halfAction (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) (b : ℝ) :
    Tendsto (T.halfAction w b) atTop (𝓝 (V.action c)) := by
  have key : ∀ x p r s : ℝ, 0 < s → |p - x| + s < r → (∀ a ∈ Z, |a - p| < s) →
      T.halfAction w p s ≤ T.halfAction w x r := fun x p r s hs hr ha => by
    simpa using (h.isFamily.energy_eq h.isLagrangianCone hT hw.toIsCurve (κ := Unit) (x := x)
      (r := r) (p := fun _ => p) (s := fun _ => s) ((add_nonneg (abs_nonneg _) hs.le).trans_lt hr)
      (fun _ => hs) (fun _ => hr) (fun i j hij => (hij rfl).elim) fun z hz a haZ hza =>
        hz.1.2 <| mem_iUnion.2 ⟨(), by
          rw [hza, mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
          exact ha a haZ⟩).1
  have h0 : ∀ d : ℝ, Tendsto (fun r => T.halfAction w 0 (r + d)) atTop (𝓝 (V.action c)) := fun d =>
    hw.top_action.comp (tendsto_atTop_add_const_right _ d tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (h0 (-(|b| + 1))) (h0 (|b| + 1)) ?_ ?_
  · have h1 : ∀ᶠ r : ℝ in atTop, ∀ a ∈ Z, |a| < r + -(|b| + 1) := (eventually_all_finset Z).2
      fun a _ => (tendsto_atTop_add_const_right _ _ tendsto_id).eventually_gt_atTop _
    have h2 := (tendsto_atTop_add_const_right atTop (-(|b| + 1)) tendsto_id).eventually_gt_atTop 0
    filter_upwards [h1, h2] with r h1 h2
    exact key _ _ _ _ h2 (by rw [zero_sub, abs_neg]; linarith) (by simpa using h1)
  · have h1 : ∀ᶠ r : ℝ in atTop, ∀ a ∈ Z, |a - b| < r := (eventually_all_finset Z).2
      fun a _ => eventually_gt_atTop _
    filter_upwards [h1, eventually_gt_atTop 0] with r h1 h2
    exact key _ _ _ _ h2 (by rw [sub_zero]; linarith) h1

/-- **Discs in affine coordinates**, with their covectors scaled. -/
theorem HasCylinderEnds.comp_affine (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : HasCylinderEnds T L R V Z c e w) {a s : ℝ} (ha : 0 < a) (b : ℝ) (hs : 0 < s) :
    HasCylinderEnds (T.scale s⁻¹) L R V (Z.image fun x => (x - b) / a) c (fun x => e (b + a * x))
      fun z => scaleFibre s (w (b + a * z)) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hb : ∀ x : ℝ, b + a * ((x - b) / a) = x := fun x => by field_simp; ring
  have hbC : ∀ x : ℝ, (b : ℂ) + a * ((x - b) / a : ℝ) = x := fun x => by exact_mod_cast hb x
  have hinj : ∀ (x : ℝ) (z : ℂ), b + a * z = x ↔ z = ((x - b) / a : ℝ) := fun x z => by
    rw [← hbC x, add_right_inj, mul_right_inj' ha']
  have hact : ∀ x r : ℝ, 0 < r →
      (T.scale s⁻¹).halfAction (fun z => scaleFibre s (w (b + a * z))) x r =
        T.halfAction w (b + a * x) (a * r) := fun x r hr =>
    (Target.halfAction_scale hs hr x).trans (Target.halfAction_comp_affine ha hr b x)
  have himp : ∀ z ∈ upperHalf, b + a * z ∈ upperHalf := fun z hz =>
    (mul_nonneg ha.le hz).trans_eq (im_affine b a z).symm
  -- the cylinders in the new coordinates
  have hmap : ∀ i, ∃ κ : ℝ, ∀ z ∈ upperHalf, z ≠ 0 → ∀ s₀ x, 
      relDist (scaleFibre s x) (scaleFibre (s * (s₀ * a ^ κ)) (V.map i z)) =
        relDist x (scaleFibre s₀ (V.map i (a * z))) := fun i => by
    obtain ⟨κ, hκ⟩ := h.map_mul i
    refine ⟨κ, fun z hz hz0 s₀ x => ?_⟩
    rw [hκ a ha z hz hz0, scaleFibre_scaleFibre, ← scaleFibre_scaleFibre, relDist_scaleFibre hs]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · convert hw.toIsBoundedCurve.comp_affine h.isFamily h.isLagrangianCone hT ha b hs using 1
    ext z
    exact Finset.forall_mem_image.trans (forall₂_congr fun x _ => (hinj x z).not.symm)
  · obtain ⟨s₀, hs₀, H⟩ := hw.top
    obtain ⟨κ, hκ⟩ := hmap c
    refine ⟨s * (s₀ * a ^ κ), by positivity, ?_⟩
    have h1 : Tendsto (fun z : ℂ => a * z) (cobounded ℂ ⊓ 𝓟 upperHalf)
        (cobounded ℂ ⊓ 𝓟 upperHalf) := tendsto_inf.2
      ⟨(tendsto_mul_left_cobounded ha').mono_left inf_le_left, tendsto_principal.2 <|
        mem_of_superset (mem_inf_of_right (mem_principal_self _)) fun z (hz : 0 ≤ z.im) => by
          simpa [upperHalf] using mul_nonneg ha.le hz⟩
    have h2 : Tendsto (fun z : ℂ => b + a * z) (cobounded ℂ ⊓ 𝓟 upperHalf)
        (cobounded ℂ ⊓ 𝓟 upperHalf) := tendsto_inf.2
      ⟨((tendsto_const_add_cobounded _).comp (tendsto_mul_left_cobounded ha')).mono_left
        inf_le_left, tendsto_principal.2 <|
          mem_of_superset (mem_inf_of_right (mem_principal_self _)) himp⟩
    have h3 := (h.tendsto_relDist_add c b).comp h1
    have h4 := ((H.comp h2).mul (h3.const_add 1)).add h3
    rw [zero_mul, zero_add] at h4
    refine squeeze_zero' (.of_forall fun _ => relDist_nonneg _ _) ?_ h4
    have h5 : ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ≠ 0 :=
      tendsto_id.eventually_ne_cobounded 0 |>.filter_mono inf_le_left
    filter_upwards [h5, h2.eventually h5, mem_inf_of_right (mem_principal_self upperHalf)]
      with z hz0 hz1 hz
    have haz : a * z ∈ upperHalf := (mul_nonneg ha.le hz).trans_eq (by simp)
    have h6 := relDist_le (y := scaleFibre s₀ (V.map c (b + a * z)))
      (z := scaleFibre s₀ (V.map c (a * z)))
      (smul_ne_zero hs₀.ne' (h.map_snd_ne_zero c (himp z hz) hz1))
      (smul_ne_zero hs₀.ne' (h.map_snd_ne_zero c haz (mul_ne_zero ha' hz0))) (w (b + a * z))
    rwa [relDist_scaleFibre hs₀, ← hκ z hz hz0] at h6
  · refine ((hw.tendsto_halfAction h hT b).comp (tendsto_id.const_mul_atTop ha)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [hact _ _ hr, mul_zero, add_zero]
    rfl
  · refine Finset.forall_mem_image.2 fun x hx => ?_
    obtain ⟨s₀, hs₀, H⟩ := hw.ends x hx
    obtain ⟨κ, hκ⟩ := hmap (e x)
    refine ⟨s * (s₀ * a ^ κ), by positivity, ?_⟩
    rw [hb]
    have h1 : Tendsto (fun z : ℂ => b + a * z) (𝓝[upperHalf \ {(((x - b) / a : ℝ) : ℂ)}]
        ((x - b) / a : ℝ)) (𝓝[upperHalf \ {(x : ℂ)}] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (by fun_prop : Continuous fun z : ℂ => b + a * z).tendsto ((x - b) / a : ℝ)
        rw [hbC] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact ⟨himp z hz.1, fun h => hz.2 ((hinj x z).1 h)⟩
    refine (H.comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have h2 : z - ((x - b) / a : ℝ) ∈ upperHalf := by simpa [upperHalf] using hz.1
    rw [hκ _ h2 (sub_ne_zero.2 hz.2), mul_sub, ← add_sub_add_left_eq_sub _ _ (b : ℂ), hbC]
    rfl
  · refine Finset.forall_mem_image.2 fun x hx => ?_
    rw [hb]
    have h1 : Tendsto (fun r => a * r) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_const_mul a).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact mul_pos ha hr
    refine ((hw.ends_action x hx).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [hact _ _ hr, hb]
    rfl

end

/-! ### Listed punctures -/

variable {κ : Type*} {p : κ → ℝ} {e : κ → ι}

/-- Discs with listed punctures in affine coordinates. -/
theorem IsEndDisc.comp_affine (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hw : IsEndDisc T L R V p c e w) {a s : ℝ} (ha : 0 < a) (b : ℝ) (hs : 0 < s) :
    IsEndDisc (T.scale s⁻¹) L R V (fun i => (p i - b) / a) c e
      fun z => scaleFibre s (w (b + a * z)) := by
  obtain ⟨hp, Z, e', hZ, he, hw⟩ := hw
  refine ⟨fun i j hij => hp (sub_left_injective ((div_left_inj' ha.ne').1 hij)), _, _, ?_,
    fun i => ?_, hw.comp_affine h hT ha b hs⟩
  · rw [Finset.coe_image, ← hZ, ← range_comp]
    rfl
  · rw [← he i]
    congr 1
    field_simp
    ring

/-- The sum over the punctures of a disc. -/
theorem sum_eq_sum_of_range_eq [Fintype κ] (hp : Function.Injective p) {Z : Finset ℝ}
    (hZ : range p = Z) {e' : ℝ → ι} (he : ∀ i, e' (p i) = e i) {A : Type*} [AddCommMonoid A]
    (g : ι → A) : ∑ i, g (e i) = ∑ x ∈ Z, g (e' x) := by
  classical
  obtain rfl : Finset.univ.image p = Z := Finset.coe_injective (by simpa using hZ)
  rw [Finset.sum_image hp.injOn]
  exact Finset.sum_congr rfl fun i _ => by rw [he]

/-- The punctures of a disc may be listed in another way. -/
theorem IsEndDisc.comp_equiv {κ' : Type*} (hw : IsEndDisc T L R V p c e w) (σ : κ' ≃ κ) :
    IsEndDisc T L R V (fun i => p (σ i)) c (fun i => e (σ i)) w := by
  obtain ⟨hp, Z, e', hZ, he, hw⟩ := hw
  exact ⟨hp.comp σ.injective, Z, e', (σ.surjective.range_comp p).trans hZ, fun i => he _, hw⟩

/-- The punctures of a disc, listed along the boundary. -/
theorem HasCylinderEnds.isEndDisc {Z : Finset ℝ} {e : ℝ → ι}
    (hw : HasCylinderEnds T L R V Z c e w) :
    IsEndDisc T L R V (Z.orderEmbOfFin rfl) c (fun i => e (Z.orderEmbOfFin rfl i)) w :=
  ⟨(Z.orderEmbOfFin rfl).injective, Z, e, Z.range_orderEmbOfFin rfl, fun _ => rfl, hw⟩

theorem sum_orderEmbOfFin (Z : Finset ℝ) (e : ℝ → ι) {A : Type*} [AddCommMonoid A] (g : ι → A) :
    ∑ i, g (e (Z.orderEmbOfFin rfl i)) = ∑ a ∈ Z, g (e a) :=
  sum_eq_sum_of_range_eq (Z.orderEmbOfFin rfl).injective (Z.range_orderEmbOfFin rfl)
    (fun _ => rfl) g

end KnotContact.Compactness
