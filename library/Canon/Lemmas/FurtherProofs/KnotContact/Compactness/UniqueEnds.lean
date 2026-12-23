/-
Discs that agree on the open half plane.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderExponent
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.LimitNear
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# Discs that agree on the open half plane

The values of a disc on the open half plane determine its boundary values, its punctures and the
cylinders at its ends.

## Main results

* `KnotContact.Compactness.HasCylinderEnds.unique`, `KnotContact.Compactness.IsEndDisc.unique`: the
  punctures and the cylinders.
* `KnotContact.Compactness.IsEndDisc.eq_of_eq`: the boundary values.
* `KnotContact.Compactness.Target.IsSame.isEndDisc`: targets that agree have the same discs.
-/

open Set Filter Topology Bornology UpperHalfPlane

noncomputable section

namespace KnotContact.Compactness

variable {ι : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T T' : Target}
  {c c' : ι} {w w' : ℂ → Phase}

/-- Targets that agree see the same actions of maps that agree on the open half plane. -/
theorem Target.IsSame.halfAction_eq_of_eq (hT : T.IsSame T')
    (hw : ∀ z : ℍ, w z ∈ punctured) (h : ∀ z : ℍ, w z = w' z) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    T.halfAction w x r = T'.halfAction w' x r := by
  refine intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le fun t ht => ?_
  have h1 : 0 < (x + r * Complex.exp (t * Complex.I)).im := by
    simpa [Complex.exp_ofReal_mul_I_im] using mul_pos hr (Real.sin_pos_of_mem_Ioo ht)
  have h2 : w =ᶠ[𝓝 (x + r * Complex.exp (t * Complex.I))] w' :=
    eventuallyEq_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds h1)
      fun z hz => h ⟨z, hz⟩
  have h3 := hT.2 (hw ⟨_, h1⟩)
  have h4 := h ⟨_, h1⟩
  rw [coe_mk] at h3 h4
  simp only [Target.form, fderivWithin_upperHalf h1, h2.fderiv_eq, ← h4, h3]

/-- Cylinders with one action that are near one map are equal. -/
theorem IsSetting.eq_of_tendsto (h : IsSetting 𝒯 L R V) {i j : ι} (hij : V.action i = V.action j)
    {l : Filter ℂ} {a : ℝ} (hl : ∀ p : ℂ → Prop, (∀ᶠ z in l, p z) →
      ∃ r > 0, ∀ z ∈ upperHalf, r ≤ ‖z‖ → ‖z‖ ≤ 2 * r → p (a + z))
    (hw : ∀ᶠ z in l, (w z).2 ≠ 0 ∧ w z = w' z) (h1 : ∃ s : ℝ, 0 < s ∧
      Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - a)))) l (𝓝 0))
    (h2 : ∃ s : ℝ, 0 < s ∧
      Tendsto (fun z => relDist (w' z) (scaleFibre s (V.map j (z - a)))) l (𝓝 0)) : i = j := by
  obtain ⟨s, hs, h1⟩ := h1
  obtain ⟨t, ht, h2⟩ := h2
  obtain ⟨η, hη, H⟩ := h.exists_eq_of_near
  have hε : 0 < min (η / 5) (1 / 2) := lt_min (by positivity) one_half_pos
  obtain ⟨r, hr, hr'⟩ := hl _ (hw.and ((h1.eventually_le_const hε).and (h2.eventually_le_const hε)))
  refine H i j hij (t / s) 0 r (div_pos ht hs) hr (by rw [abs_zero]; positivity)
    fun z hz hz1 hz2 => ?_
  obtain ⟨⟨h3, h0⟩, h4, h5⟩ := hr' z hz hz1 hz2
  have hz0 : z ≠ 0 := norm_pos_iff.1 (hr.trans_le hz1)
  rw [add_sub_cancel_left] at h4 h5
  rw [← h0] at h5
  have h6 := relDist_le_five_mul h3 (smul_ne_zero hs.ne' (h.map_snd_ne_zero i hz hz0))
    (smul_ne_zero ht.ne' (h.map_snd_ne_zero j hz hz0)) (min_le_right _ _) h4 h5
  rw [relDist_scaleFibre_scaleFibre hs] at h6
  rw [Complex.ofReal_zero, sub_zero]
  linarith [min_le_left (η / 5) (1 / 2)]

/-- Covectors that grow or shrink like a power have no limit. -/
private theorem not_tendsto_of_rpow {l : Filter ℝ} [l.NeBot] (hl : Tendsto (fun t => 2 * t) l l)
    (hl0 : ∀ᶠ t in l, 0 < t) {s κ : ℝ} (hs : 0 < s) (hκ : κ ≠ 0) {v x : Phase} (hv : v.2 ≠ 0)
    (hx : x.2 ≠ 0) {f : ℝ → Phase} (hf : ∀ t, 0 < t → (f t).2 ≠ 0)
    (H : Tendsto (fun t => relDist (f t) (scaleFibre s (scaleFibre (t ^ κ) v))) l (𝓝 0)) :
    ¬Tendsto f l (𝓝 x) := by
  intro hlim
  have hst {t : ℝ} (ht : 0 < t) : 0 < s * t ^ κ := mul_pos hs (Real.rpow_pos_of_pos ht κ)
  simp only [scaleFibre_scaleFibre] at H
  have h1 : Tendsto (fun t : ℝ => scaleFibre (s * t ^ κ) v) l (𝓝 x) := by
    refine tendsto_of_relDist hx (hl0.mono fun t ht => smul_ne_zero (hst ht).ne' hv) ?_
    have h2 : Tendsto (fun t : ℝ => relDist x (f t)) l (𝓝 0) := by
      simpa [relDist] using ((tendsto_const_nhds (x := x.1)).sub hlim.fst_nhds).norm.add
        ((hlim.snd_nhds.norm.inv₀ (norm_ne_zero_iff.2 hx)).mul
          ((tendsto_const_nhds (x := x.2)).sub hlim.snd_nhds).norm)
    have h4 := (h2.mul (H.const_add 1)).add H
    rw [zero_mul, zero_add] at h4
    refine squeeze_zero' (.of_forall fun _ => relDist_nonneg _ _) ?_ h4
    filter_upwards [hl0] with t ht using relDist_le (hf t ht) (smul_ne_zero (hst ht).ne' hv) x
  have h2 : Tendsto (fun t : ℝ => s * t ^ κ) l (𝓝 (‖x.2‖ / ‖v.2‖)) := by
    refine (h1.snd_nhds.norm.div_const _).congr' (hl0.mono fun t ht => ?_)
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg (hst ht).le,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hv)]
  have h4 := tendsto_nhds_unique_of_eventuallyEq (h2.comp hl) (h2.const_mul (2 ^ κ)) <|
    hl0.mono fun t ht => by
      rw [Function.comp_apply, Real.mul_rpow zero_le_two ht.le, mul_left_comm]
  have h5 := mul_right_cancel₀ (div_ne_zero (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hv))
    (h4.symm.trans (one_mul _).symm)
  exact hκ ((Real.rpow_right_inj two_pos (by norm_num)).1 (h5.trans (Real.rpow_zero 2).symm))

/-- Vertical rays end on the real line. -/
private theorem tendsto_ray (a : ℝ) :
    Tendsto (fun t : ℝ => (a : ℂ) + t * Complex.I) (𝓝[>] 0) (𝓝[{z | 0 < z.im}] a) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => by simpa using ht⟩
  have : Continuous fun t : ℝ => (a : ℂ) + t * Complex.I := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

namespace HasCylinderEnds

variable {Z Z' : Finset ℝ} {e e' : ℝ → ι}

theorem mem_punctured (hw : HasCylinderEnds T L R V Z c e w) (z : ℍ) : w z ∈ punctured :=
  hw.mapsTo ⟨fun a _ h => z.im_pos.ne' (by simpa using congrArg Complex.im h), z.im_pos.le⟩

/-- Off its punctures a disc tends to its values through the open half plane. -/
theorem tendsto_apply (hw : HasCylinderEnds T L R V Z c e w) {z : ℂ} (hz : z ∈ upperHalf)
    (hZ : ∀ a ∈ Z, z ≠ (a : ℂ)) : Tendsto w (𝓝[{z | 0 < z.im}] z) (𝓝 (w z)) :=
  (hw.contDiffOn.continuousOn z ⟨hZ, hz⟩).tendsto.mono_left <| nhdsWithin_le_iff.2 <|
    inter_mem (mem_nhdsWithin_of_mem_nhds (hw.isOpen.mem_nhds hZ))
      (mem_of_superset self_mem_nhdsWithin fun _ => le_of_lt (α := ℝ))

theorem eq_of_eq (hw : HasCylinderEnds T L R V Z c e w) (hw' : HasCylinderEnds T' L R V Z' c' e' w')
    (h : ∀ z : ℍ, w z = w' z) {z : ℂ} (hz : z ∈ upperHalf) (hZ : ∀ a ∈ Z, z ≠ (a : ℂ))
    (hZ' : ∀ a ∈ Z', z ≠ (a : ℂ)) : w z = w' z := by
  have : (𝓝[{z | 0 < z.im}] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 ((Complex.closure_setOfPred_lt_im 0).superset hz)
  exact tendsto_nhds_unique_of_eventuallyEq (hw.tendsto_apply hz hZ) (hw'.tendsto_apply hz hZ')
    (eventually_mem_nhdsWithin.mono fun y hy => h ⟨y, hy⟩)

/-- A disc has no limit at its punctures: there its covectors grow or shrink. -/
theorem not_tendsto (h : IsSetting 𝒯 L R V) (hw : HasCylinderEnds T L R V Z c e w) {a : ℝ}
    (ha : a ∈ Z) {x : Phase} (hx : x.2 ≠ 0) :
    ¬Tendsto (fun t : ℝ => w (a + t * Complex.I)) (𝓝[>] 0) (𝓝 x) := by
  obtain ⟨κ, hκ0, hκ⟩ := h.exists_exponent (e a)
  obtain ⟨s, hs, H⟩ := hw.ends a ha
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have h1 : Tendsto (fun t : ℝ => 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
      mul_pos two_pos (mem_Ioi.1 ht)⟩
    simpa using ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := H.comp ((tendsto_ray a).mono_right (nhdsWithin_mono _ fun z (hz : 0 < z.im) =>
    ⟨hz.le, fun hza => hz.ne' (by simpa using congrArg Complex.im hza)⟩))
  refine not_tendsto_of_rpow h1 self_mem_nhdsWithin hs hκ0
    (h.map_snd_ne_zero (e a) hI Complex.I_ne_zero) hx
    (fun t ht => hw.mem_punctured ⟨_, by simpa using ht⟩) (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply, add_sub_cancel_left, hκ t ht _ hI Complex.I_ne_zero]

/-- A disc has no limit at infinity. -/
theorem not_tendsto_top (h : IsSetting 𝒯 L R V) (hw : HasCylinderEnds T L R V Z c e w) {x : Phase}
    (hx : x.2 ≠ 0) : ¬Tendsto (fun t : ℝ => w (t * Complex.I)) atTop (𝓝 x) := by
  obtain ⟨κ, hκ0, hκ⟩ := h.exists_exponent c
  obtain ⟨s, hs, H⟩ := hw.top
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have h1 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.I) atTop (cobounded ℂ ⊓ 𝓟 upperHalf) := by
    refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 ?_⟩
    · simpa using tendsto_abs_atTop_atTop
    · filter_upwards [eventually_ge_atTop 0] with t ht
      simpa [upperHalf] using ht
  refine not_tendsto_of_rpow (tendsto_id.const_mul_atTop two_pos) (eventually_gt_atTop 0) hs hκ0
    (h.map_snd_ne_zero c hI Complex.I_ne_zero) hx
    (fun t ht => hw.mem_punctured ⟨_, by simpa using ht⟩) ((H.comp h1).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Function.comp_apply, hκ t ht _ hI Complex.I_ne_zero]

/-- Discs that agree on the open half plane have the same punctures. -/
private theorem subset (h : IsSetting 𝒯 L R V) (hw : HasCylinderEnds T L R V Z c e w)
    (hw' : HasCylinderEnds T' L R V Z' c' e' w') (heq : ∀ z : ℍ, w z = w' z) : Z ⊆ Z' := by
  intro a ha
  by_contra ha'
  have h1 : (a : ℂ) ∈ upperHalf := by simp [upperHalf]
  have h2 : ∀ b ∈ Z', (a : ℂ) ≠ b := fun b hb hab => ha' (Complex.ofReal_injective hab ▸ hb)
  exact hw.not_tendsto h ha (hw'.mapsTo ⟨h2, h1⟩) (((hw'.tendsto_apply h1 h2).comp
    (tendsto_ray a)).congr' (eventually_mem_nhdsWithin.mono fun t ht =>
      (heq ⟨_, by simpa using ht⟩).symm))

/-- **The ends of a disc** are known from the open half plane. -/
theorem unique (h : IsSetting 𝒯 L R V) (hT : T.IsSame T') (hw : HasCylinderEnds T L R V Z c e w)
    (hw' : HasCylinderEnds T' L R V Z' c' e' w') (heq : ∀ z : ℍ, w z = w' z) :
    Z' = Z ∧ c' = c ∧ ∀ a ∈ Z, e' a = e a := by
  obtain rfl : Z' = Z :=
    (hw'.subset h hw fun z => (heq z).symm).antisymm (hw.subset h hw' heq)
  have hact := hT.halfAction_eq_of_eq hw.mem_punctured heq
  have h0 : ∀ z ∈ upperHalf, (∀ b ∈ Z', z ≠ (b : ℂ)) → (w' z).2 ≠ 0 ∧ w' z = w z := fun z hz hZ =>
    ⟨hw'.mapsTo ⟨hZ, hz⟩, (hw.eq_of_eq hw' heq hz hZ hZ).symm⟩
  refine ⟨rfl, h.eq_of_tendsto (a := 0) (l := cobounded ℂ ⊓ 𝓟 upperHalf)
    (tendsto_nhds_unique_of_eventuallyEq hw'.top_action hw.top_action
      ((eventually_gt_atTop 0).mono fun r hr => (hact 0 hr).symm)) (fun p hp => ?_) ?_
    (by simpa using hw'.top) (by simpa using hw.top), fun a ha => h.eq_of_tendsto
      (tendsto_nhds_unique_of_eventuallyEq (hw'.ends_action a ha) (hw.ends_action a ha)
        (eventually_mem_nhdsWithin.mono fun r hr => (hact a hr).symm)) (fun p hp => ?_) ?_
    (hw'.ends a ha) (hw.ends a ha)⟩
  · rw [eventually_inf_principal, ← comap_norm_atTop, eventually_comap] at hp
    obtain ⟨r, hr⟩ := eventually_atTop.1 hp
    refine ⟨max r 1, lt_max_of_lt_right one_pos, fun z hz h1 _ => ?_⟩
    simpa using hr _ ((le_max_left _ _).trans h1) z rfl hz
  · filter_upwards [mem_inf_of_right (mem_principal_self _), (eventually_all_finset Z').2 fun b _ =>
      (tendsto_id.eventually_ne_cobounded (b : ℂ)).filter_mono inf_le_left] with z hz hZ
    exact h0 z hz hZ
  · obtain ⟨ε, hε, hp'⟩ := Metric.mem_nhdsWithin_iff.1 hp
    have hε3 : 0 < ε / 3 := by positivity
    refine ⟨ε / 3, hε3, fun z hz h1 h2 => hp' ⟨?_, by simpa [upperHalf] using hz, fun hza => ?_⟩⟩
    · rw [mem_ball_iff_norm, add_sub_cancel_left]
      linarith
    · exact norm_pos_iff.1 (hε3.trans_le h1) (by simpa using hza)
  · have hZ : ∀ᶠ z in 𝓝[upperHalf \ {(a : ℂ)}] a, ∀ b ∈ Z', z ≠ (b : ℂ) :=
      (eventually_all_finset Z').2 fun b _ => by
        obtain rfl | hb := eq_or_ne a b
        exacts [eventually_mem_nhdsWithin.mono fun z hz => hz.2,
          eventually_ne_nhdsWithin (Complex.ofReal_injective.ne hb)]
    filter_upwards [self_mem_nhdsWithin, hZ] with z hz using h0 z hz.1

end HasCylinderEnds

/-- Targets that agree have the same discs. -/
theorem Target.IsSame.hasCylinderEnds (hT : T.IsSame T') {Z : Finset ℝ} {e : ℝ → ι}
    (hw : HasCylinderEnds T L R V Z c e w) : HasCylinderEnds T' L R V Z c e w where
  __ := hT.isBoundedCurve hw.toIsBoundedCurve
  top := hw.top
  top_action := hw.top_action.congr' <| (eventually_gt_atTop 0).mono fun _ =>
    hT.halfAction_eq_of_eq hw.mem_punctured (fun _ => rfl) 0
  ends := hw.ends
  ends_action a ha := (hw.ends_action a ha).congr' <| eventually_mem_nhdsWithin.mono fun _ =>
    hT.halfAction_eq_of_eq hw.mem_punctured (fun _ => rfl) a

section

variable {κ : Type*} {b : κ → ℝ} {e e' : κ → ι}

theorem Target.IsSame.isEndDisc (hT : T.IsSame T') (hw : IsEndDisc T L R V b c e w) :
    IsEndDisc T' L R V b c e w := by
  obtain ⟨hb, Z, e', hZ, he, hw⟩ := hw
  exact ⟨hb, Z, e', hZ, he, hT.hasCylinderEnds hw⟩

/-- **The boundary values** of a disc are known from the open half plane. -/
theorem IsEndDisc.eq_of_eq (hw : IsEndDisc T L R V b c e w) (hw' : IsEndDisc T' L R V b c' e' w')
    (h : ∀ z : ℍ, w z = w' z) {z : ℂ} (hz : z ∈ upperHalf) (hb : ∀ i, z ≠ b i) : w z = w' z := by
  obtain ⟨-, Z, E, hZ, -, hw⟩ := hw
  obtain ⟨-, Z', E', hZ', -, hw'⟩ := hw'
  obtain rfl : Z = Z' := Finset.coe_injective (hZ.symm.trans hZ')
  have h1 : ∀ a ∈ Z, z ≠ (a : ℂ) := fun a ha => by
    obtain ⟨i, rfl⟩ := hZ.superset ha
    exact hb i
  exact hw.eq_of_eq hw' h hz h1 h1

end

/-- **The listed ends of a disc** are known from the open half plane. -/
theorem IsEndDisc.unique (h : IsSetting 𝒯 L R V) (hT : T.IsSame T') {k k' : ℕ} {b : Fin k → ℝ}
    {b' : Fin k' → ℝ} {e : Fin k → ι} {e' : Fin k' → ι} (hb : StrictMono b) (hb' : StrictMono b')
    (hw : IsEndDisc T L R V b c e w) (hw' : IsEndDisc T' L R V b' c' e' w')
    (heq : ∀ z : ℍ, w z = w' z) :
    c' = c ∧ (⟨k', b', e'⟩ : Σ k, (Fin k → ℝ) × (Fin k → ι)) = ⟨k, b, e⟩ := by
  obtain ⟨-, Z, E, hZ, hE, hw⟩ := hw
  obtain ⟨-, Z', E', hZ', hE', hw'⟩ := hw'
  obtain ⟨rfl, hc, hEE⟩ := hw.unique h hT hw' heq
  obtain rfl : k' = k := by
    have h1 := Nat.card_range_of_injective hb.injective
    rw [hZ, ← hZ', Nat.card_range_of_injective hb'.injective] at h1
    simpa using h1
  obtain rfl : b' = b := (hb'.range_inj hb).1 (hZ'.trans hZ.symm)
  obtain rfl : e' = e := funext fun i => by
    rw [← hE, ← hE', hEE _ (Finset.mem_coe.1 (hZ ▸ mem_range_self i))]
  exact ⟨hc, rfl⟩

end KnotContact.Compactness
