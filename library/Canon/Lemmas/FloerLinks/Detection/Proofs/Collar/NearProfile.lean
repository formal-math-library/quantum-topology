/-
Lemmas only: the planar functions of a sheet parallel to a part of the edge on its near side.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Profile
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The near side of a parallel sheet in the plane

At depth `w > 0` under the sheet over the ledge height `g` the width is at most the product of the
gauge and the height exactly when `profile k w ≤ g`.  For small `k` this cuts an interval out of
each level: between two roots near the sheet and near the edge.  The mixed suture function is
nonnegative exactly below the line `η * (g - w) = 4 * w * s`.

## Main definitions

* `FloerLinks.Detection.Collar.profile`

## Main results

* `FloerLinks.Detection.Collar.width_le_iff`, `mixed_eq`
* `FloerLinks.Detection.Collar.profile_le_iff_mem_Icc`, `exists_roots`
-/

noncomputable section

open Set Filter Topology

namespace FloerLinks.Detection.Collar

/-- The least ledge height over which a depth below the sheet lies in the cut. -/
def profile (k w : ℝ) : ℝ := w + k * ((w ^ 2)⁻¹ + 4)

variable {k η ε g s w w₁ w₂ c d : ℝ}

/-- The gauge is even. -/
theorem gauge_neg (u : ℝ) : gauge (-u) = gauge u := by simp [gauge]

/-- The lift is odd. -/
theorem lift_neg (u : ℝ) : lift (-u) = -lift u := by simp [lift, neg_div]

/-- On the profile the gauge times the height above the depth is the width. -/
theorem gauge_mul_profile (hη : 0 < η) (hw : 0 < w) :
    gauge (-w) * (η * (profile (ε / (16 * η)) w - w)) = ε := by
  rw [gauge_neg, gauge, profile]
  field_simp
  ring

/-- A depth lies in the cut exactly when the ledge is at least the profile. -/
theorem width_le_iff (hη : 0 < η) (hw : 0 < w) :
    ε ≤ gauge (-w) * (η * (g - w)) ↔ profile (ε / (16 * η)) w ≤ g := by
  rw [← gauge_mul_profile (ε := ε) hη hw, mul_le_mul_iff_of_pos_left (gauge_pos (by linarith)),
    mul_le_mul_iff_of_pos_left hη, sub_le_sub_iff_right, gauge_mul_profile hη hw]

/-- A depth lies on the edge of the cut exactly when the ledge is the profile. -/
theorem width_eq_iff (hη : 0 < η) (hw : 0 < w) :
    gauge (-w) * (η * (g - w)) = ε ↔ g = profile (ε / (16 * η)) w := by
  refine ⟨fun h => ?_, fun h => h ▸ gauge_mul_profile hη hw⟩
  exact sub_left_inj.1 (mul_left_cancel₀ hη.ne' (mul_left_cancel₀
    (gauge_pos (neg_ne_zero.2 hw.ne')).ne' (h.trans (gauge_mul_profile hη hw).symm)))

/-- The mixed expression of gauge and lift, factored. -/
theorem mixed_eq : gauge (-w) * s + η * (g - w) * lift (-w) =
    4 * w / (1 + 4 * w ^ 2) * (4 * w * s - η * (g - w)) := by
  rw [gauge_neg, lift_neg, gauge, lift]
  field_simp
  ring

/-- The mixed expression is nonnegative exactly from a slope on. -/
theorem mixed_nonneg_iff (hw : 0 < w) :
    0 ≤ gauge (-w) * s + η * (g - w) * lift (-w) ↔ η * (g - w) ≤ 4 * w * s := by
  rw [mixed_eq, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

/-- The mixed expression is nonpositive exactly up to a slope. -/
theorem mixed_nonpos_iff (hw : 0 < w) :
    gauge (-w) * s + η * (g - w) * lift (-w) ≤ 0 ↔ 4 * w * s ≤ η * (g - w) := by
  rw [mixed_eq, mul_nonpos_iff_pos_imp_nonpos]
  have : 0 < 4 * w / (1 + 4 * w ^ 2) := by positivity
  exact ⟨fun h => sub_nonpos.1 (h.1 this), fun h => ⟨fun _ => sub_nonpos.2 h, fun _ => this.le⟩⟩

/-- The profile exceeds the depth. -/
theorem lt_profile (hk : 0 < k) (w : ℝ) : w < profile k w := by
  have : 0 < k * ((w ^ 2)⁻¹ + 4) := by positivity
  rw [profile]
  linarith

/-- The profile is continuous at positive depths. -/
theorem continuousOn_profile : ContinuousOn (profile k) (Ioi 0) :=
  continuousOn_id.add ((((continuousOn_id.pow 2).inv₀ fun _ hw =>
    (pow_pos (mem_Ioi.1 hw) 2).ne').add continuousOn_const).const_smul k)

/-- Through two depths of one level the profile factors. -/
theorem profile_sub_eq (h₁ : 0 < w₁) (h₁₂ : w₁ < w₂) (e₁ : profile k w₁ = g)
    (e₂ : profile k w₂ = g) (hw : 0 < w) :
    profile k w - g =
      (w - w₁) * (w - w₂) * (((w₁ + w₂) * w + w₁ * w₂) / ((w₁ + w₂) * w ^ 2)) := by
  have h₂ := h₁.trans h₁₂
  have hk : ∀ v, 0 < v → profile k v - g = ((v - g) * v ^ 2 + k * (1 + 4 * v ^ 2)) / v ^ 2 :=
    fun v hv => by rw [profile]; field_simp; ring
  have q₁ := (div_eq_zero_iff.1 ((hk w₁ h₁).symm.trans (sub_eq_zero.2 e₁))).resolve_right
    (pow_pos h₁ 2).ne'
  have q₂ := (div_eq_zero_iff.1 ((hk w₂ h₂).symm.trans (sub_eq_zero.2 e₂))).resolve_right
    (pow_pos h₂ 2).ne'
  have hb : w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2 = (g - 4 * k) * (w₁ + w₂) :=
    mul_left_cancel₀ (sub_ne_zero.2 h₁₂.ne) (by linear_combination q₁ - q₂)
  rw [hk w hw, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (w ^ 2 * (-w₁ ^ 2 + w ^ 2)) * hb + (w ^ 2 * (w₁ + w₂)) * q₁

/-- Between two depths of one level the profile stays below it, outside it is above. -/
theorem profile_le_iff_mem_Icc (h₁ : 0 < w₁) (h₁₂ : w₁ < w₂) (e₁ : profile k w₁ = g)
    (e₂ : profile k w₂ = g) (hw : 0 < w) : profile k w ≤ g ↔ w ∈ Icc w₁ w₂ := by
  have h₂ := h₁.trans h₁₂
  have ht : 0 < ((w₁ + w₂) * w + w₁ * w₂) / ((w₁ + w₂) * w ^ 2) := by positivity
  rw [← sub_nonpos, profile_sub_eq h₁ h₁₂ e₁ e₂ hw]
  refine ⟨fun h => ?_, fun h => mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h.1) (sub_nonpos.2 h.2)) ht.le⟩
  have := nonpos_of_mul_nonpos_left h ht
  constructor <;> by_contra hh <;> rw [not_le] at hh <;> nlinarith

/-- A level is reached at no third depth. -/
theorem profile_eq_iff (h₁ : 0 < w₁) (h₁₂ : w₁ < w₂) (e₁ : profile k w₁ = g)
    (e₂ : profile k w₂ = g) (hw : 0 < w) : profile k w = g ↔ w = w₁ ∨ w = w₂ := by
  refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> assumption⟩
  have h0 := profile_sub_eq h₁ h₁₂ e₁ e₂ hw
  rw [h, sub_self, eq_comm, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at h0
  have h₂ := h₁.trans h₁₂
  exact h0.resolve_right (by positivity)

/-- Below a level reached at two inner depths the profile has a root on each side of them. -/
theorem exists_roots (hk : 0 < k) (hc : 0 < c) (hcd : c ≤ d) (hd : d < g)
    (hcg : profile k c < g) (hdg : profile k d < g) :
    ∃ w₁ w₂, 0 < w₁ ∧ w₁ < c ∧ d < w₂ ∧ w₂ < g ∧ profile k w₁ = g ∧ profile k w₂ = g := by
  have hd0 := hc.trans_le hcd
  obtain ⟨x, hx, hxc, hxg⟩ : ∃ x > 0, x ≤ c ∧ g < profile k x := by
    have hg : 0 < g := hd0.trans hd
    refine ⟨min c (min 1 (k / g)), lt_min hc (lt_min one_pos (div_pos hk hg)),
      min_le_left _ _, ?_⟩
    set x := min c (min 1 (k / g))
    have hx : 0 < x := lt_min hc (lt_min one_pos (div_pos hk hg))
    have hx1 : x ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hxk : g * x ≤ k := by
      have : x ≤ k / g := (min_le_right _ _).trans (min_le_right _ _)
      rwa [le_div_iff₀ hg, mul_comm] at this
    have h1 : g ≤ k * (x ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx 2)]
      nlinarith [mul_le_mul_of_nonneg_left hx1 (mul_nonneg hg.le hx.le)]
    rw [profile, mul_add]
    linarith
  obtain ⟨w₁, ⟨hw₁, hw₁c⟩, e₁⟩ := intermediate_value_Ioo' hxc
    (continuousOn_profile.mono fun v hv => hx.trans_le hv.1) ⟨hcg, hxg⟩
  obtain ⟨w₂, ⟨hdw₂, hw₂⟩, e₂⟩ := intermediate_value_Ioo hd.le
    (continuousOn_profile.mono fun v hv => hd0.trans_le hv.1) ⟨hdg, lt_profile hk g⟩
  exact ⟨w₁, w₂, hx.trans hw₁, hw₁c, hdw₂, hw₂, e₁, e₂⟩

/-- For small widths the profile at a depth below a level stays below it. -/
theorem eventually_profile_lt (h : w < g) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), profile (ε / (16 * η)) w < g := by
  have h0 : Tendsto (fun ε => profile (ε / (16 * η)) w) (𝓝 0) (𝓝 w) := by
    have : Continuous fun ε => profile (ε / (16 * η)) w := by unfold profile; fun_prop
    simpa [profile] using this.tendsto 0
  exact (h0.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds h)

/-- On its rise above the edge the ledge has a continuous inverse. -/
theorem exists_ledge_inverse : ∃ f : ℝ → ℝ, Continuous f ∧
    ∀ v ∈ Icc (0 : ℝ) (1 / 2), f v ∈ Icc (-1 / 2 : ℝ) 0 ∧ ledge (f v) = v := by
  have hI : Icc (-1 / 2 : ℝ) 0 ⊆ Icc (-1) 0 := Icc_subset_Icc_left (by norm_num)
  have hmap : MapsTo ledge (Icc (-1 / 2) 0) (Icc 0 (1 / 2)) := fun v hv =>
    ⟨ledge_neg_half ▸ monotone_ledge hv.1, (le_abs_self _).trans (abs_ledge_le v)⟩
  have hbij : Function.Bijective (hmap.restrict ledge _ _) := by
    refine ⟨fun v v' h => Subtype.ext (strictMonoOn_ledge.injOn (hI v.2) (hI v'.2)
      (congrArg Subtype.val h)), fun v => ?_⟩
    obtain ⟨u, hu, huv⟩ := intermediate_value_Icc (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
      contDiff_ledge.continuous.continuousOn
      (show (v : ℝ) ∈ Icc (ledge (-1 / 2)) (ledge 0) by
        rw [ledge_neg_half, ledge_of_nonneg le_rfl]; exact v.2)
    exact ⟨⟨u, hu⟩, Subtype.ext huv⟩
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (contDiff_ledge.continuous.continuousOn.mapsToRestrict hmap)
  refine ⟨IccExtend (by norm_num : (0 : ℝ) ≤ 1 / 2) fun v => (e.symm v : ℝ),
    (continuous_subtype_val.comp e.symm.continuous).Icc_extend', fun v hv => ?_⟩
  rw [IccExtend_of_mem _ _ hv]
  exact ⟨(e.symm _).2, congrArg Subtype.val (e.apply_symm_apply ⟨v, hv⟩)⟩

end FloerLinks.Detection.Collar

end
