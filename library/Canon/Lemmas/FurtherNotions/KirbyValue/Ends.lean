/-
The ends of the arcs of a cut are attached to the coupons of the picture.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.ArcSystem
import Canon.Lemmas.FurtherNotions.KirbyValue.Coupons

/-!
# The ends of the arcs

When all 1-handles are upright, the ends of the arcs of a cut lie on the bases of the coupons and
leave them radially.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsArc.exists_base`: the place of an end.
-/

open Set Function Metric Topology TopologicalSpace Skein Filter RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The differential of the reflection is the reflection. -/
theorem fderiv_mirror (e : Bool) (v w : Space) : fderiv ℝ (mirror e) v w = mirror e w := by
  let L : Space →ₗ[ℝ] Space :=
    { toFun := mirror e
      map_add' := fun v w => by
        rw [← sub_neg_eq_add, mirror_sub, ← neg_one_smul ℝ w, mirror_smul, neg_one_smul,
          sub_neg_eq_add]
      map_smul' := mirror_smul e }
  exact DFunLike.congr_fun (L.toContinuousLinearMap.hasFDerivAt (x := v)).fderiv w

/-- The differential of an upright foot. -/
theorem IsUprightFoot.fderiv_apply {φ : AttachingMap} {e : Bool} {r₀ : ℝ}
    (hφ : IsUprightFoot φ e r₀) {v : Space} (hv : ‖v‖ < 2) (w : Space) :
    fderiv ℝ (φ e) v w = r₀ • mirror e w := by
  have h1 : φ e =ᶠ[𝓝 v] fun v => φ e 0 + r₀ • mirror e v := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with v' hv'
    exact hφ.2 v' (mem_closedBall_zero_iff.2 hv'.le)
  have h2 : DifferentiableAt ℝ (mirror e) v := (contDiff_mirror e).differentiable (by simp) v
  rw [h1.fderiv_eq, fderiv_const_add, fderiv_fun_const_smul h2, smul_apply,
    fderiv_mirror]

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {i : Fin n} {a b : ℝ} {F N : ℝ → Space}

/-- **The ends of the arcs.**  The end `e` of an arc lies on a base of the coupon of a foot and
leaves it radially, with its framing towards the viewer. -/
theorem IsArc.exists_base (hg : V.IsStraight ρ g) (h : V.IsArc ρ g i a b F N)
    (hH : (V.hidden ρ g i).Nonempty) (hup : ∀ φ ∈ V.region.feet, IsUpright φ) (e : Bool) :
    ∃ φ ∈ V.region.feet, ∃ d top, ∃ x ∈ Ioo (0 : ℝ) 1,
      F (if e then b else a) = φ d (couponSquare (ρ φ d) d (x, level top)) ∧
      (∃ c > (0 : ℝ), -outward e • deriv F (if e then b else a) =
        c • couponSquare (ρ φ d) false (x, level top)) ∧ N (if e then b else a) 1 < 0 := by
  set y := if e then b else a with hy
  have hyH : y ∈ V.hidden ρ g i := by
    rw [hy]
    split_ifs
    exacts [(h.mem_hidden hH).2, (h.mem_hidden hH).1]
  have hyI : y ∈ Icc a b := by
    rw [hy]
    split_ifs
    exacts [right_mem_Icc.2 h.lt.le, left_mem_Icc.2 h.lt.le]
  obtain ⟨k, hk, hk0, hk1, hk2⟩ := h.isArcPoint y hyI e
    (fun he => by simpa [hy, he] using h.lt) (fun he => by simpa [hy, he] using h.lt)
  obtain h1 | ⟨φ, hφ, d, v, hv, hkv⟩ := hk.isOuter hg
  · exact absurd h1 (hyH _ hk.eventually_lift.self_of_nhds.2)
  obtain ⟨κ, h1, h2, h3, h4, h5, ⟨a₁, -, h6, h7⟩, b₂, hb₂, a₂, h8⟩ :=
    hg.exists_radial_lift hφ hv hk.eventually_lift hkv
  obtain ⟨r₀, hr₀, hφr⟩ := hup φ hφ
  have hρ := hg.isCut.mem φ hφ d
  have hv2 : v 2 ≠ 0 := fun h => (abs_nonneg (v 0)).not_gt (by simpa [h] using h5)
  obtain ⟨top, htop⟩ : ∃ top, 0 < outward top * v 2 := by
    rcases lt_or_gt_of_ne hv2 with h | h
    · exact ⟨false, by simpa [outward] using h⟩
    · exact ⟨true, by simpa [outward] using h⟩
  obtain ⟨x, hx, hxv⟩ := exists_couponSquare_eq (by linarith [hρ.1]) d hv h4 h5 htop
  have hD : ∀ w, fderiv ℝ k (y, 0) w = r₀ • mirror d (fderiv ℝ κ (y, 0) w) := fun w => by
    have h9 : φ d ∘ κ =ᶠ[𝓝 (y, 0)] k := h3
    rw [← h9.fderiv_eq, fderiv_comp _
      ((V.region.isFeet.contDiff φ hφ d).contDiffAt.differentiableAt (by simp))
      (h1.differentiableAt (by simp)), ContinuousLinearMap.comp_apply, h2,
      IsUprightFoot.fderiv_apply ⟨hr₀, hφr d⟩ (hv.trans_lt hρ.2)]
  have hm : mirror d v = couponSquare (ρ φ d) false (x, level top) := by
    rw [← hxv, couponSquare_eq, mirror_mirror]
  refine ⟨φ, hφ, d, top, x, hx, by rw [← hk0, hkv, hxv], ⟨-outward e * (r₀ * a₁), ?_, ?_⟩, ?_⟩
  · cases e
    · obtain ⟨z, hz1, hz2, hz3⟩ := ((h7.filter_mono (side_le false y)).and
        (hk.eventually_mem_cut.and (self_mem_nhdsWithin : Ioi y ∈ 𝓝[>] y))).exists
      have h9 : 0 < a₁ := (pos_iff_pos_of_mul_pos (hz1.1 hz2)).2 (sub_pos.2 hz3)
      simpa [outward] using mul_pos hr₀ h9
    · obtain ⟨z, hz1, hz2, hz3⟩ := ((h7.filter_mono (side_le true y)).and
        (hk.eventually_mem_cut.and (self_mem_nhdsWithin : Iio y ∈ 𝓝[<] y))).exists
      have h9 : a₁ < 0 := (neg_iff_neg_of_mul_pos (hz1.1 hz2)).2 (sub_neg.2 hz3)
      simpa [outward] using mul_neg_of_pos_of_neg hr₀ h9
  · rw [← hk1, hD, h6, mirror_smul, hm, smul_smul, smul_smul, mul_assoc]
  · rw [← hk2, hD, h8, mirror_sub, mirror_smul]
    simpa [mirror, h4] using mul_pos hr₀ hb₂

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
