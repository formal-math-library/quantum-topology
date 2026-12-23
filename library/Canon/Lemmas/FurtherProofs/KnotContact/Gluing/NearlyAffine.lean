/-
Symmetries that carry discs nearly to a disc nearly fix infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chains
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.OnePositiveEnd
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular

/-!
# Nearly affine symmetries

Möbius transformations that carry discs nearly to a disc with a positive end at infinity are nearly
affine if the discs have one positive end, at infinity, or a second one at a puncture and the edges
on its two sides lie in disjoint cones.

## Main results

* `KnotContact.Gluing.isNearlyAffine_of_action_pos`: discs with one positive end.
* `KnotContact.Gluing.isNearlyAffine_of_hasSides`: discs with two positive ends.
-/

open Set Filter Topology Metric UpperHalfPlane

noncomputable section

namespace KnotContact.Gluing

open Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ν : Type*} {V : Cylinders ν} {k K : ℕ}
  {b : Fin k → ℝ} {c : ν} {e : Fin k → ν} {w : ℂ → Phase} {W : HalfMap} {T₀ T₁ : Target}
  {e₀ : Fin K → ν}

/-- Symmetries of discs with one positive end, at infinity, are nearly affine. -/
theorem isNearlyAffine_of_action_pos (hV : IsSetting 𝒯 L R V) (hT₀ : T₀ ∈ 𝒯) (hT₁ : T₁ ∈ 𝒯)
    (hpos : ∀ x, 0 < V.action (e₀ x)) (hW : ∀ z : ℍ, W z = w z) (hw : IsEndDisc T₁ L R V b c e w)
    (hc : 0 < V.action c) (c₀ : ν) : IsNearlyAffine (cylinderMaps T₀ L R V c₀ e₀) T₀ T₁ W := by
  intro u g s hu hs hT hconv
  choose _ v _ hv hv' using hu
  exact hV.exists_affine (fun n => ⟨hT₀, hv n⟩) (fun _ => hpos) ⟨hT₁, hw⟩ hc hv' hW hs hT hconv

/-- The same for discs with a second positive end, if the edges on its two sides lie in disjoint
cones, and the limit has its edge far left in the left one. -/
theorem isNearlyAffine_of_hasSides (hV : IsSetting 𝒯 L R V) {L₀ L₁ : Set Phase}
    (hL : Disjoint L₀ L₁) (hL₁ : ∀ x ∈ closure L₁, x.2 ≠ 0 → x ∈ L₁)
    (hcone : ∀ r > (0 : ℝ), ∀ x ∈ L₁, scaleFibre r x ∈ L₁) (hT₀ : T₀ ∈ 𝒯) (hT₁ : T₁ ∈ 𝒯)
    {i₀ : Fin K} {c₀ : ν} {A : Set HalfMap}
    (hA : ∀ u ∈ A, ∃ a w, StrictMono a ∧ IsEndDisc T₀ L R V a c₀ e₀ w ∧
      HasSides V L₀ L₁ a e₀ i₀ w ∧ ∀ z : ℍ, u z = w z)
    (hW : ∀ z : ℍ, W z = w z) (hw : IsEndDisc T₁ L R V b c e w) (hc : 0 < V.action c)
    (hleft : ∀ᶠ s : ℝ in atBot, w s ∈ L₀) : IsNearlyAffine A T₀ T₁ W := by
  intro u g s hu hs hT hconv
  choose a v _ hv hsides hv' using fun n => hA _ (hu n)
  refine exists_affine_of_eventually_lt fun M => by_contra fun hcon => ?_
  obtain ⟨φ, ξ, p, t, hφ, ht, hpt⟩ := exists_tendsto_turned hv' hW hconv (not_eventually.1 hcon)
  have hmem : ∀ n, T₀.scale (s (φ n))⁻¹ ∈ 𝒯 := fun n =>
    hV.isFamily.scale_mem _ hT₀ _ (inv_pos.2 (hs (φ n)))
  choose hinj Z e' hZ he' hv₁ using fun n =>
    (hv (φ n)).comp_affine hV hT₀ (ht n) (p n) (hs (φ n))
  obtain ⟨-, Z', e'', -, -, hw'⟩ := hw
  obtain ⟨D, hD, hcurve, h1⟩ := hw'.exists_turned hV hT₁ hc ξ
  obtain ⟨ψ, S, hψ, hS, hlim⟩ := hV.exists_subseq_sdiff hmem hv₁ (fun n => by
    rw [← sum_eq_sum_of_range_eq (hinj n) (hZ n) (he' n) V.action,
      ← sum_eq_sum_of_range_eq (hinj n) (hZ n) (he' n) fun i => |V.action i|]) hcurve hpt
  have hφψ := (hφ.comp hψ).tendsto_atTop
  have hfin : (D \ S)ᶜ.Finite := by
    rw [compl_sdiff]
    exact S.finite_toSet.union hD
  -- the second positive end tends to the origin
  have hend : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ n in atTop,
      |(a (φ (ψ n)) i₀ - p (ψ n)) / t (ψ n)| < r := by
    filter_upwards [h1, eventually_forall_norm_ne hfin, self_mem_nhdsWithin] with r h1 h2 hr
    obtain ⟨h3, h4⟩ := hV.tendsto_halfAction_sdiff (fun n => hmem (ψ n)) hT₁
      ⟨hT.1.comp hφψ, hT.2.comp hφψ⟩ (fun n => hv₁ (ψ n)) hcurve hS hlim (x := 0) hr
        fun z hz => by_contra fun hzD => h2 z hzD (by simpa using hz)
    filter_upwards [h3, h4.eventually_lt_const h1] with n h3 h4
    by_contra hcon
    refine h4.not_ge ((hv₁ _).halfAction_nonneg hV (hmem _) hr (fun x hx hxr => ?_) h3)
    obtain ⟨i, rfl⟩ : x ∈ range _ := hZ (ψ n) ▸ Finset.mem_coe.2 hx
    rw [he']
    rcases eq_or_ne i i₀ with rfl | hi
    · exact (hcon (by simpa using hxr)).elim
    · exact ((hsides 0).action_pos i hi).le
  -- right of it the edge is in `L₁`
  have hturn : Tendsto (fun y : ℝ => ξ - y⁻¹) (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_left _ ξ (tendsto_neg_atTop_atBot.comp tendsto_inv_nhdsGT_zero)
  obtain ⟨y, ⟨hy, hy'⟩, hy0⟩ := (((hturn.eventually hleft).and
    (eventually_forall_norm_ne hfin)).and self_mem_nhdsWithin).exists
  have hyD : (y : ℂ) ∈ D \ S := by_contra fun h => hy' _ h (Complex.norm_of_nonneg (le_of_lt hy0))
  have hyU : (y : ℂ) ∈ upperHalf := by simp [upperHalf]
  obtain ⟨r, hr, hry⟩ := (hend.and (nhdsWithin_le_nhds (gt_mem_nhds hy0))).exists
  obtain ⟨ρ, hρ, hρ'⟩ := hS y hyD.2
  have hcl : w (ξ - (y : ℂ)⁻¹) ∈ closure L₁ := by
    refine mem_closure_of_tendsto (hlim.tendstoLocallyUniformlyOn.tendsto_at ⟨hyD, hyU⟩) ?_
    filter_upwards [hr, hρ'] with n hn hn'
    have h2 : (p (ψ n) + t (ψ n) * y : ℂ) = (p (ψ n) + t (ψ n) * y : ℝ) := by push_cast; rfl
    rw [h2]
    refine hcone _ (hs _) _ ((hsides _).right _ ?_ fun i hi => ?_)
    · have h3 := ((le_abs_self _).trans_lt hn).trans hry
      rw [div_lt_iff₀ (ht _)] at h3
      linarith
    · refine hn' ((a (φ (ψ n)) i - p (ψ n)) / t (ψ n)) ?_ ?_
      · exact Finset.mem_coe.1 (hZ (ψ n) ▸ mem_range_self i)
      · rw [← hi, add_sub_cancel_left, mul_div_cancel_left₀ _ (ht _).ne']
        exact mem_ball_self hρ
  refine disjoint_left.1 hL hy ?_
  push_cast
  exact hL₁ _ hcl (hcurve.mapsTo ⟨hyD.1, hyU⟩)

end KnotContact.Gluing
