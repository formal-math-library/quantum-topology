/-
Maps that are cylinders over near chords near the origin and near infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ChordCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DefectSize
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LimitFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearLifts
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Decaying

/-!
# Joined cylinders

The lower and the upper data of a cobordism near the trivial one have chords near each chord of
the limit.  The cylinder over the lower chord is holomorphic near the origin and that over the upper
chord near infinity, and between two half circles both are near the cylinder over the chord of the
limit.  So they are joined there to a map which is nearly holomorphic.

## Main results

* `KnotContact.exists_joined_maps`: homogeneous maps that have one limit are joined.
* `KnotContact.IsNearTrivial.exists_joined`: the cylinders are joined.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness
open Gluing (IsConicMap defect defectSize endWeight jetDist join)
open ScaledHalfPlane (IsMarking area scale)

section Limits

/-- Points that converge, as constant maps. -/
theorem IsSmoothLimit.of_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} (hA : IsOpen A) {a : ℕ → F} {a₀ : F}
    (h : Tendsto a atTop (𝓝 a₀)) : IsSmoothLimit A (fun n _ => a n) fun _ => a₀ :=
  ⟨hA, fun _ => contDiffOn_const, contDiffOn_const,
    (tendstoSmoothlyOn_iff hA contDiffOn_const).2 fun x _ k => by
      rcases eq_or_ne k 0 with rfl | hk
      · simp only [iteratedFDerivWithin_zero_eq_comp]
        exact ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto _).comp
          (h.comp tendsto_fst)
      · simpa [iteratedFDerivWithin_const_of_ne hk] using tendsto_const_nhds⟩

/-- The plane without the lower half of the imaginary axis. -/
private def slitDomain : Set ℂ :=
  (fun z => -Complex.I * z) ⁻¹' Complex.slitPlane

private theorem isOpen_slitDomain : IsOpen slitDomain :=
  Complex.isOpen_slitPlane.preimage (by fun_prop)

private theorem contDiffOn_halfLog : ContDiffOn ℝ ∞ halfLog slitDomain := fun z hz =>
  ((((analyticAt_clog hz).contDiffAt.comp z (contDiffAt_const.mul contDiffAt_id)).add
    contDiffAt_const).restrict_scalars ℝ).contDiffWithinAt

private theorem contDiff_flowCylinder :
    ContDiff ℝ ∞ fun a : Phase × ℝ × ℂ => flowCylinder a.1 a.2.1 a.2.2 := by
  have h1 : ContDiff ℝ ∞ fun a : Phase × ℝ × ℂ => a.2.2.im :=
    Complex.imCLM.contDiff.comp (by fun_prop)
  have h2 : ContDiff ℝ ∞ fun a : Phase × ℝ × ℂ => a.2.2.re :=
    Complex.reCLM.contDiff.comp (by fun_prop)
  unfold flowCylinder
  fun_prop

/-- **Cylinders over segments that converge** do so, too. -/
private theorem isSmoothLimit_flowCylinder {x : ℕ → Phase} {x₀ : Phase} {T : ℕ → ℝ} {T₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hT : Tendsto T atTop (𝓝 T₀)) :
    IsSmoothLimit slitDomain (fun n z => flowCylinder (x n) (T n) (halfLog z))
      fun z => flowCylinder x₀ T₀ (halfLog z) :=
  ((IsSmoothLimit.of_tendsto isOpen_slitDomain hx).prodMk
    ((IsSmoothLimit.of_tendsto isOpen_slitDomain hT).prodMk
      (.const isOpen_slitDomain contDiffOn_halfLog))).comp_left contDiff_flowCylinder

/-- Maps that converge, moved by diffeomorphisms of space that tend to the identity. -/
theorem IsSmoothLimit.lift {D : Set ℂ} {W : ℕ → ℂ → Phase} {V : ℂ → Phase} (h : IsSmoothLimit D W V)
    {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
    (hφ : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id) :
    IsSmoothLimit D (fun n z => cotangentLift (φ n) (W n z)) V :=
  IsSmoothLimit.comp ⟨isOpen_univ, fun n => (contDiff_cotangentLift (φ n)).contDiffOn,
    contDiff_id.contDiffOn, tendstoSmoothlyOn_cotangentLift hφ⟩ h (fun _ => mapsTo_univ _ _)
      (mapsTo_univ _ _)

/-- Maps that converge with their derivatives are near their limit on compact sets. -/
theorem eventually_jetDist_le {D A : Set ℂ} {W : ℕ → ℂ → Phase} {V : ℂ → Phase}
    (h : IsSmoothLimit D W V) (hA : IsCompact A) (hAD : A ⊆ D ∩ upperHalf)
    (h0 : ∀ z ∈ A, (V z).2 ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z ∈ A, jetDist ‖z‖ V (W n) z ≤ η := by
  refine eventually_forall_of_isCompact hA fun z hz => ?_
  have hle : atTop ×ˢ 𝓝[A] z ≤ atTop (α := ℕ) ×ˢ 𝓝[D] z :=
    prod_mono le_rfl (nhdsWithin_mono z fun y hy => (hAD hy).1)
  have hd (f : ℂ → Phase) (hf : ContDiffOn ℝ ∞ f D) {y : ℂ} (hy : y ∈ A) :
      fderivWithin ℝ f upperHalf y = fderiv ℝ f y :=
    fderivWithin_eq_fderiv (ScaledHalfPlane.uniqueDiffOn_upperHalf y (hAD hy).2)
      ((hf.contDiffAt (h.isOpen.mem_nhds (hAD hy).1)).differentiableAt (by simp))
  have h1 (F : ℕ → ℂ → Phase) (hF : IsSmoothLimit D F V) :
      Tendsto (fun y : ℕ × ℂ => F y.1 y.2) (atTop ×ˢ 𝓝[A] z) (𝓝 (V z)) ∧
        Tendsto (fun y : ℕ × ℂ => fderiv ℝ (F y.1) y.2) (atTop ×ˢ 𝓝[A] z) (𝓝 (fderiv ℝ V z)) := by
    have h2 := hF.tendsto.tendstoLocallyUniformlyOn
    have h3 := hF.fderiv.tendsto.tendstoLocallyUniformlyOn
    rw [inter_univ] at h2 h3
    exact ⟨(tendsto_prod_nhdsWithin h2 hF.contDiffOn_lim.continuousOn (hAD hz).1).mono_left hle,
      (tendsto_prod_nhdsWithin h3 hF.fderiv.contDiffOn_lim.continuousOn (hAD hz).1).mono_left hle⟩
  obtain ⟨h2, h3⟩ := h1 W h
  obtain ⟨h4, h5⟩ := h1 (fun _ => V) (.const h.isOpen h.contDiffOn_lim)
  have h6 := h3.sub h5
  rw [sub_self] at h6
  have h7 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Phase →L[ℝ] E) :
      Tendsto (fun y : ℕ × ℂ => ‖B.comp (fderiv ℝ (W y.1) y.2 - fderiv ℝ V y.2)‖)
        (atTop ×ˢ 𝓝[A] z) (𝓝 0) := by
    have h8 : Continuous fun M : ℂ →L[ℝ] Phase => ‖B.comp M‖ :=
      (continuous_const.clm_comp continuous_id).norm
    simpa [Function.comp_def] using (h8.tendsto 0).comp h6
  have h8 := h4.snd_nhds.norm.inv₀ (norm_ne_zero_iff.2 (h0 z hz))
  have h9 := ((h2.fst_nhds.sub h4.fst_nhds).norm.add
    (h8.mul (h2.snd_nhds.sub h4.snd_nhds).norm)).add
      ((tendsto_snd.mono_right nhdsWithin_le_nhds).norm.mul ((h7 (.fst ℝ Space Space)).add
        (h8.mul (h7 (.snd ℝ Space Space)))))
  simp only [sub_self, norm_zero, mul_zero, add_zero] at h9
  filter_upwards [h9.eventually_le_const hη, tendsto_snd.eventually eventually_mem_nhdsWithin] with
    y hy hyA
  rw [jetDist, relDist, hd _ (h.contDiffOn _) hyA, hd _ h.contDiffOn_lim hyA]
  exact hy

end Limits

section Conic

variable {L L' : Set Phase} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase} {V W : ℂ → Phase}
  {κ κ' η : ℝ}

theorem _root_.KnotContact.Gluing.IsConicMap.differentiableWithinAt (hV : IsConicMap L V κ) {z : ℂ}
    (hz : z ∈ upperHalf) (h0 : z ≠ 0) : DifferentiableWithinAt ℝ V upperHalf z :=
  (ScaledHalfPlane.contDiffWithinAt_of_sdiff (X := {0}) (by simpa using hV.contDiffOn)
    ⟨hz, by simpa using h0⟩).differentiableWithinAt (by simp)

/-- If two conic maps are near each other on the half circle, then they are so everywhere, up to
scalings. -/
theorem exists_jetDist_scale_le (hV : IsConicMap L V κ) (hW : IsConicMap L W κ')
    (h : ∀ z ∈ upperHalf, ‖z‖ = 1 → jetDist ‖z‖ V W z ≤ η) {z : ℂ} (hz : z ∈ upperHalf)
    (h0 : z ≠ 0) : ∃ s : ℝ, 0 < s ∧ jetDist ‖z‖ (fun y => scaleFibre s (V y)) W z ≤ η := by
  have ht : 0 < ‖z‖ := norm_pos_iff.2 h0
  have ht' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hm {y : ℂ} (hy : y ∈ upperHalf) : (y - (0 : ℝ)) / ‖z‖ ∈ upperHalf :=
    ScaledHalfPlane.mapsTo_affine ht 0 hy
  have hne {y : ℂ} (hy : y ≠ 0) : (y - (0 : ℝ)) / ‖z‖ ≠ 0 := by simpa using ⟨hy, h0⟩
  have hmul {U : ℂ → Phase} {α : ℝ} (hU : IsConicMap L U α) :
      ∀ᶠ y in 𝓝[upperHalf] z, U y = scaleFibre (‖z‖ ^ α) (U ((y - (0 : ℝ)) / ‖z‖)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with
      y hy hy0
    rw [← hU.map_mul _ ht _ (hm hy) (hne hy0), Complex.ofReal_zero, sub_zero, mul_div_cancel₀ _ ht']
  refine ⟨‖z‖ ^ (κ' - κ), by positivity, ?_⟩
  rw [Gluing.jetDist_congr hz (hmul hW) ((hmul hV).mono fun y hy => ?_),
    Gluing.jetDist_comp_affine (by positivity) ht 0 hz
      (hV.differentiableWithinAt (hm hz) (hne h0)) (hW.differentiableWithinAt (hm hz) (hne h0)),
    div_self ht.ne']
  · have h1 : ‖(z - (0 : ℝ)) / ‖z‖‖ = 1 := by simp [h0]
    exact h1 ▸ h _ (hm hz) h1
  · rw [hy, scaleFibre_scaleFibre, ← Real.rpow_add ht, sub_add_cancel]

/-- **Conic maps that converge are joined** between the half circles of radius one and two. -/
theorem exists_joined_maps (hL : IsLagrangianCone L) (hN : IsRetraction L N) (hV : IsConicMap L V κ)
    {W W' : ℕ → ℂ → Phase} {α α' : ℕ → ℝ} (hW : ∀ n, IsConicMap L (W n) (α n))
    (hW' : ∀ n, IsConicMap L (W' n) (α' n))
    (h : ∀ r η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z ∈ upperHalf, 1 ≤ ‖z‖ → ‖z‖ ≤ r →
      jetDist ‖z‖ V (W n) z ≤ η ∧ jetDist ‖z‖ V (W' n) z ≤ η) :
    ∃ u : ℕ → ℂ → Phase, (∀ n, ContDiffOn ℝ ∞ (u n) (upperHalf \ {0})) ∧
      (∀ n, ∀ s : ℝ, s ≠ 0 → u n s ∈ L) ∧
      (∀ᶠ n in atTop, ∀ z : ℂ, (‖z‖ ≤ 1 → u n z = W n z) ∧ (2 ≤ ‖z‖ → u n z = W' n z)) ∧
      ∀ r η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ z ∈ upperHalf, 1 ≤ ‖z‖ → ‖z‖ ≤ r →
        jetDist ‖z‖ V (u n) z ≤ η := by
  classical
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hb1 (z : ℂ) (hz : ‖z‖ ≤ 1) : b z = 1 := b.one_of_mem_closedBall (by simpa using hz)
  have hb0 (z : ℂ) (hz : 2 ≤ ‖z‖) : b z = 0 := b.zero_of_le_dist (by simpa using hz)
  obtain ⟨B, hB⟩ := hV.exists_bound
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ w, ‖w‖ * ‖fderiv ℝ b w‖ ≤ A := by
    have hc : Continuous fun w : ℂ => ‖w‖ * ‖fderiv ℝ b w‖ :=
      continuous_norm.mul (hb.continuous_fderiv (by simp)).norm
    obtain ⟨A, hA⟩ := hc.bounded_above_of_compact_support
      (b.hasCompactSupport.fderiv (𝕜 := ℝ)).norm.mul_left
    exact ⟨A, fun w => (le_abs_self _).trans (hA w)⟩
  obtain ⟨ρ₁, hρ₁, M, hM⟩ := hN.exists_jetDist_join_le B (max B A)
  obtain ⟨ρ₂, hρ₂, hjoin⟩ := hN.exists_join_mem hL B
  let P (n : ℕ) : Prop := ∀ z ∈ upperHalf, 1 ≤ ‖z‖ → ‖z‖ ≤ 2 →
    jetDist ‖z‖ V (W n) z ≤ min ρ₁ ρ₂ ∧ jetDist ‖z‖ V (W' n) z ≤ min ρ₁ ρ₂
  have hP : ∀ᶠ n in atTop, P n := h 2 _ (lt_min hρ₁ hρ₂)
  have key {n : ℕ} {z : ℂ} {η : ℝ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) (hη : η ≤ ρ₁)
      (h1 : jetDist ‖z‖ V (W n) z ≤ η ∧ jetDist ‖z‖ V (W' n) z ≤ η) :=
    hM z hz b V (W n) (W' n) ‖z‖ η (hb.differentiable (by simp) z).differentiableWithinAt
      (hV.differentiableWithinAt hz h0) ((hW n).differentiableWithinAt hz h0)
      ((hW' n).differentiableWithinAt hz h0) (hV.fibre_ne_zero z hz h0) (hB z hz h0).1
      (norm_nonneg z) ⟨b.nonneg, b.le_one⟩
      ((fderivWithin_eq_fderiv (ScaledHalfPlane.uniqueDiffOn_upperHalf z hz)
        (hb.differentiable (by simp) z) ▸ hA z).trans (le_max_right _ _))
      ((hB z hz h0).2.trans (le_max_left _ _)) hη h1.1 h1.2
  have hcases (z : ℂ) : ‖z‖ ≤ 1 ∨ 2 ≤ ‖z‖ ∨ 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 := by
    rcases le_total ‖z‖ 1 with h1 | h1
    · exact .inl h1
    · exact .inr ((le_total 2 ‖z‖).imp_right fun h2 => ⟨h1, h2⟩)
  let u (n : ℕ) : ℂ → Phase := if P n then fun z => join N (b z) (W n z) (W' n z) else V
  have hu {n : ℕ} (hn : P n) : u n = fun z => join N (b z) (W n z) (W' n z) := if_pos hn
  have hu' {n : ℕ} (hn : ¬P n) : u n = V := if_neg hn
  refine ⟨u, fun n => ?_, fun n s hs => ?_, ?_, fun r η hη => ?_⟩
  · by_cases hn : P n
    · rw [hu hn]
      refine hN.contDiffOn_join hb.contDiffOn (hW n).contDiffOn (hW' n).contDiffOn fun z hz => ?_
      have h1 := (hW n).fibre_ne_zero z hz.1 hz.2
      have h2 := (hW' n).fibre_ne_zero z hz.1 hz.2
      rcases hcases z with h3 | h3 | h3
      · exact ⟨h1, h2, by simpa [hb1 z h3] using h1⟩
      · exact ⟨h1, h2, by simpa [hb0 z h3] using h2⟩
      · obtain ⟨h4, h5, h6, -⟩ := key hz.1 hz.2 (min_le_left _ _) (hn z hz.1 h3.1 h3.2)
        exact ⟨h4, h5, h6⟩
    · exact hu' hn ▸ hV.contDiffOn
  · by_cases hn : P n
    · rw [hu hn]
      have hs' : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
      rcases hcases s with h3 | h3 | h3
      · simpa [hb1 _ h3, Gluing.join_one] using (hW n).boundary s hs
      · simpa [hb0 _ h3, Gluing.join_zero] using (hW' n).boundary s hs
      · obtain ⟨h1, h2⟩ := hn s hs' h3.1 h3.2
        exact hjoin _ (hV.boundary s hs) (hB s hs' (by simpa using hs)).1 _ ((hW n).boundary s hs) _
          ((hW' n).boundary s hs) _ ⟨b.nonneg, b.le_one⟩
          ((Gluing.relDist_le_jetDist (norm_nonneg _)).trans (h1.trans (min_le_right _ _)))
          ((Gluing.relDist_le_jetDist (norm_nonneg _)).trans (h2.trans (min_le_right _ _)))
    · exact hu' hn ▸ hV.boundary s hs
  · filter_upwards [hP] with n hn z
    rw [hu hn]
    exact ⟨fun hz => by simp [hb1 z hz, Gluing.join_one],
      fun hz => by simp [hb0 z hz, Gluing.join_zero]⟩
  · filter_upwards [hP, h r (min ρ₁ (η / (|M| + 1))) (lt_min hρ₁ (by positivity))] with n hn h1 z hz
      hz1 hzr
    have h2 := (key hz (norm_pos_iff.1 (one_pos.trans_le hz1)) (min_le_left _ _)
      (h1 z hz hz1 hzr)).2.2.2
    rw [hu hn]
    refine h2.trans ?_
    have h3 : M * min ρ₁ (η / (|M| + 1)) ≤ |M| * (η / (|M| + 1)) :=
      mul_le_mul (le_abs_self M) (min_le_right _ _) (by positivity) (abs_nonneg M)
    refine h3.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg M]

/-- Curves on the half plane without the origin, moved by a diffeomorphism of space. -/
theorem isCurve_lift {U : ℂ → Phase} (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)
    (h : IsCurve J L' upperHalf {0}ᶜ U) (hφ : cotangentLift φ ⁻¹' L' = L) :
    IsCurve (pullBack (cotangentLift φ) J) L upperHalf {0}ᶜ
      fun z => cotangentLift φ.symm (U z) := by
  have h1 : (cotangentLift φ ∘ fun z => cotangentLift φ.symm (U z)) = U :=
    funext fun z => cotangentLift_apply_symm φ (U z)
  rwa [← hφ, isCurve_pullBack_iff φ ScaledHalfPlane.uniqueDiffOn_upperHalf, h1]

/-- Curves for a pulled back structure have no defect for the pull-back of a structure that agrees
with the first one along them. -/
theorem defectSize_eq_zero {Φ : Phase → Phase} {J' : Phase → Phase →L[ℝ] Phase} {u : ℂ → Phase}
    (hW : IsCurve (pullBack Φ J) L upperHalf {0}ᶜ W) {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0)
    (hu : u =ᶠ[𝓝[upperHalf] z] W) (hJ : J' (Φ (W z)) = J (Φ (W z))) :
    defectSize (pullBack Φ J') u z = 0 := by
  have h1 : pullBack Φ J' (W z) = pullBack Φ J (W z) := by rw [pullBack, pullBack, hJ]
  rw [Gluing.defectSize_congr hz hu h1, defectSize, hW.holomorphic z ⟨h0, hz⟩]
  simp [Gluing.cylinderNorm]

/-- Conic maps, moved by a diffeomorphism of space. -/
theorem isConicMap_lift {U : ℂ → Phase} (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space)
    (h : IsConicMap L' U κ) (hφ : cotangentLift φ ⁻¹' L' = L) :
    IsConicMap L (fun z => cotangentLift φ.symm (U z)) κ where
  contDiffOn := (contDiff_cotangentLift φ.symm).comp_contDiffOn h.contDiffOn
  fibre_ne_zero z hz h0 := cotangentLift_snd_ne_zero φ.symm (h.fibre_ne_zero z hz h0)
  boundary s hs := by
    rw [← hφ, mem_preimage, cotangentLift_apply_symm]
    exact h.boundary s hs
  map_mul t ht z hz h0 := by rw [h.map_mul t ht z hz h0, cotangentLift_scaleFibre]

end Conic

/-- The cylinders over chords are conic curves. -/
private theorem cylinder_spec {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) (hp : ∀ s, K 0 s ≠ p) (c : LinkChord K p) :
    IsCurve J (conormalCone K ∪ fibreCone p) upperHalf {0}ᶜ
        (fun z => c.cylinder false (halfLog z)) ∧
      IsConicMap (conormalCone K ∪ fibreCone p) (fun z => c.cylinder false (halfLog z))
        (c.length / Real.pi) := by
  obtain ⟨R, hR⟩ := exists_norm_fst_le K p
  have hL := isLagrangianCone_union hp
  exact ⟨(isBoundedCurve_chordCylinders hJ hL hR (Chord.ofLinkChord c, false)
    (T := ⟨J, fun x => ‖x.2‖⁻¹⟩) ⟨fun _ _ => rfl, fun _ _ => rfl⟩).toIsCurve,
    Gluing.isConicMap_chordCylinders hJ hL hR (Chord.ofLinkChord c, false)⟩

private theorem isCompact_halfAnnulus (r : ℝ) :
    IsCompact {z ∈ upperHalf | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r} := by
  refine (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset ?_ fun z hz => by simpa using hz.2.2
  exact isClosed_upperHalf.inter ((isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const))

private theorem ne_zero_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : z ≠ 0 :=
  norm_pos_iff.1 (one_pos.trans_le hz)

/-- Functions that are small on a half annulus and zero elsewhere have small norms. -/
theorem tendsto_eLpNorm_of_annulus {f : ℕ → ℂ → Vec} (δ : ℝ) {r : ℝ} (hf : ∀ ε > 0, ∀ᶠ n in atTop,
    ∀ z ∈ upperHalf, z ≠ 0 → ‖f n z‖ ≤ ε ∧ (‖z‖ < 1 ∨ r < ‖z‖ → f n z = 0)) :
    Tendsto (fun n => eLpNorm (f n) 4 (area {0} (endWeight {0} δ δ))) atTop (𝓝 0) := by
  have hX : IsMarking {0} := ⟨by simp, by simp⟩
  obtain ⟨C, hw⟩ := Gluing.isWeight_endWeight hX δ δ
  set w := endWeight {0} δ δ
  -- a function in the space that is positive off the origin
  let g (z : ℂ) : ℝ := (w z)⁻¹ * min (scale {0} z) (scale {0} z)⁻¹
  have hs (z : ℂ) (hz : z ∈ upperHalf \ ({0} : Finset ℂ)) := ScaledHalfPlane.scale_pos hX.1 hz.2
  have hsc : ContinuousOn (scale {0}) (upperHalf \ ({0} : Finset ℂ)) := fun z hz =>
    (ScaledHalfPlane.contDiffAt_scale hX.1 hz.2).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (upperHalf \ ({0} : Finset ℂ)) :=
    (hw.contDiffOn.continuousOn.inv₀ fun z hz => (hw.pos z hz).ne').mul
      (hsc.inf (hsc.inv₀ fun z hz => (hs z hz).ne'))
  have hg0 (z : ℂ) (hz : z ∈ upperHalf \ ({0} : Finset ℂ)) : 0 < g z :=
    mul_pos (inv_pos.2 (hw.pos z hz)) (lt_min (hs z hz) (inv_pos.2 (hs z hz)))
  have hg : MemLp g 4 (area {0} w) := ScaledHalfPlane.memLp_area_of_norm_le hX hw hgc one_pos
    (C := 1) fun z hz => by
      rw [Real.norm_of_nonneg (hg0 z hz).le, mul_inv_cancel_left₀ (hw.pos z hz).ne', one_mul,
        Real.rpow_one]
  let A : Set ℂ := {z ∈ upperHalf | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r}
  have hA0 : A ⊆ upperHalf \ ({0} : Finset ℂ) := fun z hz =>
    ⟨hz.1, by simpa using ne_zero_of_one_le hz.2.1⟩
  obtain ⟨m, hm⟩ := (isCompact_halfAnnulus r).exists_bound_of_continuousOn
    ((hgc.mono hA0).inv₀ fun z hz => (hg0 z (hA0 hz)).ne')
  have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (t * |m|) * eLpNorm g 4 (area {0} w)) (𝓝[>] 0)
      (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ => t * |m|) (𝓝[>] 0) (𝓝 (0 * |m|)) :=
      ((continuous_id.mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h2) (.inr hg.2.ne)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨t, ht, ht0⟩ := ((h1.eventually_le_const hε).and eventually_mem_nhdsWithin).exists
  filter_upwards [hf t ht0] with n hn
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ 4).trans ht
  filter_upwards [ScaledHalfPlane.ae_mem_area {0} w] with z hz
  obtain ⟨h2, h3⟩ := hn z hz.1 (by simpa using hz.2)
  have h4 := hg0 z hz
  by_cases hzA : z ∈ A
  · have h5 : (g z)⁻¹ ≤ |m| := (le_abs_self _).trans ((hm z hzA).trans (le_abs_self m))
    rw [Real.norm_of_nonneg h4.le, mul_assoc]
    exact h2.trans (le_mul_of_one_le_right (le_of_lt ht0) ((inv_le_iff_one_le_mul₀ h4).1 h5))
  · rw [h3, norm_zero]
    · have := le_of_lt (mem_Ioi.1 ht0)
      positivity
    · by_contra! h5
      exact hzA ⟨hz.1, h5⟩

/-- A curve for the limit of targets is nearly a curve for them on compact sets. -/
theorem eventually_defectSize_le {L : Set Phase} {T : ℕ → Target} {T' : Target}
    (hT : TendstoTarget T T') (hT' : ContDiffOn ℝ ∞ T'.acs punctured) {D A : Set ℂ} {V : ℂ → Phase}
    (hV : IsCurve T'.acs L upperHalf D V) (hA : IsCompact A) (hAD : A ⊆ D ∩ upperHalf) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ z ∈ A, ‖z‖ * defectSize (T n).acs V z ≤ ε := by
  refine eventually_forall_of_isCompact hA fun z hz => ?_
  have h1 : Tendsto (fun y : ℕ × ℂ => V y.2) (atTop ×ˢ 𝓝[A] z) (𝓝 (V z)) :=
    ((hV.contDiffOn.continuousOn z (hAD hz)).mono hAD).tendsto.comp tendsto_snd
  have h2 : Tendsto (fun y : ℕ × ℂ => fderivWithin ℝ V upperHalf y.2) (atTop ×ˢ 𝓝[A] z)
      (𝓝 (fderivWithin ℝ V upperHalf z)) :=
    ((continuousOn_fderivWithin hV.contDiffOn hV.isOpen ScaledHalfPlane.uniqueDiffOn_upperHalf z
      (hAD hz)).mono hAD).tendsto.comp tendsto_snd
  have h3 := (hT.tendsto_acs hT' (hV.mapsTo (hAD hz))).comp (tendsto_fst.prodMk h1)
  have h4 : Continuous fun a : (ℂ →L[ℝ] Phase) × (Phase →L[ℝ] Phase) =>
      a.1 1 + a.2 (a.1 Complex.I) := by fun_prop
  have h5 := (h4.tendsto _).comp (h2.prodMk_nhds h3)
  rw [hV.holomorphic z (hAD hz)] at h5
  have h6 := (tendsto_snd.mono_right nhdsWithin_le_nhds).norm.mul (h5.fst_nhds.norm.add
    ((h1.snd_nhds.norm.inv₀ (norm_ne_zero_iff.2 (hV.mapsTo (hAD hz)))).mul h5.snd_nhds.norm))
  simp only [Prod.fst_zero, Prod.snd_zero, norm_zero, mul_zero, add_zero] at h6
  exact h6.eventually_le_const hε

/-- The length of the covectors of a cylinder. -/
theorem LinkChord.norm_snd_cylinder {K : SpaceKnot} {p : Space} (c : LinkChord K p) {z : ℂ}
    (hz : z ≠ 0) : ‖(c.cylinder false (halfLog z)).2‖ = ‖z‖ ^ (c.length / Real.pi) := by
  have h1 : ‖c.start.2‖ = 1 := (Chord.ofLinkChord c).norm_start
  have h2 : (halfLog z).re = Real.log ‖z‖ := by simp [halfLog, Complex.log_re]
  simp [LinkChord.cylinder, flowCylinder, norm_smul, h1, h2,
    Real.rpow_def_of_pos (norm_pos_iff.2 hz), mul_comm]

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)} {R : ℝ}
  {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
  {f : ℕ → Phase → ℝ} {κ : ℕ → ℝ} {𝒯 : Set Compactness.Target} {N : Phase → Phase}
  {c : LinkChord K₀ p₀} {c₀ : ∀ n, LinkChord (K n) (p n)} {c₁ : ∀ n, LinkChord (K' n) (p' n)}

/-- The cylinders over the upper chords reach the upper end at one radius. -/
theorem IsNearTrivial.exists_radius (h : IsNearTrivial C R J₀) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hl : Tendsto (fun n => (c₁ n).length) atTop (𝓝 ℓ)) :
    ∃ r : ℝ, 2 ≤ r ∧ ∀ᶠ n in atTop, ∀ z : ℂ, r ≤ ‖z‖ →
      3 ≤ ‖((C n).upperCylinder (c₁ n) false (halfLog z)).2‖ := by
  obtain ⟨e, he⟩ : ∃ e : Space, e ≠ 0 := exists_ne 0
  have hfar (n : ℕ) (q : Space) (hq : R ≤ ‖q‖) : (C n).map.symm q = q :=
    (congrArg _ (h.far n (q, e) he hq).1.symm).trans ((C n).map.symm_apply_apply q)
  have hexp : 0 < ℓ / 2 / Real.pi := by positivity
  obtain ⟨r, hr6, hr2⟩ := (((tendsto_rpow_atTop hexp).eventually_ge_atTop 6).and
    (eventually_ge_atTop 2)).exists
  refine ⟨r, hr2, ?_⟩
  filter_upwards [eventually_norm_cotangentLift hfar (tendstoSmoothlyOn_symm h.tendsto_map)
    one_half_lt_one one_lt_two, hl.eventually_const_le (half_lt_self hℓ)] with n hn hln z hz
  have h1 : 1 ≤ ‖z‖ := one_le_two.trans (hr2.trans hz)
  have hz0 := ne_zero_of_one_le h1
  have h2 := (c₁ n).norm_snd_cylinder hz0
  have h3 : 6 ≤ ‖z‖ ^ ((c₁ n).length / Real.pi) := hr6.trans
    ((Real.rpow_le_rpow (by linarith) hz hexp.le).trans
      (Real.rpow_le_rpow_of_exponent_le h1 (by gcongr)))
  have h4 := (hn ((c₁ n).cylinder false (halfLog z)) (norm_pos_iff.1 (by linarith))).1
  change 3 ≤ ‖(cotangentLift (C n).map.symm _).2‖
  linarith

/-- **Joined cylinders.**  Let chords `c₀ n` of the lower data and `c₁ n` of the upper data have one
limit.  There are nearly holomorphic maps on the cone of the limit that are the cylinder over the
first one near the origin, the cylinder over the second one near infinity, and near the cylinder
over the limit between them. -/
theorem IsNearTrivial.exists_joined (h : IsNearTrivial C R J₀)
    (hC : IsLimitFamily C K₀ p₀ J₀ φ f κ 𝒯) (h₀ : ∀ s, K₀ 0 s ≠ p₀)
    (hN : IsRetraction (conormalCone K₀ ∪ fibreCone p₀) N) (hJ : ∀ n, IsCylindrical (J n))
    (hJ' : ∀ n, IsCylindrical (J' n)) (hJ₀ : IsCylindrical J₀)
    (hs₀ : Tendsto (fun n => (c₀ n).start) atTop (𝓝 c.start))
    (hl₀ : Tendsto (fun n => (c₀ n).length) atTop (𝓝 c.length))
    (hs₁ : Tendsto (fun n => (c₁ n).start) atTop (𝓝 c.start))
    (hl₁ : Tendsto (fun n => (c₁ n).length) atTop (𝓝 c.length)) (δ : ℝ) :
    ∃ (r : ℝ) (u : ℕ → ℂ → Phase), 0 < r ∧ (∀ n, ContDiffOn ℝ ∞ (u n) (upperHalf \ {0})) ∧
      (∀ n, ∀ s : ℝ, s ≠ 0 → u n s ∈ conormalCone K₀ ∪ fibreCone p₀) ∧
      (∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ≠ 0 →
        (‖z‖ ≤ 1 → cotangentLift (φ n) (u n z) = (c₀ n).cylinder false (halfLog z)) ∧
        (r ≤ ‖z‖ → cotangentLift (φ n) (u n z) = (C n).upperCylinder (c₁ n) false (halfLog z))) ∧
      (∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, 1 ≤ ‖z‖ → ‖z‖ ≤ r →
        relDist (u n z) (c.cylinder false (halfLog z)) ≤ η) ∧
      (∀ η > 0, ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ≠ 0 → ∃ s : ℝ, 0 < s ∧
        jetDist ‖z‖ (fun y => scaleFibre s (c.cylinder false (halfLog y))) (u n) z ≤ η) ∧
      Tendsto (fun n => eLpNorm (defect N (limitTarget C φ f n).acs {0} (u n)) 4
        (area {0} (endWeight {0} δ δ))) atTop (𝓝 0) := by
  have hL := isLagrangianCone_union h₀
  have hp (n : ℕ) (s : ℝ) : K n 0 s ≠ p n := by
    rw [← hC.map_knot, ← hC.map_point]
    exact (φ n).injective.ne (h₀ s)
  have hp' (n : ℕ) (s : ℝ) : K' n 0 s ≠ p' n := fun h1 => hp n s
    ((C n).map.injective (((C n).map_knot s).trans (h1.trans (C n).map_point.symm)))
  have hpre (n : ℕ) : cotangentLift (φ n) ⁻¹' (conormalCone (K n) ∪ fibreCone (p n)) =
      conormalCone K₀ ∪ fibreCone p₀ := by
    rw [preimage_union, preimage_cotangentLift_conormalCone (φ n) (hC.map_knot n),
      preimage_cotangentLift_fibreCone (φ n) (hC.map_point n)]
  -- the cylinders over the chords on the cone of the limit
  let V (z : ℂ) : Phase := c.cylinder false (halfLog z)
  let W (n : ℕ) (z : ℂ) : Phase := cotangentLift (φ n).symm ((c₀ n).cylinder false (halfLog z))
  let W' (n : ℕ) (z : ℂ) : Phase :=
    cotangentLift (φ n).symm ((C n).upperCylinder (c₁ n) false (halfLog z))
  obtain ⟨hV, hVL⟩ := cylinder_spec hJ₀ h₀ c
  have hc (n : ℕ) := cylinder_spec (hJ n) (hp n) (c₀ n)
  have hc' (n : ℕ) := cylinder_spec (hJ' n) (hp' n) (c₁ n)
  have hW (n : ℕ) := isCurve_lift (φ n) (hc n).1 (hpre n)
  have hW' (n : ℕ) := isCurve_lift (φ n) (isCurve_lift (C n).map (hc' n).1 (C n).preimage_union)
    (hpre n)
  have hWL (n : ℕ) := isConicMap_lift (φ n) (hc n).2 (hpre n)
  have hWL' (n : ℕ) := isConicMap_lift (φ n) (isConicMap_lift (C n).map (hc' n).2
    (C n).preimage_union) (hpre n)
  have hφ := tendstoSmoothlyOn_symm hC.tendsto_map
  have hlim : IsSmoothLimit slitDomain W V := (isSmoothLimit_flowCylinder hs₀ hl₀).lift hφ
  have hlim' : IsSmoothLimit slitDomain W' V := ((isSmoothLimit_flowCylinder hs₁ hl₁).lift
    (tendstoSmoothlyOn_symm h.tendsto_map)).lift hφ
  have hmem {r : ℝ} : {z ∈ upperHalf | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r} ⊆ slitDomain ∩ upperHalf := fun z hz =>
    ⟨mem_slitPlane hz.1 (ne_zero_of_one_le hz.2.1), hz.1⟩
  have hV0 {r : ℝ} (z : ℂ) (hz : z ∈ {z ∈ upperHalf | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ r}) : (V z).2 ≠ 0 :=
    hVL.fibre_ne_zero z hz.1 (ne_zero_of_one_le hz.2.1)
  have hnear (r η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, 1 ≤ ‖z‖ → ‖z‖ ≤ r →
      jetDist ‖z‖ V (W n) z ≤ η ∧ jetDist ‖z‖ V (W' n) z ≤ η := by
    filter_upwards [eventually_jetDist_le hlim (isCompact_halfAnnulus r) hmem hV0 hη,
      eventually_jetDist_le hlim' (isCompact_halfAnnulus r) hmem hV0 hη] with n h1 h2 z hz hz1 hzr
    exact ⟨h1 z ⟨hz, hz1, hzr⟩, h2 z ⟨hz, hz1, hzr⟩⟩
  obtain ⟨u, hu, huL, hue, hun⟩ := exists_joined_maps hL hN hVL hWL hWL' hnear
  obtain ⟨r, hr2, hr⟩ := h.exists_radius c.length_pos hl₁
  have hlt {n : ℕ} (h1 : ∀ z : ℂ, (‖z‖ ≤ 1 → u n z = W n z) ∧ (2 ≤ ‖z‖ → u n z = W' n z)) {z : ℂ}
      (hz : ‖z‖ < 1) : u n =ᶠ[𝓝[upperHalf] z] W n := mem_nhdsWithin_of_mem_nhds <| by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with y hy
    exact (h1 y).1 hy.le
  have hgt {n : ℕ} (h1 : ∀ z : ℂ, (‖z‖ ≤ 1 → u n z = W n z) ∧ (2 ≤ ‖z‖ → u n z = W' n z)) {z : ℂ}
      (hz : 2 < ‖z‖) : u n =ᶠ[𝓝[upperHalf] z] W' n := mem_nhdsWithin_of_mem_nhds <| by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    exact (h1 y).2 hy.le
  have hscale (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop, ∀ z ∈ upperHalf, z ≠ 0 → ∃ s : ℝ, 0 < s ∧
      jetDist ‖z‖ (fun y => scaleFibre s (V y)) (u n) z ≤ η := by
    filter_upwards [hue, hun 2 η hη, hnear 1 η hη] with n h1 h2 h3 z hz h0
    rcases lt_or_ge ‖z‖ 1 with hz1 | hz1
    · rw [funext fun s => congrArg (0 < s ∧ · ≤ η) (Gluing.jetDist_congr hz (hlt h1 hz1) .rfl)]
      exact exists_jetDist_scale_le hVL (hWL n) (fun y hy hy1 => (h3 y hy hy1.ge hy1.le).1) hz h0
    · rcases le_or_gt ‖z‖ 2 with hz2 | hz2
      · exact ⟨1, one_pos, by simpa [scaleFibre] using h2 z hz hz1 hz2⟩
      · rw [funext fun s => congrArg (0 < s ∧ · ≤ η) (Gluing.jetDist_congr hz (hgt h1 hz2) .rfl)]
        exact exists_jetDist_scale_le hVL (hWL' n) (fun y hy hy1 => (h3 y hy hy1.ge hy1.le).2) hz h0
  refine ⟨r, u, two_pos.trans_le hr2, hu, huL, ?_, fun η hη => ?_, hscale, ?_⟩
  · filter_upwards [hue] with n hn z _ _
    exact ⟨fun hz => (congrArg _ ((hn z).1 hz)).trans (cotangentLift_apply_symm (φ n) _), fun hz =>
      (congrArg _ ((hn z).2 (hr2.trans hz))).trans (cotangentLift_apply_symm (φ n) _)⟩
  · filter_upwards [hun r η hη] with n h1 z hz hz1 hzr
    exact (Gluing.relDist_le_jetDist (y := V) (norm_nonneg z)).trans (h1 z hz hz1 hzr)
  have h𝒯 := hC.isFamily
  obtain ⟨B, hB⟩ := hVL.exists_bound
  obtain ⟨K₁, hK₁, hd₁⟩ := Gluing.exists_norm_defect_bound h𝒯 hN (B + 1)
  obtain ⟨K₂, hK₂, hd₂⟩ := Gluing.exists_defectSize_le h𝒯 B B
  have hT := hC.tendsto (fun _ => 1) fun _ => one_pos
  simp only [Target.scale_one] at hT
  refine tendsto_eLpNorm_of_annulus δ (r := r) fun ε hε => ?_
  have hε' : 0 < ε / (2 * (K₁ * K₂ + 1)) := by positivity
  filter_upwards [hue, hr, hscale (1 / 4) (by norm_num), hun r _ (lt_min one_half_pos hε'),
    eventually_defectSize_le hT hJ₀.contDiffOn hV (isCompact_halfAnnulus r)
      (fun z hz => ⟨ne_zero_of_one_le hz.2.1, hz.1⟩) hε'] with n h1 h2 h3 h4 h5 z hz h0
  have hs : scale {0} z = ‖z‖ := by rw [ScaledHalfPlane.scale_singleton, sub_zero]
  -- the defect is comparable to its size
  obtain ⟨s, hs0, h6⟩ := h3 z hz h0
  have h7 := (Gluing.relDist_le_jetDist (norm_nonneg z)).trans h6
  have h8 : ‖(u n z).1‖ ≤ B + 1 := by
    have h9 : ‖(u n z).1 - (V z).1‖ ≤ 1 / 4 := (le_add_of_nonneg_right (by positivity)).trans h7
    have h10 := norm_le_norm_add_norm_sub' (u n z).1 (V z).1
    linarith [(hB z hz h0).1]
  have h9 := (hd₁ _ (hC.mem n) {0} (u n) z (snd_ne_zero_of_relDist_le
    (smul_ne_zero hs0.ne' (hVL.fibre_ne_zero z hz h0)) h7) h8).1
  rw [hs] at h9
  have hzero (h10 : ‖z‖ < 1 ∨ r < ‖z‖) : defectSize (limitTarget C φ f n).acs (u n) z = 0 := by
    rcases h10 with h10 | h10
    · refine defectSize_eq_zero (hW n) hz h0 (hlt h1 h10) ?_
      have h11 : ‖((c₀ n).cylinder false (halfLog z)).2‖ ≤ 1 :=
        ((c₀ n).norm_snd_cylinder h0).trans_le
          (Real.rpow_le_one (norm_nonneg z) h10.le (by positivity [(c₀ n).length_pos.le]))
      rw [cotangentLift_apply_symm]
      exact h.lower n _ ((hc n).1.mapsTo ⟨h0, hz⟩) (by linarith)
    · refine defectSize_eq_zero (hW' n) hz h0 (hgt h1 (hr2.trans_lt h10)) ?_
      rw [cotangentLift_apply_symm]
      exact h.upper n _ (h2 z h10.le)
  refine ⟨?_, fun h10 => ?_⟩
  · by_cases h10 : ‖z‖ < 1 ∨ r < ‖z‖
    · rw [hzero h10, mul_zero, mul_zero] at h9
      exact h9.trans hε.le
    · push Not at h10
      have h11 := h4 z hz h10.1 h10.2
      have h12 := hd₂ _ (hC.mem n) V (u n) z ‖z‖ (hVL.fibre_ne_zero z hz h0) (hB z hz h0).1
        (norm_nonneg z) (hB z hz h0).2 (h11.trans (min_le_left _ _))
      have h13 := h9.trans (mul_le_mul_of_nonneg_left (h12.trans (mul_le_mul_of_nonneg_left
        (add_le_add (h5 z ⟨hz, h10⟩) (h11.trans (min_le_right _ _))) hK₂)) hK₁.le)
      refine h13.trans ?_
      have h14 : K₁ * (K₂ * (ε / (2 * (K₁ * K₂ + 1)) + ε / (2 * (K₁ * K₂ + 1)))) =
          K₁ * K₂ * ε / (K₁ * K₂ + 1) := by
        field_simp
        ring
      rw [h14, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hK₁.le hK₂]
  · rw [hzero h10, mul_zero, mul_zero] at h9
    exact norm_le_zero_iff.1 h9

end KnotContact

end
