/-
Symmetries between discs with one positive end fix infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Turn
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniqueEnds
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# Symmetries fix the positive end

A Möbius transformation that does not fix infinity carries large half circles to small ones about a
real point, and turns them about.  Near a real point the actions of a disc with one positive end are
not negative in the limit, so no such transformation carries one such disc to another.

## Main results

* `KnotContact.Compactness.IsEndDisc.exists_action_eq_neg`,
  `KnotContact.Compactness.IsEndDisc.exists_flip_eq`: symmetries that move infinity.
* `KnotContact.Compactness.IsEndDisc.apply_eq_zero`: symmetries between discs with one positive end
  fix infinity.
* `KnotContact.Compactness.IsSetting.eq_of_move`: they carry punctures to punctures with the same
  cylinders.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Compactness

variable {ι κ κ' : Type*} {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {T : Target}
  {c c' : ι} {b : κ → ℝ} {b' : κ' → ℝ} {e : κ → ι} {e' : κ' → ι} {u u' : ℂ → Phase} {s : ℝ}

/-- Near a real point the actions have a negative limit only at a puncture with this action. -/
private theorem exists_eq_of_neg (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hu : IsEndDisc T L R V b c e u) {ξ A : ℝ} (hA : Tendsto (T.halfAction u ξ) (𝓝[>] 0) (𝓝 A))
    (hA0 : A < 0) : ∃ i, b i = ξ ∧ V.action (e i) = A := by
  obtain ⟨-, Z, E, hZ, hE, hu⟩ := hu
  by_cases hξ : ξ ∈ Z
  · obtain ⟨i, rfl⟩ := hZ.superset hξ
    exact ⟨i, rfl, hE i ▸ tendsto_nhds_unique (hu.ends_action _ hξ) hA⟩
  · obtain ⟨ρ, hρ, hD⟩ := Metric.isOpen_iff.1 hu.isOpen ξ fun a ha hξa =>
      hξ (Complex.ofReal_injective hξa ▸ ha)
    refine (hA0.not_ge (ge_of_tendsto hA ?_)).elim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hρ)] with r hr hrρ
    simpa using (h.isFamily.energy_eq h.isLagrangianCone hT hu.toIsCurve (κ := Empty) (x := ξ)
      (p := Empty.elim) (s := Empty.elim) hr nofun nofun nofun fun z hz =>
        hD (Metric.closedBall_subset_ball hrρ hz.1.1)).1

/-- A symmetry that does not fix infinity, in another coordinate. -/
private theorem exists_smul_eq {g : SL(2, ℝ)} (hg : g 1 0 ≠ 0) : ∃ x a : ℝ, 0 < a ∧ ∀ z : ℍ,
    ∃ w : ℍ, (w : ℂ) = x + a * z ∧ ((g • w : ℍ) : ℂ) = (g 0 0 / g 1 0 : ℝ) - (z : ℂ)⁻¹ := by
  have hdet := g.2
  rw [Matrix.det_fin_two] at hdet
  have h1 : (g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℂ) = 1 := by exact_mod_cast hdet
  have h2 : (g 1 0 : ℂ) ≠ 0 := by exact_mod_cast hg
  refine ⟨-(g 1 1 / g 1 0), (g 1 0 ^ 2)⁻¹, by positivity, fun z => ?_⟩
  have hz0 : (z : ℂ) ≠ 0 := z.ne_zero
  refine ⟨⟨(-(g 1 1 / g 1 0) : ℝ) + ((g 1 0 ^ 2)⁻¹ : ℝ) * z, ?_⟩, rfl, ?_⟩
  · rw [im_affine]
    exact mul_pos (by positivity) z.im_pos
  · have h3 : (g 1 0 : ℂ) * (-(g 1 1 / g 1 0) + ((g 1 0 : ℂ) ^ 2)⁻¹ * z) + g 1 1 = z / g 1 0 := by
      field_simp
      ring
    rw [coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    push_cast
    rw [h3]
    field_simp
    linear_combination -(g 1 0 : ℂ) * h1

/-- After a symmetry that moves infinity a disc is, in another coordinate, the first one turned
about. -/
private theorem exists_turned (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) (hs : 0 < s)
    (hu' : IsEndDisc (T.scale s⁻¹) L R V b' c' e' u') {g : SL(2, ℝ)}
    (hg : ∀ z : ℍ, u' z = scaleFibre s (u ↑(g • z))) (h0 : g 1 0 ≠ 0) :
    ∃ Z E w, HasCylinderEnds T L R V Z c' E w ∧
      ∀ z : ℍ, w z = u ((g 0 0 / g 1 0 : ℝ) - (z : ℂ)⁻¹) := by
  obtain ⟨x, a, ha, hga⟩ := exists_smul_eq h0
  have hw := hu'.comp_affine h (h.isFamily.scale_mem T hT _ (inv_pos.2 hs)) ha x (inv_pos.2 hs)
  rw [inv_inv, Target.scale_scale, inv_mul_cancel₀ hs.ne', Target.scale_one] at hw
  obtain ⟨-, Z, E, -, -, hw⟩ := hw
  refine ⟨Z, E, _, hw, fun z => ?_⟩
  obtain ⟨w, hw, hgw⟩ := hga z
  rw [← hw, hg, hgw, scaleFibre_scaleFibre, inv_mul_cancel₀ hs.ne', scaleFibre, one_smul]

/-- **Symmetries that move infinity** carry a positive end there to a puncture with the opposite
action. -/
theorem IsEndDisc.exists_action_eq_neg (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hu : IsEndDisc T L R V b c e u) (hs : 0 < s) (hu' : IsEndDisc (T.scale s⁻¹) L R V b' c' e' u')
    (hc' : 0 < V.action c') {g : SL(2, ℝ)} (hg : ∀ z : ℍ, u' z = scaleFibre s (u ↑(g • z)))
    (h0 : g 1 0 ≠ 0) : ∃ i, b i = g 0 0 / g 1 0 ∧ V.action (e i) = -V.action c' := by
  obtain ⟨_, _, w, hw, heq⟩ := exists_turned h hT hs hu' hg h0
  set ξ := g 0 0 / g 1 0
  refine exists_eq_of_neg h hT hu ?_ (neg_neg_of_pos hc')
  obtain ⟨-, Z, E, -, -, hu⟩ := hu
  refine (hw.top_action.neg.comp tendsto_inv_nhdsGT_zero).congr' ?_
  have hne : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a ∈ Z, r ≠ |ξ - a| := (eventually_all_finset Z).2 fun a _ =>
    ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _)) (finite_singleton _).compl_mem_cofinite
  filter_upwards [self_mem_nhdsWithin, hne] with r hr hne
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  rw [Function.comp_apply, (Target.IsSame.refl T).halfAction_eq_of_eq
      (w' := fun z => u (ξ - z⁻¹)) hw.mem_punctured heq 0 hr',
    halfAction_turn_zero (D' := {0}ᶜ ∩ (fun z : ℂ => ξ - z⁻¹) ⁻¹' {z | ∀ a ∈ Z, z ≠ (a : ℂ)})
      hu.toIsCurve (h.isFamily.contDiffOn_weight T hT).continuousOn ?_
      (fun z hz => ((differentiableAt_inv hz.1).const_sub (ξ : ℂ)).differentiableWithinAt)
      (fun z hz => ⟨hz.1.2, ?_⟩) hr'
      (fun z hz => ⟨norm_pos_iff.1 (hz ▸ hr'), fun a ha hza => hne a ha ?_⟩), inv_inv, neg_neg]
  · exact ContinuousOn.isOpen_inter_preimage
      (fun z hz => (continuousAt_const.sub (continuousAt_inv₀ hz)).continuousWithinAt)
      isOpen_compl_singleton hu.isOpen
  · have h1 : 0 ≤ z.im := hz.2
    simpa [upperHalf, neg_div] using div_nonneg h1 (Complex.normSq_nonneg z)
  · have h1 : z⁻¹ = (ξ - a : ℝ) := by rw [Complex.ofReal_sub, ← hza, sub_sub_cancel]
    rw [← inv_inv r, ← hz, ← norm_inv, h1, Complex.norm_real, Real.norm_eq_abs]

/-- The cylinder that comes to infinity is that of the puncture with its ends exchanged. -/
theorem IsEndDisc.exists_flip_eq (h : IsSetting 𝒯 L R V) {flip : ι → ι}
    (hflip : ∀ i, ∀ z ∈ upperHalf, z ≠ 0 → V.map (flip i) z = V.map i (-z⁻¹))
    (haction : ∀ i, V.action (flip i) = -V.action i) (hT : T ∈ 𝒯) (hu : IsEndDisc T L R V b c e u)
    (hs : 0 < s) (hu' : IsEndDisc (T.scale s⁻¹) L R V b' c' e' u') (hc' : 0 < V.action c')
    {g : SL(2, ℝ)} (hg : ∀ z : ℍ, u' z = scaleFibre s (u ↑(g • z))) (h0 : g 1 0 ≠ 0) :
    ∃ i, b i = g 0 0 / g 1 0 ∧ flip (e i) = c' := by
  classical
  obtain ⟨i, hi, -⟩ := hu.exists_action_eq_neg h hT hs hu' hc' hg h0
  obtain ⟨_, _, w, hw, heq⟩ := exists_turned h hT hs hu' hg h0
  obtain ⟨-, _, _, -, -, hv⟩ := hu.turn h hflip haction hT i
  exact ⟨i, hi, (hw.unique h (.refl T) hv fun z => by rw [heq, hi]).2.1⟩

/-- **Symmetries between discs with one positive end fix infinity.** -/
theorem IsEndDisc.apply_eq_zero (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯)
    (hu : IsEndDisc T L R V b c e u) (he : ∀ i, 0 < V.action (e i)) (hs : 0 < s)
    (hu' : IsEndDisc (T.scale s⁻¹) L R V b' c' e' u') (hc' : 0 < V.action c') {g : SL(2, ℝ)}
    (hg : ∀ z : ℍ, u' z = scaleFibre s (u ↑(g • z))) : g 1 0 = 0 := by
  by_contra h0
  obtain ⟨i, -, hi⟩ := hu.exists_action_eq_neg h hT hs hu' hc' hg h0
  linarith [he i]

/-- Symmetries that fix infinity are affine. -/
theorem coe_smul_eq {g : SL(2, ℝ)} (hg : g 1 0 = 0) : 0 < g 0 0 ^ 2 ∧
    ∀ z : ℍ, ((g • z : ℍ) : ℂ) = (g 0 0 * g 0 1 : ℝ) + (g 0 0 ^ 2 : ℝ) * z := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  have h1 : g 0 0 * g 1 1 = 1 := by simpa [hg] using h
  have h2 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨by positivity, fun z => ?_⟩
  have h3 : (g 0 0 : ℂ) ≠ 0 := by exact_mod_cast h2
  rw [coe_specialLinearGroup_apply, eq_inv_of_mul_eq_one_right h1]
  simp only [Algebra.algebraMap_self, RingHom.id_apply, hg, Complex.ofReal_zero, zero_mul, zero_add]
  push_cast
  field_simp
  ring

/-- Discs with one positive end that agree up to a symmetry have the same ends. -/
theorem IsSetting.eq_of_move (h : IsSetting 𝒯 L R V) (hT : T ∈ 𝒯) {k k' : ℕ} {b : Fin k → ℝ}
    {b' : Fin k' → ℝ} (hb : StrictMono b) (hb' : StrictMono b') {e : Fin k → ι} {e' : Fin k' → ι}
    (hc : 0 < V.action c ∧ ∀ i, 0 < V.action (e i))
    (hc' : 0 < V.action c' ∧ ∀ i, 0 < V.action (e' i)) (hs : 0 < s)
    (hu : IsEndDisc T L R V b c e u) (hu' : IsEndDisc (T.scale s⁻¹) L R V b' c' e' u')
    {g : SL(2, ℝ)} (hg : ∀ z : ℍ, u' z = scaleFibre s (u ↑(g • z))) :
    g 1 0 = 0 ∧ c' = c ∧ (⟨k', b', e'⟩ : Σ k, (Fin k → ℝ) × (Fin k → ι)) =
      ⟨k, fun i => (b i - g 0 0 * g 0 1) / g 0 0 ^ 2, e⟩ := by
  have hg0 := hu.apply_eq_zero h hT hc.2 hs hu' hc'.1 hg
  obtain ⟨ha, hga⟩ := coe_smul_eq hg0
  refine ⟨hg0, IsEndDisc.unique h (.refl _) (fun i j hij => ?_) hb' (hu.comp_affine h hT ha _ hs)
    hu' fun z => ((hg z).trans (by rw [hga])).symm⟩
  have := hb hij
  gcongr

end KnotContact.Compactness
