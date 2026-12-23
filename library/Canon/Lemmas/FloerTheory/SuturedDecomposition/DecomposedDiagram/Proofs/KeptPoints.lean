/-
A point where the map into the cut is smooth in every component of the model.
-/
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Decomposition
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CopyDiagram.Middle
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.HeightPoint
import Canon.Lemmas.Sutured.Decomposition.DecomposedDiagram.PieceCurves

/-!
# Kept points

Every component of the region of a cut model has a point where the function on the pieces exceeds
one half and the level is less than a quarter: one moves along the piece to the middle, along the
line away from the end, and back to the height of a quarter.  A map that agrees there with a
positive local diffeomorphism of the complement of the surface is one at such a point.

## Main results

* `FarFloer.Sutured.CutData.exists_middle_section`
* `FarFloer.Sutured.CutData.exists_mem_component_middle`
* `FarFloer.Sutured.CutData.exists_keptPoints`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

namespace CutData

variable (K : CutData D C S)

section Curve

variable {c : ℝ → M} {a b : ℝ} (hc : IsMIntegralCurveOn c D.field (uIcc a b))
  (hU : ∀ s ∈ uIcc a b, c s ∈ (𝓡∂ 3).interior M \ S.carrier)

include hc hU

/-- The level does not decrease on it. -/
theorem monotoneOn_level (hR : K.width / 2 < K.radius (c a)) :
    MonotoneOn (K.level ∘ c) (uIcc a b) := fun r hr r' hr' h => by
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hsub : Icc r r' ⊆ uIcc a b := ordConnected_uIcc.out hr hr'
  by_cases h0 : D.field (c r) = 0
  · rw [comp_apply, comp_apply, apply_eq_of_field_eq_zero D.isGradientLike.1 ordConnected_Icc
      (hc.mono hsub) (left_mem_Icc.2 h) (right_mem_Icc.2 h) h0]
  · exact (K.isCutModel.height_lt c r r' hlt (hc.mono hsub) (fun s hs => ⟨hU s (hsub hs),
      by rw [K.radius_eq_of_curve ordConnected_uIcc hc hU (hsub hs) left_mem_uIcc]; exact hR⟩)
      h0).le

/-- A curve between two points at levels of the region stays in its component. -/
theorem mem_component_of_curve (ha : c a ∈ K.region)
    (hb : steepProfile K.width K.profile (K.level (c b)) ≤ K.radius (c a)) :
    c b ∈ connectedComponentIn K.region (c a) := by
  have hP := K.isBandProfile
  have hR : K.width / 2 < K.radius (c a) := (K.region_subset_domain ha).2
  have hm := K.monotoneOn_level hc hU hR
  have hreg : ∀ s ∈ uIcc a b, c s ∈ K.region := fun s hs => by
    refine ⟨hU s hs, ?_⟩
    rw [K.radius_eq_of_curve ordConnected_uIcc hc hU hs left_mem_uIcc]
    have hmax : |K.level (c s)| ≤ max |K.level (c a)| |K.level (c b)| := by
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le_max_abs_abs (hm left_mem_uIcc hs h1) (hm hs right_mem_uIcc h2)
      · rw [max_comm]
        exact abs_le_max_abs_abs (hm right_mem_uIcc hs h1) (hm hs left_mem_uIcc h2)
    rw [← steepProfile_abs]
    refine (hP.strictMonoOn_steepProfile.monotoneOn (mem_Ici.2 (abs_nonneg _))
      (mem_Ici.2 ((abs_nonneg _).trans (le_max_left _ _))) hmax).trans ?_
    rcases max_choice |K.level (c a)| |K.level (c b)| with he | he <;> rw [he, steepProfile_abs]
    · exact ha.2
    · exact hb
  exact (isPreconnected_uIcc.image c hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem c left_mem_uIcc)
    (image_subset_iff.2 (show uIcc a b ⊆ c ⁻¹' K.region from hreg))
    (mem_image_of_mem c right_mem_uIcc)

end Curve

/-- The function on the pieces is at least the width on a piece that is not shorter. -/
theorem width_le_radius {z : C.Decomposed} (hz : K.width ≤ K.rho z) {t : ℝ} {x : M}
    (h : D.IsOnPiece C S z t x) : K.width ≤ K.radius x := by
  rcases le_or_gt (K.rho z) (1 / 2) with h2 | h2
  · rwa [K.isCutModel.eq_end z t x h h2]
  · linarith [K.isCutModel.half_lt z t x h h2, K.isCutModel.delta_mem.2]

/-- The level increases along a piece. -/
theorem level_lt_of_isOnPiece {z : C.Decomposed} {t t' : ℝ} {x x' : M} (hlt : t < t')
    (h : D.IsOnPiece C S z t x) (h' : D.IsOnPiece C S z t' x')
    (hR : K.width / 2 < K.radius x) : K.level x < K.level x' := by
  obtain ⟨c, hc, rfl, rfl, hP⟩ := h.exists_curve h'
  have hU : ∀ s ∈ uIcc t t', c s ∈ (𝓡∂ 3).interior M \ S.carrier := fun s hs => (hP s hs).2.1
  have hsub : Icc t t' ⊆ uIcc t t' := Icc_subset_uIcc
  exact K.isCutModel.height_lt c t t' hlt (hc.mono hsub) (fun s hs => ⟨hU s (hsub hs),
    by rw [K.radius_eq_of_curve ordConnected_uIcc hc hU (hsub hs) left_mem_uIcc]; exact hR⟩)
    (field_ne_zero_of_reaches (field_ne_zero_of_height_eq_zero (D.inclusion_mem_level _).2) h.1)

/-- **The middle of a piece depends continuously on the piece.** -/
theorem exists_middle_section : ∃ X : C.Decomposed → M, ContinuousOn X {z | K.width ≤ K.rho z} ∧
    ∀ z, K.width ≤ K.rho z → ∃ t, D.IsOnPiece C S z t (X z) ∧ K.level (X z) = 0 := by
  have hex : ∀ z, ∃ x, K.width ≤ K.rho z →
      ∃ t, D.IsOnPiece C S z t x ∧ K.level x = 0 := fun z => by
    by_cases hz : K.width ≤ K.rho z
    · obtain ⟨t, x, h⟩ := K.isCutModel.exists_apply_eq_zero z hz
      exact ⟨x, fun _ => ⟨t, h⟩⟩
    · exact ⟨D.inclusion (C.proj z), fun h => absurd h hz⟩
  choose X hX using hex
  refine ⟨X, fun z₀ hz₀ => ?_, hX⟩
  obtain ⟨t₀, hx₀, hH₀⟩ := hX z₀ hz₀
  obtain ⟨ζ, hζc, hζ₀, hζ⟩ := K.adapted.exists_piece_section hx₀
  intro N hN
  rw [Filter.mem_map]
  have hbox : ∀ᶠ a in 𝓝 (z₀, t₀), D.IsOnPiece C S a.1 a.2 (ζ a) ∧ ζ a ∈ N :=
    hζ.and (hζc.continuousAt.preimage_mem_nhds (by rwa [hζ₀]))
  obtain ⟨W, hW, V, hV, hWV⟩ := mem_nhds_prod_iff.1 hbox
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hmem : ∀ t, |t - t₀| ≤ ε / 2 → t ∈ V := fun t ht => hεV (by
    rw [Metric.mem_ball, Real.dist_eq]
    linarith)
  have hpt : ∀ t, |t - t₀| ≤ ε / 2 → D.IsOnPiece C S z₀ t (ζ (z₀, t)) := fun t ht =>
    (hWV (mk_mem_prod (mem_of_mem_nhds hW) (hmem t ht))).1
  have hw₀ := K.width_le_radius hz₀ hx₀
  obtain ⟨hd, hd'⟩ := K.isCutModel.delta_mem
  -- a time before the middle and one after it, for the pieces nearby
  have side : ∀ t, |t - t₀| ≤ ε / 2 → ∀ {s : ℝ}, 0 < s * K.level (ζ (z₀, t)) →
      ∀ᶠ z in 𝓝 z₀, ∃ x, D.IsOnPiece C S z t x ∧ 0 < s * K.level x := fun t ht s hs => by
    have hp := hpt t ht
    obtain ⟨η, hηc, hη₀, hη⟩ := K.adapted.exists_piece_section hp
    have hl : Tendsto (fun z => (z, t)) (𝓝 z₀) (𝓝 (z₀, t)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hdom : ζ (z₀, t) ∈ K.domain := ⟨hp.2.1, by linarith [K.width_le_radius hz₀ hp]⟩
    have hHc : ContinuousAt K.level (ζ (z₀, t)) :=
      K.isCutModel.continuousOn_height.continuousAt (K.isOpen_domain.mem_nhds hdom)
    have hlim : Tendsto (fun z => η (z, t)) (𝓝 z₀) (𝓝 (ζ (z₀, t))) :=
      hη₀ ▸ hηc.continuousAt.tendsto.comp hl
    filter_upwards [hl.eventually hη,
      ((hHc.tendsto.comp hlim).const_mul s).eventually (eventually_gt_nhds hs)] with z h1 h2
    exact ⟨η (z, t), h1, h2⟩
  have hm : |t₀ - ε / 2 - t₀| ≤ ε / 2 := le_of_eq (by
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)])
  have hp : |t₀ + ε / 2 - t₀| ≤ ε / 2 := le_of_eq (by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hε)])
  have hlow := K.level_lt_of_isOnPiece (by linarith) (hpt _ hm) hx₀
    (by linarith [K.width_le_radius hz₀ (hpt _ hm)])
  have hhigh := K.level_lt_of_isOnPiece (by linarith) hx₀ (hpt _ hp) (by linarith)
  rw [hH₀] at hlow hhigh
  filter_upwards [(side _ hm (s := -1) (by linarith)).filter_mono nhdsWithin_le_nhds,
    (side _ hp (s := 1) (by linarith)).filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds hW, self_mem_nhdsWithin] with z ⟨x₁, h₁, hs₁⟩ ⟨x₂, h₂, hs₂⟩ hzW
    (hz : K.width ≤ K.rho z)
  obtain ⟨t, ht, hH⟩ := hX z hz
  have hwx := K.width_le_radius hz ht
  have htmem : |t - t₀| ≤ ε / 2 := by
    refine abs_le.2 ⟨?_, ?_⟩
    · by_contra hcon
      linarith [K.level_lt_of_isOnPiece (show t < t₀ - ε / 2 by linarith) ht h₁ (by linarith)]
    · by_contra hcon
      linarith [K.level_lt_of_isOnPiece (show t₀ + ε / 2 < t by linarith) h₂ ht
        (by linarith [K.width_le_radius hz h₂])]
  obtain ⟨hζp, hζN⟩ := hWV (mk_mem_prod hzW (hmem t htmem))
  show X z ∈ N
  rwa [ht.1.eq D.isGradientLike.1 hζp.1]

/-- Next to the height of a quarter there are points of both sides. -/
theorem exists_mem_component_beside {q : M} (hq : q ∈ K.region) (hR : 1 / 2 < K.radius q)
    (hH : |K.level q| = 1 / 4) :
    (∃ p ∈ connectedComponentIn K.region q, 1 / 2 < K.radius p ∧
        K.level p ∈ Ioo (K.level q - 1 / 4) (K.level q)) ∧
      ∃ p ∈ connectedComponentIn K.region q, 1 / 2 < K.radius p ∧
        K.level p ∈ Ioo (K.level q) (K.level q + 1 / 4) := by
  obtain ⟨hd, hd'⟩ := K.isCutModel.delta_mem
  have hne : D.field q ≠ 0 := fun h0 => by
    have h := (K.isCutModel.apply_zero q h0).1
    rw [hH] at h
    exact lt_irrefl _ h
  obtain ⟨c, hc0, hc⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (v := D.field) (t₀ := (0 : ℝ))
    ((D.isGradientLike.1.contMDiffAt (x := q)).of_le (by simp)) hq.1.1
  obtain ⟨η, hη, hcI⟩ := isMIntegralCurveAt_iff'.1 hc
  set V : Set M := {p | p ∈ (𝓡∂ 3).interior M \ S.carrier ∧ 1 / 2 < K.radius p}
  have hV : IsOpen V :=
    K.isCutModel.continuousOn_piece.isOpen_inter_preimage S.isOpen_interior_diff_carrier isOpen_Ioi
  have hdom : K.domain ∈ 𝓝 q := K.isOpen_domain.mem_nhds (K.region_subset_domain hq)
  have hHc : ContinuousAt K.level q := K.isCutModel.continuousOn_height.continuousAt hdom
  have hcc : ContinuousAt c 0 := hc.continuousAt
  have hsteep : steepProfile K.width K.profile (K.level q) < 1 / 2 := by
    rw [K.isBandProfile.steepProfile_of_abs_le (by rw [hH]; norm_num),
      show K.level q ^ 2 = (1 / 4 : ℝ) ^ 2 by rw [← sq_abs, hH]]
    linarith
  have hev : ∀ᶠ p in 𝓝 q, p ∈ V ∧ steepProfile K.width K.profile (K.level p) < 1 / 2 ∧
      K.level p ∈ Ioo (K.level q - 1 / 4) (K.level q + 1 / 4) :=
    (hV.eventually_mem ⟨hq.1, hR⟩).and
      (((K.isBandProfile.contDiff_steepProfile.continuous.continuousAt.comp hHc).eventually
          (eventually_lt_nhds hsteep)).and
        (hHc.eventually (Ioo_mem_nhds (by linarith) (by linarith))))
  obtain ⟨ε, hε, hεc⟩ := Metric.eventually_nhds_iff.1
    (((show Tendsto c (𝓝 0) (𝓝 q) by rw [← hc0]; exact hcc).eventually hev).and
      (Metric.ball_mem_nhds (0 : ℝ) hη))
  set τ := ε / 2 with hτ
  have hsmall : ∀ s ∈ Icc (-τ) τ, dist s 0 < ε := fun s hs => by
    rw [dist_zero_right, Real.norm_eq_abs]
    linarith [abs_le.2 hs, hτ]
  have hcI' : IsMIntegralCurveOn c D.field (Icc (-τ) τ) :=
    hcI.mono fun s hs => (hεc (hsmall s hs)).2
  have h0 : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hτ],
    by linarith [hτ]⟩
  have hdom' : ∀ s ∈ Icc (-τ) τ, c s ∈ (𝓡∂ 3).interior M \ S.carrier ∧
      K.width / 2 < K.radius (c s) := fun s hs => by
    obtain ⟨⟨h1, h2⟩, -⟩ := (hεc (hsmall s hs)).1
    exact ⟨h1, by linarith⟩
  have hmem : ∀ s ∈ Icc (-τ) τ, c s ∈ connectedComponentIn K.region q := fun s hs => by
    have hsub : c '' Icc (-τ) τ ⊆ K.region := image_subset_iff.2 fun r hr => by
      obtain ⟨⟨h1, h2⟩, h3, -⟩ := (hεc (hsmall r hr)).1
      exact ⟨h1, (h3.trans h2).le⟩
    exact (isPreconnected_Icc.image c hcI'.continuousOn).subset_connectedComponentIn
      ⟨0, h0, hc0⟩ hsub (mem_image_of_mem c hs)
  have hneL : D.field (c (-τ)) ≠ 0 := fun hz => hne (by
    rw [← hc0, apply_eq_of_field_eq_zero D.isGradientLike.1 ordConnected_Icc hcI'
      (left_mem_Icc.2 (h0.1.trans h0.2)) h0 hz]
    exact hz)
  have hlo := K.isCutModel.height_lt c (-τ) 0 (by linarith [hτ])
    (hcI'.mono (Icc_subset_Icc_right h0.2)) (fun s hs => hdom' s ⟨hs.1, hs.2.trans h0.2⟩) hneL
  have hhi := K.isCutModel.height_lt c 0 τ (by linarith [hτ])
    (hcI'.mono (Icc_subset_Icc_left h0.1)) (fun s hs => hdom' s ⟨h0.1.trans hs.1, hs.2⟩)
    (by rwa [hc0])
  rw [hc0] at hlo hhi
  have hl : -τ ∈ Icc (-τ) τ := left_mem_Icc.2 (h0.1.trans h0.2)
  have hr : τ ∈ Icc (-τ) τ := right_mem_Icc.2 (h0.1.trans h0.2)
  exact ⟨⟨c (-τ), hmem _ hl, (hεc (hsmall _ hl)).1.1.2, (hεc (hsmall _ hl)).1.2.2.1, hlo⟩,
    c τ, hmem _ hr, (hεc (hsmall _ hr)).1.1.2, hhi, (hεc (hsmall _ hr)).1.2.2.2⟩

/-- Every point of the region is in a component with one at which the function on the pieces
exceeds one half. -/
theorem exists_mem_component_half_lt {x : M} (hx : x ∈ K.region) :
    ∃ y ∈ connectedComponentIn K.region x, 1 / 2 < K.radius y := by
  rcases lt_or_ge (1 / 2) (K.radius x) with hR | hR
  · exact ⟨x, mem_connectedComponentIn hx, hR⟩
  obtain ⟨hd, hd'⟩ := K.isCutModel.delta_mem
  obtain ⟨z, t, hzt⟩ : ∃ z t, D.IsOnPiece C S z t x := by
    by_contra hcon
    push Not at hcon
    rw [K.isCutModel.eq_one x hx.1 hcon] at hR
    norm_num at hR
  have hz : K.rho z ≤ 1 / 2 := not_lt.1 fun h => hR.not_gt (K.isCutModel.half_lt z t x hzt h)
  have hwz : K.width ≤ K.rho z := K.isCutModel.eq_end z t x hzt hz ▸ (K.radius_mem hx).1
  obtain ⟨X, hXc, hX⟩ := K.exists_middle_section
  obtain ⟨t', ht', hH'⟩ := hX z hwz
  obtain ⟨c, hc, hct, hct', hP⟩ := hzt.exists_curve ht'
  have h1 : X z ∈ connectedComponentIn K.region x := by
    have h := K.mem_component_of_curve hc (fun s hs => (hP s hs).2.1) (by rwa [hct])
      (by rw [hct, hct', hH', K.isBandProfile.steepProfile_zero]; exact (K.radius_mem hx).1)
    rwa [hct, hct'] at h
  have hz2 : K.rho z < 2 := by linarith
  have hI : Icc (K.rho z) (3 / 4) ⊆ Ioo (0 : ℝ) 2 := fun r hr =>
    ⟨by linarith [hr.1, K.isEndFunction.pos z], by linarith [hr.2]⟩
  have hρ : ∀ r ∈ Icc (K.rho z) (3 / 4), K.rho (K.line z r) = r := fun r hr =>
    K.isEndFunction.apply_line z hz2 r (hI hr)
  have hline : ContinuousOn (fun r => X (K.line z r)) (Icc (K.rho z) (3 / 4)) := by
    refine hXc.comp (K.isEndFunction.contMDiffOn_line.continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun r hr => ⟨hz2, hI hr⟩) fun r hr => ?_
    show K.width ≤ K.rho (K.line z r)
    rw [hρ r hr]
    exact hwz.trans hr.1
  have hsub : (fun r => X (K.line z r)) '' Icc (K.rho z) (3 / 4) ⊆ K.region := by
    rintro _ ⟨r, hr, rfl⟩
    have hwr : K.width ≤ K.rho (K.line z r) := by rw [hρ r hr]; exact hwz.trans hr.1
    obtain ⟨s, hs, hH⟩ := hX _ hwr
    exact ⟨hs.2.1, by rw [hH, K.isBandProfile.steepProfile_zero]; exact K.width_le_radius hwr hs⟩
  have hl : K.rho z ∈ Icc (K.rho z) (3 / 4) := left_mem_Icc.2 (by linarith)
  have hr : (3 / 4 : ℝ) ∈ Icc (K.rho z) (3 / 4) := right_mem_Icc.2 (by linarith)
  refine ⟨X (K.line z (3 / 4)), ?_, ?_⟩
  · rw [connectedComponentIn_eq h1]
    exact (isPreconnected_Icc.image _ hline).subset_connectedComponentIn
      ⟨K.rho z, hl, by simp only [K.isEndFunction.line_self z hz2]⟩ hsub (mem_image_of_mem _ hr)
  · obtain ⟨s, hs, -⟩ := hX (K.line z (3 / 4)) (by rw [hρ _ hr]; linarith)
    exact K.isCutModel.half_lt _ s _ hs (by rw [hρ _ hr]; norm_num)

/-- **Every component of the region reaches the middle away from the ends.** -/
theorem exists_mem_component_middle {x : M} (hx : x ∈ K.region) :
    ∃ y ∈ connectedComponentIn K.region x, 1 / 2 < K.radius y ∧ |K.level y| < 1 / 4 := by
  obtain ⟨q, hq, hR⟩ := K.exists_mem_component_half_lt hx
  have hqr : q ∈ K.region := connectedComponentIn_subset _ _ hq
  rw [connectedComponentIn_eq hq]
  rcases lt_or_ge |K.level q| (1 / 4) with hH | hH
  · exact ⟨q, mem_connectedComponentIn hqr, hR, hH⟩
  obtain ⟨hd, hd'⟩ := K.isCutModel.delta_mem
  have hquarter : steepProfile K.width K.profile (1 / 4) ≤ 1 / 2 := by
    rw [K.isBandProfile.steepProfile_of_abs_le (by norm_num)]
    linarith
  rcases le_abs'.1 hH with hH | hH
  · obtain ⟨c, r, hr, hc, hc0, hU, hcr⟩ :=
      K.isCutModel.exists_neg_quarter q hqr.1 (K.radius_mem hqr).1 hH
    rw [← uIcc_of_le hr] at hc hU
    have hRr : K.radius (c r) = K.radius q :=
      (K.radius_eq_of_curve ordConnected_uIcc hc hU right_mem_uIcc left_mem_uIcc).trans
        (by rw [hc0])
    have h1 := K.mem_component_of_curve hc hU (by rwa [hc0])
      (by rw [hc0, hcr, steepProfile_neg]; linarith)
    rw [hc0] at h1
    obtain ⟨-, p, hp, hpR, hpH⟩ := K.exists_mem_component_beside
      (connectedComponentIn_subset _ _ h1) (by rwa [hRr]) (by rw [hcr]; norm_num)
    rw [hcr] at hpH
    rw [connectedComponentIn_eq h1]
    exact ⟨p, hp, hpR, abs_lt.2 ⟨hpH.1, by linarith [hpH.2]⟩⟩
  · obtain ⟨c, r, hr, hc, hc0, hU, hcr⟩ :=
      K.isCutModel.exists_quarter q hqr.1 (K.radius_mem hqr).1 hH
    rw [← uIcc_of_ge hr] at hc hU
    have hRr : K.radius (c r) = K.radius q :=
      (K.radius_eq_of_curve ordConnected_uIcc hc hU right_mem_uIcc left_mem_uIcc).trans
        (by rw [hc0])
    have h1 := K.mem_component_of_curve hc hU (by rwa [hc0]) (by rw [hc0, hcr]; linarith)
    rw [hc0] at h1
    obtain ⟨⟨p, hp, hpR, hpH⟩, -⟩ := K.exists_mem_component_beside
      (connectedComponentIn_subset _ _ h1) (by rwa [hRr]) (by rw [hcr]; norm_num)
    rw [hcr] at hpH
    rw [connectedComponentIn_eq h1]
    exact ⟨p, hp, hpR, abs_lt.2 ⟨by linarith [hpH.1], hpH.2⟩⟩

variable {MN : Type} [TopologicalSpace MN] [ChartedSpace (EuclideanHalfSpace 3) MN]
  [IsManifold (𝓡∂ 3) ∞ MN] [CompactSpace MN] [T2Space MN]
  {oN : Manifold.Orientation (𝓡∂ 3) MN} {γN : SuturedManifold oN} {e : MN → M} {a : ℝ}

/-- **A point to be kept in every component of the model.** -/
theorem exists_keptPoints (hK : K.IsModelCopy γN e a) {ι : M → M} {f : MN → M}
    (hι : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ι ((𝓡∂ 3).interior M \ S.carrier))
    (hpos : ∀ q ∈ (𝓡∂ 3).interior M \ S.carrier, ∀ v, IsPositiveFrame o q v →
      IsPositiveFrame o (ι q) fun k => mfderiv (𝓡∂ 3) (𝓡∂ 3) ι q (v k))
    (hf : ∀ x, 1 / 2 ≤ K.radius (e x) → |K.level (e x)| ≤ 1 / 4 → f x = ι (e x)) :
    ∀ x : MN, ∃ y ∈ connectedComponent x, (𝓡∂ 3).IsInteriorPoint y ∧
      IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ f y ∧ oN.PreservesAt o f y := by
  intro x
  obtain ⟨p, hp, hpR, hpH⟩ :=
    K.exists_mem_component_middle (hK.range_eq.subset (mem_range_self (f := e) x))
  obtain ⟨y, rfl⟩ := hK.range_eq.superset (connectedComponentIn_subset _ _ hp)
  have hec := hK.contMDiff.continuous
  have hcomp : y ∈ connectedComponent x := by
    have hpre : IsPreconnected (e ⁻¹' connectedComponentIn K.region (e x)) := by
      refine hK.isEmbedding.isInducing.isPreconnected_image.1 ?_
      rw [image_preimage_eq_of_subset (hK.range_eq ▸ connectedComponentIn_subset _ _)]
      exact isPreconnected_connectedComponentIn
    exact hpre.subset_connectedComponent
      (mem_connectedComponentIn (hK.range_eq.subset (mem_range_self (f := e) x))) hp
  obtain ⟨hd, hd'⟩ := K.isCutModel.delta_mem
  have hyi : (𝓡∂ 3).IsInteriorPoint y :=
    ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint y).resolve_right fun hb => by
      have he := (hK.mem_boundary_iff y).1 hb
      rw [K.isBandProfile.steepProfile_of_abs_le (by linarith)] at he
      nlinarith [sq_abs (K.level (e y)), abs_nonneg (K.level (e y))]
  have hU : ∀ w, e w ∈ (𝓡∂ 3).interior M \ S.carrier := fun w =>
    (hK.range_eq.subset (mem_range_self (f := e) w)).1
  have hopen := S.isOpen_interior_diff_carrier
  have hev : (ι ∘ e) =ᶠ[𝓝 y] f := by
    have h1 : ContinuousAt K.radius (e y) :=
      K.isCutModel.continuousOn_piece.continuousAt (hopen.mem_nhds (hU y))
    have h2 : ContinuousAt K.level (e y) := K.isCutModel.continuousOn_height.continuousAt
      (K.isOpen_domain.mem_nhds ⟨hU y, by linarith⟩)
    filter_upwards [((h1.comp hec.continuousAt).eventually (eventually_gt_nhds hpR)),
      ((h2.abs.comp hec.continuousAt).eventually (eventually_lt_nhds hpH))] with w hw hw'
    exact (hf w hw.le hw'.le).symm
  have hιd : ∀ w, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ ι (e w) := fun w =>
    hι.contMDiffAt (hopen.mem_nhds (hU w))
  have ho : oN.PreservesAt o (ι ∘ e) y :=
    (preservesAt_of_isPositiveFrame (hpos _ (hU y))).comp (hK.preservesAt y hyi)
      ((hιd y).mdifferentiableAt (by simp)) ((hK.contMDiff y).mdifferentiableAt (by simp))
  have hbij : Bijective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (ι ∘ e) y) := by
    obtain ⟨A, hA, -⟩ := ho
    exact (funext hA : ⇑A = _) ▸ A.bijective
  exact ⟨y, hcomp, hyi, isLocalDiffeomorphAt_congr_of_eventuallyEq
    (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hyi
      (.of_forall fun w => (hιd w).comp w (hK.contMDiff w)) hbij) hev,
    ho.congr_of_eventuallyEq hev⟩

end CutData

end FarFloer.Sutured

end
