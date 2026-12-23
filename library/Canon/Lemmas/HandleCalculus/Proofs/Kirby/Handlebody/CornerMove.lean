/-
Rounding the corners along finitely many tori of a manifold.
-/
import Canon.Lemmas.Kirby.ZeroTrace.HandleRounding
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Rounding along tori

Let finitely many disjoint tori of a four-manifold have coordinates `(a, b)` of `ℂ × ℂ`, the torus
being `‖a‖ = ‖b‖ = 1`.  The rounding map of these coordinates, spread by the identity, is a
homeomorphism of the manifold which is a local diffeomorphism off the tori.

## Main definitions

* `Handlebody.torusBox`, `Handlebody.torusCore`: where the coordinates are
  needed and where the map is not the identity.

## Main results

* `Handlebody.exists_cornerMove`: the homeomorphism.
-/

noncomputable section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology

open Kirby Kirby.HandleRounding

namespace HandleCalculus.Handlebody

/-- The open set where both radii lie between `1/2` and `3/2`. -/
def torusBox : Set (ℂ × ℂ) := (ball 0 (3 / 2) ×ˢ ball 0 (3 / 2)) \
  (closedBall 0 (1 / 2) ×ˢ univ ∪ univ ×ˢ closedBall 0 (1 / 2))

/-- The compact set where both radii lie between `4/5` and `6/5`. -/
def torusCore : Set (ℂ × ℂ) := (closedBall 0 (6 / 5) \ ball 0 (4 / 5)) ×ˢ
  (closedBall 0 (6 / 5) \ ball 0 (4 / 5))

/-- The box in the radii. -/
theorem mem_torusBox_iff {q : ℂ × ℂ} :
    q ∈ torusBox ↔ (1 / 2 < ‖q.1‖ ∧ ‖q.1‖ < 3 / 2) ∧ 1 / 2 < ‖q.2‖ ∧ ‖q.2‖ < 3 / 2 := by
  simp only [torusBox, Set.mem_sdiff, mem_prod, mem_ball_zero_iff, mem_union, mem_univ, and_true,
    true_and, mem_closedBall_zero_iff, not_or, not_le]
  tauto

/-- The core in the radii. -/
theorem mem_torusCore_iff {q : ℂ × ℂ} :
    q ∈ torusCore ↔ (4 / 5 ≤ ‖q.1‖ ∧ ‖q.1‖ ≤ 6 / 5) ∧ 4 / 5 ≤ ‖q.2‖ ∧ ‖q.2‖ ≤ 6 / 5 := by
  simp only [torusCore, mem_prod, Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  tauto

/-- The box is open. -/
theorem isOpen_torusBox : IsOpen torusBox :=
  (isOpen_ball.prod isOpen_ball).sdiff
    ((isClosed_closedBall.prod isClosed_univ).union (isClosed_univ.prod isClosed_closedBall))

/-- The core is compact. -/
theorem isCompact_torusCore : IsCompact torusCore :=
  ((isCompact_closedBall _ _).diff isOpen_ball).prod ((isCompact_closedBall _ _).diff isOpen_ball)

/-- The core lies in the box. -/
theorem torusCore_subset_torusBox : torusCore ⊆ torusBox := fun q hq => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_torusCore_iff.1 hq
  exact mem_torusBox_iff.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Outside the core the rounding map is the identity. -/
theorem roundCorner_eq_self_of_notMem {q : ℂ × ℂ} (h : q ∉ torusCore) : roundCorner q = q := by
  refine roundCorner_eq_self ?_
  by_contra h0
  obtain ⟨h1, h2, h3, h4⟩ := near_of_push_ne_zero h0
  exact h (mem_torusCore_iff.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)

/-- The rounding map keeps the core. -/
theorem roundCorner_mem_torusCore {q : ℂ × ℂ} (h : q ∈ torusCore) : roundCorner q ∈ torusCore := by
  by_cases h0 : push q = 0
  · rwa [roundCorner_eq_self h0]
  obtain ⟨h1, h2, h3, h4⟩ := near_of_push_ne_zero h0
  have := push_le q
  have := push_nonneg q
  rw [mem_torusCore_iff, norm_roundCorner_fst, norm_roundCorner_snd]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- The rounding map keeps the box, and only points of the box go into it. -/
theorem roundCorner_mem_torusBox_iff {q : ℂ × ℂ} : roundCorner q ∈ torusBox ↔ q ∈ torusBox := by
  by_cases h : q ∈ torusCore
  · exact iff_of_true (torusCore_subset_torusBox (roundCorner_mem_torusCore h))
      (torusCore_subset_torusBox h)
  · rw [roundCorner_eq_self_of_notMem h]

/-- Off the torus the rounding map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_roundCorner {q : ℂ × ℂ} (h : ¬(‖q.1‖ = 1 ∧ ‖q.2‖ = 1)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ roundCorner q := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · have ho : IsOpen {p : ℂ × ℂ | ¬(‖p.1‖ = 1 ∧ ‖p.2‖ = 1)} :=
      ((isClosed_eq continuous_fst.norm continuous_const).inter
        (isClosed_eq continuous_snd.norm continuous_const)).isOpen_compl
    filter_upwards [ho.mem_nhds h] with p hp using (contDiffAt_roundCorner hp).contMDiffAt
  · rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_roundCorner h

variable {ι : Type*} [Finite ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W]
  [ChartedSpace H W] {e : ι → ℂ × ℂ → W}

/-- The rounding along tori with disjoint coordinates. -/
theorem exists_cornerMove
    (he : ∀ i, ∀ q ∈ torusBox, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ (e i) q)
    (hinj : ∀ i j, ∀ q ∈ torusBox, ∀ q' ∈ torusBox, e i q = e j q' → i = j ∧ q = q') :
    ∃ ρ : W ≃ₜ W, (∀ i, ∀ q ∈ torusBox, ρ (e i q) = e i (roundCorner q)) ∧
      (∀ x ∉ ⋃ i, e i '' torusCore, ρ x = x) ∧
      ∀ x, (∀ i, ∀ q ∈ torusBox, ‖q.1‖ = 1 → ‖q.2‖ = 1 → e i q ≠ x) →
        IsLocalDiffeomorphAt I I ∞ ρ x := by
  classical
  let ρ : W → W := fun x =>
    if h : ∃ p : ι × (ℂ × ℂ), p.2 ∈ torusBox ∧ e p.1 p.2 = x then
      e h.choose.1 (roundCorner h.choose.2) else x
  have hρ : ∀ i, ∀ q ∈ torusBox, ρ (e i q) = e i (roundCorner q) := fun i q hq => by
    have h : ∃ p : ι × (ℂ × ℂ), p.2 ∈ torusBox ∧ e p.1 p.2 = e i q := ⟨(i, q), hq, rfl⟩
    obtain ⟨h1, h2⟩ := hinj _ i _ h.choose_spec.1 q hq h.choose_spec.2
    simp only [ρ, dif_pos h, h1, h2]
  set K : Set W := ⋃ i, e i '' torusCore with hKdef
  have hec : ∀ i, ∀ q ∈ torusBox, ContinuousAt (e i) q := fun i q hq =>
    (he i q hq).contMDiffAt.continuousAt
  have hK : IsCompact K := isCompact_iUnion fun i =>
    isCompact_torusCore.image_of_continuousOn fun q hq =>
      (hec i q (torusCore_subset_torusBox hq)).continuousWithinAt
  have hout : ∀ x ∉ K, ρ x = x := fun x hx => by
    by_cases h : ∃ p : ι × (ℂ × ℂ), p.2 ∈ torusBox ∧ e p.1 p.2 = x
    · obtain ⟨⟨i, q⟩, hq, rfl⟩ := h
      rw [hρ i q hq, roundCorner_eq_self_of_notMem fun hc =>
        hx (mem_iUnion.2 ⟨i, q, hc, rfl⟩)]
    · simp only [ρ, dif_neg h]
  -- near a point of a box the map is the rounding map in the coordinates
  have hnear : ∀ i, ∀ q (hq : q ∈ torusBox),
      ρ =ᶠ[𝓝 (e i q)] e i ∘ roundCorner ∘ (he i q hq).localInverse := fun i q hq => by
    set g := (he i q hq).localInverse
    have h1 : g (e i q) = q :=
      (he i q hq).localInverse_left_inv (he i q hq).localInverse_mem_target
    filter_upwards [g.open_source.mem_nhds (he i q hq).localInverse_mem_source,
      (he i q hq).localInverse_contMDiffAt.continuousAt.eventually_mem
        (isOpen_torusBox.mem_nhds (by rw [h1]; exact hq))] with y hy hy'
    show ρ y = e i (roundCorner (g y))
    rw [← hρ i (g y) hy']
    exact congrArg ρ ((he i q hq).localInverse_right_inv hy).symm
  have hboxout : ∀ x, x ∉ (⋃ i, e i '' torusBox) → ∀ᶠ y in 𝓝 x, ρ y = y := fun x hx =>
    mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds fun hm => hx
      (iUnion_mono (fun i => image_mono torusCore_subset_torusBox) hm)) hout
  have hcont : Continuous ρ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ ⋃ i, e i '' torusBox
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      refine ContinuousAt.congr ?_ (hnear i q hq).symm
      have h1 : (he i q hq).localInverse (e i q) = q :=
        (he i q hq).localInverse_left_inv (he i q hq).localInverse_mem_target
      refine ContinuousAt.comp ?_ (continuous_roundCorner.continuousAt.comp
        (he i q hq).localInverse_contMDiffAt.continuousAt)
      rw [comp_apply, h1]
      exact hec i _ (roundCorner_mem_torusBox_iff.2 hq)
    · exact continuousAt_id.congr (Filter.EventuallyEq.symm (hboxout x hx))
  have hinjρ : Injective ρ := by
    have key : ∀ i, ∀ q ∈ torusBox, ∀ y, ρ y = ρ (e i q) → y = e i q := fun i q hq y hy => by
      rw [hρ i q hq] at hy
      by_cases hyb : y ∈ ⋃ j, e j '' torusBox
      · obtain ⟨j, q', hq', rfl⟩ := mem_iUnion.1 hyb
        rw [hρ j q' hq'] at hy
        obtain ⟨rfl, h2⟩ := hinj j i _ (roundCorner_mem_torusBox_iff.2 hq') _
          (roundCorner_mem_torusBox_iff.2 hq) hy
        rw [injective_roundCorner h2]
      · rw [(hboxout y hyb).self_of_nhds] at hy
        have hm : y ∈ ⋃ j, e j '' torusBox :=
          mem_iUnion.2 ⟨i, _, roundCorner_mem_torusBox_iff.2 hq, hy.symm⟩
        exact absurd hm hyb
    intro x y hxy
    by_cases hx : x ∈ ⋃ i, e i '' torusBox
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact (key i q hq y hxy.symm).symm
    by_cases hy : y ∈ ⋃ i, e i '' torusBox
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hy
      exact key i q hq x hxy
    rwa [(hboxout x hx).self_of_nhds, (hboxout y hy).self_of_nhds] at hxy
  have hsurj : Surjective ρ := fun x => by
    by_cases hx : x ∈ ⋃ i, e i '' torusBox
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨p, rfl⟩ := surjective_roundCorner q
      exact ⟨e i p, hρ i p (roundCorner_mem_torusBox_iff.1 hq)⟩
    · exact ⟨x, (hboxout x hx).self_of_nhds⟩
  -- the map is closed: off the core it is the identity
  have hclosed : IsClosedMap ρ := fun A hA => by
    have hid : ∀ x ∈ closure Kᶜ, ρ x = x := fun x hx =>
      closure_minimal (fun y hy => hout y hy) (isClosed_eq hcont continuous_id) hx
    have e1 : ρ '' A = ρ '' (A ∩ K) ∪ A ∩ closure Kᶜ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        by_cases hxK : x ∈ K
        · exact Or.inl ⟨x, ⟨hx, hxK⟩, rfl⟩
        · rw [hout x hxK]
          exact Or.inr ⟨hx, subset_closure hxK⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨hy, hy'⟩)
        · exact mem_image_of_mem ρ hx.1
        · exact ⟨y, hy, hid y hy'⟩
    rw [e1]
    exact ((hK.inter_left hA).image hcont).isClosed.union (hA.inter isClosed_closure)
  refine ⟨(Equiv.ofBijective ρ ⟨hinjρ, hsurj⟩).toHomeomorphOfContinuousClosed hcont hclosed,
    hρ, hout, fun x hx => ?_⟩
  by_cases hxb : x ∈ ⋃ i, e i '' torusBox
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hxb
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (he i q hq)
      (j' := e i ∘ roundCorner) ((isLocalDiffeomorphAt_roundCorner fun h =>
        hx i q hq h.1 h.2 rfl).comp I W (he i _ (roundCorner_mem_torusBox_iff.2 hq))) ?_
    filter_upwards [isOpen_torusBox.mem_nhds hq] with u hu using hρ i u hu
  · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((Diffeomorph.refl I W ∞).isLocalDiffeomorph x) (Filter.EventuallyEq.symm (hboxout x hxb))

end HandleCalculus.Handlebody

end
