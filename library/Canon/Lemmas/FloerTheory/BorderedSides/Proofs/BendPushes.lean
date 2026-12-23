/-
What is above and below a side pushed off the core of the chart of a bend.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Placed
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendPush

/-!
# The two bodies of a side pushed off a bend

In the chart of a bend `V` of a side `U` of the interior the points outside `U`, and those below
it in the manifold with boundary, are moved off the core into those outside, respectively below,
`V`, and nothing off the chart moves.  So discs and homotopies in a body of the side off the
chart give discs and homotopies in that of the bend, with the same ends.

## Main results

* `FloerTheory.BorderedSides.exists_chartMove`: a map of the model carried by a chart.
* `FloerTheory.BorderedSides.exists_upperPush`: the map outside the side.
* `FloerTheory.BorderedSides.exists_lowerPush`: the map below it.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function Canon Canon.BirthModel Bridge.Stable FloerAnalysis.MOV

noncomputable section

namespace FloerTheory.BorderedSides

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {P : Type*} [TopologicalSpace P] [T2Space P]
  {ι : P → Y} {U V : Set P}
  {ψ : OpenPartialHomeomorph P Space}

/-- A continuous map of the model between sides `SA` and `SB`, fixed far out, is carried by a
chart to a map of a set `A` which reads as `SA` in the chart and keeps the chart. -/
theorem exists_chartMove {X : Type*} [TopologicalSpace X] [T2Space X]
    {ψ : OpenPartialHomeomorph X Space} (hball : closedBall 0 128 ⊆ ψ.target)
    {SA SB : Space → Prop} {F : Space → Space}
    (hFc : Continuous F) (hF : ∀ p, SA p →
      SB (F p) ∧ (110 ≤ ‖p‖ → F p = p) ∧ (‖p‖ < 110 → ‖F p‖ ≤ 128))
    {A B : Set X} (hA : ∀ x ∈ ψ.source, x ∈ A ↔ SA (ψ x))
    (hB : ∀ x ∈ ψ.source, x ∈ B ↔ SB (ψ x)) (hout : ∀ x ∈ A, x ∉ ψ.source → x ∈ B) :
    ∃ r : X → X, ContinuousOn r A ∧ MapsTo r A B ∧
      (∀ x ∉ ψ.source, r x = x) ∧ ∀ x ∈ A, x ∈ ψ.source → r x ∈ ψ.source := by
  classical
  set r : X → X := fun x => if x ∈ ψ.source then ψ.symm (F (ψ x)) else x
    with hr
  have htgt : ∀ x ∈ A, x ∈ ψ.source → F (ψ x) ∈ ψ.target := fun x hxA hxs => by
    obtain ⟨-, h1, h2⟩ := hF _ ((hA x hxs).1 hxA)
    rcases le_or_gt 110 ‖ψ x‖ with hp | hp
    · rw [h1 hp]; exact ψ.map_source hxs
    · exact hball (mem_closedBall_zero_iff.2 (h2 hp))
  set C := ψ.symm '' closedBall (0 : Space) 110
  have hCsub : closedBall (0 : Space) 110 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hC : IsClosed C :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hCsub)).isClosed
  have hid : ∀ x ∈ A, x ∉ C → r x = x := fun x hxA hxC => by
    by_cases hxs : x ∈ ψ.source
    · have hp : 110 ≤ ‖ψ x‖ := le_of_not_gt fun hlt =>
        hxC ⟨ψ x, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hxs⟩
      simp only [hr, if_pos hxs, (hF _ ((hA x hxs).1 hxA)).2.1 hp, ψ.left_inv hxs]
    · simp only [hr, if_neg hxs]
  refine ⟨r, fun x hxA => ?_, fun x hxA => ?_, fun x hxs => if_neg hxs, fun x hxA hxs => ?_⟩
  · by_cases hxs : x ∈ ψ.source
    · have hc : ContinuousAt (fun y => ψ.symm (F (ψ y))) x :=
        ContinuousAt.comp (f := fun y => F (ψ y)) (ψ.continuousAt_symm (htgt x hxA hxs))
          ((hFc.continuousAt (x := ψ x)).comp (ψ.continuousAt hxs))
      refine hc.continuousWithinAt.congr_of_eventuallyEq ?_ (if_pos hxs)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ψ.open_source.mem_nhds hxs)] with y hy
      exact if_pos hy
    · have hxC : x ∉ C := fun ⟨p, hp, e⟩ => hxs (e ▸ ψ.map_target (hCsub hp))
      refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (if_neg hxs)
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hC.isOpen_compl.mem_nhds hxC)] with y hyA hyC
      exact hid y hyA hyC
  · by_cases hxs : x ∈ ψ.source
    · simp only [hr, if_pos hxs]
      rw [hB _ (ψ.map_target (htgt x hxA hxs)), ψ.right_inv (htgt x hxA hxs)]
      exact (hF _ ((hA x hxs).1 hxA)).1
    · simp only [hr, if_neg hxs]
      exact hout x hxA hxs
  · simp only [hr, if_pos hxs]
    exact ψ.map_target (htgt x hxA hxs)

/-- Off the chart of a bend the closures of the bend and of the side agree. -/
theorem mem_closure_iff_out (hball : closedBall 0 128 ⊆ ψ.target)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0))
    (hout : ∀ y ∉ ψ.source, (y ∈ V ↔ y ∈ U)) {x : P} (hx : x ∉ ψ.source) :
    x ∈ closure V ↔ x ∈ closure U := by
  have hsub : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  have hC : IsClosed (ψ.symm '' closedBall (0 : Space) 46) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono hsub)).isClosed
  simp only [mem_closure_iff_frequently]
  refine frequently_congr ?_
  filter_upwards [hC.isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ => hx (h ▸ ψ.map_target (hsub hp))]
    with y hy
  exact Bridge.Stable.mem_iff_of_notMem_core hin hout fun hys => le_of_not_gt fun hlt =>
    hy ⟨ψ y, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hys⟩

/-- **What is outside a side is pushed outside its bend**, fixed off the chart. -/
theorem exists_upperPush (hball : closedBall 0 128 ⊆ ψ.target)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0))
    (hout : ∀ y ∉ ψ.source, (y ∈ V ↔ y ∈ U)) :
    ∃ r : P → P, ContinuousOn r Uᶜ ∧ MapsTo r Uᶜ Vᶜ ∧ ∀ y ∉ ψ.source, r y = y := by
  obtain ⟨F, hFc, hF⟩ := exists_push_model 1 (Or.inl rfl)
  obtain ⟨r, hrc, hrm, hrfix, -⟩ := exists_chartMove (A := Uᶜ) (B := Vᶜ)
    (SA := fun p => 0 ≤ 1 * flat 1 (-1) p) (SB := fun p => 0 ≤ 1 * height 1 (-1) 0 p)
    hball hFc (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hF p hp
      exact ⟨by rwa [height_zero_eq_flat 1 (-1) (by nlinarith)], h3, h4⟩)
    (fun x hx => by rw [mem_compl_iff, (hin x hx).1, not_lt, one_mul])
    (fun x hx => by rw [mem_compl_iff, (hin x hx).2, not_lt, one_mul])
    fun x hx hxs => fun hxV => hx ((hout x hxs).1 hxV)
  exact ⟨r, hrc, hrm, hrfix⟩

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]

/-- **What is below a side is pushed below its bend**, fixed off the chart. -/
theorem exists_lowerPush (hι : Topology.IsOpenEmbedding ι)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ P) (hball : closedBall 0 128 ⊆ ψ.target)
    (hin : ∀ y ∈ ψ.source, (y ∈ U ↔ flat 1 (-1) (ψ y) < 0) ∧
      (y ∈ V ↔ height 1 (-1) 0 (ψ y) < 0))
    (hout : ∀ y ∉ ψ.source, (y ∈ V ↔ y ∈ U)) :
    ∃ r : Y → Y, ContinuousOn r (lowerBody ι U) ∧
      MapsTo r (lowerBody ι U) (lowerBody ι V) ∧ ∀ q ∉ ι '' ψ.source, r q = q := by
  rcases isEmpty_or_nonempty P with hP | hP
  · refine ⟨id, continuousOn_id, fun q _ => ?_, fun _ _ => rfl⟩
    rintro ⟨y, -, -⟩
    exact isEmptyElim y
  set σ := hι.toOpenPartialHomeomorph ι
  have hσ : ∀ y, σ.symm (ι y) = y := fun y => hι.toOpenPartialHomeomorph_left_inv ι
  set Ψ := σ.symm.trans ψ
  have hsrc : Ψ.source = ι '' ψ.source := by
    ext q
    simp only [Ψ, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.symm_source, σ, hι.toOpenPartialHomeomorph_target]
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      exact ⟨y, by rwa [hσ] at hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mem_range_self y, by rwa [hσ]⟩
  have hΨ : ∀ y, Ψ (ι y) = ψ y := fun y => congrArg ψ (hσ y)
  have hlow : ∀ (W : Set P) (y : P), ι y ∈ lowerBody ι W ↔ y ∈ closure W := fun W y => by
    rw [lowerBody, mem_compl_iff, hι.injective.mem_set_image, mem_compl_iff, not_not]
  obtain ⟨F, hFc, hF⟩ := exists_push_model (-1) (Or.inr rfl)
  obtain ⟨r, hrc, hrm, hrfix, -⟩ := exists_chartMove (ψ := Ψ) (A := lowerBody ι U)
    (B := lowerBody ι V)
    (SA := fun p => 0 ≤ (-1) * flat 1 (-1) p) (SB := fun p => 0 ≤ (-1) * height 1 (-1) 0 p)
    (fun p hp => ⟨hball hp, by simp [σ]⟩) hFc
    (fun p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hF p hp
      exact ⟨by rwa [height_zero_eq_flat 1 (-1) (by nlinarith)], h3, h4⟩)
    (fun q hq => by
      obtain ⟨y, hy, rfl⟩ := hsrc ▸ hq
      rw [hlow, hΨ, mem_closure_iff_nonpos hψ (contDiff_flat 1 (-1))
        (fun p _ => fderiv_flat_ne_zero p) (fun z hz => (hin z hz).1) hy, neg_one_mul, neg_nonneg])
    (fun q hq => by
      obtain ⟨y, hy, rfl⟩ := hsrc ▸ hq
      rw [hlow, hΨ, mem_closure_iff_nonpos hψ (contDiff_height 1 (-1) 0)
        (fun p hp => fderiv_height_ne_zero hp) (fun z hz => (hin z hz).2) hy, neg_one_mul,
        neg_nonneg])
    fun q hq hqs => by
      by_cases hr : q ∈ range ι
      · obtain ⟨y, rfl⟩ := hr
        rw [hlow] at hq ⊢
        exact (mem_closure_iff_out hball hin hout fun hy =>
          hqs (hsrc ▸ mem_image_of_mem ι hy)).2 hq
      · exact fun ⟨y, _, hy⟩ => hr ⟨y, hy⟩
  exact ⟨r, hrc, hrm, hsrc ▸ hrfix⟩

end FloerTheory.BorderedSides

end
