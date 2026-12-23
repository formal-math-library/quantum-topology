/-
Handle slides of trisection diagrams by ribbon neighbourhoods of two curves and an arc.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlanePants
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Trisection.Moves

/-!
# Handle slides along an arc

A handle slide of a trisection diagram replaces a curve by the third boundary curve of a ribbon
neighbourhood of two curves of one colour and an arc between them.

## Main results

* `Trisection.isHandleSlide_iff_ribbon`: handle slides are those along arcs.
-/

open Set Metric Topology
open scoped Manifold ContDiff

namespace Trisection

/-- A neighbourhood of the disc with two holes contains a disc with two smaller holes. -/
theorem exists_ribbon_subset {N : Set ℂ} (hN : IsOpen N) (h : Manifold3.discWithHoles 2 ⊆ N) :
    ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ closedBall (0 : ℂ) 3 \ (ball 0 r ∪ ball 1 r) ⊆ N := by
  obtain ⟨δ, hδ, hsub⟩ := FloerAnalysis.isCompact_discWithHoles_two.exists_thickening_subset_open
    hN h
  obtain ⟨r, hr, hr'⟩ := exists_between (max_lt (by norm_num : (0 : ℝ) < 1 / 4)
    (sub_lt_self (1 / 4 : ℝ) hδ))
  have hr0 : 0 < r := (le_max_left _ _).trans_lt hr
  have hrδ : 1 / 4 - r < δ := by linarith [(le_max_right _ _).trans_lt hr]
  -- a point near one of the holes is close to the circle of the hole
  have key : ∀ w : ℂ, r ≤ ‖w‖ → ‖w‖ < 1 / 4 → ∃ v : ℂ, ‖v‖ = 1 / 4 ∧ dist w v < δ := by
    intro w hw hw'
    have hw0 : 0 < ‖w‖ := hr0.trans_le hw
    refine ⟨((1 / 4 / ‖w‖ : ℝ) : ℂ) * w, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hw0.ne']
    · have : w - ((1 / 4 / ‖w‖ : ℝ) : ℂ) * w = ((1 - 1 / 4 / ‖w‖ : ℝ) : ℂ) * w := by
        push_cast
        ring
      rw [dist_eq_norm, this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        ← abs_of_pos hw0, ← abs_mul, abs_of_pos hw0, sub_mul, one_mul,
        div_mul_cancel₀ _ hw0.ne', abs_sub_comm, abs_of_pos (by linarith)]
      linarith
  refine ⟨r, hr0, hr', fun z hz => hsub ?_⟩
  obtain ⟨hz3, hz⟩ := hz
  simp only [mem_union, mem_ball, not_or, not_lt, dist_eq_norm, sub_zero] at hz
  rw [mem_closedBall_zero_iff] at hz3
  rw [mem_thickening_iff]
  rcases lt_or_ge ‖z‖ (1 / 4) with h0 | h0
  · obtain ⟨v, hv, hd⟩ := key z hz.1 h0
    refine ⟨v, FloerAnalysis.mem_discWithHoles_two.2 ⟨by linarith, hv.ge, ?_⟩, hd⟩
    have := norm_sub_norm_le (1 : ℂ) v
    rw [norm_one, norm_sub_rev] at this
    linarith
  rcases lt_or_ge ‖z - 1‖ (1 / 4) with h1 | h1
  · obtain ⟨v, hv, hd⟩ := key (z - 1) hz.2 h1
    have h2 := norm_sub_norm_le (1 : ℂ) (-v)
    have h3 := norm_add_le v 1
    rw [norm_one, norm_neg, sub_neg_eq_add, add_comm] at h2
    rw [norm_one] at h3
    refine ⟨v + 1, FloerAnalysis.mem_discWithHoles_two.2 ⟨by linarith, by linarith, ?_⟩, ?_⟩
    · rw [add_sub_cancel_right, hv]
    · rwa [dist_eq_norm, ← sub_sub, sub_right_comm, ← dist_eq_norm]
  · exact ⟨z, FloerAnalysis.mem_discWithHoles_two.2 ⟨hz3, h0, h1⟩, by simpa using hδ⟩

/-- **A handle slide replaces a curve by the third boundary curve of a ribbon neighbourhood.**  The
ribbon neighbourhood of two curves `i` and `j` of one colour and of an arc between them is the image
of the closed disc of radius `3` without two open discs of radius `r < 1 / 4` about `0` and `1`.
The curves are those of the circles of radius `1 / 4` about `0` and `1`, and the arc that of the
segment between them.  The three boundary curves are the images of the circles of radius `r`, which
are parallel to the two curves, and that of the outer circle, which replaces the curve `i`. -/
theorem isHandleSlide_iff_ribbon {T T' : Diagram} :
    IsHandleSlide T T' ↔ ∃ (h : T'.surface = T.surface) (c : Fin 3) (i j : Fin T.genus),
      i ≠ j ∧ (∀ c', c' ≠ c → T'.systemOn h c' = T.system c') ∧
      ∃ (r : ℝ) (K : Set ℂ) (E : ℂ → T.surface.carrier), 0 < r ∧ r < 1 / 4 ∧
        K = closedBall 0 3 \ (ball 0 r ∪ ball 1 r) ∧
        IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ E K ∧ InjOn E K ∧
        E '' sphere 0 (1 / 4) = range (T.curve c i) ∧
        E '' sphere 1 (1 / 4) = range (T.curve c j) ∧
        (∀ l, l ≠ i → l ≠ j → Disjoint (E '' K) (range (T.curve c l))) ∧
        T'.systemOn h c = (⋃ (l) (_ : l ≠ i), range (T.curve c l)) ∪ E '' sphere 0 3 := by
  constructor
  · rintro ⟨h, c, i, j, P, hij, hoth, hP, hinj, hPi, hPj, hdis, hsys⟩
    obtain ⟨V, hV, hsub, hinjV⟩ := hinj.exists_isOpen_superset
      FloerAnalysis.isCompact_discWithHoles_two (fun x hx => (hP ⟨x, hx⟩).contMDiffAt.continuousAt)
      fun x hx => (hP ⟨x, hx⟩).exists_injOn
    let W : Set ℂ := {x | IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ P x}
    have hW : IsOpen W := isOpen_iff_mem_nhds.2 fun x ⟨Φ, hx, hΦ⟩ =>
      Filter.mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
    have hWP : ContinuousOn P W := fun x hx => hx.contMDiffAt.continuousAt.continuousWithinAt
    let C : Set T.surface.carrier := ⋃ (l) (_ : l ≠ i ∧ l ≠ j), range (T.curve c l)
    have hC : IsClosed C := isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
      (isCompact_range (T.isSmoothEmbedding c l).isEmbedding.continuous).isClosed
    obtain ⟨r, hr, hr', hN⟩ := exists_ribbon_subset
      (hV.inter (hWP.isOpen_inter_preimage hW hC.isOpen_compl)) fun x hx =>
        ⟨hsub hx, hP ⟨x, hx⟩, fun hxC => by
          obtain ⟨l, ⟨hli, hlj⟩, hl⟩ := mem_iUnion₂.1 hxC
          exact disjoint_left.1 (hdis l hli hlj) (mem_image_of_mem P hx) hl⟩
    refine ⟨h, c, i, j, hij, hoth, r, _, P, hr, hr', rfl, fun x => (hN x.2).2.1,
      hinjV.mono fun x hx => (hN hx).1, hPi, hPj, fun l hli hlj => disjoint_left.2 ?_, hsys⟩
    rintro _ ⟨x, hx, rfl⟩ hl
    exact (hN hx).2.2 (mem_iUnion₂.2 ⟨l, ⟨hli, hlj⟩, hl⟩)
  · rintro ⟨h, c, i, j, hij, hoth, r, K, E, hr, hr', rfl, hE, hinj, hEi, hEj, hdis, hsys⟩
    have hsub : Manifold3.discWithHoles 2 ⊆ closedBall 0 3 \ (ball 0 r ∪ ball 1 r) := fun z hz => by
      obtain ⟨h3, h0, h1⟩ := FloerAnalysis.mem_discWithHoles_two.1 hz
      simp only [mem_sdiff, mem_closedBall_zero_iff, mem_union, mem_ball, not_or, not_lt,
        dist_eq_norm, sub_zero]
      exact ⟨h3, by linarith, by linarith⟩
    exact ⟨h, c, i, j, E, hij, hoth, fun x => hE ⟨x, hsub x.2⟩, hinj.mono hsub, hEi, hEj,
      fun l hli hlj => (hdis l hli hlj).mono_left (image_mono hsub), hsys⟩

end Trisection
