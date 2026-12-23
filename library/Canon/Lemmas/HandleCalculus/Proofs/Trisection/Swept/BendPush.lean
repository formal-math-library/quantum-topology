/-
The function of a sweep pushed by the sweep of a bend.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.BendBox

/-!
# Pushing a sweep by a bend

In a chart over the slab in which a function is a multiple of the model without critical points,
that multiple of the sweep of a bend replaces the function above the top and is faded out below
it; outside a compact part of the chart the function is not changed.

## Main definitions

* `HandleCalculus.Trisect.bendCore`: the compact part of the slab.

## Main results

* `HandleCalculus.Trisect.exists_bendPush`: the pushed function and its derivatives in the chart.
-/

noncomputable section

open Set Filter Function Metric Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open PieceSplitting Canon.BirthModel

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The part of the slab in which a bend changes a function. -/
def bendCore : Set (Space × ℝ) := closedBall 0 46 ×ˢ Icc (-1 / 2) 1

/-- It is compact and in the slab. -/
theorem bendCore_spec : IsCompact bendCore ∧ bendCore ⊆ bendSlab :=
  ⟨(isCompact_closedBall _ _).prod isCompact_Icc, fun _ h =>
    ⟨closedBall_subset_ball (by norm_num) h.1, by linarith [h.2.1], by linarith [h.2.2]⟩⟩

/-- A function composed with a chart has the composed derivative. -/
theorem fderiv_apply_of_comp_eq {Λ : OpenPartialHomeomorph (Space × ℝ) E4}
    (hΛc : ContDiffOn ℝ ∞ Λ Λ.source) {r : Space × ℝ} (hr : r ∈ Λ.source) {g : E4 → ℝ}
    (hg : DifferentiableAt ℝ g (Λ r)) {F : Space × ℝ → ℝ}
    (h : (fun r => g (Λ r)) =ᶠ[𝓝 r] F) (v : Space × ℝ) :
    fderiv ℝ g (Λ r) (fderiv ℝ Λ r v) = fderiv ℝ F r v := by
  rw [← h.fderiv_eq, show (fun r => g (Λ r)) = g ∘ Λ from rfl, fderiv_comp r hg
    ((hΛc.contDiffAt (Λ.open_source.mem_nhds hr)).differentiableAt (by simp))]
  rfl

/-- **The pushed function.** -/
theorem exists_bendPush {h : E4 → ℝ} (hh : ContDiff ℝ ∞ h) {ε : ℝ} (hε : ε ≠ 0)
    {Λ : OpenPartialHomeomorph (Space × ℝ) E4} (hΛs : Λ.source = bendSlab)
    (hΛc : ContDiffOn ℝ ∞ Λ Λ.source) (hΛc' : ContDiffOn ℝ ∞ Λ.symm Λ.target)
    (hflat : ∀ r ∈ bendSlab, h (Λ r) = ε * flat 1 (-1) r.1) :
    ∃ h' : E4 → ℝ, ContDiff ℝ ∞ h' ∧
      (∀ q ∉ Λ '' bendCore, h' =ᶠ[𝓝 q] h) ∧ (∀ q ∉ Λ.target, h' q = h q) ∧
      ∀ r ∈ bendSlab, -1 / 4 < r.2 → h' (Λ r) = ε * bendSweep r ∧
        (fderiv ℝ h' (Λ r) = 0 ↔ fderiv ℝ bendSweep r = 0) ∧
        ∀ v, fderiv ℝ h' (Λ r) (fderiv ℝ Λ r v) = ε * fderiv ℝ bendSweep r v := by
  set m : Space × ℝ → ℝ := fun r =>
    ε * Real.smoothTransition (4 * r.2 + 2) * (bendSweep r - flat 1 (-1) r.1) with hmdef
  have hm : ContDiff ℝ ∞ m :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_snd).add contDiff_const))).mul
      (contDiff_bendSweep.sub ((contDiff_flat 1 (-1)).comp contDiff_fst))
  have hm0 : ∀ r ∉ bendCore, m r = 0 := fun r hr => by
    simp only [bendCore, mem_prod, mem_closedBall_zero_iff, mem_Icc, not_and_or, not_le] at hr
    rcases hr with h | h | h
    · simp [m, bendSweep_eq_flat (q := r) (.inl (by nlinarith))]
    · simp [m, Real.smoothTransition.zero_of_nonpos (show 4 * r.2 + 2 ≤ 0 by linarith)]
    · simp [m, bendSweep_eq_flat (q := r) (.inr h.le)]
  set h' : E4 → ℝ := fun q => h q + Λ.target.indicator (fun q => m (Λ.symm q)) q with hdef
  have hC : IsClosed (Λ '' bendCore) := (bendCore_spec.1.image_of_continuousOn
    (Λ.continuousOn.mono (hΛs ▸ bendCore_spec.2))).isClosed
  have hoff : ∀ q ∉ Λ '' bendCore, h' =ᶠ[𝓝 q] h := fun q hq => by
    filter_upwards [hC.isOpen_compl.mem_nhds hq] with y hy
    simp only [h', add_eq_left]
    refine indicator_apply_eq_zero.2 fun hyt => hm0 _ fun hc => hy ⟨_, hc, Λ.right_inv hyt⟩
  have hon : ∀ r ∈ bendSlab, -1 / 4 < r.2 → h' (Λ r) = ε * bendSweep r := fun r hr hz => by
    have hs : r ∈ Λ.source := hΛs ▸ hr
    simp only [h', indicator_of_mem (Λ.map_source hs), Λ.left_inv hs, m,
      Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * r.2 + 2 by linarith), hflat r hr]
    ring
  have hh' : ContDiff ℝ ∞ h' := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ Λ '' bendCore
    · obtain ⟨r, hr, rfl⟩ := hq
      have ht : Λ r ∈ Λ.target := Λ.map_source (hΛs ▸ bendCore_spec.2 hr)
      refine (hh.contDiffAt.add (hm.contDiffAt.comp (Λ r)
        (hΛc'.contDiffAt (Λ.open_target.mem_nhds ht)))).congr_of_eventuallyEq ?_
      filter_upwards [Λ.open_target.mem_nhds ht] with y hy
      simp [h', indicator_of_mem hy]
    · exact hh.contDiffAt.congr_of_eventuallyEq (hoff q hq)
  refine ⟨h', hh', hoff, fun q hq => by simp [h', indicator_of_notMem hq],
    fun r hr hz => ⟨hon r hr hz, ?_⟩⟩
  have hs : r ∈ Λ.source := hΛs ▸ hr
  have hev : (fun r => h' (Λ r)) =ᶠ[𝓝 r] fun r => ε * bendSweep r := by
    filter_upwards [isOpen_bendSlab.mem_nhds hr, continuousAt_snd.eventually_const_lt hz] with y hy
      hy'
    exact hon y hy hy'
  have hbs := (contDiff_bendSweep.differentiable (by simp) r).hasFDerivAt.const_mul ε
  have hd : ∀ v, fderiv ℝ h' (Λ r) (fderiv ℝ Λ r v) = ε * fderiv ℝ bendSweep r v := fun v => by
    rw [fderiv_apply_of_comp_eq hΛc hs (hh'.differentiable (by simp) _) hev v, hbs.fderiv]
    rfl
  refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, hd⟩
  · refine ContinuousLinearMap.ext fun v => ?_
    have := hd v
    rw [h0] at this
    simpa [hε] using this
  · have ht := Λ.map_source hs
    have hev' : h' =ᶠ[𝓝 (Λ r)] fun q => ε * bendSweep (Λ.symm q) := by
      filter_upwards [Λ.open_target.mem_nhds ht,
        (Λ.continuousAt_symm ht).eventually ((Λ.left_inv hs).symm ▸
          continuousAt_snd.eventually_const_lt hz)] with y hy hy'
      exact (congrArg h' (Λ.right_inv hy)).symm.trans (hon _ (hΛs ▸ Λ.map_target hy) hy')
    have hd0 : HasFDerivAt (fun r => ε * bendSweep r) (ε • fderiv ℝ bendSweep r)
        (Λ.symm (Λ r)) := (Λ.left_inv hs).symm ▸ hbs
    rw [hev'.fderiv_eq, show (fun q => ε * bendSweep (Λ.symm q)) =
      (fun r => ε * bendSweep r) ∘ Λ.symm from rfl, (hd0.comp (Λ r) ((hΛc'.contDiffAt
      (Λ.open_target.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt).fderiv, h0]
    simp

end HandleCalculus.Trisect

end
