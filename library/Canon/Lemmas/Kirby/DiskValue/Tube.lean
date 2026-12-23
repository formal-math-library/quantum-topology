/-
A thin box along a compact piece of the middle line of a tube is embedded.
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.RibbonGraph.DiagramMap

/-!
# Tubes along curves

Over a compact set of times on which its middle line is embedded, a thin part of a tube is embedded
as well.  A band, moved a little in the direction of the depth, sweeps a tube.

## Main results

* `Kirby.DiskValue.exists_smoothTube`: thin tubes are embedded.
* `Kirby.DiskValue.det3_fderiv_band`: the orientation of the tube along a band.
-/

open Set Filter Function Metric RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace Kirby.DiskValue

/-- **Thin tubes are embedded.**  The middle line of the tube `A` is embedded over the compact set
`I` of times, and `A` is a local diffeomorphism there.  Then `A` embeds a thin box round this part
of the middle line. -/
theorem exists_smoothTube {A : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hA : ContDiff ℝ ∞ A) {I : Set ℝ}
    (hI : IsCompact I) (hinj : InjOn (fun s => A (s, 0, 0)) I)
    (hdet : ∀ s ∈ I, det3 (fderiv ℝ A (s, 0, 0) (1, 0, 0)) (fderiv ℝ A (s, 0, 0) (0, 1, 0))
      (fderiv ℝ A (s, 0, 0) (0, 0, 1)) < 0)
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hAU : ∀ s ∈ I, A (s, 0, 0) ∈ U) :
    ∃ ε > 0, InjOn A (I ×ˢ Icc (-ε) ε ×ˢ Icc (-ε) ε) ∧
      ∀ q ∈ I ×ˢ Icc (-ε) ε ×ˢ Icc (-ε) ε, A q ∈ U ∧ det3 (fderiv ℝ A q (1, 0, 0))
        (fderiv ℝ A q (0, 1, 0)) (fderiv ℝ A q (0, 0, 1)) < 0 := by
  have hK : IsCompact (I ×ˢ ({0} : Set ℝ) ×ˢ ({0} : Set ℝ)) :=
    hI.prod (isCompact_singleton.prod isCompact_singleton)
  have hd : Continuous fun q : ℝ × ℝ × ℝ => det3 (fderiv ℝ A q (1, 0, 0)) (fderiv ℝ A q (0, 1, 0))
      (fderiv ℝ A q (0, 0, 1)) := by
    have h := hA.continuous_fderiv (by simp)
    unfold det3
    fun_prop
  obtain ⟨V, hV, hKV, hVi⟩ := InjOn.exists_isOpen_superset (f := A)
    (by
      rintro ⟨s, _, _⟩ ⟨hs, rfl, rfl⟩ ⟨t, _, _⟩ ⟨ht, rfl, rfl⟩ h
      exact congrArg (fun s : ℝ => (s, (0 : ℝ), (0 : ℝ))) (hinj hs ht h))
    hK (fun _ _ => hA.continuous.continuousAt) (by
      rintro ⟨s, _, _⟩ ⟨hs, rfl, rfl⟩
      have h := injective_of_det3_pos (-fderiv ℝ A (s, 0, 0)) (by
        have h1 := hdet s hs
        simp only [det3, neg_apply, Prod.fst_neg, Prod.snd_neg] at h1 ⊢
        linarith)
      exact (hA.contDiffAt.hasStrictFDerivAt (by simp)).exists_nhds_injOn
        fun x y e => h (congrArg Neg.neg e))
  obtain ⟨ε, hε, h⟩ := hK.exists_cthickening_subset_open
    (hV.inter ((hU.preimage hA.continuous).inter (isOpen_lt hd continuous_const)))
    (by
      rintro ⟨s, _, _⟩ ⟨hs, rfl, rfl⟩
      exact ⟨hKV ⟨hs, rfl, rfl⟩, hAU s hs, hdet s hs⟩)
  have h' : I ×ˢ Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆
      cthickening ε (I ×ˢ ({0} : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
    rintro ⟨s, u, w⟩ ⟨hs, hu, hw⟩
    refine mem_cthickening_of_dist_le _ (s, 0, 0) _ _ ⟨hs, rfl, rfl⟩ ?_
    simpa [Prod.dist_eq, hε.le] using ⟨abs_le.2 hu, abs_le.2 hw⟩
  exact ⟨ε, hε, hVi.mono fun q hq => (h (h' hq)).1, fun q hq => (h (h' hq)).2⟩

/-- A band, moved a little in the direction of the depth, sweeps a tube.  It has the orientation of
the band and this direction. -/
theorem det3_fderiv_band {a : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a) (q : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (fun q : ℝ × ℝ × ℝ => a (q.1, q.2.1) + (0, -q.2.2, 0)) q (1, 0, 0))
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ => a (q.1, q.2.1) + (0, -q.2.2, 0)) q (0, 1, 0))
      (fderiv ℝ (fun q : ℝ × ℝ × ℝ => a (q.1, q.2.1) + (0, -q.2.2, 0)) q (0, 0, 1)) =
    det3 (0, 1, 0) (fderiv ℝ a (q.1, q.2.1) (0, 1)) (fderiv ℝ a (q.1, q.2.1) (1, 0)) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ × ℝ => a (q.1, q.2.1) + (0, -q.2.2, 0)) _ q :=
    ((ha.differentiable (by simp) _).hasFDerivAt.comp q
      (hasFDerivAt_fst.prodMk hasFDerivAt_snd.fst)).add
      ((hasFDerivAt_const 0 _).prodMk (hasFDerivAt_snd.snd.neg.prodMk (hasFDerivAt_const 0 _)))
  rw [h.fderiv]
  simp [det3, Prod.mk_zero_zero]
  ring

end Kirby.DiskValue

end
