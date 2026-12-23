/-
The linearised equation of a disc in another frame.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SameMap

/-!
# Linearisations in another frame

The linearised equation at a strip can be written in every frame along the strip, with another
term of order zero.

## Main results

* `SeidelSmith.isOver_changedRep`: the representative with the new frame.
* `SeidelSmith.isLinearization_changedRep`: it is the linearised equation.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ x.1 y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X}
  (hr : r.IsOver φ) (hr' : r'.IsOver φ) (hmap : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map p)
include hr hr' hmap

/-- The frame of `r'` with the potential of `r` lies over the class. -/
theorem isOver_changedRep (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    (changedRep r r' J).IsOver φ := by
  have hmap' : ∀ p ∈ HeegaardFloer.strip, r.map p = r'.map p := fun p hp => (hmap p hp).symm
  have hG := hasBoundedDeriv_frameChange (isSmoothlyOver_of_isOver hr)
    (isSmoothlyOver_of_isOver hr') (c := 0) fun p hp => by simpa using hmap p hp
  have hH := hasBoundedDeriv_frameChange (isSmoothlyOver_of_isOver hr')
    (isSmoothlyOver_of_isOver hr) (c := 0) fun p hp => by simpa using hmap' p hp
  have hd : ∀ v, ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ (frameChange r r' 0)
      HeegaardFloer.strip p v) HeegaardFloer.strip := fun v =>
    (hG.1.fderivWithin ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) le_rfl).clm_apply
      contDiffOn_const
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → r'.HasEnd z σ →
      (changedRep r r' J).HasEnd z σ := by
    intro z σ he he'
    obtain ⟨R', l, hR', -, hm', -, -⟩ := exists_rep_end hr' he'
    obtain ⟨l', hl', hf', -, hP⟩ := endLimit_changedPotential hr hr' hJ hmap he he'
    exact hasEnd_of_endLimits (R := R') hR' hl' hm' hf' hP
  exact ⟨hr'.1, hr'.2.1, hr'.2.2.1, ((hG.1.mul hr.2.2.2.1).sub ((hd (1, 0)).add
      (((hasUniformDerivBounds_coefficients hr' hJ).1.1 ()).mul (hd (0, 1))))).mul hH.1,
    hr'.2.2.2.2.1, hend hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1, hend hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2⟩

/-- **The linearised equation in another frame.** -/
theorem isLinearization_changedRep (hl : r.IsLinearization J) :
    (changedRep r r' J).IsLinearization J := by
  have hmap' : ∀ p ∈ HeegaardFloer.strip, r.map p = r'.map p := fun p hp => (hmap p hp).symm
  intro ξ hξ p hp
  have hps : p ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  set G := frameChange r r' 0
  set H := frameChange r' r 0
  have hG := hasBoundedDeriv_frameChange (isSmoothlyOver_of_isOver hr)
    (isSmoothlyOver_of_isOver hr') (c := 0) fun p hp => by simpa using hmap p hp
  have hη : fieldMul H ξ ∈ stripSections d := by
    have h := reframe_mem_stripSections (isSmoothlyOver_of_isOver hr') (isSmoothlyOver_of_isOver hr)
      (c := 0) (fun p hp => by simpa using hmap' p hp) hξ
    rwa [show r'.reframe r 0 ξ = fieldMul H ξ from funext fun q => by
      simp [StripRep.reframe, H, frameChange]] at h
  have hGH : fieldMul G (fieldMul H ξ) = ξ := funext fun q => by
    by_cases hq : q ∈ HeegaardFloer.strip
    · exact frameChange_frameChange hr hr' hq (ξ q)
    · show G q (H q (ξ q)) = ξ q
      rw [hξ.1.1 q hq, map_zero, map_zero]
  have hop : (changedRep r r' J).operator J (fieldMul G (fieldMul H ξ)) =
      fieldMul G (r.operator J (fieldMul H ξ)) := by
    rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
    refine fieldOperator_fieldMul hG.1 hη.1.2.1
      (fun p hp v => lead_frameChange (J := J) hr' hr hmap hp v) fun p hp v => ?_
    show _ + _ + changedPotential r r' J p (G p v) = _
    simp only [changedPotential, sub_apply, add_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply]
    rw [frameChange_frameChange hr' hr hp v]
    show fderivWithin ℝ G HeegaardFloer.strip p (1, 0) v +
      lead r' J p (fderivWithin ℝ G HeegaardFloer.strip p (0, 1) v) + _ = _
    abel
  have hfr : ∀ q ∈ HeegaardFloer.strip, ∀ v, r'.frame q (G q v) = r.frame q v := fun q hq v => by
    have h := DFunLike.congr_fun (hr'.2.1 q hq).1 (r.frame q v)
    simpa [G, frameChange] using h
  have hfr' : ∀ q ∈ HeegaardFloer.strip, ∀ v, r.frame q (H q v) = r'.frame q v := fun q hq v => by
    have h := DFunLike.congr_fun (hr.2.1 q hq).1 (r'.frame q v)
    simpa [H, frameChange] using h
  have hn : HeegaardFloer.strip ∈ 𝓝 p := Filter.mem_of_superset
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have h1 := hl _ hη p hp
  rw [hGH] at hop
  rw [hop]
  refine (hfr p hps _).trans (h1.trans ?_)
  have h2 : (fun q => (changedRep r r' J).frameInChart ((changedRep r r' J).map p) q (ξ q)) =ᶠ[𝓝 p]
      fun q => r.frameInChart (r.map p) q (fieldMul H ξ q) := by
    filter_upwards [hn] with q hq
    show mfderiv _ _ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p)) (r'.map q) (r'.frame q (ξ q)) =
      mfderiv _ _ (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p)) (r.map q) (r.frame q (H q (ξ q)))
    rw [hfr' q hq, hmap q hq, hmap p hps]
  have h3 : (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) ((changedRep r r' J).map p)
      ((changedRep r r' J).map q)) =ᶠ[𝓝 p]
      fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q) := by
    filter_upwards [hn] with q hq
    show extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map q) = _
    rw [hmap q hq, hmap p hps]
  rw [h2.fderiv_eq, h3.fderiv_eq]
  show _ = _ + (show Fin d → ℂ from J p.1 (r'.map p) _) +
    fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J (r'.map p) (p.1, z))
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (r'.map p) (r'.map p)) (r'.frame p (ξ p)) _
  rw [hmap p hps, ← hfr' p hps]
  rfl

end SeidelSmith
