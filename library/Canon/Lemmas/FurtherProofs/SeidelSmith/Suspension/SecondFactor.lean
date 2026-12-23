/-
The linearised equation along a strip in a product and that of its second component.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductStructure

/-!
# The second component of a linearised equation

Take an almost complex structure on a product of two manifolds that covers one on the second
factor.  Then the projection carries the linearised equation along a strip in the product to the
linearised equation along the second component of the strip.

## Main results

* `SeidelSmith.snd_operator`: the statement for the operators of two representatives.
-/

open Set Metric HeegaardFloer EmbeddedKahler FarFloer.Signs FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
  [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B] {Tα Tβ : Set (M × B)} {x y : M × B}
  {φ : WhitneyClass Tα Tβ x y} {r : StripRep (d + n) (M × B)} {r' : StripRep n B}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {J : EndomorphismPath 𝓘(ℝ, Fin n → ℂ) B}

/-- The second component of the derivative of a chart of the product. -/
theorem snd_mfderiv_extChartAt {x p : M × B}
    (hp : p ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).source) (v : Fin (d + n) → ℂ) :
    (joinSplitting d n).snd (mfderiv 𝓘(ℝ, Fin (d + n) → ℂ) 𝓘(ℝ, Fin (d + n) → ℂ)
      (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x) p v : Fin (d + n) → ℂ) =
      (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (extChartAt 𝓘(ℝ, Fin n → ℂ) x.2) p.2
        ((joinSplitting d n).snd v) : Fin n → ℂ) := by
  obtain ⟨h, h'⟩ := mem_extChartAt_source_join.1 hp
  rw [extChartAt_source] at h h'
  have h₁ := (hasMFDerivAt_extChartAt_join (x := x) (q := p)
    (mdifferentiableAt_extChartAt h).hasMFDerivAt
    (mdifferentiableAt_extChartAt h').hasMFDerivAt).mfderiv
  exact (congrArg (fun A : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
    (joinSplitting d n).snd (A v)) h₁).trans (snd_blockMap _ _ _ v)

/-- A structure that covers one on the second factor, in a chart. -/
theorem snd_pathInChart {s : ℝ} (hAJ : ∀ (p : M × B) (v : Fin (d + n) → ℂ),
      ((joinEquiv d n).symm (A s p v)).2 = J s p.2 ((joinEquiv d n).symm v).2) {x : M × B}
    {z : Fin (d + n) → ℂ} (hz : z ∈ (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).target)
    (v : Fin (d + n) → ℂ) :
    (joinSplitting d n).snd (pathInChart 𝓘(ℝ, Fin (d + n) → ℂ) A x (s, z) v) =
      pathInChart 𝓘(ℝ, Fin n → ℂ) J x.2 (s, (joinSplitting d n).snd z)
        ((joinSplitting d n).snd v) := by
  obtain ⟨h, h'⟩ := mem_extChartAt_target_join hz
  have hd : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x.1).symm
      ((joinSplitting d n).fst z) := mdifferentiableAt_atlas_symm (chart_mem_atlas _ x.1) h
  have hd' : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (extChartAt 𝓘(ℝ, Fin n → ℂ) x.2).symm
      ((joinSplitting d n).snd z) := mdifferentiableAt_atlas_symm (chart_mem_atlas _ x.2) h'
  have h₁ := (hasMFDerivAt_extChartAt_join_symm (x := x) hd.hasMFDerivAt hd'.hasMFDerivAt).mfderiv
  have h₂ := congrArg (fun A : (Fin (d + n) → ℂ) →L[ℝ] Fin (d + n) → ℂ =>
    (joinSplitting d n).snd (A v)) h₁
  simp only [FloerAnalysis.pathInChart_eq_coefficients]
  refine (snd_mfderiv_extChartAt ((extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x).map_target hz) _).trans ?_
  refine congrArg (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (extChartAt 𝓘(ℝ, Fin n → ℂ) x.2)
    ((extChartAt 𝓘(ℝ, Fin n → ℂ) x.2).symm ((joinSplitting d n).snd z)) : (Fin n → ℂ) → Fin n → ℂ)
      ((hAJ _ _).trans ?_)
  exact congrArg (J s ((extChartAt 𝓘(ℝ, Fin n → ℂ) x.2).symm ((joinSplitting d n).snd z)) :
    (Fin n → ℂ) → Fin n → ℂ) (h₂.trans (snd_blockMap _ _ _ v))

/-- The derivative of a structure that covers one on the second factor, in the chart at a point. -/
theorem snd_fderiv_pathInChart (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) A)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hAJ : ∀ (p : M × B) (v : Fin (d + n) → ℂ),
      ((joinEquiv d n).symm (A s p v)).2 = J s p.2 ((joinEquiv d n).symm v).2) (x : M × B)
    (w v : Fin (d + n) → ℂ) :
    (joinSplitting d n).snd (fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin (d + n) → ℂ) A x (s, z))
      (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x x) w v) =
      fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin n → ℂ) J x.2 (s, z))
        (extChartAt 𝓘(ℝ, Fin n → ℂ) x.2 x.2) ((joinSplitting d n).snd w)
        ((joinSplitting d n).snd v) := by
  have e : (joinSplitting d n).snd (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x x) =
      extChartAt 𝓘(ℝ, Fin n → ℂ) x.2 x.2 := congrArg Prod.snd ((joinEquiv d n).symm_apply_apply _)
  have h := (joinSplitting d n).snd.hasFDerivAt.comp (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x x)
    ((differentiableAt_pathInChart hA x hs).hasFDerivAt.clm_apply (hasFDerivAt_const v _))
  have h' := (differentiableAt_pathInChart hJ x.2 hs).hasFDerivAt
  rw [← e] at h'
  have h'' := (h'.comp (extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) x x)
    (joinSplitting d n).snd.hasFDerivAt).clm_apply
      (hasFDerivAt_const ((joinSplitting d n).snd v) _)
  have hu := h.unique (h''.congr_of_eventuallyEq ?_)
  · have := DFunLike.congr_fun hu w
    rw [← e]
    simpa using this
  · filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, Fin (d + n) → ℂ)) x] with z hz
    exact snd_pathInChart hAJ hz v

/-- **The projection to the second factor carries the linearised equation to that of the second
component**, when the structure on the product covers the one on the second factor. -/
theorem snd_operator (hA : IsAlmostComplexPath 𝓘(ℝ, Fin (d + n) → ℂ) A)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) J)
    (hAJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M × B) (v : Fin (d + n) → ℂ),
      ((joinEquiv d n).symm (A s p v)).2 = J s p.2 ((joinEquiv d n).symm v).2)
    (hr : r.IsOver φ) (hm : ∀ q ∈ strip, r'.map q = (r.map q).2) (hl : r.IsLinearization A)
    (hl' : r'.IsLinearization J) {ξ : ℝ × ℝ → Fin (d + n) → ℂ} (hξ : ξ ∈ stripSections (d + n))
    {η : ℝ × ℝ → Fin n → ℂ} (hη : η ∈ stripSections n)
    (h : ∀ q ∈ strip, r'.frame q (η q) = ((joinEquiv d n).symm (r.frame q (ξ q))).2)
    {q : ℝ × ℝ} (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    ((joinEquiv d n).symm (r.frame q (r.operator A ξ q))).2 =
      r'.frame q (r'.operator J η q) := by
  have hn : strip ∈ 𝓝 q := prod_mem_nhds (Icc_mem_nhds hq.1.1 hq.1.2) Filter.univ_mem
  have hqs := mem_of_mem_nhds hn
  have hs : q.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hq.1
  obtain ⟨hD, hsrc⟩ := differentiableAt_frameInChart hr hn
    ((hξ.1.2.1.contDiffAt hn).differentiableAt (by simp))
  have hM := ((contDiffWithinAt_chart_map hr hqs (mem_extChartAt_source (r.map q))).contDiffAt
    hn).differentiableAt (by simp)
  have f₁ : fderiv ℝ (fun p' => r'.frameInChart (r'.map q) p' (η p')) q =
      (joinSplitting d n).snd.comp
        (fderiv ℝ (fun p' => r.frameInChart (r.map q) p' (ξ p')) q) := by
    refine (((joinSplitting d n).snd.hasFDerivAt.comp q hD.hasFDerivAt).congr_of_eventuallyEq
      ?_).fderiv
    filter_upwards [hsrc, hn] with p' hp' hps
    refine Eq.trans ?_ (snd_mfderiv_extChartAt hp' (r.frame p' (ξ p'))).symm
    show (mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (extChartAt 𝓘(ℝ, Fin n → ℂ) (r'.map q))
      (r'.map p') (r'.frame p' (η p')) : Fin n → ℂ) = _
    rw [hm q hqs, hm p' hps, h p' hps]
    rfl
  have f₂ : fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin n → ℂ) (r'.map q) (r'.map p')) q =
      (joinSplitting d n).snd.comp
        (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin (d + n) → ℂ) (r.map q) (r.map p')) q) := by
    refine (((joinSplitting d n).snd.hasFDerivAt.comp q hM.hasFDerivAt).congr_of_eventuallyEq
      ?_).fderiv
    filter_upwards [hn] with p' hps
    rw [hm q hqs, hm p' hps]
    exact (congrArg Prod.snd ((joinEquiv d n).symm_apply_apply
      (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map q).1 (r.map p').1,
        extChartAt 𝓘(ℝ, Fin n → ℂ) (r.map q).2 (r.map p').2))).symm
  have e₁ := congrArg (joinSplitting d n).snd (hl ξ hξ q hq)
  have e₂ := hl' η hη q hq
  rw [f₁, f₂, h q hqs, hm q hqs] at e₂
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  refine (map_add _ _ _).trans (congrArg₂ (· + ·) ((map_add _ _ _).trans
    (congrArg₂ (· + ·) rfl (hAJ _ hs _ _))) ?_)
  exact snd_fderiv_pathInChart hA hJ hq.1 (hAJ _ hs) _ _ _

end SeidelSmith
