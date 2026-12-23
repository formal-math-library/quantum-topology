/-
Paths of metrics which move off the perturbations of a family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Images
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths from a metric to its image

The perturbations of a family are off a compact set `C`.  For one parameter the metric of the family
is joined to each metric which is the same off `C`, and the perturbation does not change.

## Main definition

* `FurtherProofs.InstantonKnot.Family.withMetrics`: other metrics, with the perturbation of one
  parameter.

## Main result

* `FurtherProofs.InstantonKnot.Family.IsOff.exists_path`: **the path**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {Q : Perturbation F} {P : Family F Λ} {C : Set M}

section

variable {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] (hP : P.IsOff C) (hC : IsCompact C)
  (l : Λ) {G : Λ' → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
  (hGC : ∀ t, ∀ x ∉ C, (G t).toFun x = (P.metric l).toFun x)

/-- **The perturbation of one parameter with other metrics**, which are the same off `C`. -/
def withMetrics : Family F Λ' where
  metric := G
  isSmoothFamily_metric := hG
  core := P.core ∪ C
  isCompact_core := P.isCompact_core.union hC
  metric_eq_one t x hx := (hGC t x fun h => hx (.inr h)).trans (P.metric_eq_one l fun h =>
    hx (.inl h))
  fixedTerm := P.fixedTerm
  Index := P.Index
  localTerm := P.localTerm
  hasCompactDomain := P.hasCompactDomain
  support_subset m := (P.support_subset m).trans subset_union_left
  coefficient m _ := P.coefficient m l
  contDiff_coefficient _ := contDiff_const
  isSeparated t x := by
    by_cases hx : x ∈ C
    · exact .inr ((hP.eventually t hx).mono fun z hz => ⟨hz.1, fun m => .inr (hz.2 m)⟩)
    · refine .inl ?_
      filter_upwards [(hC.isClosed.isOpen_compl.eventually_mem hx).prod_inr_nhds t] with z hz
      rw [hGC _ _ hz, hGC _ _ hz]

theorem IsOver.withMetrics (hW : P.IsOver W Q) (hGp : ∀ t x, ((G t).toFun x).PosDef) :
    (withMetrics hP hC l hG hGC).IsOver W Q :=
  ⟨⟨hGp, hW.isAdapted, hW.exists_isLocalOver⟩, hW.fixedTerm_eq, fun t x hx => by
    have hx' : x ∉ C := fun h => hP.fixedTerm.ne_of_mem (hW.fixedTerm_eq.symm ▸ hx) h rfl
    filter_upwards [hW.eventually_eq_one l hx, hC.isClosed.isOpen_compl.eventually_mem hx']
      with y hy hy' using (hGC t y hy').trans hy⟩

end

/-- **The path from the metric of one parameter** to another one which is the same off `C`. -/
theorem IsOff.exists_path (hP : P.IsOff C) (hC : IsCompact C) (hW : P.IsOver W Q) (l : Λ)
    {G : T.Stretch} (hG : ∀ x, (G.toFun x).PosDef)
    (hGC : ∀ x ∉ C, G.toFun x = (P.metric l).toFun x) :
    ∃ R : Family F ℝ, R.IsOver W Q ∧ (∀ t x, (R.metric t).toFun x =
      (1 - Real.smoothTransition t) • (P.metric l).toFun x + Real.smoothTransition t • G.toFun x) ∧
        ∀ t, R.term t = P.term l := by
  let θ (t : ℝ) : Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition t, Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hs := (MetricFrame.isSmoothFamily_const (P.metric l)).line
    (MetricFrame.isSmoothFamily_const G) (fun _ => hW.posDef l) (fun _ => hG)
      Real.smoothTransition.contDiff fun t => (θ t).2
  refine ⟨withMetrics hP hC l hs fun t x hx => ?_, hW.withMetrics hP hC l hs _ fun t x => ?_,
    fun _ _ => rfl, fun _ => rfl⟩
  · show (1 - Real.smoothTransition t) • (P.metric l).toFun x + _ • G.toFun x = _
    rw [hGC x hx, ← add_smul, sub_add_cancel, one_smul]
  · exact convex_posDef 4 (hW.posDef l x) (hG x) (sub_nonneg.2 (θ t).2.2) (θ t).2.1
      (sub_add_cancel 1 _)

end FurtherProofs.InstantonKnot.Family
