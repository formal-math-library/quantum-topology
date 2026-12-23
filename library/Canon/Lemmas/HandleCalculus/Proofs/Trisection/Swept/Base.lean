/-
The sweep of the standard side of the boundary of the model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Bends
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.Halves
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Basic
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum

/-!
# The sweep of the standard side

The negative of the last coordinate sweeps the model through the upper half of its boundary, with
no boxes at all.

## Main results

* `HandleCalculus.Trisect.hasSweep_side`: the sweep.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open PieceSplitting

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The height of the model changes along the last axis at twice the last coordinate. -/
theorem fderiv_height_single_last (k : ℕ) (q : E4) :
    fderiv ℝ (Model.height k) q (EuclideanSpace.single 3 1) = 2 * q 3 := by
  have h1 : HasDerivAt (fun t : ℝ => Model.height k (q + t • EuclideanSpace.single 3 1))
      (fderiv ℝ (Model.height k) q (EuclideanSpace.single 3 1)) 0 :=
    ((Model.contDiff_height k).differentiable (by simp) q).hasFDerivAt.hasLineDerivAt _
  have h2 : HasDerivAt (fun t : ℝ => Model.height k (q + t • EuclideanSpace.single 3 1))
      (2 * q 3) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_add (q 3)).pow 2).const_add
      (Model.height k q - q 3 ^ 2)
    refine (h.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv (by simp)
    simp [Model.height]
    ring
  exact HasDerivAt.unique h1 h2

/-- The open upper half of the boundary is the interior of the closed one. -/
theorem interior_side_one (k : ℕ) : interior (side k 1) = {y | 0 < incl y 3} := by
  have hs : side k 1 = {y : (boundary k).carrier | 0 ≤ incl y 3} := by simp [side]
  refine Subset.antisymm ?_ (interior_maximal
    (fun y (hy : 0 < incl y 3) => hs.superset (hy.le : 0 ≤ incl y 3))
    (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp
      continuous_incl)))
  intro y hy
  rcases (show 0 ≤ incl y 3 from hs.subset (interior_subset hy)).eq_or_lt with h0 | h
  swap
  · exact h
  have hmin : IsLocalMin (fun z : (boundary k).carrier => incl z 3) y := by
    filter_upwards [isOpen_interior.mem_nhds hy] with z hz
    rw [← h0]
    exact hs.subset (interior_subset hz)
  exact absurd hmin.mfderiv_eq_zero (mfderiv_incl_last_ne_zero h0.symm)

/-- **The standard sweep.** -/
theorem hasSweep_side (k : ℕ) : HasSweep k (interior (side k 1)) := by
  have hU := interior_side_one k
  have hsp := isSmoothHeegaardSplitting_halves k
  obtain ⟨P, -, hP⟩ := exists_node_lowSide_eq_interior hsp
  obtain ⟨f, hf, hfU, -⟩ := P.middle.exists_isMorseFunction_isSplittingSet
  have hT : IsTubes (fun i : Fin 0 => (i.elim0 : ℝ × ℂ → (boundary k).carrier)) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨g, hg⟩ := exists_isTubeFun hT (ρ := 3 / 4) (by norm_num)
  let π₃ : E4 →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  have hfd : ∀ q : E4, fderiv ℝ (fun z : E4 => -z 3) q = -π₃ := fun q => (-π₃).fderiv
  have hdown : ∀ q : E4, 0 < fderiv ℝ (fun z : E4 => -z 3) q (-EuclideanSpace.single 3 1) :=
    fun q => by rw [hfd]; simp [π₃]
  refine ⟨0, fun z => -z 3, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ⟨(-π₃).contDiff, fun y => ?_, fun y => ?_, fun q hq h0 => ?_,
      fun q hq hn => ⟨-EuclideanSpace.single 3 1, ?_, hdown q⟩,
      fun q hq hp => ⟨-EuclideanSpace.single 3 1, ?_, hdown q⟩, fun i => i.elim0, fun i => i.elim0,
      fun q hq => ⟨fun h => ?_, fun ⟨i, _⟩ => i.elim0⟩, hT, fun i => i.elim0,
      g, hg, ?_⟩, fun i => i.elim0⟩
  · rw [hU]
    exact neg_lt_zero
  · rw [neg_eq_zero, hU]
    have hc : Continuous fun z : (boundary k).carrier => incl z 3 :=
      π₃.continuous.comp continuous_incl
    refine ⟨fun h0 => ?_, fun h => (frontier_lt_subset_eq continuous_const hc h).symm⟩
    rw [(isOpen_lt continuous_const hc).frontier_eq]
    refine ⟨by_contra fun hn => mfderiv_incl_last_ne_zero h0 ?_,
      fun h : (0 : ℝ) < incl y 3 => h.ne' h0⟩
    have hm : IsLocalMin (-fun z : (boundary k).carrier => incl z 3) y := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with z hz
      simp only [Pi.neg_apply, h0, neg_zero]
      exact neg_nonneg.2 (not_lt.1 fun hlt => hz (subset_closure hlt))
    have hd := hm.mfderiv_eq_zero (E := EuclideanSpace ℝ (Fin 3))
    rw [mfderiv_neg] at hd
    exact ContinuousLinearMap.ext fun v => neg_eq_zero.1 (DFunLike.congr_fun hd v)
  · refine ⟨EuclideanSpace.single 3 1, ?_, ?_⟩
    · rw [fderiv_height_single_last]
      have : q 3 = 0 := neg_eq_zero.1 h0
      simp [this]
    · rw [hfd]; simp [π₃]
  · rw [map_neg, fderiv_height_single_last]
    linarith
  · rw [map_neg, fderiv_height_single_last]
    linarith
  · have := hdown q
    rw [h] at this
    simp at this
  · have hD : tubeDomain (fun i : Fin 0 => (i.elim0 : ℝ × ℂ → (boundary k).carrier)) (3 / 4) = ∅ :=
      iUnion_of_empty _
    exact ⟨f, hf, fun x hx => absurd hx (by simp [hD]), hP ▸ hfU, by simp [hD]⟩

end HandleCalculus.Trisect

end
