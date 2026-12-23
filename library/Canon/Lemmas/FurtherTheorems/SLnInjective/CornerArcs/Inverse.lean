/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.CornerRelation
import Canon.Lemmas.FurtherTheorems.SLnInjective.CornerArcs.WallCorner

/-!
# Corner arcs with highest states are invertible modulo bad arcs

## Main results

* `FurtherTheorems.SLnInjective.exists_cornerRow`: every wall has a corner arc in each direction, and
  its value with highest states is invertible.
-/

open scoped Manifold ContDiff
open Set Function Surface Skein SLnTriangle RiseArcs

universe u v t

noncomputable section

namespace FurtherTheorems.SLnInjective

open SLnQuantumTrace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}
  {ψ : EuclideanHalfSpace 2 → S}

/-- The lower boundary ray of a chart at a boundary puncture lies on one wall. -/
theorem connectedComponentIn_eq_of_neg (hψ : IsOrientedCorner o ψ) {x : EuclideanHalfSpace 2}
    (h0 : x.1 0 = 0) (h1 : x.1 1 < 0) :
    connectedComponentIn ((𝓡∂ 2).boundary S) (ψ x) =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ (halfPlanePt 0 (-1))) := by
  have hne : ∀ t ∈ Iio (0 : ℝ), halfPlanePt 0 t ≠ 0 := fun t ht h =>
    (mem_Iio.1 ht).ne (congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h)
  have hc : ContinuousOn (fun t => ψ (halfPlanePt 0 t)) (Iio 0) :=
    hψ.1.continuousOn.comp (continuous_halfPlanePt.comp
      (continuous_const.prodMk continuous_id)).continuousOn hne
  refine (connectedComponentIn_eq ((isPreconnected_Iio.image _ hc).subset_connectedComponentIn
    (mem_image_of_mem _ (show (-1 : ℝ) ∈ Iio 0 by simp)) ?_ ?_)).symm
  · rintro _ ⟨t, ht, rfl⟩
    exact (hψ.2.2.2.1 _ (hne t ht)).2 (max_self 0)
  · exact ⟨x.1 1, h1, congrArg ψ (eq_halfPlanePt_zero h0 rfl).symm⟩

/-- **Corner arcs with highest states are invertible modulo bad arcs**: at a boundary puncture there
are corner arcs in both directions whose value with highest states has a left inverse, if the bad
arcs are killed. -/
theorem exists_cornerRow_of_isOrientedCorner (hψ : IsOrientedCorner o ψ) {R : Type*} [CommRing R]
    {v : Rˣ} {A : Type*} [Ring A] [Algebra R A] (φ : StatedSLnSkein n o R v →ₐ[R] A)
    (hφ : ∀ W, IsBadArc o W → φ (StatedSLnSkein.mk o R v W) = 0) {h : Fin n} (hh : (h : ℕ) + 1 = n)
    (b : Bool) : ∃ (C' : Set S) (r : Fin 2 → ℝ) (c : (Fin 2 → Fin n) → StatedSLnSkein n o R v),
      IsRow o v ![b, !b]
        ![connectedComponentIn ((𝓡∂ 2).boundary S) (ψ (halfPlanePt 0 (-1))), C'] r c ∧
      (∀ s, s 0 < s 1 → φ (c s) = 0) ∧ ∃ m, m * φ (c fun _ => h) = 1 := by
  obtain ⟨c, hc, p, hp, h0, h1, hrel⟩ := exists_cornerLegs (n := n) hψ b v
  have key : ∀ (j : Fin 2) (s : Bool → Fin n),
      ((p j 0).1.1 1 < 0 → 0 < (p j 1).1.1 1 → s false < s true →
        φ (StatedSLnSkein.mk o R v (riseWeb (hc.comp fun _ : Fin 1 => j) (isSeparated_neg (c j))
          fun _ => s)) = 0) ∧
      (0 < (p j 0).1.1 1 → (p j 1).1.1 1 < 0 → s true < s false →
        φ (StatedSLnSkein.mk o R v (riseWeb (hc.comp fun _ : Fin 1 => j) (isSeparated_neg (c j))
          fun _ => s)) = 0) := fun j s => by
    have h2 := exists_isCornerArc_isotopic hψ (hc.comp fun _ : Fin 1 => j) (hp j)
      (isSeparated_neg (c j)) fun _ => s
    refine ⟨fun h3 h4 h5 => ?_, fun h3 h4 h5 => ?_⟩
    · obtain ⟨W, hW, hi⟩ := h2.1 h3 h4
      rw [StatedSLnSkein.mk_eq_of_isotopic hi]
      exact hφ W ⟨_, _, h5, hW⟩
    · obtain ⟨W, hW, hi⟩ := h2.2 h3 h4
      rw [StatedSLnSkein.mk_eq_of_isotopic hi]
      exact hφ W ⟨_, _, h5, hW⟩
  obtain ⟨σ, e0, e1⟩ : ∃ σ : Fin 2 ≃ Bool, σ 0 = !b ∧ σ 1 = b := by
    cases b
    exacts [⟨finTwoEquiv.trans Equiv.boolNot, rfl, rfl⟩, ⟨finTwoEquiv, rfl, rfl⟩]
  have e2 : σ.symm (!b) = 0 := (Equiv.symm_apply_eq σ).2 e0.symm
  have e3 : σ.symm b = 1 := (Equiv.symm_apply_eq σ).2 e1.symm
  have hrow := (isRow_riseWeb (n := n) (by omega) o v (hc.comp fun _ : Fin 1 => 1)
    (isSeparated_neg (c 1))).reindex σ
  have hd : Bool.not ∘ σ = ![b, !b] := funext fun i => by
    fin_cases i
    exacts [(congrArg Bool.not e0).trans (Bool.not_not b), congrArg Bool.not e1]
  have hw : (fun i => connectedComponentIn ((𝓡∂ 2).boundary S) (c 1 (endTime i))) ∘ σ =
      ![connectedComponentIn ((𝓡∂ 2).boundary S) (ψ (halfPlanePt 0 (-1))),
        connectedComponentIn ((𝓡∂ 2).boundary S) (c 1 (endTime b))] := funext fun i => by
    fin_cases i
    · have h2 : (p 1 (endTime !b)).1.1 1 < 0 := by
        cases b
        · simpa [cornerSign, endTime] using h1.2
        · simpa [cornerSign, endTime] using h1.1
      have h3 := (mem_boundary_comp_shrink_iff hψ (p 1 (endTime !b))).1 (by
        rw [hp 1 _ (endTime_mem_Icc _)]
        exact (hc.mem_boundary_iff 1 _ (endTime_mem_Icc _)).2 (by cases b <;> simp [endTime]))
      rw [PuncturedHalfPlane.mem_boundary_iff] at h3
      obtain ⟨r, hr, h⟩ := exists_shrink_apply (p 1 (endTime !b))
      show connectedComponentIn _ (c 1 (endTime (σ 0))) = _
      rw [e0, ← hp 1 _ (endTime_mem_Icc _)]
      exact connectedComponentIn_eq_of_neg hψ (by rw [h, h3, mul_zero])
        (by rw [h]; exact mul_neg_of_pos_of_neg hr h2)
    · exact congrArg (fun i => connectedComponentIn ((𝓡∂ 2).boundary S) (c 1 (endTime i))) e1
  rw [hd, hw] at hrow
  refine ⟨_, _, _, hrow, fun s hs => ?_, φ (StatedSLnSkein.mk o R v (riseWeb
    (hc.comp fun _ : Fin 1 => 0) (isSeparated_neg (c 0)) fun _ _ => h.rev)), ?_⟩
  · cases b
    · refine (key 1 (s ∘ σ.symm)).2 (by simpa [cornerSign] using h1.1)
        (by simpa [cornerSign] using h1.2) ?_
      exact (congrArg s e2).trans_lt (hs.trans_eq (congrArg s e3).symm)
    · refine (key 1 (s ∘ σ.symm)).1 (by simpa [cornerSign] using h1.1)
        (by simpa [cornerSign] using h1.2) ?_
      exact (congrArg s e2).trans_lt (hs.trans_eq (congrArg s e3).symm)
  · have h2 := congrArg φ (hrel h.rev h)
    rw [if_pos h.rev_rev.symm, map_smul, map_one, map_sum, Finset.sum_eq_single h] at h2
    · rw [map_smul, map_mul, ← Units.smul_def, ← Units.smul_def, smul_left_cancel_iff] at h2
      refine Eq.trans ?_ h2.symm
      congr 4
      all_goals exact funext fun _ => funext fun e => by cases e <;> rfl
    · intro k _ hk
      have hk' : k < h := by omega
      rw [map_smul, map_mul]
      cases b
      · rw [(key 0 fun e => bif e then k.rev else h.rev).1 (by simpa [cornerSign] using h0.1)
          (by simpa [cornerSign] using h0.2) (Fin.rev_lt_rev.2 hk'), zero_mul, smul_zero]
      · rw [(key 1 fun e => bif e then h else k).1 (by simpa [cornerSign] using h1.1)
          (by simpa [cornerSign] using h1.2) hk', mul_zero, smul_zero]
    · exact fun h2 => absurd (Finset.mem_univ h) h2

/-- **Corner arcs at every wall**: every wall has a corner arc in each direction, and its value with
highest states has a left inverse if the bad arcs are killed. -/
theorem exists_cornerRow {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
    {lam : IdealTriangulation S F E} (hlam : lam.IsSmooth (𝓡∂ 2) o) {R : Type*} [CommRing R]
    {w : Rˣ} {A : Type*} [Ring A] [Algebra R A] (φ : StatedSLnSkein n o R w →ₐ[R] A)
    (hφ : ∀ W, IsBadArc o W → φ (StatedSLnSkein.mk o R w W) = 0) {h : Fin n} (hh : (h : ℕ) + 1 = n)
    {x : S} (hx : x ∈ (𝓡∂ 2).boundary S) (b : Bool) :
    ∃ (C' : Set S) (r : Fin 2 → ℝ) (c : (Fin 2 → Fin n) → StatedSLnSkein n o R w),
      IsRow o w ![b, !b] ![connectedComponentIn ((𝓡∂ 2).boundary S) x, C'] r c ∧
      (∀ s, s 0 < s 1 → φ (c s) = 0) ∧ ∃ m, m * φ (c fun _ => h) = 1 := by
  obtain ⟨ψ, hψ, hψx⟩ := (exists_isOrientedCorner_wall hlam hx).1
  rw [connectedComponentIn_eq hψx]
  exact exists_cornerRow_of_isOrientedCorner hψ φ hφ hh b

end FurtherTheorems.SLnInjective
