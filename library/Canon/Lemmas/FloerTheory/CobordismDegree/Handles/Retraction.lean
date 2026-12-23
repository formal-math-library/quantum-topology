/-
The complement of the middle discs of the handles deforms into the set below them.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Handles.Basic

/-!
# The complement of the middle discs

Away from its middle disc `0 × D²` a two-handle can be pushed outwards along the first factor into
its attaching part.  All handles are pushed at once, and the set below them is fixed.

## Main results

* `FloerTheory.CobordismDegree.IsTwoHandles.exists_deformation`.
-/

open Set Metric Filter Topology AlgebraicTopology
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree.IsTwoHandles

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 4) X} {C : Set X}
  {h : Fin n → Plane × Plane → X}

/-- The complement of the middle discs deforms into the set to which the handles are attached,
which is fixed; the first vectors of the points of the handles are moved outwards. -/
theorem exists_deformation (H : IsTwoHandles o C h) :
    ∃ F : C(unitInterval × ↥(middlesCompl h), ↥(middlesCompl h)),
      (∀ p, F (0, p) = p) ∧ (∀ t (p : ↥(middlesCompl h)), (p : X) ∈ C → F (t, p) = p) ∧
      (∀ p, (F (1, p) : X) ∈ C) ∧
      ∀ (p : ↥(middlesCompl h)) (j : Fin n), ∀ q ∈ fullHandle, h j q = p →
        (F (1, p) : X) = h j (‖q.1‖⁻¹ • q.1, q.2) := by
  classical
  have hg := H.isClosedEmbedding_handlesMap
  let e := hg.isEmbedding.toHomeomorph
  -- the move in the handles
  have hpos : ∀ w : ↥(middlesCompl h), ∀ hw : (w : X) ∈ range H.handlesMap,
      ((e.symm ⟨w, hw⟩).2 : Plane × Plane).1 ≠ 0 := fun w hw h0 => w.2 (mem_iUnion.2
    ⟨(e.symm ⟨w, hw⟩).1, (e.symm ⟨w, hw⟩).2, ⟨h0, (e.symm ⟨w, hw⟩).2.2.2⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨w, hw⟩)⟩)
  let M : unitInterval × ↥(middlesCompl h) → X := fun p =>
    if hw : (p.2 : X) ∈ range H.handlesMap then
      h (e.symm ⟨p.2, hw⟩).1 (radialStep p.1 (e.symm ⟨p.2, hw⟩).2) else p.2
  have hMh : ∀ (t : unitInterval) (w : ↥(middlesCompl h)) (j : Fin n) (q : Plane × Plane),
      q ∈ fullHandle → h j q = w → M (t, w) = h j (radialStep t q) := fun t w j q hq hqw => by
    have hw : (w : X) ∈ range H.handlesMap := ⟨(j, ⟨q, hq⟩), hqw⟩
    have h1 : e.symm ⟨w, hw⟩ = (j, ⟨q, hq⟩) :=
      e.symm_apply_eq.2 (Subtype.ext hqw.symm)
    simp only [M, dif_pos hw, h1]
  have hMC : ∀ (t : unitInterval) (w : ↥(middlesCompl h)), (w : X) ∈ C → M (t, w) = w :=
    fun t w hw => by
      by_cases hr : (w : X) ∈ range H.handlesMap
      · obtain ⟨⟨j, q⟩, hqw⟩ := hr
        have hq : h j q ∈ C := (show h j q = w from hqw) ▸ hw
        rw [hMh t w j q q.2 hqw, radialStep_of_norm_eq_one _ ((H.mem_iff j q.2).1 hq)]
        exact hqw
      · exact dif_neg hr
  have hM : Continuous M := by
    have hp2 : Continuous fun p : unitInterval × ↥(middlesCompl h) => (p.2 : X) :=
      continuous_subtype_val.comp continuous_snd
    let A₁ : Set (unitInterval × ↥(middlesCompl h)) := (fun p => (p.2 : X)) ⁻¹' C
    let A₂ : Set (unitInterval × ↥(middlesCompl h)) := (fun p => (p.2 : X)) ⁻¹' range H.handlesMap
    have h1 : ContinuousOn M A₁ := hp2.continuousOn.congr fun p hp => hMC p.1 p.2 hp
    have h2 : ContinuousOn M A₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hi : Continuous fun p : ↥A₂ => e.symm ⟨(p.1.2 : X), p.2⟩ :=
        e.symm.continuous.comp ((hp2.comp continuous_subtype_val).subtype_mk _)
      have hq : Continuous fun p : ↥A₂ => ((e.symm ⟨(p.1.2 : X), p.2⟩).2 : Plane × Plane) :=
        continuous_subtype_val.comp (continuous_snd.comp hi)
      have ht : Continuous fun p : ↥A₂ => (p.1.1 : ℝ) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hψ : Continuous fun p : ↥A₂ => ((e.symm ⟨(p.1.2 : X), p.2⟩).1,
          (⟨radialStep p.1.1 (e.symm ⟨(p.1.2 : X), p.2⟩).2,
            (radialStep_mem p.1.1 (e.symm ⟨(p.1.2 : X), p.2⟩).2.2 (hpos p.1.2 p.2)).1⟩ :
              ↥fullHandle)) :=
        (continuous_fst.comp hi).prodMk (Continuous.subtype_mk
          ((((continuous_const.sub ht).add (ht.mul ((continuous_fst.comp hq).norm.inv₀ fun p =>
            (norm_pos_iff.2 (hpos p.1.2 p.2)).ne'))).smul (continuous_fst.comp hq)).prodMk
              (continuous_snd.comp hq)) _)
      refine (H.handlesMap.continuous.comp hψ).congr fun p => Eq.symm ?_
      exact dif_pos (c := (p.1.2 : X) ∈ range H.handlesMap) p.2
    have hU : A₁ ∪ A₂ = univ := eq_univ_of_forall fun p => H.mem_or_mem_range p.2
    exact continuousOn_univ.1 (hU ▸ h1.union_of_isClosed h2 (H.isClosed.preimage hp2)
      (hg.isClosed_range.preimage hp2))
  have hmem : ∀ p, M p ∈ middlesCompl h := fun ⟨t, w⟩ => by
    rcases H.mem_or_mem_range w with hc | ⟨⟨j, q⟩, hqw⟩
    · rw [hMC t w hc]
      exact w.2
    · have h0 : (q : Plane × Plane).1 ≠ 0 := fun h0 =>
        w.2 (mem_iUnion.2 ⟨j, q, ⟨h0, q.2.2⟩, hqw⟩)
      rw [hMh t w j q q.2 hqw]
      exact H.mem_middlesCompl j (radialStep_mem t q.2 h0).1 (radialStep_mem t q.2 h0).2
  refine ⟨⟨fun p => ⟨M p, hmem p⟩, hM.subtype_mk _⟩, fun p => Subtype.ext ?_,
    fun t p hp => Subtype.ext (hMC t p hp), fun w => ?_, fun w j q hq hqw => ?_⟩
  · rcases H.mem_or_mem_range p with hc | ⟨⟨j, q⟩, hqw⟩
    · exact hMC 0 p hc
    · refine (hMh 0 p j q q.2 hqw).trans ?_
      rw [show (((0 : unitInterval) : ℝ)) = 0 from rfl, radialStep_zero]
      exact hqw
  · rcases H.mem_or_mem_range w with hc | ⟨⟨j, q⟩, hqw⟩
    · show M (1, w) ∈ C
      rw [hMC 1 w hc]
      exact hc
    · have h0 : (q : Plane × Plane).1 ≠ 0 := fun h0 =>
        w.2 (mem_iUnion.2 ⟨j, q, ⟨h0, q.2.2⟩, hqw⟩)
      show M (1, w) ∈ C
      rw [hMh 1 w j q q.2 hqw, H.mem_iff j (radialStep_mem 1 q.2 h0).1, norm_radialStep 1 h0]
      simp
  · refine (hMh 1 w j q hq hqw).trans (congrArg (h j) ?_)
    simp [radialStep]

end FloerTheory.CobordismDegree.IsTwoHandles

end
