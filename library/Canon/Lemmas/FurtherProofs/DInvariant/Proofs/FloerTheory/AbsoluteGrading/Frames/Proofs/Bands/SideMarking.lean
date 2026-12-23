import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Bands.Reading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Reading

/-!
# The side marking of the band model

The marking of the band model reads the loops off the cores in the sides, the boundary circle as
the surface word and the cores as the first generators, so homeomorphisms of the model that
permute the cores read as planar elements.

## Main definitions

* `FloerTheory.AbsoluteGrading.Bands.core g i`: the core with the value of the generator `i`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands.exists_isSideMarking`: the marking.
-/

open Set Function FundamentalGroup Surface Surface.BandModel

open FurtherProofs.DInvariant.Surface.Johnson (genA genB)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands

open _root_.FloerTheory.AbsoluteGrading.Bands

variable {g : ℕ}

/-- The core with the value of the generator `i`. -/
def core (g : ℕ) (i : Fin g) : C(Circle, ↥(carrier g)) := ribbonLoop g i.rev middle

/-- The union of the cores in the model. -/
theorem mem_iUnion_core_iff {x : ↥(carrier g)} :
    x ∈ ⋃ i, range (core g i) ↔ (x : ℂ × ℝ) ∈ cores g := by
  simp only [cores, mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, z, rfl⟩
    exact ⟨i.rev, z, rfl⟩
  · rintro ⟨i, z, h⟩
    refine ⟨i.rev, z, Subtype.ext ?_⟩
    show ribbon g i.rev.rev (z, middle) = _
    rw [Fin.rev_rev]
    exact h

/-- **The marking of the band model.** -/
theorem exists_isSideMarking (hg : 0 < g) (c : C(Circle, ↥(carrier g)))
    (hc : ∀ (i : ℕ) (hi : i < (chain g).length) (s : unitInterval),
      (c (Circle.exp (2 * Real.pi * ((i + s) / (chain g).length))) : ℂ × ℝ) = (chain g)[i] s) :
    (c 1 : ℂ × ℝ) ∉ cores g ∧
    ∃ E : FundamentalGroup ↥(carrier g) (c 1) ≃* FreeGroup (Fin g ⊕ Fin g),
      IsSideMarking E (core g) ∧ E (circleClass c) = surfaceRelator g := by
  obtain ⟨hoff, E, hrel, hin, hloop, hside⟩ := exists_reading hg c hc
  refine ⟨hoff, E, ⟨fun i => ?_, fun l hl => hin l fun t h => hl t (mem_iUnion_core_iff.2 h),
    fun k => ?_, fun i => ?_⟩, hrel⟩
  · intro a b h
    exact (Prod.ext_iff.1 (injective_ribbon g i.rev (Subtype.ext_iff.1 h))).1
  · -- the loop of a ribbon circle off the middle
    have key : ∀ (j : Fin g) (s : unitInterval), s ≠ middle →
        ∃ l : Path (c 1) (c 1), (∀ t, l t ∉ ⋃ i, range (core g i)) ∧
          E (fromPath (Path.Homotopic.Quotient.mk l)) =
            if (s : ℝ) < 1 / 2 then (sideWord (sideB j.rev))⁻¹ else sideWord (sideA j.rev) := by
      intro j s hs
      obtain ⟨q, hq, e⟩ := hside j s hs
      refine ⟨_, fun t h => ?_, e⟩
      have hr : range (q.trans ((circleLoop (ribbonLoop g j s)).trans q.symm)) ⊆
          {x | (x : ℂ × ℝ) ∉ cores g} := by
        rw [Path.trans_range, Path.trans_range, Path.symm_range]
        rintro _ (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩)
        exacts [hq u, fun h => hs (ribbon_mem_cores_iff.1 h), hq u]
      exact hr ⟨t, rfl⟩ (mem_iUnion_core_iff.1 h)
    have h0 : (0 : unitInterval) ≠ middle := fun e => by
      simpa [middle] using congrArg Subtype.val e
    have h1 : (1 : unitInterval) ≠ middle := fun e => by
      simpa [middle] using congrArg Subtype.val e
    obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
    · obtain ⟨l, hl, e⟩ := key i.rev 1 h1
      rw [if_neg (by norm_num), Fin.rev_rev] at e
      exact ⟨l, hl, e⟩
    · obtain ⟨l, hl, e⟩ := key i.rev 0 h0
      rw [if_pos (by norm_num), Fin.rev_rev] at e
      refine ⟨l.symm, fun t => hl _, ?_⟩
      rw [← inv_inv (sideWord (sideB i)), ← e, ← map_inv]
      rfl
  · obtain ⟨q, -, -⟩ := hside i.rev 1 fun e => by simpa [middle] using congrArg Subtype.val e
    -- down the ribbon to the core
    let down : C(unitInterval, ↥(carrier g)) :=
      ⟨fun t => ribbonLoop g i.rev (Icc.convexComb 1 middle t) 1,
        (by fun_prop : Continuous fun t => ribbon g i.rev (1, Icc.convexComb 1 middle t)).subtype_mk
          _⟩
    let p : Path (c 1) (core g i 1) :=
      q.trans ⟨down, by simp [down], by simp [down, core]⟩
    obtain ⟨w, hw⟩ := hloop i.rev middle p
    rw [Fin.rev_rev] at hw
    have hrep : RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk
        (p.trans ((circleLoop (core g i)).trans p.symm)))) (core g i) := by
      refine ⟨p, ?_⟩
      have h := fundamentalGroupMulEquivOfPath_symm_apply p.symm (circleClass (core g i))
      rw [Path.symm_symm] at h
      refine Eq.trans ?_ h
      rw [fundamentalGroupMulEquivOfPath_apply p.symm, Path.symm_symm]
      rfl
    refine hrep.iff_isConj.2 (isConj_iff.2 ⟨E.symm w⁻¹, E.injective ?_⟩)
    simp only [map_mul, map_inv, E.apply_symm_apply]
    refine (congrArg (fun y => w⁻¹ * y * w⁻¹⁻¹) hw).trans ?_
    group

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.Bands
