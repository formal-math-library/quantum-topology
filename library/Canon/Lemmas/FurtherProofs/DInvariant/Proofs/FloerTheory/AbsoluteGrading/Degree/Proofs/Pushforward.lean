import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.CircleTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Basic

/-!
# Moved cycles

The class of a moved cycle is the moved class of the cycle.  The turns of the shift along a cycle
are four times the form against the vector of the crossed homomorphism.  The inverse of a map that
fixes the disc fixes it and is read as the inverse.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.chainClass_moved`: cycles.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.chainIncrement_shift`: the
  shift.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.reading_symm`: the reading of
  an inverse. -/

open Set Function Bruschlinsky HeegaardFloer FloerAnalysis FiniteTypeFoundations.MoritaCore Matrix
  Module

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} {M : GradingModel n} {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- **The class of a moved cycle.** -/
theorem chainClass_moved {P : Chain M.Surface} (hP : IsCycle P) :
    IsCycle (Finsupp.mapDomain (s ∘ ·) P) ∧
      chainClass (Finsupp.mapDomain (s ∘ ·) P) = M.pushClass s (chainClass P) := by
  classical
  have hQ : IsCycle (Finsupp.mapDomain (s ∘ ·) P) := by
    refine ⟨fun γ hγ => ?_, fun h => ?_⟩
    · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hγ)
      exact s.continuous.comp (hP.continuous δ hδ)
    · rw [← hP.boundary (fun p => h (s p)), chainBoundary, chainBoundary,
        Finsupp.linearCombination_mapDomain]
      rfl
  refine ⟨hQ, LinearMap.ext fun x => ?_⟩
  obtain ⟨u, rfl⟩ := cls_surjective x
  show _ = chainClass P (pullback _ _)
  rw [pullback_cls, chainClass_cls hQ, chainClass_cls hP, chainTurns, chainTurns,
    Finsupp.linearCombination_mapDomain]
  rfl

/-- **The turns of the shift along a cycle** are four times the form against the vector of the
crossed homomorphism. -/
theorem chainIncrement_shift (hs : s ∈ M.fixedGroup) {P : Chain M.Surface} (hP : IsCycle P) :
    chainIncrement (shiftRatio s M.sect) P =
      ((4 * M.form (M.classMap ℚ (windingCrossed (M.reading s))) (chainClass P) : ℚ) : ℂ) *
        (2 * π * Complex.I) := by
  have hdet := fun p => hs.1 p (mem_univ p)
  have hfix := M.isFixedNearZeros hs
  rw [show shiftRatio s M.sect =
      ⇑(⟨shiftRatio s M.sect, continuous_shiftRatio M.sect_continuous hfix⟩ : C(M.Surface, ℂ))
      from rfl, chainIncrement_eq_chainClass (shiftRatio_ne_zero hdet hfix) hP]
  set u := shiftDirection s M.sect hdet M.sect_continuous hfix
  have h : evalClass (cls u) =
      (4 : ℚ) • M.form (M.classMap ℚ (windingCrossed (M.reading s))) :=
    linearMap_ext_generators fun j => by
      rw [evalClass_apply, circleClass_apply, Bruschlinsky.degree_cls, degree_shiftDirection,
        LinearMap.smul_apply, ← M.classMap_single, M.form_classMap, coe_generatorMap,
        M.turns_shift s hs j, smul_eq_mul, Int.cast_mul, Int.cast_ofNat]
  congr 2
  exact LinearMap.congr_fun h (chainClass P)

/-- The inverse fixes the disc. -/
theorem symm_mem_fixedGroup (hs : s ∈ M.fixedGroup) : s.symm ∈ M.fixedGroup :=
  ⟨fun p _ => BP.det_mfderiv_symm_pos s (fun q => hs.1 q (mem_univ q)) p, fun p hp =>
    s.injective ((s.apply_symm_apply p).trans (hs.2 hp).symm)⟩

/-- The identity is read as one. -/
theorem reading_refl : M.reading (Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞) = 1 := by
  have h := M.reading_trans _ (refl_mem_fixedGroup (M := M)) _ (refl_mem_fixedGroup (M := M))
  rw [show (Diffeomorph.refl 𝓘(ℝ, ℂ) M.Surface ∞).trans (Diffeomorph.refl _ _ _) =
    Diffeomorph.refl _ _ _ from Diffeomorph.ext fun _ => rfl] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- **An inverse is read as the inverse.** -/
theorem reading_symm (hs : s ∈ M.fixedGroup) : M.reading s.symm = (M.reading s)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← M.reading_trans s hs _ (symm_mem_fixedGroup hs), s.symm_trans_self, reading_refl]

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
