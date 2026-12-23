/-
Moves of a three-manifold that keep the values of a function.
-/
import Canon.Bridge.Proofs.Waldhausen.LevelPush
import Canon.Lemmas.Links2.AmbientIsotopy.Stages
import Canon.Published2.AmbientIsotopy.Family
import Mathlib.Topology.Homotopy.Basic

/-!
# Level moves

A level move of the proofs, `WaldhausenSphere.IsLevelMove h O Φ`, is a diffeomorphism `Φ` joined to
the identity by continuous maps, perhaps not injective, that keep the values of `h` and fix all
points off `O`.  So it is a homotopy in the sense of Mathlib, `ContinuousMap.HomotopicWith`, through
such maps.  The stages of an ambient isotopy that preserves the levels of `h`,
`Published2.AmbientIsotopy.PreservesLevels`, are level moves, but the antipodal map of space is a
level move of the zero function and the end of no isotopy.

## Main results

* `Published2.Links.LevelMove.isLevelMove_iff`
* `Published2.Links.LevelMove.isLevelMove_stage`,
  `Published2.Links.LevelMove.exists_isLevelMove_forall_stage_ne`
-/

open Set WaldhausenSphere
open scoped Manifold ContDiff

namespace Published2.Links.LevelMove

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {O : Set N}

/-- **A level move is a diffeomorphism that is homotopic to the identity through maps that keep the
values of the function and fix the points off the set.** -/
theorem isLevelMove_iff {Φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} :
    IsLevelMove h O Φ ↔ (ContinuousMap.id N).HomotopicWith ⟨Φ, Φ.continuous⟩
      fun g => (∀ x, h (g x) = h x) ∧ ∀ x ∉ O, g x = x := by
  constructor
  · rintro ⟨H, hc, h0, h1, hh, hO⟩
    exact ⟨{ toFun := fun p => H (p.1, p.2)
             continuous_toFun := by fun_prop
             map_zero_left := h0
             map_one_left := h1
             prop' := fun t => ⟨hh t, hO t⟩ }⟩
  · rintro ⟨F⟩
    refine ⟨fun p => F (projIcc 0 1 zero_le_one p.1, p.2), by fun_prop, fun x => ?_, fun x => ?_,
      fun t x => (F.prop (projIcc 0 1 zero_le_one t)).1 x,
      fun t x hx => (F.prop (projIcc 0 1 zero_le_one t)).2 x hx⟩
    · simp
    · simp

/-- The stages of an ambient isotopy that preserves the levels of the function and moves only points
of the set are level moves. -/
theorem isLevelMove_stage {F : AmbientIsotopy (𝓡 3) N} (hF : F.PreservesLevels h)
    (hO : ∀ t, ∀ x ∉ O, F.stage t x = x) (t : ℝ) : IsLevelMove h O (F.stage t) := by
  refine ⟨fun p => F.stage (p.1 * t) p.2, F.contMDiff_stage.continuous.comp
    (by fun_prop : Continuous fun p : ℝ × N => (p.1 * t, p.2)), fun x => ?_, fun x => ?_,
    fun s x => hF _ x, fun s x hx => hO _ x hx⟩
  · simp [F.stage_zero]
  · simp

/-- The antipodal map of space is a level move of the zero function, but it is no stage of an
ambient isotopy, as it reverses the orientation. -/
theorem exists_isLevelMove_forall_stage_ne :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      IsLevelMove 0 univ Φ ∧
        ∀ (F : AmbientIsotopy (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (t : ℝ), F.stage t ≠ Φ := by
  refine ⟨(ContinuousLinearEquiv.neg ℝ).toDiffeomorph, ⟨fun p => (1 - 2 * p.1) • p.2, by fun_prop,
    fun x => by simp, fun x => ?_, fun _ _ => rfl, fun _ x hx => absurd (mem_univ x) hx⟩,
    fun F t ht => ?_⟩
  · show (1 - 2 * 1 : ℝ) • x = -x
    module
  have hsm : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => F.stage p.1 p.2 := by
    have := F.contMDiff_stage
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  have hc : Continuous fun s => (fderiv ℝ (F.stage s) 0).det :=
    ContinuousLinearMap.continuous_det.comp (ContDiff.fderiv (f := fun s => F.stage s)
      (g := fun _ : ℝ => (0 : EuclideanSpace ℝ (Fin 3))) (n := 0) (m := 1) (hsm.of_le (by simp))
      contDiff_const (by norm_num)).continuous
  have h0 : (fderiv ℝ (F.stage 0) 0).det = 1 := by
    rw [F.stage_zero]
    show (fderiv ℝ id (0 : EuclideanSpace ℝ (Fin 3))).det = 1
    simp [ContinuousLinearMap.det]
  have h1 : (fderiv ℝ (F.stage t) 0).det = -1 := by
    rw [ht]
    show (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => -x) 0).det = -1
    have h : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => -x) 0 = -.id ℝ _ :=
      (hasFDerivAt_id _).neg.fderiv
    have h' : ((-.id ℝ _ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = (-1 : ℝ) • .id := by
      ext
      simp
    rw [h, ContinuousLinearMap.det, h', LinearMap.det_smul]
    norm_num [finrank_euclideanSpace_fin]
  obtain ⟨s, hs⟩ : ∃ s, (fderiv ℝ (F.stage s) 0).det = 0 :=
    mem_range_of_exists_le_of_exists_ge hc ⟨t, by simp [h1]⟩ ⟨0, by simp [h0]⟩
  let A : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (F.stage s).mfderivToContinuousLinearEquiv (by simp) 0
  have hA : (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
    fderiv ℝ (F.stage s) 0 := mfderiv_eq_fderiv
  exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero ((congrArg _ hA).trans hs)

end Published2.Links.LevelMove
