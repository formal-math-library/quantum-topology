import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Morse

/-!
# The sheet as a surface with boundary

A sheet of a sutured piece is a smoothly embedded surface whose boundary is the rim.

## Main results

* `Published2.Links.Sutured.exists_borderedSurface`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Canon Canon.Sutured

namespace Published2.Links.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- **A sheet is a smoothly embedded surface** whose boundary is the part of the sheet on the edge
of the piece. -/
theorem exists_borderedSurface (hφ : P.IsSheet φ) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (ι : S → N), IsEmbedding ι ∧ range ι = P.sheet φ ∧
      ContMDiff (𝓡∂ 2) (𝓡 3) ∞ ι ∧ (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) ι x)) ∧
      ∀ x, x ∈ (𝓡∂ 2).boundary S ↔ P.height (ι x) = 0 := by
  have hh := P.isCompactSide.contMDiff
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).im := hφ.contMDiff_im
  have hre : Continuous fun x => (φ x).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  let O : TopologicalSpace.Opens N :=
    ⟨{x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (φ x).im) x ≠ 0} ∩ {x | 0 < (φ x).re},
      (Manifold.isOpen_setOf_mfderiv_ne_zero hq).inter (isOpen_lt continuous_const hre)⟩
  obtain ⟨cs, hι⟩ : ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) {x : O // (φ x).im = 0},
      IsSurfaceIn (Subtype.val : {x : O // (φ x).im = 0} → O) :=
    exists_isSurfaceIn_zeros (hq.comp (contMDiff_subtype_val (U := O)))
    fun x _ hd => x.2.1 <| ContinuousLinearMap.ext fun u => by
      have h := (((hq x).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
        ((contMDiff_subtype_val (U := O) x).mdifferentiableAt (by simp :
          (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt).mfderiv
      rw [mfderiv_subtypeVal_opens] at h
      exact (DFunLike.congr_fun (h.symm.trans hd) u).trans rfl
  replace hι := hι.comp_subtypeVal
  have := hι.isManifold
  set j : {x : O // (φ x).im = 0} → N := fun y => (y.1 : N)
  have h1 : ∀ y, 0 ≤ P.height (j y) → φ (j y) = 1 := fun y hy =>
    hφ.eq_one_of_im_eq_zero hy y.2 y.1.2.2.le
  obtain ⟨cS, hS, hv, hb, hbd, -⟩ := Manifold.exists_manifold_superlevel (m := 1)
    (hh.comp hι.contMDiff) (K := {y | 0 ≤ P.height (j y)}) (fun _ => Iff.rfl) fun y hy => by
      have hy1 := h1 y (show 0 ≤ P.height (j y) from hy.ge)
      rw [hι.surjective_mfderiv_comp_iff ((hq _).mdifferentiableAt (by simp)) (fun w => w.2)
        y.1.2.1 ((hh _).mdifferentiableAt (by simp))]
      exact surjective_mfderiv_swap_pair ((hq _).mdifferentiableAt (by simp))
        ((hh _).mdifferentiableAt (by simp)) (hφ.transverse _ hy hy1)
  refine ⟨{y | 0 ≤ P.height (j y)}, inferInstance, cS, hS, j ∘ Subtype.val,
    hι.isEmbedding.comp .subtypeVal, ?_, hι.contMDiff.comp hv, fun x => ?_, fun x => ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.2, h1 _ y.2⟩
    · rintro ⟨hx, hx1⟩
      exact ⟨⟨⟨⟨x, hφ.regular x hx hx1, by simp [hx1]⟩, by simp [hx1]⟩, hx⟩, rfl⟩
  · rw [mfderiv_comp x ((hι.contMDiff _).mdifferentiableAt (by simp))
      ((hv x).mdifferentiableAt (by simp))]
    exact (hι.injective_mfderiv _).comp (hb x).1
  · rw [hbd]
    rfl

end Published2.Links.Sutured

end
