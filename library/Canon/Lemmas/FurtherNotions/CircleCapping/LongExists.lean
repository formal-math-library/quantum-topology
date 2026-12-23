/-
The thinnest strips and annuli are joined to long ones.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Capping
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.FlatAnnuli
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Joined

/-!
# Long strips and annuli exist

## Main results

* `FurtherNotions.CircleCapping.exists_isLong`
-/

open Set Manifold StatementNotions.OpenModuli ChainFactorization
open scoped ContDiff

universe u

namespace FurtherNotions.CircleCapping

/-- Over an interval the thinnest strips and annuli become long ones. -/
theorem exists_isLong {L : Type u} (α : OpenClosedBoundary L) : ∃ P : OpenClosedFamily α α 1,
    ((∀ k b z, (P.comap (Fin.succAbove 1)).outgoing k b z =
        (P.comap (Fin.succAbove 1)).incoming k b z) ∧
      ∀ b p, ∃ k, p ∈ range ((P.comap (Fin.succAbove 1)).incoming k b)) ∧
    IsLong (P.comap (Fin.succAbove 0)) := by
  have hq : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun b : ExtendedSimplex 1 =>
      2 * Real.smoothTransition (b.1 1) :=
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ 1))).contMDiff.comp
      contMDiff_simplexVal
  obtain ⟨P, hP, hP'⟩ := OpenClosedModuli.exists_flat α hq
  have h0 : ∀ b : ExtendedSimplex 0,
      2 * Real.smoothTransition ((ExtendedSimplex.map (Fin.succAbove (1 : Fin 2)) b).1 1) = 0 :=
    fun b => by simp [SurfaceFamily.simplexMap_succAbove_one]
  refine ⟨P, ⟨fun k b z => ((hP k k _ z z).2 ⟨rfl, ?_⟩).symm, fun b => hP' _ (h0 b)⟩,
    fun k k' b z w => (hP k k' _ z w).trans ?_⟩
  · rw [h0]
    simp
  · rw [(SurfaceFamily.simplexMap_succAbove_zero b).2, Real.smoothTransition.one]
    norm_num

end FurtherNotions.CircleCapping
