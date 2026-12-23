/-
The parameters of the cell in rank two are a Euclidean space, smoothly.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.GapCell
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The cell of parameters as a Euclidean space

The parameters of the cell are the points of a linear space at which one linear form is positive,
with a twist.  The logarithm of the form makes them a Euclidean space.

## Main statements

* `FurtherTheory.Faithful.exists_cellParam_chart`
-/

open GarsideBaxter.HigherTeichmuller
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

/-- **The parameters of the cell are a Euclidean space**: a bijection with it that is smooth in
both directions. -/
theorem exists_cellParam_chart (r m : ℕ) :
    ∃ (N : ℕ) (c : EuclideanSpace ℝ (Fin N) → CellParam r m)
      (p : CellCoord r m × (Fin (m - 1) → ℝ) → EuclideanSpace ℝ (Fin N)),
      ContDiff ℝ ∞ (fun w => (c w).1.1) ∧ ContDiff ℝ ∞ (fun w => (c w).2) ∧
        (∀ q : CellParam r m, ContDiffAt ℝ ∞ p (q.1.1, q.2)) ∧
        (∀ q : CellParam r m, c (p (q.1.1, q.2)) = q) ∧ ∀ w, p ((c w).1.1, (c w).2) = w := by
  let T : CellCoord r m →ₗ[ℝ] _ := gapPair
  obtain ⟨s, hs⟩ := T.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 surjective_gapPair)
  have hTs : ∀ z, gapPair (s z : CellCoord r m) = z := fun z => LinearMap.congr_fun hs z
  let W := LinearMap.ker T × (Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ)
  let pr : CellCoord r m →ₗ[ℝ] LinearMap.ker T :=
    (LinearMap.id - s.comp T).codRestrict _ fun x => by simp [T, hTs]
  let c : W → CellParam r m := fun z => (⟨z.1.1 + s (0, fun k => Real.exp (z.2.1 k)), by
    have hk : gapPair z.1.1 = 0 := z.1.2
    rw [isGapPoint_iff, map_add, hTs, hk, zero_add]
    exact ⟨rfl, fun k => Real.exp_pos _⟩⟩, z.2.2)
  let p : CellCoord r m × (Fin (m - 1) → ℝ) → W := fun x =>
    (pr x.1, fun k => Real.log ((gapPair x.1).2 k), x.2)
  have hc1 : ContDiff ℝ ∞ fun z : W => (c z).1.1 := by
    have h1 : ContDiff ℝ ∞ fun z : W => ((0, fun k => Real.exp (z.2.1 k)) :
        (Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ)) :=
      contDiff_const.prodMk (contDiff_pi.2 fun k => (contDiff_pi.1 contDiff_snd.fst k).exp)
    exact ((LinearMap.ker T).subtypeL.contDiff.comp contDiff_fst).add
      ((LinearMap.toContinuousLinearMap s).contDiff.comp h1)
  have hc2 : ContDiff ℝ ∞ fun z : W => (c z).2 :=
    show ContDiff ℝ ∞ fun z : W => z.2.2 from contDiff_snd.snd
  have hp : ∀ q : CellParam r m, ContDiffAt ℝ ∞ p (q.1.1, q.2) := fun q => by
    refine ((LinearMap.toContinuousLinearMap pr).contDiff.comp contDiff_fst).contDiffAt.prodMk
      ((contDiffAt_pi.2 fun k => ?_).prodMk contDiff_snd.contDiffAt)
    refine ContDiffAt.log ?_ (((isGapPoint_iff q.1.1).1 q.1.2).2 k).ne'
    exact ((contDiff_apply ℝ ℝ k).comp (contDiff_snd.comp
      ((LinearMap.toContinuousLinearMap T).contDiff.comp contDiff_fst))).contDiffAt
  have hcp : ∀ q : CellParam r m, c (p (q.1.1, q.2)) = q := fun q => by
    obtain ⟨h1, h2⟩ := (isGapPoint_iff q.1.1).1 q.1.2
    refine Prod.ext (Subtype.ext ?_) rfl
    have h3 : ((0, fun k => Real.exp (Real.log ((gapPair q.1.1).2 k))) :
        (Fin (m - 1) → ℝ) × (Fin (m - 1) → ℝ)) = gapPair q.1.1 :=
      Prod.ext h1.symm (funext fun k => Real.exp_log (h2 k))
    simp [c, p, pr, T, h3]
  have hpc : ∀ z : W, p ((c z).1.1, (c z).2) = z := fun z => by
    have hk : gapPair z.1.1 = 0 := z.1.2
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (funext fun k => ?_) rfl) <;>
      simp [c, p, pr, T, map_add, hTs, hk]
  let L : W ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ W)) := toEuclidean
  exact ⟨_, fun w => c (L.symm w), fun x => L (p x), hc1.comp L.symm.contDiff,
    hc2.comp L.symm.contDiff, fun q => L.contDiff.contDiffAt.comp _ (hp q),
    fun q => by simp [hcp], fun w => by simp [hpc]⟩

end FurtherTheory.Faithful
