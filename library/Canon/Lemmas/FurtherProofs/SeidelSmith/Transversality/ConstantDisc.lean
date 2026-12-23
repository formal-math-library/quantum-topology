/-
The constant disc at a common point is regular.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.NormalCoordinates
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Constant discs

At a common point of a straight pair the constant disc is regular for every tamed path, without a
further condition on the path: in coordinates in which the taming form is the standard one, the
linearised equation is bijective.

## Main results

* `SeidelSmith.IsStraightPair.isRegularDisc_const`: the constant disc is regular.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (IsTamedPath)

namespace SeidelSmith.IsStraightPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x : X}

/-- **The constant disc at a common point is regular** for every tamed path. -/
theorem isRegularDisc_const (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hx : x ∈ Tα ∩ Tβ) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    TR.IsRegularDisc p J Tα Tβ x x (ContinuousMap.const _ x) := by
  obtain ⟨G₀, form, κ, ha, hb, hskew, hfa, hfb, hκ, hform⟩ := hT.exists_straightening_inter hJ hx
  obtain ⟨G, h0, hG0, hGt, hG, hG', hα, hβ, htame⟩ :=
    FloerTheory.BorderedUniqueness.exists_normalisedCoordinates ha.mem ha.apply_zero ha.target_subset
      ha.contDiffOn ha.contDiffOn_symm ha.mem_iff hb.mem_iff (fun v => self_eq_neg.1 (hskew v v))
      hfa hfb fun s hs v hv => (by positivity : 0 < κ * ‖v‖ ^ 2).trans_le (hform s hs 0 ha.mem v)
  obtain ⟨Ψ, V, W, ρ, hchart, -, hzero⟩ :=
    exists_isDiscChart_turnedChart h0 hG0 hGt hG hG' hα hβ
  refine ⟨_, Ψ, V, W, ρ, 0, hchart, 0, ⟨⟨0, hchart.radius_pos, fun q => by simp⟩,
    fun q _ => ?_⟩, ?_⟩
  · simp [stripForm, diskExtension, hzero]
  · exact (isRegularZero_turnedChart (K := fun _ => J) h0 hGt hG hG' hp hp' (R := 0 + 1)
      (by norm_num) (hT.isStripCoeff_const hJ hchart _) fun _ => htame).1

end SeidelSmith.IsStraightPair
