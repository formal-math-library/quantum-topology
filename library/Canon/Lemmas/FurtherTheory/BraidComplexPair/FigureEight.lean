import Canon.Lemmas.FurtherTheory.BraidComplexPair.Basic
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.FigureEight
import Canon.Lemmas.Braid.ClosedBraid.FixedStrand
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Knot.IsotopyExtensionSphere

/-!
# The figure-eight knot in the complex of its braid

## Main results

* `FurtherTheory.BraidComplexPair.exists_linkSet_eq_of_isClosure`: the model of a knot that is the
  closure of the braid of a word;
* `FurtherTheory.BraidComplexPair.exists_linkSet_figureEight`: the complex of the braid word
  `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` is glued onto the sphere with any given figure-eight knot as its link.
-/

noncomputable section

open TuraevViro QuantumHyperbolic.BraidComplex
open scoped Manifold

namespace FurtherTheory.BraidComplexPair

/-- **The model of the closure of a braid**: the complex of a word that closes up to a knot is glued
onto the sphere with that knot as its link. -/
theorem exists_linkSet_eq_of_isClosure {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hn : 2 ≤ n)
    (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)
    (h2 : ∃ c c' : Fin w.length, c ≠ c' ∧ gen w c = 0 ∧ gen w c' = 0)
    (hc : Braid.ClosedBraid.numCycles (Braid.strandPerm w) = 1)
    {J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hJ : Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) J)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : J.toSphere.IsotopicB K) :
    ∃ φ : GluedSpace (side w) (perm w) (fun _ _ => False) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, linkSet w φ = K.carrier := by
  obtain ⟨L, hL⟩ : ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      Braid.IsClosedBraid w L := by
    have := Braid.ClosedBraid.exists_isClosedBraid w
    rwa [hc] at this
  have hiso : L.IsotopicB J := Knot.Link.equivalent_iff_isotopic.1
    ((Braid.ClosedBraid.isClosure_of_isClosedBraid hL).equivalent hJ)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨g, hg⟩ := (hiso.toSphere.trans hK).coarseEquivalent_carrier_sphere
  exact exists_linkSet_eq hn hgen h2 hL g hg

/-- The braid word `σ₀ σ₁⁻¹ σ₀ σ₁⁻¹` of the figure-eight knot. -/
abbrev figureEightWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (1, false), (0, true), (1, false)]

/-- **The model of the figure-eight knot**: the complex of the braid word of the figure-eight knot
is glued onto the sphere with any given figure-eight knot as its link. -/
theorem exists_linkSet_figureEight
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : K.IsotopicB Knot.figureEight.toSphere) :
    ∃ φ : GluedSpace (side figureEightWord) (perm figureEightWord) (fun _ _ => False) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, linkSet figureEightWord φ = K.carrier := by
  refine exists_linkSet_eq_of_isClosure (by norm_num) ?_ ⟨0, 2, by decide, by decide, by decide⟩
    (by decide) (J := Knot.figureEight) ?_ hK.symm
  · intro k hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩]
  · have h : (FreeGroup.mk figureEightWord : FreeGroup (Fin (3 - 1))) =
        FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ := rfl
    simp only [h, map_mul, map_inv, Braid.BraidGroup.mk_of]
    exact Braid.ClosedBraid.isClosure_figureEight

end FurtherTheory.BraidComplexPair
