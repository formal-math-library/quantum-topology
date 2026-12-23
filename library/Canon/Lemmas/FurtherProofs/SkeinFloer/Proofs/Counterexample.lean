/-
The conjecture of Gunningham, Jordan and Safronov, as we formalise it, fails in Lean for a surgery on the figure-eight knot.
-/
import Canon.Bridge.Proofs.Skein.TorusKnotFilling
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.FurtherProofs.SkeinFloer.CoreKernel
import Canon.Lemmas.FurtherProofs.SkeinFloer.Proofs.FigureEightFour
import Canon.Lemmas.FurtherProofs.SkeinFloer.Proofs.FigureEightRank

/-!
# A counterexample in Lean to our reading of the conjecture on the dimension of the skein module

The surgery of slope four on the figure-eight knot is a closed connected oriented three-manifold
whose skein module over `ℚ(A)` has dimension at least seven, while the degree zero part of its
framed sheaf-theoretic Floer cohomology has dimension five.

Gunningham, Jordan and Safronov have this example themselves, with dimension seven for the skein
module and five for its completion: *The finiteness conjecture for skein modules*, arXiv
1908.05233v5, Example 4.11.

## Main results

* `FurtherProofs.SkeinFloer.not_satisfiesGJSConjecture_figureEight_four`
* `FurtherProofs.SkeinFloer.exists_not_satisfiesGJSConjecture`
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial (T)
open DAHA.RankOne.FigureEight FarTopology.SkeinFloer Metric Skein

noncomputable section

namespace FurtherProofs.SkeinFloer

/-- The surgery of slope four on the figure-eight knot does not satisfy the conjecture of
Gunningham, Jordan and Safronov. -/
theorem not_satisfiesGJSConjecture_figureEight_four {N : Knot.Tube Knot.figureEight.toSphere}
    (hN : N.IsZeroFramed) {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) N ![4] ![1] oM) :
    ¬ SatisfiesGJSConjecture oM := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have := hM.compactSpace
  rintro ⟨n, ⟨⟨g, U₀, U₁, h, L, K, hK⟩, hn⟩, hr⟩
  let t : ℂ[T;T⁻¹]ˣ := (LaurentPolynomial.isUnit_T 1).unit
  let Q : (FractionRing ℂ[T;T⁻¹])ˣ := param (FractionRing ℂ[T;T⁻¹]) t
  have h7 := seven_le_rank_figureEight_surgery (F := FractionRing ℂ[T;T⁻¹]) hN hM (t := t) rfl
    (Q := Q) rfl fun L N hN => ker_map_val_le_fillingRelations hN fun m hm h =>
      param_zpow_ne_one t rfl (m : ℤ) (by exact_mod_cast hm.ne') (by rw [zpow_natCast, h])
  have h5 := (hasFramedFloerRank_four (p := 4) (q := 1) rfl rfl hN hM).2 g U₀ U₁ h L K hK
  rw [hn g U₀ U₁ h L K hK, Nat.cast_inj] at h5
  rw [hr, h5] at h7
  exact absurd h7 (by norm_num)

/-- **A counterexample in Lean to the conjecture of Gunningham, Jordan and Safronov, as we formalise it.**  There is a closed
connected oriented three-manifold whose skein module over `ℚ(A)` and degree zero Floer cohomology
do not have the same dimension. -/
theorem exists_not_satisfiesGJSConjecture :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (oM : Manifold.Orientation (𝓡 3) M),
      ¬ SatisfiesGJSConjecture oM := by
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨N, hN, hNo, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere
    Knot.figureEight.toSphere isOpen_univ (Set.subset_univ _)
  obtain ⟨M, i₁, i₂, i₃, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere N hNo
    (p := ![4]) (q := ![1]) fun i => by fin_cases i; exact isCoprime_one_right
  have : T2Space M := hM.1
  have := hM.pathConnectedSpace_of_sphere
  exact ⟨M, i₁, hM.1, hM.compactSpace, inferInstance, i₂, i₃, oM,
    not_satisfiesGJSConjecture_figureEight_four hN hM⟩

end FurtherProofs.SkeinFloer

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
