/-
Diagrams of one bordered manifold are joined after stabilisations.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BordismModel
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.Moves
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.CappedIsotopies
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.Realise

/-!
# Moves between diagrams of one bordered manifold

A bordered manifold is a bordism to nothing, on which each of its diagrams whose arcs leave the
puncture at the middle angles is the middle level of a height with one maximum.  The middle sides
of two such heights have common bends, so the diagrams become, after stabilisations, diagrams
placed exactly at one side; these are provincially admissible when the given ones are, and
isotopies and slides on one surface join them.

## Main results

* `FurtherProofs.exists_isJoinedOnSurface_of_middle`: from two heights.
* `FurtherProofs.exists_moves`: the moves.
-/

open scoped Manifold ContDiff Topology
open Set BorderedFloer BorderedFloer.PointedMatchedCircle FloerTheory.BorderedMoves
  FloerTheory.BorderedSides FloerTheory.BorderedUniqueness Sutured.Moves Sutured.EndFlow Bridge.Stable

noncomputable section

namespace FurtherProofs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}

/-- **Diagrams placed at the middle sides of two heights with one maximum** on one bordism, with
the middle angles, become after stabilisations provincially admissible diagrams joined on one
surface. -/
theorem exists_isJoinedOnSurface_of_middle {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} [IsEmpty N.carrier]
    {f f' : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
    {δ δ' low low' high high' c c' : ℝ} {top top' : W.carrier}
    {oW : Manifold.Orientation (𝓡∂ 3) W.carrier} {ψ : Z.Surface → W.carrier} {κ : P → W.carrier}
    (hκ : IsInteriorModel (n := 3) κ) (hψ : range ψ ⊆ (𝓡∂ 3).boundary W.carrier)
    (hf : IsTopHeight W f v δ low high top) (hf' : IsTopHeight W f' v' δ' low' high' top')
    (hc : c ∈ Ioo low high) (hc' : c' ∈ Ioo low' high')
    {e : H.Surface → P} (h : IsPlaced H oW ψ κ {y | f (κ y) < c} e)
    (hx : IsExact H κ {y | f (κ y) < c} e) (hH : H.IsProvinciallyAdmissible)
    {e' : H'.Surface → P} (h' : IsPlaced H' oW ψ κ {y | f' (κ y) < c'} e')
    (hx' : IsExact H' κ {y | f' (κ y) < c'} e') (hH' : H'.IsProvinciallyAdmissible)
    (ha : ∀ q, H.angle q = -midAngle q) (ha' : ∀ q, H'.angle q = -midAngle q) :
    ∃ K K' : AnalyticBorderedDiagram Z,
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (shrunk A) B)) H K ∧
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (shrunk A) B)) H' K' ∧
      K.IsProvinciallyAdmissible ∧ K'.IsProvinciallyAdmissible ∧ IsJoinedOnSurface K K' := by
  have hang : H.angle = H'.angle := funext fun q => (ha q).trans (ha' q).symm
  -- the sides have common bends
  have hp := isBoundaryPair_levelShift hf hc hκ
  have hp' := isBoundaryPair_levelShift hf' hc' hκ
  obtain ⟨_, -, hU⟩ := exists_isRelSplittingSet_middle hf hc hp Filter.EventuallyEq.rfl
  obtain ⟨_, -, hU'⟩ := exists_isRelSplittingSet_middle hf' hc' hp' Filter.EventuallyEq.rfl
  obtain ⟨A, B, hA, hB', hAB⟩ := exists_bends_middleSides hf hf' hc hc' hκ
  have hflat : ∀ {V}, Relation.ReflTransGen IsBend {y | f' (κ y) < c'} V → IsLocallyFlat V :=
    fun hV => by
      induction hV with
      | refl => exact hU'.isLocallyFlat
      | tail _ hs ih => exact ih.of_isBend hs
  -- the bends are stabilisations
  obtain ⟨K, f₀, hHK, hK, hxK, haK, hpK⟩ :=
    IsPlaced.exists_baseStabilisations_of_bends hκ hψ h hU.isLocallyFlat hA
  obtain ⟨K', g', hHK', hK', hxK', haK', hpK'⟩ :=
    IsPlaced.exists_baseStabilisations_of_bends hκ hψ h' hU'.isLocallyFlat hB'
  obtain ⟨g, hg, hxg⟩ := hK.exists_of_isCompactlyMovable hκ hψ hAB
  obtain ⟨m, S, ha, hc, hlow, hb, hb'⟩ := IsPlaced.exists_sameLower hκ (hflat hB') hg
    (hxg (hxK hx)) hK' (hxK' hx') (haK.trans (hang.trans haK'.symm))
  exact ⟨K, K', hHK, hHK', hpK hH, hpK' hH', isJoined_of_systems
    (hasCappedIsotopies K' fun q => (congrFun haK' q).trans (ha' q)) (hpK' hH') m S ha hc hlow hb
    hb'⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- **Diagrams of one bordered manifold**, provincially admissible and with the middle angles,
become after stabilisations diagrams joined on one surface. -/
theorem exists_moves {o : Manifold.Orientation (𝓡∂ 3) M} {φ : Z.Surface → M}
    (h : H.Represents o φ) (h' : H'.Represents o φ) (ha : ∀ q, H.angle q = -midAngle q)
    (ha' : ∀ q, H'.angle q = -midAngle q) (hH : H.IsProvinciallyAdmissible)
    (hH' : H'.IsProvinciallyAdmissible) :
    ∃ K K' : AnalyticBorderedDiagram Z,
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (shrunk A) B)) H K ∧
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (shrunk A) B)) H' K' ∧
      K.IsProvinciallyAdmissible ∧ K'.IsProvinciallyAdmissible ∧ IsJoinedOnSurface K K' := by
  obtain ⟨N, W, ψ, hW, hmodel⟩ := exists_bordismModel h.1
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel W.carrier
  obtain ⟨f, v, δ, low, high, top, c, e, hf, hc, he, hx⟩ :=
    exists_middle_of_represents W (hmodel _ h) ha hι
  obtain ⟨f', v', δ', low', high', top', c', e', hf', hc', he', hx'⟩ :=
    exists_middle_of_represents W (hmodel _ h') ha' hι
  exact exists_isJoinedOnSurface_of_middle hι hW.isEmbedding_boundary.2.le hf hf' hc hc' he hx hH
    he' hx' hH' ha ha'

end FurtherProofs

end
