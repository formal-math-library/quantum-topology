/-
Diagrams of one bordered manifold are joined after stabilisations.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Lemmas.FloerTheory.BorderedMoves.SurfaceSteps
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendCarried
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendStep
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.MiddleSides
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Proofs.Systems

/-!
# Moves between placed diagrams

Two diagrams placed exactly at sides with common bends become, after stabilisations, diagrams
placed exactly at one side.  These are joined by moves on one surface.  The middle sides of two
heights with one maximum have common bends.

## Main results

* `FloerTheory.BorderedSides.exists_isJoinedOnSurface_of_bends`: from common bends.
* `FloerTheory.BorderedSides.exists_isJoinedOnSurface_of_middle`: from two heights.
-/

open scoped Manifold ContDiff Topology
open Set BorderedFloer FloerTheory.BorderedMoves FloerTheory.BorderedUniqueness Sutured.Moves
  Sutured.EndFlow Bridge.Stable

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
  {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y}
  {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P] {ι : P → Y}

/-- **Diagrams placed at sides with common bends** become, after stabilisations, provincially
admissible diagrams joined on one surface. -/
theorem exists_isJoinedOnSurface_of_bends
    (hB : ∀ K : AnalyticBorderedDiagram Z, HasCappedIsotopies K)
    (hι : IsInteriorModel (n := 3) ι) (hφ : range φ ⊆ (𝓡∂ 3).boundary Y) {U U' W W' : Set P}
    (hU : IsLocallyFlat U) (hU' : IsLocallyFlat U') (hUW : Relation.ReflTransGen IsBend U W)
    (hUW' : Relation.ReflTransGen IsBend U' W') (hW : IsCompactlyMovable W W')
    {e : H.Surface → P} (h : IsPlaced H o φ ι U e) (hx : IsExact H ι U e)
    (hH : H.IsProvinciallyAdmissible) {e' : H'.Surface → P} (h' : IsPlaced H' o φ ι U' e')
    (hx' : IsExact H' ι U' e') (hH' : H'.IsProvinciallyAdmissible)
    (hang : H.angle = H'.angle) :
    ∃ K K' : AnalyticBorderedDiagram Z,
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (shrunk A) B)) H K ∧
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (shrunk A) B)) H' K' ∧
      K.IsProvinciallyAdmissible ∧ K'.IsProvinciallyAdmissible ∧ IsJoinedOnSurface K K' := by
  obtain ⟨K, f₀, hHK, hK, hxK, haK, hpK⟩ :=
    IsPlaced.exists_baseStabilisations_of_bends hι hφ h hU hUW
  obtain ⟨K', f', hHK', hK', hxK', haK', hpK'⟩ :=
    IsPlaced.exists_baseStabilisations_of_bends hι hφ h' hU' hUW'
  obtain ⟨f, hf, hxf⟩ := hK.exists_of_isCompactlyMovable hι hφ hW
  have hflat : ∀ {V}, Relation.ReflTransGen IsBend U' V → IsLocallyFlat V := fun hV => by
    induction hV with
    | refl => exact hU'
    | tail _ hs ih => exact ih.of_isBend hs
  obtain ⟨m, A, ha, hc, hlow, hb, hb'⟩ := IsPlaced.exists_sameLower hι (hflat hUW') hf
    (hxf (hxK hx)) hK' (hxK' hx') (haK.trans (hang.trans haK'.symm))
  exact ⟨K, K', hHK, hHK', hpK hH, hpK' hH',
    isJoined_of_systems (hB K') (hpK' hH') m A ha hc hlow hb hb'⟩

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} [IsEmpty N.carrier]
  {f f' : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q}
  {δ δ' low low' high high' c c' : ℝ} {top top' : W.carrier}
  {oW : Manifold.Orientation (𝓡∂ 3) W.carrier} {ψ : Z.Surface → W.carrier} {κ : P → W.carrier}

/-- **Diagrams placed at the middle sides of two heights with one maximum** on one bordism
become, after stabilisations, provincially admissible diagrams joined on one surface. -/
theorem exists_isJoinedOnSurface_of_middle
    (hB : ∀ K : AnalyticBorderedDiagram Z, HasCappedIsotopies K)
    (hκ : IsInteriorModel (n := 3) κ) (hψ : range ψ ⊆ (𝓡∂ 3).boundary W.carrier)
    (hf : IsTopHeight W f v δ low high top) (hf' : IsTopHeight W f' v' δ' low' high' top')
    (hc : c ∈ Ioo low high) (hc' : c' ∈ Ioo low' high')
    {e : H.Surface → P} (h : IsPlaced H oW ψ κ {y | f (κ y) < c} e)
    (hx : IsExact H κ {y | f (κ y) < c} e) (hH : H.IsProvinciallyAdmissible)
    {e' : H'.Surface → P} (h' : IsPlaced H' oW ψ κ {y | f' (κ y) < c'} e')
    (hx' : IsExact H' κ {y | f' (κ y) < c'} e') (hH' : H'.IsProvinciallyAdmissible)
    (hang : H.angle = H'.angle) :
    ∃ K K' : AnalyticBorderedDiagram Z,
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (shrunk A) B)) H K ∧
      Relation.ReflTransGen (fun A B => Nonempty (BaseStabilisation (shrunk A) B)) H' K' ∧
      K.IsProvinciallyAdmissible ∧ K'.IsProvinciallyAdmissible ∧ IsJoinedOnSurface K K' := by
  have hp := isBoundaryPair_levelShift hf hc hκ
  have hp' := isBoundaryPair_levelShift hf' hc' hκ
  obtain ⟨_, -, hU⟩ := exists_isRelSplittingSet_middle hf hc hp Filter.EventuallyEq.rfl
  obtain ⟨_, -, hU'⟩ := exists_isRelSplittingSet_middle hf' hc' hp' Filter.EventuallyEq.rfl
  obtain ⟨A, B, hA, hB', hAB⟩ := exists_bends_middleSides hf hf' hc hc' hκ
  exact exists_isJoinedOnSurface_of_bends hB hκ hψ hU.isLocallyFlat hU'.isLocallyFlat hA hB' hAB
    h hx hH h' hx' hH' hang

end FloerTheory.BorderedSides

end
