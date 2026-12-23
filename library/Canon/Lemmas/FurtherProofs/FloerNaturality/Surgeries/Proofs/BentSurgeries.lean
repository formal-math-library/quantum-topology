/-
Bends of pairs of handlebodies and surgeries.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SewnSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionBounds

/-!
# Bends and surgeries

The morphisms of surgeries of the second handlebody of a pair commute with the bends that give both
handlebodies one more handle.

## Main result

* `FurtherProofs.FloerNaturality.IsPairBend.comp_upperSurgeryHom`: bends commute with surgeries.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab Canon
open FurtherTheory.FloerNaturality FurtherProofs.NeckTriangles
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- **Bends of pairs commute with surgeries** of the second handlebody. -/
theorem IsPairBend.comp_upperSurgeryHom {F F' : BasedSurface} {E : PointedDiagram}
    {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} {L₀ L N : NeckPlace E}
    {c : BoundaryCoordinates E.Surface 1} {hc : IsShrunkCoordinate c N.coord (1 / 2)}
    {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base}
    [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
    (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
    (hK : K.curve.range = d' '' (newMap c '' range torusLower))
    (he : e.curve.range = d' '' (newMap c '' range torusUpper))
    (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))
    (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2))
    (hL : IsShrunkCoordinate N.coord L.coord (1 / 64)) {P Q : BodyPair F} {P' Q' : BodyPair F'}
    {hP : BodyPair.bend K e (BodyPair.move β P) = P'}
    {hQ : BodyPair.bend K e (BodyPair.move β Q) = Q'} (h : P.IsUpperSurgery Q)
    (h' : P'.IsUpperSurgery Q') {v : PairVertex d m f P}
    {v' : PairVertex (E := N.model hc) d' m f P'} {w : PairVertex d m f Q}
    {w' : PairVertex (E := N.model hc) d' m f Q'} {b b₁}
    (hb : IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ upperSurgeryHom (E := N.model hc) hk hd' h' v' w' = upperSurgeryHom hk hd h v w ≫ b₁ := by
  have hs := isSystem_exchangeSides P Q hk hd
  obtain ⟨a, ha, hoff⟩ := exists_isAdmissibleFamily_closedDisc hk hs L₀
  obtain ⟨H, hadm, hj⟩ := id ha
  have hT := h.isSurgery.isTorsionExchange (m := m) (σ := ![0, 1, 2]) hk hadm hd fun i => by
    have := H.isDiagramFamily i
    fin_cases i
    exacts [Body.isReadBy_of_bodyCircles hk hd P.exists_lower this (hj 0),
      Body.isReadBy_of_bodyCircles hk hd P.exists_upper this (hj 1),
      Body.isReadBy_of_bodyCircles hk hd Q.exists_upper this (hj 2)]
  obtain ⟨n, hn, hn'⟩ := exists_lowBounds_of_pairRelations hk m hadm
    (hT.relations 0 rfl 1 rfl 2 rfl)
    (V := H.turnGens m (pairTuples d m P) (pairTuples d m Q)) fun i j hij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
      exacts [(h.left.gens_eq hk hd H (by decide) (hj 0) (hj 1)).le,
        (h.right.gens_eq hk hd H (by decide) (h.lower_eq ▸ hj 0) (hj 2)).le, le_rfl]
  have hX := isExchangeClass_isSurgeryFamily (f := f) hk hd h
  exact comp_exchangeHom hk hd hd' hK he hβ hL₀ hL hX
    (isExchangeClass_isSurgeryFamily (E := N.model hc) hk hd' h') _ _ H ha hoff
    (fun hm {_} hσ hδ hδ' => ha.addCircle hk N hc hm hδ hδ'
      (areEquivalentFamilies_exchangeSides hk hd hd' hK he hβ hP hQ hm hσ))
    (haveUpperNecks_of_lowBounds hn hn' rfl ((hX.isExchanged ha).isTopCorner _)) hb hb₁

end FurtherProofs.FloerNaturality
