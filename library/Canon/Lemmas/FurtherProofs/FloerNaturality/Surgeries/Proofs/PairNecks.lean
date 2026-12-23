/-
The surgeries of a pair of handlebodies that take a neck away and put it back.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.ComplementHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodyPairSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.NeckExchanges
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.PairLoops

/-!
# Necks of pairs of handlebodies

Let a pair of handlebodies have one more handle on both sides, over which the circle of a cut
bounds.  The surgery that exchanges this circle for a dual one and the surgery back are a neck.

## Main results

* `FurtherProofs.FloerNaturality.exists_isComplementHom_upperSurgeryHom`: the surgery back.
* `FurtherProofs.FloerNaturality.isNeck_upperSurgeryHom`: the neck.
-/

open CategoryTheory Set Function Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open Bruschlinsky
open FloerAnalysis.BDC (curveMap)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) {f : Flavour}
  [Fact (1 ≤ (3 : ℝ≥0∞))] {K : Cut F} (e : K.Dual) {P : BodyPair K.base}
include hk hd

/-- The surgery back complements the action of the dual circle. -/
theorem exists_isComplementHom_upperSurgeryHom
    (h : (P.bend K e).IsUpperSurgery (P.sum K)) :
    ∃ (v : PairVertex d m f (P.sum K)) (w : PairVertex d m f (P.bend K e)),
      IsComplementHom (pairLoop hk hd v (degree (curveMap e.curve)))
        (upperSurgeryHom hk hd h w v) := by
  obtain ⟨M, m', d', k, q, Δ, hM, hadm, hd', h₀, h₁, h₂, hr, hcomp⟩ :=
    exists_isReturnTriple e P.exists_lower P.exists_upper f
  obtain ⟨c, hc, Z, rfl, hread⟩ := exists_areFamilies_of_isReadOn hM hd' hk hd
  obtain ⟨Δ, rfl⟩ := exists_markedMultiData_eq (M := hc.multi) Z Δ
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  obtain rfl : m = m' := Subsingleton.elim (α := Fin E.k) _ _
  have r₀ : (P.sum K).upper.IsReadBy d (hc.multi.curve 0) := hread 0 h₀
  have r₁ : (P.bend K e).lower.IsReadBy d (hc.multi.curve 1) := hread 1 h₁
  have r₂ : (P.bend K e).upper.IsReadBy d (hc.multi.curve 2) := hread 2 h₂
  have hsm := fun a => (hc.isDiagramFamily a).isSmoothEmbedding
  have hadm : hc.multi.IsAdmissible := isAdmissible_of_marked Z hadm
  have hX := isExchangeClass_isSurgeryFamily (f := f) hk hd h
  have hS : IsSurgeryFamily d m (P.bend K e) (P.sum K) c ![2, 0, 1] := ⟨hc, hadm, fun a => by
    fin_cases a
    exacts [r₀.areEquivalentFamilies_bodyCircles hk hd (hsm 0),
      r₁.areEquivalentFamilies_bodyCircles hk hd (hsm 1),
      r₂.areEquivalentFamilies_bodyCircles hk hd (hsm 2)]⟩
  have hS' : IsSurgeryFamily d m (P.bend K e) (P.sum K) ![c 1, c 2, c 0] ![0, 1, 2] :=
    hX.triple hS (i := 1) (j := 2) (l := 0) (by decide) (by decide) (by decide)
  -- the points on the surface of the diagram
  obtain ⟨p, rfl⟩ : ∃ p : Fin 2 → E.Surface, Z.map ∘ p = q :=
    ⟨Z.map.symm ∘ q, funext fun x => Z.map.apply_symm_apply _⟩
  have hp : ∀ x, p x ∉ ⋃ e, familySet hc.multi.curve e := fun x hx => hr.notMem x <| by
    obtain ⟨e, he⟩ := mem_iUnion.1 hx
    obtain ⟨k, t, ht⟩ := mem_iUnion.1 he
    exact mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨k, t, congrArg Z.map ht⟩⟩
  have hμ := hr.hasParity hk (e.isCircleExchange P.exists_upper) r₀ r₂
  rw [show Z.map.symm ∘ Z.map ∘ p = p from funext fun x => Z.map.symm_apply_apply _] at hμ
  have := E.isOfType.compactSpace
  have hμ := hμ.symm (hc.multi.isCurveFamily_curve 0) (hc.multi.isCurveFamily_curve 1)
    (hc.crosses 0 1 (by decide))
  have H := h.isSurgery.isExchangeRule (D := hc.multi) (σ := ![2, 0, 1]) hk hadm hd (fun x => by
    fin_cases x
    exacts [r₀, r₁, r₂]) f
  have hE := hX.isExchanged hS
  obtain ⟨r, t, ht⟩ := (H.corner 1 rfl 2 rfl 0 rfl (by decide)).exists_isComplementHom
    (hij := by decide) (hil := by decide) (hk := hk) (hS := hE.isDiscSetting_fst rfl rfl)
    (hS' := hE.isDiscSetting_snd rfl rfl) hp (by simp) hμ hcomp
    (h.left.gens_eq hk hd hc (by decide) (hS.2.2 1) (hS.2.2 2))
    (h.right.gens_eq hk hd hc (by decide) (hS.2.2 1) (hS.2.2 0))
    (isRuleHom_turnMaps hc (i := 1) (j := 2) (l := 0) (hX.isExchanged hS'))
  let s : TurnVertex _ _ (IsSurgeryFamily d m (P.bend K e) (P.sum K)) := ⟨c 1, c 2, c 0,
    hc.isDiagramFamily 1, hc.isDiagramFamily 2, hc.isDiagramFamily 0, hc.crosses 1 2 (by decide),
    hc.crosses 1 0 (by decide), hS', Z, r, t⟩
  have e₁ : exchangeHom hX (s.source hX) (s.target hX) = s.hom hX := exchangeHom_eq_hom hX s
  refine ⟨s.target hX, s.source hX, ?_⟩
  have e₂ : upperSurgeryHom hk hd h (s.source hX) (s.target hX) = s.hom hX := e₁
  rw [e₂]
  exact ht

/-- **The neck of a pair**: the circle of a cut, which bounds on both sides, is exchanged for a dual
one and back. -/
theorem isNeck_upperSurgeryHom (h : (P.sum K).IsUpperSurgery (P.bend K e))
    (h' : (P.bend K e).IsUpperSurgery (P.sum K)) (v : PairVertex d m f (P.sum K))
    (w : PairVertex d m f (P.bend K e)) :
    IsNeck (upperSurgeryHom hk hd h v w) (upperSurgeryHom hk hd h' w v) := by
  obtain ⟨v₀, w₀, H⟩ := exists_isComplementHom_upperSurgeryHom (f := f) hk hd e h'
  obtain ⟨g, _, hg⟩ := P.exists_upper
  have key := upperSurgeryHom_comp_eq_pairLoop hk hd h h' (e.isCircleExchange P.exists_upper)
    ((Cut.inf_windings_addDual_le e P.lower P.upper).trans inf_le_left)
    (K.isOfType_succ hg.isOfType) (Nat.succ_lt_succ hg.pos) v₀ w₀
  refine IsNeck.of_square (IsComplementHom.isNeck (key.symm ▸ H))
    (vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) v₀ v)
    (vertexIso (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd) w₀ w) ?_ ?_
  · rw [upperSurgeryHom_comp_vertexIso, vertexIso_comp_upperSurgeryHom]
  · rw [upperSurgeryHom_comp_vertexIso, vertexIso_comp_upperSurgeryHom]

end FurtherProofs.FloerNaturality
