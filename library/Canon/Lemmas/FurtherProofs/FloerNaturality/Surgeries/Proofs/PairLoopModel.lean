/-
The action of closed curves on the Floer complexes of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LoopModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.PairNecks

/-!
# Closed curves and Floer complexes of pairs of handlebodies

Closed curves act on the Floer complexes of pairs of handlebodies over the model surfaces.

## Main definitions

* `FurtherProofs.FloerNaturality.pairLoopModel`: the actions.
-/

noncomputable section

open CategoryTheory Set Canon Bruschlinsky HeegaardFloer FloerAnalysis
open FloerAnalysis.BDC (curveMap)
open scoped Manifold ContDiff ENNReal

namespace FurtherProofs.FloerNaturality

open BasedSurface

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {f : Flavour} {N : SurgeryModel bodySurgeries (pairModel f)}

/-- **The actions of closed curves** over the model surfaces, when the maps of surgeries are the
morphisms of pairs. -/
def pairLoopModel (hN : ∀ {g : ℕ} {P Q : BodyPair (modelStage g).surface}
    (h : P.IsUpperSurgery Q), N.upper.hom (g := g + 1) h = upperSurgeryHom (modelStage g).k_eq_one
      (modelStage g).isReadOn_chart h ((modelStage g).vertex f P) ((modelStage g).vertex f Q)) :
    LoopModel N where
  act {g} P := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => pairLoop (modelStage g).k_eq_one (modelStage g).isReadOn_chart
      ((modelStage g).vertex f P)
  act_lower {g} P L h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => pairLoop_eq_zero _ _ _ (.inl h)
  act_upper {g} P L h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => pairLoop_eq_zero _ _ _ (.inr h)
  act_mul_self {g} P L := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => pairLoop_mul_self _ _ _ L
  act_comp_upper {g} P Q h L := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => by
      rw [hN h]
      exact pairLoop_comp_upperSurgeryHom _ _ _ _ _ L
  forth_comp_back {g} P Q γ h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => by
      obtain ⟨n, hn, hF⟩ := h.exists_isOfType
      rw [hN h.forth, hN h.back]
      exact upperSurgeryHom_comp_eq_pairLoop _ _ _ _ h.exchange h.inf_windings_le hF hn _ _
  isNeck {g} P h h' := by
    rw [hN h, hN h']
    exact isNeck_upperSurgeryHom _ _ _ _ _ _ _

end FurtherProofs.FloerNaturality

end
