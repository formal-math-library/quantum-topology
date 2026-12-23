/-
The maps of surgeries of pairs of handlebodies over one surface of each genus.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BentSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodyPairSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LowerBentSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryRights
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgerySquares

/-!
# The model of surgeries of pairs of handlebodies

Over the model surfaces the products with the top classes of surgeries on either handlebody of a
pair are natural maps of the Floer complexes, and they are a model of a theory of surgeries.

## Main definitions

* `FurtherProofs.FloerNaturality.upperSurgeries`, `lowerSurgeries`: the maps of surgeries;
* `FurtherProofs.FloerNaturality.pairSurgeryModel`: the model.
-/

noncomputable section

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

namespace FurtherProofs.FloerNaturality

open BasedSurface BodyPair

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

namespace ModelStage

variable (S : ModelStage) (f : Flavour) {P Q : BodyPair S.surface}

/-- The map of a surgery on the second handlebody. -/
def upper (h : P.IsUpperSurgery Q) : S.obj f P ⟶ S.obj f Q :=
  upperSurgeryHom S.k_eq_one S.isReadOn_chart h (S.vertex f P) (S.vertex f Q)

/-- The map of a surgery on the first handlebody. -/
def lower (h : P.IsLowerSurgery Q) : S.obj f P ⟶ S.obj f Q :=
  lowerSurgeryHom S.k_eq_one S.isReadOn_chart h (S.vertex f P) (S.vertex f Q)

/-- Bends and surgeries on the second handlebody. -/
theorem bendIso_upper (h : P.IsUpperSurgery Q) : (S.bendIso f P).hom ≫
    S.next.upper f ((h.move S.handle.base).bend S.handle.cut S.handle.dual) =
      S.upper f h ≫ (S.bendIso f Q).hom :=
  have h' := S.exists_disc.choose_spec.choose_spec
  IsPairBend.comp_upperSurgeryHom S.k_eq_one S.isReadOn_chart S.next.isReadOn_chart
    S.handle.range_cut S.handle.range_dual S.handle.base_chart h'.1 h'.2 h _ (S.isBend_bendIso f P)
    (S.isBend_bendIso f Q)

/-- Bends and surgeries on the first handlebody. -/
theorem bendIso_lower (h : P.IsLowerSurgery Q) : (S.bendIso f P).hom ≫
    S.next.lower f ((h.move S.handle.base).bend S.handle.cut S.handle.dual) =
      S.lower f h ≫ (S.bendIso f Q).hom :=
  have h' := S.exists_disc.choose_spec.choose_spec
  IsPairBend.comp_lowerSurgeryHom S.k_eq_one S.isReadOn_chart S.next.isReadOn_chart
    S.handle.range_cut S.handle.range_dual S.handle.base_chart h'.1 h'.2 h _ (S.isBend_bendIso f P)
    (S.isBend_bendIso f Q)

end ModelStage

variable (f : Flavour)

/-- The maps of surgeries on the second handlebody. -/
def upperSurgeries : (pairModel f).NaturalHoms @IsUpperSurgery where
  move g _ _ h := h.move g
  hom {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => (modelStage g).upper f h
  hom_map {g} _ P _ _ _ _ h' hP hQ := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => upperSurgeryHom_comp_pairMap _ _ _ h' hP hQ _ _ _ _

/-- The maps of surgeries on the first handlebody. -/
def lowerSurgeries : (pairModel f).NaturalHoms @IsLowerSurgery where
  move g _ _ h := h.move g
  hom {g} P _ h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => (modelStage g).lower f h
  hom_map {g} _ P _ _ _ _ h' hP hQ := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => lowerSurgeryHom_comp_pairMap _ _ _ h' hP hQ _ _ _ _

/-- **The surgeries of pairs of handlebodies** over the model surfaces. -/
def pairSurgeryModel : SurgeryModel bodySurgeries (pairModel f) where
  upper := upperSurgeries f
  lower := lowerSurgeries f
  bendIso_upper {g} P _ h := by
    cases g with
    | zero => exact (isEmpty_bodyPair.false P).elim
    | succ g =>
      dsimp only [pairModel, upperSurgeries]
      exact (modelStage g).bendIso_upper f h
  bendIso_lower {g} P _ h := by
    cases g with
    | zero => exact (isEmpty_bodyPair.false P).elim
    | succ g =>
      dsimp only [pairModel, lowerSurgeries]
      exact (modelStage g).bendIso_lower f h
  right_upper {g} _ _ h := by
    dsimp only [pairModel, upperSurgeries]
    exact rightHom_comp_upperSurgeryHom (modelStage g).k_eq_one (modelStage g).isReadOn_chart
      (modelDual g) h _ _ _ _
  right_eq {g} P _ h h' := by
    cases g with
    | zero => exact (isEmpty_bodyPair.false P).elim
    | succ g =>
      dsimp only [pairModel, upperSurgeries]
      exact rightHom_eq_upperSurgeryHom _ _ h h' _ _
  lower_upper {g} P _ _ _ hs h₁ h₂ h₃ h₄ := by
    cases g with
    | zero => exact (isEmpty_bodyPair.false P).elim
    | succ g =>
      dsimp only [pairModel, upperSurgeries, lowerSurgeries]
      exact lowerSurgeryHom_comp_upperSurgeryHom _ _ h₁ h₂ h₃ h₄ hs.left hs.right _ _ _ _

end FurtherProofs.FloerNaturality

end
