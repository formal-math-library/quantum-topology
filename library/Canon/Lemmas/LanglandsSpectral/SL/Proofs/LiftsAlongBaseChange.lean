import Canon.Lemmas.InfinityCat.Proofs.MapOverEquivalence
import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.LanglandsSpectral.SL.LiftsAlongSquare
import Canon.Lemmas.LanglandsSpectral.SL.PathsComparison

/-!
# The map of lifts under equivalences of the sources and base change

Whether the map of lifts is bijective on homotopy classes may be decided after replacing the
sources by equivalent ones, and after base change of the whole square along maps of the bases.

## Main results

* `LanglandsSpectral.bijective_mapπ₀_liftsAlong_iff`: equivalent sources.
* `LanglandsSpectral.bijective_mapπ₀_liftsAlong_baseChange`: base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {K K' P P' Z T T' U U' : SSet.{u}} {f : K' ⟶ K} {q : P ⟶ K} {q' : P' ⟶ K'}
  {gP : P' ⟶ P} (sqP : IsPullback gP q' q f) {r : Z ⟶ K'} (c : P' ⟶ Z) (hc : c ≫ r = q')
  {z : T ⟶ K} {z' : T' ⟶ K'} {g : T' ⟶ T} (w : z' ≫ f = g ≫ z)

section Equivalence

variable [Quasicategory K] [Quasicategory K'] (hq : SSet.leftFibrations q)
  (hr : SSet.leftFibrations r) {y : U ⟶ K} {y' : U' ⟶ K'} {gU : U' ⟶ U}
  (v : y' ≫ f = gU ≫ y) {e : U ⟶ T} (hee : IsEquivalence e) (he : e ≫ z = y) {e' : U' ⟶ T'}
  (hee' : IsEquivalence e') (he' : e' ≫ z' = y') (hcomm : e' ≫ g = gU ≫ e)
include hq hr hee he hee' he' hcomm

/-- Bijectivity of the map of lifts passes along equivalences of the sources. -/
theorem bijective_mapπ₀_liftsAlong_iff :
    Function.Bijective (SSet.mapπ₀ (liftsAlong sqP c hc w)) ↔
      Function.Bijective (SSet.mapπ₀ (liftsAlong sqP c hc v)) := by
  have h := precomp_liftsAlong sqP c hc w v e he e' he' hcomm
  have h₁ : Function.Bijective (SSet.mapπ₀ (mapOver.precomp e he q)) :=
    (mapOver.isWeakEquivalence_precomp_of_isEquivalence hq hee he).bijective_mapπ₀
  have h₂ : Function.Bijective (SSet.mapπ₀ (mapOver.precomp e' he' r)) :=
    (mapOver.isWeakEquivalence_precomp_of_isEquivalence hr hee' he').bijective_mapπ₀
  refine ⟨fun H ↦ ?_, fun H ↦ bijective_mapπ₀_of_square h.symm h₁ h₂ H⟩
  refine Function.Bijective.of_comp_iff _ h₁ |>.1 ?_
  have e : SSet.mapπ₀ (liftsAlong sqP c hc v) ∘ SSet.mapπ₀ (mapOver.precomp e he q) =
      SSet.mapπ₀ (mapOver.precomp e' he' r) ∘ SSet.mapπ₀ (liftsAlong sqP c hc w) :=
    funext fun x ↦ (SSet.mapπ₀_comp_apply _ _ x).symm.trans
      ((congrArg (fun m ↦ SSet.mapπ₀ m x) h).trans (SSet.mapπ₀_comp_apply _ _ x))
  rw [e]
  exact h₂.comp H

end Equivalence

variable {K₀ K₀' P₀ P₀' Z₀ T₀ T₀' : SSet.{u}} {f₀ : K₀' ⟶ K₀} {q₀ : P₀ ⟶ K₀}
  {q₀' : P₀' ⟶ K₀'} {gP₀ : P₀' ⟶ P₀} (sqP₀ : IsPullback gP₀ q₀' q₀ f₀) {r₀ : Z₀ ⟶ K₀'}
  (c₀ : P₀' ⟶ Z₀) (hc₀ : c₀ ≫ r₀ = q₀') {z₀ : T₀ ⟶ K₀} {z₀' : T₀' ⟶ K₀'} {g₀ : T₀' ⟶ T₀}
  (w₀ : z₀' ≫ f₀ = g₀ ≫ z₀) {a : K₀ ⟶ K} {a' : K₀' ⟶ K'} {eP : P₀ ⟶ P}
  (sq : IsPullback eP q₀ q a) {eZ : Z₀ ⟶ Z} (sq' : IsPullback eZ r₀ r a') {eP' : P₀' ⟶ P'}
  (hgP : eP' ≫ gP = gP₀ ≫ eP) (hq' : eP' ≫ q' = q₀' ≫ a') (hc' : c₀ ≫ eZ = eP' ≫ c)
include hgP hq' hc'

/-- The map of lifts commutes with base change of the square. -/
theorem mapOverIsoOfIsPullback_liftsAlong
    (w₁ : (z₀' ≫ a') ≫ f = g₀ ≫ z₀ ≫ a) :
    (mapOverIsoOfIsPullback sq z₀).hom ≫ liftsAlong sqP c hc w₁ =
      liftsAlong sqP₀ c₀ hc₀ w₀ ≫ (mapOverIsoOfIsPullback sq' z₀').hom := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, liftsAlong, mapOver.whiskerLeft_curry_ev,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  simp only [mapOverIsoOfIsPullback, mapOver.whiskerLeft_curry_ev]
  rw [← Category.assoc (_ ◁ liftsAlong sqP₀ c₀ hc₀ w₀), liftsAlong, mapOver.whiskerLeft_curry_ev,
    Category.assoc, hc']
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (sqP.hom_ext ?_ ?_))).trans
    (Category.assoc _ _ _)
  · rw [Category.assoc, sqP.lift_fst, Category.assoc, hgP, sqP₀.lift_fst_assoc,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, Category.assoc]
  · rw [Category.assoc, sqP.lift_snd, Category.assoc, hq', sqP₀.lift_snd_assoc,
      whiskerLeft_fst_assoc, Category.assoc]

variable [Quasicategory K] [Quasicategory K'] (hqL : SSet.leftFibrations q)
  (hrL : SSet.leftFibrations r) {b : T₀ ⟶ T} (hb : IsEquivalence b) (hbz : b ≫ z = z₀ ≫ a)
  {b' : T₀' ⟶ T'} (hb' : IsEquivalence b') (hbz' : b' ≫ z' = z₀' ≫ a') (hbg : b' ≫ g = g₀ ≫ b)
include hqL hrL hb hbz hb' hbz' hbg sq sq'

/-- **Base change.** The map of lifts of a base change is bijective on homotopy classes when that
of an equivalent source over the original square is. -/
theorem bijective_mapπ₀_liftsAlong_baseChange
    (H : Function.Bijective (SSet.mapπ₀ (liftsAlong sqP c hc w))) :
    Function.Bijective (SSet.mapπ₀ (liftsAlong sqP₀ c₀ hc₀ w₀)) := by
  have w₁ : (z₀' ≫ a') ≫ f = g₀ ≫ z₀ ≫ a := by
    rw [← hbz', ← hbz, Category.assoc, w, reassoc_of% hbg]
  have H₁ := (bijective_mapπ₀_liftsAlong_iff sqP c hc w hqL hrL w₁ hb hbz hb' hbz' hbg).1 H
  exact bijective_mapπ₀_of_square
    (mapOverIsoOfIsPullback_liftsAlong sqP c hc sqP₀ c₀ hc₀ w₀ sq sq' hgP hq' hc' w₁).symm
    (bijective_mapπ₀_of_isIso _) (bijective_mapπ₀_of_isIso _) H₁

end LanglandsSpectral

end
