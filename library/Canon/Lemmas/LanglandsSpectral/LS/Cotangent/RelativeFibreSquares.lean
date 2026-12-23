import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HoPullbackSquares
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapOver

/-!
# Relative fibres of squares of left fibrations

A square of left fibrations that is a homotopy pullback on all fibres is one on the maps out of a
diagram with a left anodyne vertex, hence on its relative fibres.

## Main results

* `LanglandsSpectral.isHomotopyPullback_postcomp`.
* `LanglandsSpectral.isHomotopyPullback_mapTo`.
-/

universe u

open CategoryTheory Limits Simplicial HomotopicalAlgebra InfinityCat
open SSet (leftFibrations overFibreMap)
open HigherCat (IsHomotopyPullback hoPullback)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral

variable {B S : SSet.{u}} {p : S ⟶ B} {T X U V : Over B} (hT : leftFibrations T.hom)
  (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
  {a : T ⟶ X} {c : T ⟶ U} {f : X ⟶ V} {g : U ⟶ V} (h : a ≫ f = c ≫ g)
  (hlift : ∀ s : B _⦋0⦌, HigherCat.IsWeakEquivalence
    (overFibreMap (pathFibreProduct.lift a c h) s))
  {w : S _⦋0⦌} (hw : SSet.leftAnodyne (SSet.const w : (Δ[0] : SSet.{u}) ⟶ S))

include hT hX hU hV hlift hw in
/-- **A square that is a homotopy pullback on fibres is one on maps out of a diagram.** -/
theorem isHomotopyPullback_postcomp :
    IsHomotopyPullback (mapOver.postcomp p a.left (Over.w a))
      (mapOver.postcomp p c.left (Over.w c)) (mapOver.postcomp p f.left (Over.w f))
      (mapOver.postcomp p g.left (Over.w g)) := by
  have hs := (pathFibreProduct.isWeakEquivalence_fibre_lift_iff f g hX hU hV a c h
    (p.app _ w)).1 (hlift _)
  refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence
    (mapOver.isWeakEquivalence_evalTo (v := w) hT rfl hw)
    (mapOver.isWeakEquivalence_evalTo (v := w) hX rfl hw)
    (mapOver.isWeakEquivalence_evalTo (v := w) hU rfl hw)
    (mapOver.isWeakEquivalence_evalTo (v := w) hV rfl hw)
    (mapOver.postcomp_evalTo _ a.left (Over.w a) rfl)
    (mapOver.postcomp_evalTo _ c.left (Over.w c) rfl)
    (mapOver.postcomp_evalTo _ f.left (Over.w f) rfl)
    (mapOver.postcomp_evalTo _ g.left (Over.w g) rfl) ?_ hs.w).2 hs
  refine mapOver.hom_ext _ _ ?_
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    mapOver.whiskerLeft_postcomp_ev]
  rw [reassoc_of% mapOver.whiskerLeft_postcomp_ev p a.left (Over.w a),
    reassoc_of% mapOver.whiskerLeft_postcomp_ev p c.left (Over.w c), ← Over.comp_left,
    ← Over.comp_left, h]

include hT hX hU hV hlift hw in
/-- **A square that is a homotopy pullback on fibres is one on relative fibres.** -/
theorem isHomotopyPullback_mapTo {v : S _⦋0⦌} {b : B _⦋0⦌} (hv : p.app _ v = b)
    {xT : Δ[0] ⟶ pullback T.hom (SSet.const (X := Δ[0]) b)}
    {xX : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) b)}
    {xU : Δ[0] ⟶ pullback U.hom (SSet.const (X := Δ[0]) b)}
    {xV : Δ[0] ⟶ pullback V.hom (SSet.const (X := Δ[0]) b)}
    (ea : xT ≫ overFibreMap a b = xX) (ec : xT ≫ overFibreMap c b = xU)
    (ef : xX ≫ overFibreMap f b = xV) (eg : xU ≫ overFibreMap g b = xV) :
    IsHomotopyPullback (relFibre.mapTo hv a ea) (relFibre.mapTo hv c ec)
      (relFibre.mapTo hv f ef) (relFibre.mapTo hv g eg) := by
  have hb := (pathFibreProduct.isWeakEquivalence_fibre_lift_iff f g hX hU hV a c h b).1 (hlift _)
  have hp := isHomotopyPullback_postcomp (p := p) hT hX hU hV h hlift hw
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := hT.kanComplex_mapOver p
  have := hX.kanComplex_mapOver p
  have := hU.kanComplex_mapOver p
  have := hV.kanComplex_mapOver p
  have := InfinityCat.kanComplex_fibre_of_leftFibration hT b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hU b
  have := InfinityCat.kanComplex_fibre_of_leftFibration hV b
  have hpoint : IsHomotopyPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) (𝟙 _) (𝟙 _) :=
    (HigherCat.isHomotopyPullback_iff rfl).2
      (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst
        (IsPullback.of_horiz_isIso (f := 𝟙 (Δ[0] : SSet.{u})) ⟨rfl⟩))
  have key := IsHomotopyPullback.hoPullback_map hp hpoint hb
    (f := mapOver.evalTo T.hom hv) (g := xT) (f₁ := mapOver.evalTo X.hom hv) (g₁ := xX)
    (f₂ := mapOver.evalTo U.hom hv) (g₂ := xU) (f₀ := mapOver.evalTo V.hom hv) (g₀ := xV)
    (mapOver.postcomp_evalTo _ a.left (Over.w a) hv).symm
    (mapOver.postcomp_evalTo _ c.left (Over.w c) hv).symm
    (mapOver.postcomp_evalTo _ f.left (Over.w f) hv).symm
    (mapOver.postcomp_evalTo _ g.left (Over.w g) hv).symm
    (ea.trans (Category.id_comp _).symm) (ec.trans (Category.id_comp _).symm)
    (ef.trans (Category.id_comp _).symm) (eg.trans (Category.id_comp _).symm)
  -- a relative fibre is the homotopy fibre product of the value and the point
  have cmp : ∀ {W : Over B} (_ : leftFibrations W.hom)
      (x : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) b)),
      HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift
        (pullback.condition (f := mapOver.evalTo W.hom hv) (g := x))) := fun hW x => by
    have := mapOver.fibration_evalTo hW hv
    exact HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst
      (IsPullback.of_hasPullback _ _)
  have sq : ∀ {W W' : Over B} (r : W ⟶ W') {x : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) b)}
      {x' : Δ[0] ⟶ pullback W'.hom (SSet.const (X := Δ[0]) b)} (e : x ≫ overFibreMap r b = x'),
      relFibre.mapTo hv r e ≫ HigherCat.hoPullback.lift
          (pullback.condition (f := mapOver.evalTo W'.hom hv) (g := x')) =
        HigherCat.hoPullback.lift (pullback.condition (f := mapOver.evalTo W.hom hv) (g := x)) ≫
          HigherCat.hoPullback.map (mapOver.postcomp p r.left (Over.w r)) (𝟙 _)
            (overFibreMap r b) (mapOver.postcomp_evalTo _ r.left (Over.w r) hv).symm
            (e.trans (Category.id_comp _).symm) := fun {_ _} r {_ _} e => by
    rw [HigherCat.hoPullback.comp_lift, HigherCat.hoPullback.lift_map]
    exact HigherCat.hoPullback.lift_congr _ (relFibre.mapTo_fst hv r e)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (HigherCat.isHomotopyPullback_iff_of_isWeakEquivalence (cmp hT xT) (cmp hX xX)
    (cmp hU xU) (cmp hV xV) (sq a ea) (sq c ec) (sq f ef) (sq g eg) ?_ key.w).2 key
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [Category.assoc, relFibre.mapTo_fst, relFibre.mapTo_fst_assoc, hp.w]

end LanglandsSpectral

end
