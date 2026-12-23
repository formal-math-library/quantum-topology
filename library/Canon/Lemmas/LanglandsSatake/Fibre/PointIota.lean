import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.ExternalProduct.MapPairing
import Canon.Lemmas.LanglandsSatake.Fibre.SmoothPoint
import Canon.Lemmas.LanglandsSatake.HEqCongr

/-!
# Products of the functions of the point

On smooth spaces `P`, `Q` the pulled back functions of the point multiply: the comparison of the
product of the maps to the point after `s^* O ≅ O ⊠ O` takes `1` to `(1 ⊗ 1) ⊠ (1 ⊗ 1)`, and so is
compatible with products of maps.

## Main definitions

* `LanglandsSatake.pointIota`: the product.

## Main results

* `LanglandsSatake.carries_pointIota`, `LanglandsSatake.pointIota_theta`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

open SmoothSpace

variable {k : Type u} [Field k] [CharZero k]

/-- The product of the pulled back functions of the point. -/
def pointIota (P Q : SmoothSpace k) :
    ((smoothPullbackSystem k).pull (toPoint (P.prod Q))).obj (pointModule k) ⟶
      ((externalProduct P.toOver Q.toOver).obj
        (((smoothPullbackSystem k).pull (toPoint P)).obj (pointModule k))).obj
          (((smoothPullbackSystem k).pull (toPoint Q)).obj (pointModule k)) :=
  ((smoothPullbackSystem k).compMap ((smoothExternalSystem k).tmap (toPoint P) (toPoint Q))
      (toPoint ((point k).prod (point k))) (toPoint (P.prod Q))
      ((pointIsTerminal k).hom_ext _ _)).app (pointModule k) ≫
    ((smoothPullbackSystem k).pull ((smoothExternalSystem k).tmap (toPoint P) (toPoint Q))).map
      (pointSquareUnit k).hom ≫
    (smoothExternalSystem k).theta (toPoint P) (toPoint Q) (pointModule k) (pointModule k)

/-- **The product takes `1` to `(1 ⊗ 1) ⊠ (1 ⊗ 1)`.** -/
theorem carries_pointIota (P Q : SmoothSpace k) :
    Carries (toPoint (P.prod Q)).map (pointIota P Q) (oneSection (point k).toOver ⊤)
      ((externalPairing P.toOver Q.toOver _ _).app ((toPoint P).map.left ⁻¹ᵁ ⊤)
        ((toPoint Q).map.left ⁻¹ᵁ ⊤)
        (transferUnitOn (toPoint P).map (pointModule k) le_rfl (oneSection (point k).toOver ⊤))
        (transferUnitOn (toPoint Q).map (pointModule k) le_rfl
          (oneSection (point k).toOver ⊤))) := by
  have h := Carries.comp
    (isPullbackComposition_compMap k ((smoothExternalSystem k).tmap (toPoint P) (toPoint Q))
      (toPoint ((point k).prod (point k))) ((pointIsTerminal k).hom_ext _ (toPoint (P.prod Q)))
      (pointModule k))
    (carries_pointSquareUnit k)
    (carries_theta (toPoint P) (toPoint Q) (pointModule k) (pointModule k)
      (oneSection (point k).toOver ⊤) (oneSection (point k).toOver ⊤))
  unfold pointIota
  refine Eq.mp (congrArg (fun z => Carries (toPoint (P.prod Q)).map z
    (oneSection (point k).toOver ⊤) _) (eq_of_heq ?_)) h
  exact heq_comp_of_category_eq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
    (heq_comp_of_category_eq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      (heq_map_of_category_eq rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
        (Iso.heq_hom_of_category_eq rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl))
      HEq.rfl)

/-- The comparison of maps to the point takes `1 ⊗ 1` to `1 ⊗ (1 ⊗ 1)`. -/
theorem compMap_toPoint_one {P U : SmoothSpace k} (f : P ⟶ U) :
    (((smoothPullbackSystem k).compMap f (toPoint U) (toPoint P)
        ((pointIsTerminal k).hom_ext _ _)).app (pointModule k)).val.app
      (op ((toPoint P).map.left ⁻¹ᵁ ⊤))
      (transferUnitOn (toPoint P).map (pointModule k) le_rfl (oneSection (point k).toOver ⊤)) =
    transferUnitOn f.map ((modulePullback (toPoint U).map).obj (pointModule k)) le_rfl
      (transferUnitOn (toPoint U).map (pointModule k) le_rfl (oneSection (point k).toOver ⊤)) :=
  isPullbackComposition_compMap k f (toPoint U) _ (pointModule k) _ _ _ le_rfl le_rfl

/-- **The products are compatible with products of maps.** -/
theorem pointIota_theta {P U Q W : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ W) :
    ((smoothPullbackSystem k).compMap ((smoothExternalSystem k).tmap f g) (toPoint (U.prod W))
        (toPoint (P.prod Q)) ((pointIsTerminal k).hom_ext _ _)).app (pointModule k) ≫
      ((smoothPullbackSystem k).pull ((smoothExternalSystem k).tmap f g)).map (pointIota U W) ≫
        (smoothExternalSystem k).theta f g _ _ =
    pointIota P Q ≫ (smoothExternalSystem k).emap
      (((smoothPullbackSystem k).compMap f (toPoint U) (toPoint P)
        ((pointIsTerminal k).hom_ext _ _)).app (pointModule k))
      (((smoothPullbackSystem k).compMap g (toPoint W) (toPoint Q)
        ((pointIsTerminal k).hom_ext _ _)).app (pointModule k)) := by
  refine Carries.hom_ext (isGeneratedBy_one (point k).toOver) ?_
  rintro _ rfl
  refine ⟨_, _, Carries.comp
    (isPullbackComposition_compMap k ((smoothExternalSystem k).tmap f g) (toPoint (U.prod W))
      ((pointIsTerminal k).hom_ext _ _) (pointModule k))
    (carries_pointIota U W) (carries_theta f g _ _ _ _), ?_⟩
  have h := (carries_pointIota P Q).postcomp ((smoothExternalSystem k).emap
      (((smoothPullbackSystem k).compMap f (toPoint U) (toPoint P)
        ((pointIsTerminal k).hom_ext _ _)).app (pointModule k))
      (((smoothPullbackSystem k).compMap g (toPoint W) (toPoint Q)
        ((pointIsTerminal k).hom_ext _ _)).app (pointModule k)))
  refine Eq.mp (congrArg (Carries (toPoint (P.prod Q)).map _ (oneSection (point k).toOver ⊤)) ?_) h
  refine (externalProduct_map_externalPairing _ _ _ _ _ _).trans ?_
  exact congrArg₂ (fun m n => (externalPairing P.toOver Q.toOver _ _).app _ _ m n)
    (compMap_toPoint_one f) (compMap_toPoint_one g)

end LanglandsSatake

end
