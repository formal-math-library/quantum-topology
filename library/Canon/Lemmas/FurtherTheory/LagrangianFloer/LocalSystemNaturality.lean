/-
Pull back of odd functions and of odd cochains.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CochainsMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemCochains
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemMap

/-!
# The map from the local system to odd cochains is natural

## Main results

* `FurtherTheory.LagrangianFloer.toOddCochains_comp_oddCochainsMap`: naturality for pull back along
  maps of double covers.
-/

open CategoryTheory Limits TopologicalSpace Opposite
open FarTopology.SkeinFloer (cochainPresheaf cochainSheaf sheafifyAdjunction cochainSheafPullback)

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [Field k] {U Q U' Q' : Type} [TopologicalSpace U] [TopologicalSpace Q]
  {p : Q → U} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'}
  {hp : IsDoubleCovering p} {hp' : IsDoubleCovering p'} {G : C(U', U)} {m : C(Q', Q)}

/-- A map of double covers as a map of spaces over a map of bases. -/
def coverHomOver (hm : ∀ y, p (m y) = G (p' y)) :
    (Over.map (TopCat.ofHom G)).obj (coverOver hp') ⟶ coverOver hp :=
  Over.homMk (TopCat.ofHom m) (by ext y; exact hm y)

theorem coverHomOver_comm (hm : ∀ y, p (m y) = G (p' y))
    (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) :
    (Over.map (TopCat.ofHom G)).map (coverSwap hp') ≫ coverHomOver hm =
      coverHomOver hm ≫ coverSwap hp := by
  ext y
  exact map_sheetSwap hm hm' y

/-- Pull back of functions is pull back of cochains. -/
theorem functionCochain_pullback (hm : ∀ y, p (m y) = G (p' y))
    (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) (V : Opens (TopCat.of U))
    (s : oddFunctions k hp V) :
    (((cochainPresheaf k (TopCat.of U)).map (coverHomOver (hp := hp) (hp' := hp') hm).op).f 0).app
        (op V) ((functionCochain k hp).app (op V) s) =
      (functionCochain k hp').app (op ((Opens.map (TopCat.ofHom G)).obj V))
        ((oddFunctionPresheafMap k hp hp' G m hm hm').app (op V) s) :=
  map_pointCochain (FarTopology.SkeinFloer.mapOver (coverHomOver (hp := hp) (hp' := hp') hm) V) s.1

/-- Pull back of the cochains of a section of the local system. -/
theorem oddCochainsMap_toOddCochains_localSection (hm : ∀ y, p (m y) = G (p' y))
    (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) (V : Opens (TopCat.of U))
    (s : oddFunctions k hp V) :
    (((toOddCochains k hp ≫ oddCochainsMap k (TopCat.ofHom G) (coverHomOver hm)
        (coverHomOver_comm hm hm')) ≫ (directImageFunctor k (TopCat.ofHom G)).map
          (oddCochainSheafι k (coverOver hp') (coverSwap hp'))).f 0).hom.app (op V)
            (localSection k hp V s) =
      ((sheafifyAdjunction k (TopCat.of U')).unit.app _).app
        (op ((Opens.map (TopCat.ofHom G)).obj V))
          ((functionCochain k hp').app (op ((Opens.map (TopCat.ofHom G)).obj V))
            ((oddFunctionPresheafMap k hp hp' G m hm hm').app (op V) s)) := by
  let g := TopCat.ofHom G
  let l : (Over.map g).obj (coverOver hp') ⟶ coverOver hp := coverHomOver hm
  let a := (cochainSheaf k (TopCat.of U)).map l.op
  let e := (imageAdjunction k g).homEquiv _ _ ((cochainSheafPullback k g).app (op (coverOver hp')))
  have h := (Category.assoc (toOddCochains k hp) _ _).trans ((congrArg (toOddCochains k hp ≫ ·)
    ((oddCochainsMap_ι k g l (coverHomOver_comm hm hm')).trans (Category.assoc _ _ _))).trans
      (Category.assoc _ _ (a ≫ e)).symm)
  refine (ConcreteCategory.congr_hom (congrArg (fun b => (b.f 0).hom.app (op V)) h) _).trans ?_
  refine (congrArg (fun t => (e.f 0).hom.app (op V) ((a.f 0).hom.app (op V) t))
    (toOddCochains_localSection hp V s)).trans ?_
  refine (congrArg ((e.f 0).hom.app (op V)) (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((sheafifyAdjunction k _).unit.naturality (((cochainPresheaf k _).map l.op).f 0)) (op V))
      ((functionCochain k hp).app (op V) s)).symm).trans ?_
  refine (homEquiv_cochainSheafPullback_apply g (coverOver hp') 0 V _).trans ?_
  exact congrArg (((sheafifyAdjunction k (TopCat.of U')).unit.app _).app _)
    (functionCochain_pullback hm hm' V s)

/-- **The map to odd cochains is natural** for pull back. -/
theorem toOddCochains_comp_oddCochainsMap (hm : ∀ y, p (m y) = G (p' y))
    (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) :
    toOddCochains k hp ≫
        oddCochainsMap k (TopCat.ofHom G) (coverHomOver hm) (coverHomOver_comm hm hm') =
      localSystemMap k hp hp' G m hm hm' ≫
        (directImageFunctor k (TopCat.ofHom G)).map (toOddCochains k hp') := by
  let ι := (directImageFunctor k (TopCat.ofHom G)).map
    (oddCochainSheafι k (coverOver hp') (coverSwap hp'))
  have hι : Mono ι := inferInstance
  refine (cancel_mono ι).1 (localSystem_hom_ext fun V s =>
    (oddCochainsMap_toOddCochains_localSection hm hm' V s).trans ?_)
  refine (toOddCochains_localSection hp' _ _).symm.trans (congrArg
    (((toOddCochains k hp' ≫ oddCochainSheafι k _ _).f 0).hom.app _) ?_)
  exact (localSystemMap_localSection hp hp' G m hm hm' V s).symm

end FurtherTheory.LagrangianFloer

end
