import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.Links3.Proofs.HigherCategory.StrictLooping
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalLoops
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalGamma.Level

/-!
# Loops of symmetric monoidal higher categories at the unit

The loops of a diagram on `Γ × (Δ^op)^(k + n)` at a point at `⟨0⟩` are formed from strict fibres of
an injectively fibrant replacement, the looping of a `Γ`-object from homotopy fibres. For a diagram
of Kan complexes both map to the looping of the replacement by levelwise weak homotopy
equivalences, naturally in the diagram.

## Main definitions and results

* `Published3.Links.gammaObject`: the `Γ`-object of a diagram.
* `Published3.Links.symmetricMonoidalLoops_loopGamma`: the two loopings are weakly equivalent.
* `Published3.Links.symmetricMonoidalLoopsMap_loopGammaMap`: the induced maps correspond.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Canon.GammaSpace (strictLoops strictLoopsMap replacedPoint symmetricMonoidalLoops
  symmetricMonoidalLoopsMap)

namespace Published3.Links

open StrictLooping

variable {k n : ℕ}

/-- The `Γ`-object of a diagram on `Γ × (Δ^op)^(k + n)`, with its directions renamed. -/
def gammaObject (k n : ℕ) :
    Canon.GammaSpace.{u} (k + n) ⥤ SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + k) :=
  Functor.curry ⋙ (Functor.whiskeringLeft _ _ _).obj toCanonGamma ⋙
    (Functor.whiskeringRight _ _ _).obj (castIndex (Nat.add_comm k n))

/-- A point at `⟨0⟩` of a diagram. -/
abbrev GammaPoint (A : Canon.GammaSpace.{u} (k + n)) : Type u :=
  (A.obj (Canon.SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)) _⦋0⦌

/-- A point at `⟨0⟩` of a diagram, as an object of its `Γ`-object at `⟨0⟩`. -/
abbrev pointObj {A : Canon.GammaSpace.{u} (k + n)} (e : GammaPoint A) :
    (((gammaObject k n).obj A).obj (0 : ℕ)).Obj := e

/-- The unit objects are the base objects of the looping. -/
theorem levelUnit_eq_gammaBase {A : Canon.GammaSpace.{u} (k + n)} (e : GammaPoint A)
    (m : SegalGamma) :
    A.levelUnit e ⟨m⟩ = gammaBase ((gammaObject k n).obj A) (pointObj e) m :=
  congrArg (fun f => ((A.levels.map f).app (op (zeroIndex (k + n)))).app (op ⦋0⦌) e)
    (Canon.SegalGamma.Hom.ext (funext fun i => i.elim0) :
      ⟨Fin.elim0⟩ = toCanonGamma.map (SegalGamma.unitHom m))

section Comparison

variable {A B : Canon.GammaSpace.{u} (k + n)}

/-- The strict loops of a diagram mapped to the looping of its `Γ`-object. -/
noncomputable def strictLoopsTo (e : GammaPoint A) :
    ofGammaSpace (strictLoops (k := k) (n := n) A e) ⟶
      loopGamma k ((gammaObject k n).obj A) (pointObj e) where
  app m := ((Functor.currying.unitIso).app _).inv.app (toCanonGamma.obj m) ≫
    loopsTo (X := A.levels.obj ⟨m⟩) (A.levelUnit e ⟨m⟩) (levelUnit_eq_gammaBase e m)
  naturality m m' f := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (((Functor.currying.unitIso).app _).inv.naturality
      (toCanonGamma.map f))).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact congrArg (_ ≫ ·) (loopsTo_naturality (A.levels.map (toCanonGamma.map f))
      (Canon.GammaSpace.levelUnit_map e (toCanonGamma.map f)) _ _ _)

/-- For an injectively fibrant diagram the strict loops are weakly homotopy equivalent to the
looping at every level. -/
theorem isWeakEquivalence_strictLoopsTo (hA : Canon.IsInjectivelyFibrant A) (e : GammaPoint A)
    (m : SegalGamma) (j : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((strictLoopsTo e).app m).app j) :=
  (isWeakEquivalence_of_isIso
    (((((Functor.currying.unitIso).app _).app (toCanonGamma.obj m)).app j).inv)).comp
      (isWeakEquivalence_loopsTo (hA.gammaLevel ⟨m⟩) _ (levelUnit_eq_gammaBase e m) j)

/-- The comparison of the strict loops with the looping is natural. -/
theorem strictLoopsTo_naturality (F : A ⟶ B) {e : GammaPoint A} {e' : GammaPoint B}
    (he : (F.app (Canon.SegalGamma.mk 0, op fun _ ↦ ⦋0⦌)).app (op ⦋0⦌) e = e') :
    Functor.whiskerLeft toCanonGamma (Functor.curry.map (strictLoopsMap F he)) ≫
        strictLoopsTo e' =
      strictLoopsTo e ≫ loopGammaMap k ((gammaObject k n).map F) he := by
  refine NatTrans.ext (funext fun m => ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (NatTrans.congr_app
    ((Functor.currying.unitIso).inv.naturality _) (toCanonGamma.obj m))).trans ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (loopsTo_naturality ((Functor.curry.map F).app (toCanonGamma.obj m))
    ((Canon.GammaSpace.map_levelUnit F e _).trans (congrArg (B.levelUnit · _) he)) _ _ _)

/-- The loops of a diagram at the unit mapped to the looping of the `Γ`-object of the replacement of
the diagram. -/
noncomputable def symmetricMonoidalLoopsTo (e : GammaPoint A) :
    ofGammaSpace (symmetricMonoidalLoops (k := k) (n := n) A e) ⟶
      loopGamma k ((gammaObject k n).obj (Canon.InjectiveReplacement.obj A))
        (pointObj (replacedPoint e)) :=
  strictLoopsTo (replacedPoint e)

/-- The looping of the `Γ`-object of a diagram mapped to the looping of the `Γ`-object of its
replacement. -/
noncomputable def loopGammaUnit (e : GammaPoint A) :
    loopGamma k ((gammaObject k n).obj A) (pointObj e) ⟶
      loopGamma k ((gammaObject k n).obj (Canon.InjectiveReplacement.obj A))
        (pointObj (replacedPoint e)) :=
  loopGammaMap k ((gammaObject k n).map (Canon.InjectiveReplacement.unit A)) rfl

/-- The loops at the unit of a diagram of Kan complexes and the looping of its `Γ`-object are weakly
homotopy equivalent at every level: both map by weak homotopy equivalences to the looping of the
`Γ`-object of the replacement. -/
theorem symmetricMonoidalLoops_loopGamma (hA : ∀ p, SSet.KanComplex (A.obj p)) (e : GammaPoint A)
    (m : SegalGamma) (j : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((symmetricMonoidalLoopsTo e).app m).app j) ∧
      IsWeakEquivalence (((loopGammaUnit e).app m).app j) :=
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant hA
  ⟨isWeakEquivalence_strictLoopsTo hR _ m j,
    isWeakEquivalence_iteratedLoopingMap_app k
      (((gammaObject k n).map (Canon.InjectiveReplacement.unit A)).app m)
      (objMap_app_gammaBase_of_eq _ rfl m) (fun _ => hA _)
      (fun _ => Canon.IsInjectivelyFibrant.kanComplex_obj hR _)
      (fun _ => (isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit A _)) j⟩

/-- The maps of loops and of loopings induced by a map of diagrams correspond: both are carried to
the map of loopings induced by the map of replacements. -/
theorem symmetricMonoidalLoopsMap_loopGammaMap (F : A ⟶ B) (e : GammaPoint A) :
    Functor.whiskerLeft toCanonGamma (Functor.curry.map (symmetricMonoidalLoopsMap F e)) ≫
        symmetricMonoidalLoopsTo _ =
      symmetricMonoidalLoopsTo e ≫
        loopGammaMap k ((gammaObject k n).map (Canon.InjectiveReplacement.map F))
          (Canon.GammaSpace.map_replacedPoint F e) ∧
    loopGammaMap k ((gammaObject k n).map F) rfl ≫ loopGammaUnit _ =
      loopGammaUnit e ≫ loopGammaMap k ((gammaObject k n).map (Canon.InjectiveReplacement.map F))
        (Canon.GammaSpace.map_replacedPoint F e) := by
  have w : (gammaObject k n).map F ≫ (gammaObject k n).map (Canon.InjectiveReplacement.unit B) =
      (gammaObject k n).map (Canon.InjectiveReplacement.unit A) ≫
        (gammaObject k n).map (Canon.InjectiveReplacement.map F) := by
    rw [← Functor.map_comp, ← Functor.map_comp, Canon.InjectiveReplacement.unit_map]
  refine ⟨strictLoopsTo_naturality _ _, NatTrans.ext (funext fun m => ?_)⟩
  have h := objMap_app_gammaBase_of_eq ((gammaObject k n).map F ≫
    (gammaObject k n).map (Canon.InjectiveReplacement.unit B)) (e := pointObj e) rfl m
  refine (iteratedLoopingMap_comp k (((gammaObject k n).map F).app m) _ _ _ h).symm.trans ?_
  exact (iteratedLoopingMap_congr k (NatTrans.congr_app w m) _ (w ▸ h)).trans
    (iteratedLoopingMap_comp k _ _ _ _ _)

end Comparison

end Published3.Links
