import Canon.Lemmas.InfinityCat.CatElements.RestrictedTransports
import Canon.Lemmas.InfinityCat.ModuleCategory.MapOfEnds
import Canon.Lemmas.FurtherNotions.AssociatedMap.Actions

/-!
# Strict actions and the map between the ends

A natural action of the values of a functor from a category to infinity-categories on a coCartesian
fibration gives an equivalence from the elements of the functor.  For actions on the source and the
target of a map `r`, one on its cylinder restricts to that on the source.  So `r`, after the
equivalence of the source, is the map between the ends of every diagram that is equivalent to the
functor, and the equivalence depends on the first end only.

## Main definitions and results

* `FurtherNotions.AssociatedMap.StrictAction.toFibration`: the equivalence.
* `FurtherNotions.AssociatedMap.cylinderAction`: the action on the cylinder of a map.
* `FurtherNotions.AssociatedMap.isMapOfEnds_of_strictAction`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.LeftStraighten FurtherTheory

noncomputable section

namespace FurtherNotions.AssociatedMap

variable {I : Type u} [Category.{0} I]

section Action

variable {G : I ⥤ CatObj.{u}} {X : SSet.{u}} {q : X ⟶ (nerve I : SSet.{u})} (τ : StrictAction G q)

/-- The transports of an action. -/
def StrictAction.transports : DiagramTransports (strictDiagram G) q :=
  strictTransports τ.act τ.act_proj τ.act_natural

/-- The map to the fibration of an action. -/
def StrictAction.toFibration [InnerFibration q] : catElements (strictDiagram G) ⟶ X :=
  τ.transports.toFibration

/-- **The elements of the functor are the fibration** of an action. -/
theorem StrictAction.isClassifyingEquivalence_toFibration [InnerFibration q]
    (hq : IsCoCartesianFibration q) :
    IsClassifyingEquivalence (strictDiagram G) q τ.toFibration := by
  refine τ.transports.isClassifyingEquivalence_toFibration hq
    (fun b c x J hx => τ.isCoCartesianEdge_act _ x _ hx) fun k => ?_
  obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective k
  obtain ⟨J, hJ, hJι⟩ := τ.exists_isEquivalence i
  refine (congrArg IsEquivalence ?_).mp hJ
  exact (cancel_mono (fibre q (nerveEquiv.symm i : (nerve I : SSet.{u}) _⦋0⦌)).ι).1
    (hJι.trans ((vertexMap_strictTransports τ.act τ.act_proj τ.act_natural i).symm.trans
      (Subcomplex.lift_ι _ _).symm))

end Action

section Cylinder

variable {G : I × Fin 2 ⥤ CatObj.{u}} {X Y : SSet.{u}} {q : Y ⟶ (nerve I : SSet.{u})} {r : X ⟶ Y}
  {τ₀ : StrictAction (level G 0) (r ≫ q)} {τ₁ : StrictAction (level G 1) q}
  (hτ : ∀ i : I, (show (G.obj (i, 0)).carrier ⟶ (G.obj (i, 1)).carrier from
    G.map (raise i)) ▷ nerve (Under i) ≫ τ₁.act i = τ₀.act i ≫ r)
  (hq : IsCoCartesianFibration q) (hs : IsCoCartesianFibration (r ≫ q))
  (hr : ∀ e, IsCoCartesianEdge (r ≫ q) e → IsCoCartesianEdge q (r.app _ e))

/-- The action on the cylinder of a map. -/
def cylinderAction : StrictAction G (mapCylinder.projPairs q r) where
  act := cylinderAct τ₀ τ₁
  act_proj := cylinderAct_proj τ₀ τ₁
  act_natural := cylinderAct_natural hτ
  isCoCartesianEdge_act := isCoCartesianEdge_cylinderAct hq hs hr
  exists_isEquivalence := exists_isEquivalence_cylinderAct

/-- **The action on the cylinder restricts** to that on the source. -/
theorem areNaturallyEquivalentOver_toFibration_cylinderAction [InnerFibration (r ≫ q)]
    [InnerFibration (mapCylinder.projPairs q r)] :
    AreNaturallyEquivalentOver (mapCylinder.projPairs q r) (τ₀.toFibration ≫ ι₀ ≫ fromSource q r)
      ((elementsPull CatObj.forget (nerveMap (CategoryTheory.Prod.sectL I (0 : Fin 2)))
        (strictDiagram G) :
          catElements (strictDiagram (level G 0)) ⟶ catElements (strictDiagram G)) ≫
        (cylinderAction hτ hq hs hr).toFibration) := by
  refine DiagramTransports.areNaturallyEquivalentOver_toFibration (p := strictDiagram G)
    (r := nerveMap (CategoryTheory.Prod.sectL I (0 : Fin 2))) (f := ι₀ ≫ fromSource q r)
    (cylinderAction hτ hq hs hr).transports τ₀.transports rfl fun {e d} b c x J => ?_
  exact congrArg (fun w : (Δ[1] : SSet.{u}).obj d => (fromSource q r).app d ((τ₀.act _).app d
    (x, strictDiagram.underChain (b : ComposableArrows I e.unop.len) c.down (out.maxHom J)
      fun l => out.le_of_mem J (out.maxHom_mem J l)), w)) (SSet.stdSimplex.ext _ _ fun l => rfl)

end Cylinder

/-- The elements of a restricted diagram among those of the diagram. -/
abbrev restrictedElements {K K' : SSet.{u}} (j : K' ⟶ K)
    (D : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}) :
    catElements (SSet.uliftFunctor.{u + 1, u}.map j ≫ D) ⟶ catElements D :=
  elementsPull CatObj.forget j D

variable {J : Type u} [Category.{0} J] {φ : I × Fin 2 ⥤ J} {G : J ⥤ CatObj.{u}} {X Y : SSet.{u}}
  {p : X ⟶ (nerve I : SSet.{u})} {q : Y ⟶ (nerve I : SSet.{u})} {r : X ⟶ Y}
  {τ₀ : StrictAction (level (φ ⋙ G) 0) p} {τ₁ : StrictAction (level (φ ⋙ G) 1) q}
  {D : SSet.uliftFunctor.{u + 1, u}.obj (nerve J : SSet.{u}) ⟶ CatInfty.{u}}
  {b : catElements D ⟶ catElements (strictDiagram G)}
  {b₀ : catElements (SSet.uliftFunctor.{u + 1, u}.map
      (nerveMap (CategoryTheory.Prod.sectL I (0 : Fin 2) ⋙ φ)) ≫ D) ⟶
    catElements (strictDiagram (level (φ ⋙ G) 0))}

/-- **Maps of strict diagrams.**  Let `b` be an equivalence of the elements of a diagram `D` with
those of a functor `G`, and let the values of `G` at the ends of `φ` act on `X` and on `Y`,
compatibly with `r`.  Then the map between the ends of `D` along `φ` is `r`, after the equivalence
of the first end that `b` and the action on `X` give. -/
theorem isMapOfEnds_of_strictAction [InnerFibration p]
    (hτ : ∀ i : I, (show ((φ ⋙ G).obj (i, 0)).carrier ⟶ ((φ ⋙ G).obj (i, 1)).carrier from
      (φ ⋙ G).map (raise i)) ▷ nerve (Under i) ≫ τ₁.act i = τ₀.act i ≫ r)
    (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p) (hrp : r ≫ q = p)
    (hr : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (r.app _ e))
    (hb : IsEquivalenceOver (catElements.proj D) (catElements.proj (strictDiagram G)) b)
    (hb₀ : b₀ ≫ catElements.proj _ = catElements.proj _)
    (hb' : b₀ ≫ restrictedElements (nerveMap (CategoryTheory.Prod.sectL I (0 : Fin 2) ⋙ φ))
      (strictDiagram G) = restrictedElements _ D ≫ b) :
    IsMapOfEnds (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map
        (KanExtension.timesJoin I 1 ≫ nerveMap φ) ≫ D))
      (restrictedElements ι₀ _) q ((b₀ ≫ τ₀.toFibration) ≫ r) := by
  subst hrp
  let j : nerve I ⊗ Δ[1] ⟶ nerve J := KanExtension.timesJoin I 1 ≫ nerveMap φ
  let χ := SSet.uliftFunctor.{u + 1, u}.map j ≫ D
  let χ' := SSet.uliftFunctor.{u + 1, u}.map j ≫ strictDiagram G
  have : Quasicategory (nerve I ⊗ Δ[1] : SSet.{u}) :=
    quasicategory_of_iso (asIso (KanExtension.timesSplit I 1))
  have hZ := isCoCartesianFibration_mapCylinder hq hp hr
  have hZ' := isCoCartesianFibration_projPairs hq hp hr
  have hχ := isCoCartesianFibration_catElementsProj χ
  have hχ' := isCoCartesianFibration_catElementsProj χ'
  have hφG := isCoCartesianFibration_catElementsProj (strictDiagram (φ ⋙ G))
  have := hZ.1
  have := hZ'.1
  have := hφG.1
  have := hχ'.1
  have : Quasicategory (mapCylinder q r) := quasicategory_of_innerFibration (mapCylinder.proj q r)
  have : Quasicategory (catElements χ') := quasicategory_of_innerFibration (catElements.proj χ')
  have : Quasicategory (catElements (strictDiagram (φ ⋙ G))) :=
    quasicategory_of_innerFibration (catElements.proj (strictDiagram (φ ⋙ G)))
  obtain ⟨β, hβ, hβ'⟩ := hb.exists_baseChange (isCoCartesianFibration_catElementsProj D)
    (isCoCartesianFibration_catElementsProj _) (isPullback_elementsPull CatObj.forget j D)
    (isPullback_elementsPull CatObj.forget j (strictDiagram G))
  let ε : catElements χ' ⟶ catElements (strictDiagram (φ ⋙ G)) :=
    restrictedElements (KanExtension.timesJoin I 1) (strictDiagram (φ ⋙ G))
  let F : catElements (strictDiagram (φ ⋙ G)) ⟶ mapCylinder q r :=
    (cylinderAction hτ hq hp hr).toFibration
  have hF : IsClassifyingEquivalence (strictDiagram (φ ⋙ G)) (mapCylinder.projPairs q r) F :=
    (cylinderAction hτ hq hp hr).isClassifyingEquivalence_toFibration hZ'
  have sq : IsPullback ε (catElements.proj χ') (catElements.proj (strictDiagram (φ ⋙ G)))
    (KanExtension.timesJoin I 1) := isPullback_elementsPull CatObj.forget _ _
  have : IsIso ε := sq.isIso_fst_of_isIso
  have he : IsEquivalenceOver (catElements.proj χ') (mapCylinder.proj q r) (ε ≫ F) := by
    refine ((isEquivalence_of_isIso ε).comp hF.2.isEquivalence).isEquivalenceOver hχ' hZ ?_
    rw [← cancel_mono (KanExtension.timesJoin I 1), Category.assoc, Category.assoc]
    exact (congrArg (ε ≫ ·) hF.2.1).trans sq.w
  refine isMapOfEnds_of_cylinder hχ (isPullback_elementsPull CatObj.forget ι₀ χ) hq hp hr
    (hβ'.comp he hχ) ?_
  let a : catElements (SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ χ) ⟶ catElements χ :=
    restrictedElements ι₀ χ
  let e₀ : catElements (strictDiagram (level (φ ⋙ G) 0)) ⟶ catElements (strictDiagram (φ ⋙ G)) :=
    restrictedElements (nerveMap (CategoryTheory.Prod.sectL I (0 : Fin 2))) (strictDiagram (φ ⋙ G))
  have hφ : IsPullback (restrictedElements (nerveMap φ) (strictDiagram G))
    (catElements.proj (strictDiagram (φ ⋙ G))) (catElements.proj (strictDiagram G)) (nerveMap φ) :=
    isPullback_elementsPull CatObj.forget _ _
  have h₁ : a ≫ β ≫ ε = b₀ ≫ e₀ := hφ.hom_ext ((congrArg (a ≫ ·) hβ).trans hb'.symm)
    ((congrArg (fun w => a ≫ w ≫ KanExtension.timesJoin I 1) hβ'.1).trans
      (congrArg (· ≫ nerveMap (CategoryTheory.Prod.sectL I (0 : Fin 2))) hb₀).symm)
  have h₂ : a ≫ β ≫ ε ≫ F = b₀ ≫ e₀ ≫ F := congrArg (· ≫ F) h₁
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left b₀
    (areNaturallyEquivalentOver_toFibration_cylinderAction hτ hq hp hr)
  refine h₃.baseChangeOver (isPullback_projPairs q r) hZ' (i := 𝟙 _) rfl h₂ ?_
  exact (cancel_mono (KanExtension.timesJoin I 1)).1
    ((congrArg (· ≫ mapCylinder.projPairs q r) h₂).trans
      (CatTransfer.comp_eq_of_areNaturallyEquivalentOver h₃))

end FurtherNotions.AssociatedMap

end
