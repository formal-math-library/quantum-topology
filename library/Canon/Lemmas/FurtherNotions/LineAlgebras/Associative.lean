/-
Algebras over the little intervals as algebras over the associative ∞-operad.
-/
import Canon.Lemmas.FurtherTheory.CubeNerve.LittleIntervals
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.NFinIsofibration
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.InfinityCat.SegalOfLocalization

/-!
# Algebras over the little intervals as associative algebras

The ∞-operad of little intervals is equivalent to the nerve of the category of finite sets with
ordered fibres, so its algebras extend to algebras over that nerve.

## Main definitions and results

* `FurtherNotions.LineAlgebras.toAssNerve`: the equivalence, with `isEquivalence_toAssNerve`.
* `FurtherNotions.LineAlgebras.exists_associative_extension`: the extension of an algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open FurtherTheory

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- An edge of the nerve of pointed finite sets is inert when its morphism is. -/
theorem isInert_homEquiv_iff {x y : NFin.{u} _⦋0⦌} (e : Edge x y) :
    FinPtd.IsInert (nerve.homEquiv (C := FinPtd.{u}) e) ↔ NFin.IsInertEdge e.edge :=
  (congrArg NFin.IsInertEdge ((nerve.mk₁_homEquiv_apply (C := FinPtd.{u}) e).trans
    (ComposableArrows.mk₁_hom _))).to_iff

/-- A map over the target of an equivalence over pointed finite sets is a map of ∞-operads when its
restriction along the equivalence is one. -/
theorem isOperadMap_of_isEquivalence_comp {X Y V : SSet.{u}} {p : X ⟶ NFin.{u}}
    {p' : Y ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} (hq : IsCoCartesianFibration q) {φ : X ⟶ Y}
    (hφ : IsEquivalence φ) (hp : φ ≫ p' = p) {T : Y ⟶ V} (hT : T ≫ q = p')
    (h : IsOperadMap p q (φ ≫ T)) : IsOperadMap p' q T := by
  have hN : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨hX, hY, G, h₁, h₂⟩ := id hφ
  have hG : IsEquivalence G := ⟨hY, hX, φ, h₂.symm, h₁.symm⟩
  -- the inverse commutes with the maps to pointed finite sets up to isomorphism
  obtain ⟨K, K₀, K₁, hK⟩ := h₂.symm.comp_right p'
  replace K₀ : ι₀ ≫ K = p' := K₀.trans (Category.id_comp _)
  replace K₁ : ι₁ ≫ K = G ≫ p := K₁.trans ((Category.assoc _ _ _).trans (congrArg (G ≫ ·) hp))
  have hi : ∀ x, IsIso (nerve.homEquiv (C := FinPtd.{u}) (componentEdge K K₀ K₁ x)) := fun x =>
    (isInvertibleEdge_iff_isIso_homEquiv _).1 (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' _) (component_eq_app_σ K x) (hK x))
  have hco : ∀ e, IsInertEdgeOver p' e → IsInertEdgeOver p (G.app _ e) := fun e he => by
    refine ⟨?_, hG.isCoCartesianEdge_app (D := FinPtd.{u})
      (fun x => @asIso _ _ _ _ (nerve.homEquiv (componentEdge K K₀ K₁ x)) (hi x))
      (fun e => homEquiv_map_comp_componentEdge (D := FinPtd.{u}) K K₀ K₁ e) he.2⟩
    have h := homEquiv_map_comp_componentEdge (D := FinPtd.{u}) K K₀ K₁ (Edge.mk' e)
    refine (isInert_homEquiv_iff ((Edge.mk' e).map (G ≫ p))).1
      (FinPtd.IsInert.of_comp (@FinPtd.IsInert.of_isIso _ _ _ (hi _)) (h ▸ ?_))
    exact ((isInert_homEquiv_iff ((Edge.mk' e).map p')).2 he.1).comp
      (@FinPtd.IsInert.of_isIso _ _ _ (hi _))
  refine ⟨hT, fun e he => ⟨?_, ?_⟩⟩
  · exact (congrArg NFin.IsInertEdge (ConcreteCategory.congr_hom (NatTrans.congr_app hT _) e)).mpr
      he.1
  · obtain ⟨H, H₀, H₁, hH⟩ := h₂.comp_right T
    rw [Category.id_comp] at H₁
    rw [← H₁]
    refine isCoCartesianEdge_app_end hq.1 H e ?_
      (isCoCartesianEdge_component_of_isInvertibleTransformation hq hH)
    rw [H₀, Category.assoc]
    exact (h.2 _ (hco e he)).2

/-- The map from the ∞-operad of little intervals to the associative one. -/
def toAssNerve : LittleCubesOperad.lift.{u} 1 ⟶ assNerve.{u} :=
  SSet.uliftFunctor.{u, 0}.map LittleIntervals.toAssoc

theorem isEquivalence_toAssNerve : IsEquivalence toAssNerve.{u} :=
  CatTransfer.isEquivalence_uliftMap LittleIntervals.isEquivalence_toAssoc

/-- It lies over pointed finite sets. -/
theorem toAssNerve_comp_forgetMap :
    toAssNerve.{u} ≫ AssociativeCut.forgetMap = LittleCubesOperad.liftProj 1 := by
  ext d ⟨S⟩
  exact congrArg (fun y => (y ⋙ LittleCubesOperad.liftFinPtd : ComposableArrows FinPtd.{u} _))
    (ConcreteCategory.congr_hom (NatTrans.congr_app LittleIntervals.toAssoc_comp d) S)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {A : LittleCubesOperad.lift.{u} 1 ⟶ V}

/-- **An algebra over the little intervals extends to an associative algebra.** -/
theorem exists_associative_extension (hq : IsCoCartesianFibration q)
    (hA : IsOperadMap (LittleCubesOperad.liftProj 1) q A) :
    ∃ T : assNerve.{u} ⟶ V, IsOperadMap AssociativeCut.forgetMap q T ∧
      AreNaturallyEquivalentOver q (toAssNerve ≫ T) A := by
  have hφ := isEquivalence_toAssNerve.{u}
  have := hφ.1
  have := hφ.2.1
  have hloc := isLocalizationAt_comp_of_isEquivalence
    (isLocalizationAt_id_of_invertible (S := fun _ => False) fun _ h => h.elim) hφ
  rw [Category.id_comp] at hloc
  obtain ⟨T, hT, h⟩ := exists_extension_over_of_isLocalizationAt (I := FinPtd.{u}) hq hloc
    (L' := A) (fun _ h => h.elim) (toAssNerve_comp_forgetMap.trans hA.1.symm)
  have hφT : (toAssNerve ≫ T) ≫ q = LittleCubesOperad.liftProj 1 :=
    (Category.assoc _ _ _).trans ((congrArg (toAssNerve ≫ ·) hT).trans toAssNerve_comp_forgetMap)
  have hφT' : IsOperadMap (LittleCubesOperad.liftProj 1) q (toAssNerve ≫ T) := by
    refine ⟨hφT, fun e he => ⟨?_, (h.isCoCartesianEdge_app_iff hq e).2 (hA.2 e he).2⟩⟩
    have hi := he.1
    rw [← hφT] at hi
    exact hi
  exact ⟨T, isOperadMap_of_isEquivalence_comp hq hφ toAssNerve_comp_forgetMap hT hφT', h⟩

end FurtherNotions.LineAlgebras

end
