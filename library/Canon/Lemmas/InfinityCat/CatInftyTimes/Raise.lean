import Canon.Lemmas.InfinityCat.CatInftyTimes.AlgebraDiagram
import Canon.Lemmas.InfinityCat.CatInftyTimes.Operations
import Canon.Lemmas.InfinityCat.CatInftyTimes.Universe
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.MeetAlgebra
import Canon.Lemmas.InfinityCat.UliftSymmetricMonoidal

/-!
# The Cartesian operad in the next universe

Families of infinity-categories of one universe are families of the next, with the same index sets
and the same coCartesian edges: these are the ones whose operations are equivalences.

## Main results

* `InfinityCat.CatInftyTimes.raise_comp_proj`
* `InfinityCat.CatInftyTimes.isCoCartesianEdge_raise`
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory Opposite CoherentNerve

namespace InfinityCat

namespace CatFamily

variable {X Y : CatFamily.{u}} (f : X ⟶ Y) (j : Fin Y.card)

/-- A morphism of families in a larger universe. -/
theorem ulift_functor_map : ulift.{v}.functor.map f = uliftEquiv.{v} X Y _ f := by
  refine (MeetAlgebra.homEquiv'_symm_catFamily _).trans ?_
  refine congrArg (uliftEquiv.{v} X Y _) ?_
  exact ((homEquiv' X Y).symm_apply_eq.1
    (MeetAlgebra.homEquiv'_symm_catFamily (X := X) (Y := Y) f)).symm

/-- The operations of a morphism of families in a larger universe. -/
theorem operation_ulift_app {c : SimplexCategoryᵒᵖ}
    (x : ((uliftObj.{v} X).inputs (index (uliftEquiv.{v} X Y _ f)) j).obj c) :
    (operation (Y := uliftObj.{v} Y) (uliftEquiv.{v} X Y _ f) j).app c x =
      ⟨(operation f j).app c fun i => ULift.down (x i)⟩ := by
  refine (operation_app (Y := uliftObj.{v} Y) _ j (c.unop.const ⦋0⦌ 0).op x).trans ?_
  exact congrArg ULift.up (operation_app f j (c.unop.const ⦋0⦌ 0).op _).symm

/-- An operation that is an isomorphism is one in a larger universe. -/
theorem isIso_operation_ulift (h : IsIso (operation f j)) :
    IsIso (operation (ulift.{v}.functor.map f) j) := by
  refine (congrArg (fun g : uliftObj.{v} X ⟶ uliftObj.{v} Y => IsIso (operation g j))
    (ulift_functor_map.{v} f)).mpr ?_
  have (c : SimplexCategoryᵒᵖ) :
      IsIso ((operation (Y := uliftObj.{v} Y) (uliftEquiv.{v} X Y _ f) j).app c) := by
    have hb := (isIso_iff_bijective ((operation f j).app c)).1 inferInstance
    refine (isIso_iff_bijective _).2 ⟨fun x y hxy => funext fun i => ?_, fun z => ?_⟩
    · rw [operation_ulift_app, operation_ulift_app] at hxy
      exact congrArg ULift.up (congrFun (hb.1 (congrArg ULift.down hxy)) i)
    · obtain ⟨y, hy⟩ := hb.2 z.down
      exact ⟨fun i => ⟨y i⟩, (operation_ulift_app f j _).trans (congrArg ULift.up hy)⟩
  exact NatIso.isIso_of_isIso_app _

end CatFamily

namespace CatInftyTimes

/-- A family of infinity-categories has the same index set in the next universe. -/
theorem raise_comp_proj :
    raise.{u} ≫ proj = SSet.uliftFunctor.{u + 2}.map proj ≫ NFin.ofULift := by
  have h {X Y : CatFamily.{u}} (f : X ⟶ Y) :
      CatFamily.index (CatFamily.ulift.{u + 1}.functor.map f) = CatFamily.index f :=
    congrArg (fun g => g.1) (CatFamily.ulift_functor_map f)
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun S => ?_)
  refine (CatFamily.ulift.{u + 1, u}.toNerveApp_onSimplex CatFamily.isConstantOnEdges_indexFunctor
    (fun X Y e => (h _).trans ((CatFamily.isConstantOnEdges_indexFunctor e).trans (h _).symm))
      S.down).trans ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun i j f => heq_of_eq (h _)

/-- The edge of a morphism of families whose operations are isomorphisms is coCartesian. -/
theorem isCoCartesianEdge_of_isIso {X Y : CatFamily.{u}} (f : X ⟶ Y)
    (h : ∀ j, IsIso (CatFamily.operation f j)) : IsCoCartesianEdge CatInftyTimes.proj
      ((ofNerve CatFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
  isCoCartesianEdge_ofNerve_app_mk₁ CatFamily.indexFunctor
    CatFamily.isConstantOnEdges_indexFunctor CatInftyTimes.proj (fun _ _ => rfl) f
    (CatFamily.isStrictlyCoCartesian_of_isIso f h)

/-- The operations of the products of the members over a map of pointed sets. -/
theorem isIso_operation_collect (X : CatFamily.{u}) {n : ℕ} (α : Fin X.card → Option (Fin n))
    (j : Fin n) : IsIso (CatFamily.operation (X.collect α) j) :=
  (congrArg (fun t => IsIso t) (CatFamily.operation_homMk (Y := X.collected α) α _ j)).mpr
    (IsIso.id _)

/-- In the next universe these products are a coCartesian edge too. -/
theorem isCoCartesianEdge_raise_collect (X : CatFamily.{u}) {n : ℕ}
    (α : Fin X.card → Option (Fin n)) : IsCoCartesianEdge proj (raise.app (op ⦋1⦌)
      ⟨(ofNerve CatFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ (X.collect α))⟩) := by
  refine (congrArg (IsCoCartesianEdge proj)
    (CatFamily.ulift.{u + 1}.onSimplex_mk₁ (X.collect α))).mpr ?_
  exact isCoCartesianEdge_of_isIso _ fun j => CatFamily.isIso_operation_ulift _ _
    (isIso_operation_collect X α j)

/-- Passing to the next universe keeps coCartesian edges. -/
theorem isCoCartesianEdge_raise {e : CatInftyTimes.{u} _⦋1⦌} (he : IsCoCartesianEdge proj e) :
    IsCoCartesianEdge proj (raise.app (op ⦋1⦌) ⟨e⟩) := by
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : CatFamily.{u}) (f : X ⟶ Y),
      e = (ofNerve CatFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, eq_ofOrderFunctor_mk₁ e⟩
  have : Quasicategory CatInftyTimes.{u} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{u}))
  have : Quasicategory CatInftyTimes.{u + 1} :=
    inferInstanceAs (Quasicategory (SimplicialNerve CatFamily.{u + 1}))
  have hw : IsCoCartesianEdge proj ((ofNerve CatFamily.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (X.collect f.1))) :=
    isCoCartesianEdge_of_isIso _ (isIso_operation_collect X f.1)
  have hp : InnerFibration (SSet.uliftFunctor.{u + 2}.map proj.{u} ≫ NFin.uliftIso.{u + 2}.hom) :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 2}) _
  have hr : InnerFibration proj.{u + 1} :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 2}) _
  have h₁ {Z : CatFamily.{u}} (g : X ⟶ Z) :
      CatInftyTimes.{u}.δ 1 ((ofNerve CatFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
        (ofNerve CatFamily.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ X) :=
    (δ_naturality_apply (ofNerve CatFamily.{u}) 1 (ComposableArrows.mk₁ g)).symm.trans
      (congrArg ((ofNerve CatFamily.{u}).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have h₂ : proj.app (op ⦋1⦌) ((ofNerve CatFamily.{u}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (X.collect f.1))) =
      proj.app (op ⦋1⦌) ((ofNerve CatFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) :=
    (toNerveApp_ofNerve_mk₁ CatFamily.isConstantOnEdges_indexFunctor (X.collect f.1)).trans
      (toNerveApp_ofNerve_mk₁ CatFamily.isConstantOnEdges_indexFunctor f).symm
  exact IsCoCartesianEdge.app_of_same_source hp hr raise
    ((isCoCartesianEdge_ulift_comp_iff proj NFin.uliftIso.{u + 2} _).2 he)
    ((isCoCartesianEdge_ulift_comp_iff proj NFin.uliftIso.{u + 2} _).2 hw)
    (congrArg ULift.up ((h₁ f).trans (h₁ (X.collect f.1)).symm))
    (congrArg (fun t => NFin.uliftIso.{u + 2}.hom.app _ ⟨t⟩) h₂)
    (isCoCartesianEdge_raise_collect X f.1)

end CatInftyTimes

end InfinityCat
