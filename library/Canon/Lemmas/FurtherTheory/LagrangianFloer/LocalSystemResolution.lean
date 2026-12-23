/-
Odd cochains resolve the local system of a double cover.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemCochains
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddResolution

/-!
# Odd cochains resolve the local system of a double cover

## Main results

* `FurtherTheory.LagrangianFloer.quasiIso_toOddCochains`: on a locally contractible space the map
  from the local system of a double cover to the sheaves of odd cochains is a quasi-isomorphism.
-/

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology FarTopology.SkeinFloer

variable {k : Type} [Field k] {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p)

/-- A double cover with the exchange of its sheets. -/
theorem isCover_coverOver : IsCover (coverOver hp) (coverSwap hp) :=
  ⟨hp, hp.otherPoint_ne⟩

/-- The cochain of the image of an odd function. -/
theorem functionsToOddCochains_app (V : Opens (TopCat.of U))
    (z : ((CochainComplex.singleFunctor _ 0).obj (oddFunctionPresheaf k hp)).X 0 |>.obj (op V)) :
    ((oddCochainPresheafι k (coverOver hp) (coverSwap hp)).f 0).app (op V)
        (((functionsToOddCochains k hp).f 0).app (op V) z) =
      pointCochain k (spaceOver (coverOver hp) V) ((HomologicalComplex.singleObjXSelf
        (ComplexShape.up ℤ) 0 (oddFunctionPresheaf k hp)).hom.app (op V) z).1 := by
  have h : functionsToOddCochains k hp ≫ oddCochainPresheafι k _ _ = functionsToCochains k hp :=
    kernel.lift_ι _ _ _
  have h0 := (congrArg (fun f => f.f 0) h).trans (HomologicalComplex.mkHomFromSingle_f _ _)
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.app (op V)) h0) z

/-- **Odd cochains resolve the local system** of a double cover of a locally contractible space. -/
theorem quasiIso_toOddCochains [T2Space U] (hU : ∀ (x : U) (V : Opens U), x ∈ V →
    ∃ W : Opens U, W ≤ V ∧ x ∈ W ∧ ContractibleSpace W) : QuasiIso (toOddCochains k hp) := by
  have : T2Space (TopCat.of U) := ‹T2Space U›
  let E := fun V : Opens (TopCat.of U) => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (oddFunctionPresheaf k hp)).app (op V)
  let q := spaceOver (coverOver hp)
  have hq := quasiIso_sheafify_of_cocycles (isCover_coverOver hp) (functionsToOddCochains k hp) hU
    (fun V z z' hz => ?_) fun V w hσ hc => ?_
  · let e := (HomologicalComplex.singleMapHomologicalComplex (sheafify k (TopCat.of U))
      (ComplexShape.up ℤ) 0).symm.app (oddFunctionPresheaf k hp)
    have he : QuasiIso e.hom := inferInstance
    exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ he
      (@quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ hq inferInstance)
  · refine (ConcreteCategory.isIso_iff_bijective (E V).hom).1 inferInstance |>.1 (Subtype.ext
      (funext fun e => ?_))
    have h := (functionsToOddCochains_app hp V z).symm.trans
      ((congrArg _ hz).trans (functionsToOddCochains_app hp V z'))
    have h := congrFun (congrArg (cochainFunctorXEquiv k (q V) 0) h)
      (SingularSimplex.vertexAt (X := q V) e)
    have he := toMap_vertexAt (X := q V) e (stdSimplex.vertex 0)
    refine (congrArg _ he.symm).trans (Eq.trans ?_ (congrArg _ he))
    exact (cochainFunctorXEquiv_pointCochain _ _).symm.trans
      (h.trans (cochainFunctorXEquiv_pointCochain _ _))
  · refine ⟨(E V).inv ⟨_, hc, fun y h h' => hσ ⟨y, h⟩⟩, (oddCochainPresheafι_app 0 V).1
      ((functionsToOddCochains_app hp V _).trans ?_)⟩
    refine (congrArg (pointCochain k (q V)) (congrArg Subtype.val ((E V).inv_hom_id_apply _))).trans
      ((cochainFunctorXEquiv k (q V) 0).injective (funext fun ρ => ?_))
    obtain ⟨e, rfl⟩ := SingularSimplex.exists_vertexAt ρ
    refine (cochainFunctorXEquiv_pointCochain _ _).trans ?_
    exact congrArg (fun e => cochainOf (n := 0) V w (SingularSimplex.vertexAt (X := q V) e))
      (toMap_vertexAt (X := q V) e (stdSimplex.vertex 0))

end FurtherTheory.LagrangianFloer

end
