/-
Odd functions as odd cochains.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CochainModel
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemSections
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddCochainSheaf

/-!
# The local system of a double cover and odd cochains

The locally constant functions on a double cover which change their sign under the exchange of the
sheets are odd cocycles of degree zero.

## Main definitions

* `FurtherTheory.LagrangianFloer.toOddCochains`: the map from the local system of a double cover to
  the complex of sheaves of odd cochains.
-/

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology FarTopology.SkeinFloer

variable (k : Type) [Field k]

section Point

/-- A function as a singular cochain of degree zero. -/
def pointCochain (Z : TopCat.{0}) : (Z → k) →ₗ[k] ((cochainFunctor k).obj (op Z)).X 0 :=
  (cochainFunctorXEquiv k Z 0).symm.toLinearMap ∘ₗ
    LinearMap.funLeft k k fun ρ => SingularSimplex.toMap ρ (stdSimplex.vertex 0)

variable {k} {Z Z' : TopCat.{0}}

theorem cochainFunctorXEquiv_pointCochain (s : Z → k) (ρ : (TopCat.toSSet.obj Z) _⦋0⦌) :
    cochainFunctorXEquiv k Z 0 (pointCochain k Z s) ρ =
      s (SingularSimplex.toMap ρ (stdSimplex.vertex 0)) :=
  congrFun ((cochainFunctorXEquiv k Z 0).apply_symm_apply _) ρ

/-- Pull back of functions is pull back of cochains. -/
theorem map_pointCochain (g : Z' ⟶ Z) (s : Z → k) :
    ((cochainFunctor k).map g.op).f 0 (pointCochain k Z s) = pointCochain k Z' (s ∘ g) := by
  refine (cochainFunctorXEquiv k Z' 0).injective (funext fun ρ => ?_)
  refine (congrFun (cochainFunctorXEquiv_map k g.hom 0 (pointCochain k Z s)) ρ).trans ?_
  exact (cochainFunctorXEquiv_pointCochain s _).trans
    (cochainFunctorXEquiv_pointCochain (Z := Z') (s ∘ g) ρ).symm

/-- Locally constant functions are cocycles. -/
theorem d_pointCochain {s : Z → k} (hs : IsLocallyConstant s) :
    ((cochainFunctor k).obj (op Z)).d 0 1 (pointCochain k Z s) = 0 := by
  refine (cochainFunctorXEquiv k Z 1).injective ((cochainFunctorXEquiv_d k 0 _).trans ?_)
  refine Eq.trans ?_ (map_zero _).symm
  refine mem_singularCocycles_iff.1 (mem_singularCocycles_zero_iff.2 fun x y ⟨γ⟩ => ?_)
  have hγ := (hs.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace 0 1
  refine (cochainFunctorXEquiv_pointCochain s _).trans
    (Eq.trans ?_ (cochainFunctorXEquiv_pointCochain s _).symm)
  simpa [SingularSimplex.vertexAt] using hγ

end Point

section Cover

variable {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p)

/-- Locally constant functions on a double cover as cochains of degree zero. -/
def functionCochain : oddFunctionPresheaf k hp ⟶
    ((cochainPresheaf k (TopCat.of U)).obj (op (coverOver hp))).X 0 where
  app V := ModuleCat.ofHom (pointCochain k (spaceOver (coverOver hp) V.unop) ∘ₗ
    (oddFunctions k hp (V.unop : Opens (TopCat.of U))).subtype)
  naturality V W g := by
    ext s
    exact (map_pointCochain (spaceOverRestrict (coverOver hp) g.unop.le) s.1).symm

/-- The map from the locally constant functions to the complex of cochains. -/
def functionsToCochains : (CochainComplex.singleFunctor _ 0).obj (oddFunctionPresheaf k hp) ⟶
    (cochainPresheaf k (TopCat.of U)).obj (op (coverOver hp)) :=
  HomologicalComplex.mkHomFromSingle (functionCochain k hp) fun j hj => by
    obtain rfl : j = 1 := hj.symm
    ext V s
    exact d_pointCochain s.2.1

theorem functionsToCochains_comp : functionsToCochains k hp ≫
    (𝟙 _ + (cochainPresheaf k (TopCat.of U)).map (coverSwap hp).op) = 0 := by
  refine HomologicalComplex.from_single_hom_ext ?_
  have h : functionCochain k hp ≫
      (𝟙 _ + ((cochainPresheaf k (TopCat.of U)).map (coverSwap hp).op).f 0) = 0 := by
    ext V s
    let c := pointCochain k (spaceOver (coverOver hp) V)
    let t : spaceOver (coverOver hp) V → k := s.1
    have e : t + t ∘ mapOver (coverSwap hp) V = 0 := funext fun y =>
      (congrArg (t y + ·) (s.2.2 y.1 y.2 _)).trans (add_neg_cancel _)
    refine (congrArg (c t + ·) (map_pointCochain (mapOver (coverSwap hp) V) t)).trans ?_
    exact (map_add c _ _).symm.trans ((congrArg c e).trans (map_zero c))
  refine (congrArg (· ≫ _) (HomologicalComplex.mkHomFromSingle_f _ _)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans comp_zero)

/-- The map from the locally constant odd functions to the odd cochains. -/
def functionsToOddCochains : (CochainComplex.singleFunctor _ 0).obj (oddFunctionPresheaf k hp) ⟶
    oddCochainPresheaf k (coverOver hp) (coverSwap hp) :=
  kernel.lift _ (functionsToCochains k hp) (functionsToCochains_comp k hp)

/-- The map from the local system of a double cover to the sheaves of odd cochains. -/
def toOddCochains : localSystem k hp ⟶ oddCochainSheaf k (coverOver hp) (coverSwap hp) :=
  (HomologicalComplex.singleMapHomologicalComplex (sheafify k (TopCat.of U)) _ 0).inv.app _ ≫
    ((sheafify k (TopCat.of U)).mapHomologicalComplex _).map (functionsToOddCochains k hp) ≫
      (sheafifyOddCochainIso k (coverOver hp) (coverSwap hp)).hom

variable {k}

/-- The map to odd cochains, as a map to cochains. -/
theorem toOddCochains_comp_ι : toOddCochains k hp ≫ oddCochainSheafι k _ _ =
    (HomologicalComplex.singleMapHomologicalComplex (sheafify k (TopCat.of U)) _ 0).inv.app _ ≫
      ((sheafify k (TopCat.of U)).mapHomologicalComplex _).map (functionsToCochains k hp) := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ?_))
  refine (congrArg (_ ≫ ·) (sheafifyOddCochainIso_hom_ι k _ _)).trans ?_
  exact (Functor.map_comp _ _ _).symm.trans (congrArg _ (kernel.lift_ι _ _ _))

/-- The cochain of a section of the local system. -/
theorem toOddCochains_localSection (V : Opens (TopCat.of U)) (s : oddFunctions k hp V) :
    ((toOddCochains k hp ≫ oddCochainSheafι k _ _).f 0).hom.app (op V) (localSection k hp V s) =
      ((sheafifyAdjunction k (TopCat.of U)).unit.app _).app (op V)
        ((functionCochain k hp).app (op V) s) := by
  let A := oddFunctionPresheaf k hp
  let S := sheafify k (TopCat.of U)
  have h : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (S.obj A)).inv ≫
      ((HomologicalComplex.singleMapHomologicalComplex S _ 0).inv.app A ≫
        (S.mapHomologicalComplex _).map (functionsToCochains k hp)).f 0 =
      S.map (functionCochain k hp) := by
    have h {X Y Z : (TopCat.of U).Sheaf (ModuleCat.{0} k)} (e : X ≅ Y) (x : Y ⟶ Z) :
      e.inv ≫ e.hom ≫ x = x := by simp
    rw [HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_inv_app_self]
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((h _ _).trans ?_)
    refine (S.map_comp _ _).symm.trans (congrArg S.map ?_)
    exact (congrArg (_ ≫ ·) (HomologicalComplex.mkHomFromSingle_f _ _)).trans
      (Iso.inv_hom_id_assoc _ _)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun a => a.hom)
    ((congrArg (fun a => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (S.obj A)).inv ≫
      a.f 0) (toOddCochains_comp_ι hp)).trans h)) (op V))
        (((sheafifyAdjunction k (TopCat.of U)).unit.app A).app (op V) s)).trans ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((sheafifyAdjunction k (TopCat.of U)).unit.naturality (functionCochain k hp)) (op V)) s).symm

end Cover

end FurtherTheory.LagrangianFloer

end
