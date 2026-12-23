/-
Finite products of functors to modules and the homology of their images.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.LinearAlgebra.Pi

/-!
# Products of functors to modules

* `FoamCat.piFunctor`: the pointwise product of finitely many functors to modules.
* `FoamCat.nonempty_homology_piFunctor`: the homology of the image of a complex under the product
  is the product of the homologies.
-/

universe w v u

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace FoamCat

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C]
  {B : Type} (F : B → C ⥤ ModuleCat.{w} R)

/-- The pointwise product of a family of functors to modules. -/
def piFunctor : C ⥤ ModuleCat.{w} R where
  obj X := ModuleCat.of R (∀ b, (F b).obj X)
  map f := ModuleCat.ofHom (LinearMap.pi fun b => ((F b).map f).hom ∘ₗ LinearMap.proj b)
  map_id X := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun b => ?_)
    simp
  map_comp f g := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun b => ?_)
    simp

variable [∀ b, (F b).Additive]

instance piFunctor_additive : (piFunctor F).Additive :=
  ⟨fun {_ _ f g} => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun b => by
    simp [piFunctor]
    rfl)⟩

/-- The projection to a factor. -/
def piProj (b : B) : piFunctor F ⟶ F b where
  app _ := ModuleCat.ofHom (LinearMap.proj b)
  naturality _ _ _ := rfl

variable [Fintype B] [DecidableEq B]

/-- The inclusion of a factor. -/
def piIncl (b : B) : F b ⟶ piFunctor F where
  app X := ModuleCat.ofHom (LinearMap.single R (fun b => (F b).obj X) b)
  naturality X Y f := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun b' => ?_)
    change (Pi.single b (((F b).map f).hom x) : ∀ b, (F b).obj Y) b' =
      ((F b').map f).hom ((Pi.single b x : ∀ b, (F b).obj X) b')
    rcases eq_or_ne b' b with rfl | h
    · rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

omit [Preadditive C] [∀ b, (F b).Additive] [Fintype B] in
/-- The inclusion of a factor followed by its projection. -/
theorem piIncl_comp_piProj (b b' : B) (h : b ≠ b') : piIncl F b ≫ piProj F b' = 0 := by
  refine NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  exact Pi.single_eq_of_ne (M := fun b => (F b).obj X) (Ne.symm h) x

omit [Preadditive C] [∀ b, (F b).Additive] [Fintype B] in
/-- The inclusion of a factor followed by its own projection. -/
theorem piIncl_comp_piProj_self (b : B) : piIncl F b ≫ piProj F b = 𝟙 _ := by
  refine NatTrans.ext (funext fun X => ModuleCat.hom_ext (LinearMap.ext fun x => ?_))
  exact Pi.single_eq_same (M := fun b => (F b).obj X) b x

omit [Preadditive C] [∀ b, (F b).Additive] in
/-- The factors exhaust the product. -/
theorem sum_piProj_comp_piIncl : ∑ b, piProj F b ≫ piIncl F b = 𝟙 _ := by
  refine NatTrans.ext (funext fun X =>
    ModuleCat.hom_ext (LinearMap.ext fun x => funext fun b => ?_))
  simp only [NatTrans.app_sum, ModuleCat.hom_sum, LinearMap.sum_apply, NatTrans.comp_app,
    NatTrans.id_app]
  change (∑ a, (Pi.single a (x a) : ∀ b, (F b).obj X)) b = x b
  exact congrFun (Finset.univ_sum_single (M := fun a => (F a).obj X) fun a => x a) b

variable {ι : Type*} {c : ComplexShape ι}

/-- The homology of the image under a product is the product of the homologies. -/
theorem nonempty_homology_piFunctor (K : HomologicalComplex C c) (i : ι) :
    Nonempty (((((piFunctor F).mapHomologicalComplex c).obj K).homology i) ≃ₗ[R]
      ∀ b, (((F b).mapHomologicalComplex c).obj K).homology i) := by
  let π b := homologyMap ((NatTrans.mapHomologicalComplex (piProj F b) c).app K) i
  let σ b := homologyMap ((NatTrans.mapHomologicalComplex (piIncl F b) c).app K) i
  have hcomp : ∀ b b', σ b ≫ π b' = homologyMap
      ((NatTrans.mapHomologicalComplex (piIncl F b ≫ piProj F b') c).app K) i := fun b b' => by
    rw [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app, homologyMap_comp]
  have hone : ∀ b, σ b ≫ π b = 𝟙 _ := fun b => by
    rw [hcomp, piIncl_comp_piProj_self, NatTrans.mapHomologicalComplex_id]
    exact homologyMap_id _ _
  have hzero : ∀ b b', b ≠ b' → σ b ≫ π b' = 0 := fun b b' h => by
    rw [hcomp, piIncl_comp_piProj F b b' h]
    exact (congrArg (homologyMap · i) (HomologicalComplex.hom_ext _ _ fun j => rfl)).trans
      (homologyMap_zero _ _ i)
  have hsum : ∑ b, π b ≫ σ b = 𝟙 _ := by
    simp only [π, σ, ← homologyMap_comp]
    refine Eq.trans ((homologyFunctor (ModuleCat R) c i).map_sum _ _).symm
      (Eq.trans (congrArg (homologyFunctor (ModuleCat R) c i).map ?_) (homologyMap_id _ _))
    refine HomologicalComplex.hom_ext _ _ fun j => ?_
    have := congrArg (fun η => η.app (K.X j)) (sum_piProj_comp_piIncl F)
    refine Eq.trans ((HomologicalComplex.eval (ModuleCat R) c j).map_sum _ _) ?_
    simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app] at this
    exact this
  refine ⟨LinearEquiv.ofLinearMap (LinearMap.pi fun b => (π b).hom)
    (∑ b, (σ b).hom ∘ₗ LinearMap.proj b) (LinearMap.ext fun x => funext fun b => ?_)
    (LinearMap.ext fun x => ?_)⟩
  · simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, map_sum,
      LinearMap.proj_apply, LinearMap.id_apply]
    rw [Finset.sum_eq_single b]
    · exact congrArg (fun g => g.hom (x b)) (hone b)
    · exact fun b' _ hb => congrArg (fun g => g.hom (x b')) (hzero b' b hb)
    · exact fun h => absurd (Finset.mem_univ b) h
  · simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, LinearMap.pi_apply,
      LinearMap.id_apply]
    have := congrArg (fun g => g.hom x) hsum
    simpa [ModuleCat.hom_sum] using this

end FoamCat

end
