import Canon.HigherFusion.GappedBoundary.CatCPresentation
import Canon.Lemmas.Semisimple.DecompositionFunctor
import Canon.Lemmas.TensorCat.FiniteModules.VectBalanced
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.VecEndofunctor
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Right exact functors out of vector spaces

In `Cat_ℂ` a 1-morphism out of the category of finite-dimensional vector spaces is an object of
its target, the value at the line.

* `FurtherProofs.TVRT.evalLine`: evaluation at the line.
* `FurtherProofs.TVRT.isEquivalence_evalLine`: it is an equivalence.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple MonoidalCategory TensorCat
  HigherFusion

noncomputable section

namespace FurtherProofs.TVRT

attribute [local instance] matCompletionLinear

/-- An additive functor preserves finite colimits if all objects of its source are projective. -/
theorem preservesFiniteColimits_of_projective {C : Type*} [Category* C] [Abelian C]
    (h : ∀ X : C, Projective X) {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    (F : C ⥤ D) [F.Additive] : PreservesFiniteColimits F := by
  have : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F := fun {X Y} f => by
    have := h (cokernel f)
    have := h (Abelian.image f)
    let S := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f) (kernel.condition _)
    have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (kernelIsKernel _) }
    have : IsSplitEpi (Abelian.factorThruImage f) :=
      ⟨⟨Projective.factorThru (𝟙 _) (Abelian.factorThruImage f), Projective.factorThru_comp _ _⟩⟩
    have he : Epi (F.map (Abelian.factorThruImage f)) := inferInstance
    exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
      ((CokernelCofork.isColimitMapCoconeEquiv _ F).symm
        (isCokernelEpiComp (hS.splittingOfProjective.map F).gIsCokernel _ (hg := he)
          ((congrArg F.map (Abelian.image.fac f)).symm.trans (F.map_comp _ _))))
  exact F.preservesFiniteColimits_of_preservesCokernels

variable (A : CatCObj)

/-- Evaluation at the line, on the 1-morphisms of `Cat_ℂ` out of vector spaces. -/
def evalLine : (catCVect ⟶ A) ⥤ A.carrier where
  obj F := F.functor.obj (FGModuleCat.of ℂ ℂ)
  map η := η.app (FGModuleCat.of ℂ ℂ)

/-- A vector space is a finite direct sum of lines. -/
def lineDecomposition (V : FGModuleCat.{0} ℂ) :
    Decomposition (fun _ : PUnit.{1} => FGModuleCat.of ℂ ℂ) V where
  n := Module.finrank ℂ V
  idx _ := ⟨⟩
  ι i := pointHom V (Module.finBasis ℂ V i)
  π i := coordHom (Module.finBasis ℂ V) i
  ι_π i := by
    rw [pointHom_comp_coordHom, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, one_smul]
  ι_π_ne i j h := by
    rw [pointHom_comp_coordHom, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne (Ne.symm h), zero_smul]
  total := sum_coordHom_comp_pointHom _

/-- The endomorphisms of the line are the scalars. -/
theorem bijective_algebraMap_line :
    Function.Bijective (algebraMap ℂ (End (FGModuleCat.of ℂ ℂ))) := by
  refine ⟨fun a b h => ?_, fun f => ⟨f.hom.hom 1, FGModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩⟩
  · have := congrArg (fun f : End (FGModuleCat.of ℂ ℂ) => f.hom.hom (1 : ℂ)) h
    change a • (1 : ℂ) = b • (1 : ℂ) at this
    simpa using this
  · change f.hom.hom 1 • (1 : ℂ) = f.hom.hom 1
    simp

/-- Every object of a finitely cocomplete linear category is the value at the line of a right
exact linear functor. -/
theorem exists_evalLine_obj_iso (a : A.carrier) :
    ∃ F : catCVect ⟶ A, Nonempty ((evalLine A).obj F ≅ a) := by
  have : HasFiniteBiproducts A.carrier := .of_hasFiniteCoproducts
  have : IsLocallyFinite ℂ (FGModuleCat.{0} ℂ) := fgModuleCat_isLocallyFinite
  have : IsSemisimple (FGModuleCat.{0} ℂ) := fgModuleCat_isSemisimple (k := ℂ)
  let X : PUnit.{1} → FGModuleCat.{0} ℂ := fun _ => FGModuleCat.of ℂ ℂ
  have oX : HomOrthogonal X := fun i j h => absurd rfl h
  let F := familyFunctor (k := ℂ) (X := X) oX (fun _ => bijective_algebraMap_line) fun _ => a
  let G : FGModuleCat.{0} ℂ ⥤ A.carrier := decompositionFunctor lineDecomposition ⋙ matLift F
  have hA : G.Additive := inferInstance
  have hL : G.Linear ℂ := inferInstance
  have hC : PreservesFiniteColimits G :=
    preservesFiniteColimits_of_projective (projective_of_isSemisimple_of_isLocallyFinite ℂ) G
  refine ⟨{ functor := G, additive := hA, linear := hL, preservesFiniteColimits := hC }, ⟨?_⟩⟩
  exact (matLift F).mapIso (lineDecomposition (X ⟨⟩)).matObjIsoEmbedding ≪≫
    (embeddingMatLiftIso F).app ⟨⟩

/-- Evaluation at the line is an equivalence. -/
theorem isEquivalence_evalLine : (evalLine A).IsEquivalence where
  faithful := ⟨fun {F _ η θ} h => NatTrans.ext (funext
    (FiniteModules.eq_of_naturality_of_unit ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
      (fun g => η.naturality g) (fun g => θ.naturality g) h))⟩
  full := ⟨fun {F G} φ => FiniteModules.exists_natTrans_app_unit
    ⟨F.additive, F.linear, F.preservesFiniteColimits⟩
    ⟨G.additive, G.linear, G.preservesFiniteColimits⟩ φ⟩
  essSurj := ⟨exists_evalLine_obj_iso A⟩

end FurtherProofs.TVRT
