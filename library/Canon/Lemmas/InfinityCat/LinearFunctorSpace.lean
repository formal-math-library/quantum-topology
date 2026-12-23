import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.InfinityCat.CoherentAdjoinBottom
import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.SectionKan.Sections

/-!
# The space of linear functors

The maps over the base between two modules have a simplicial set of maps.  Its simplices with
invertible edges whose vertices are linear functors that preserve small colimits are the core of the
infinity-category of these functors.  So they form a Kan complex.

## Main results

* `InfinityCat.linearFunctorSpaceIso`
* `InfinityCat.IsCommutativeModule.kanComplex_linearFunctorSpace`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SimplicialCategory (sHom homEquiv')

namespace InfinityCat

/-- An isomorphism carries the core to the core. -/
noncomputable def coreIso {X Y : SSet.{u}} (i : X ≅ Y) :
    (core X : SSet.{u}) ≅ (core Y : SSet.{u}) where
  hom := coreMap i.hom
  inv := coreMap i.inv
  hom_inv_id := by
    ext n x
    refine Subtype.ext ?_
    change i.inv.app n (i.hom.app n x.1) = x.1
    simp
  inv_hom_id := by
    ext n x
    refine Subtype.ext ?_
    change i.hom.app n (i.inv.app n x.1) = x.1
    simp

/-- The simplices of a full part with invertible edges are its core. -/
noncomputable def coreInfIso {X : SSet.{u}} (P : Set (X _⦋0⦌)) :
    ((core X ⊓ fullSubcomplex X P : X.Subcomplex) : SSet.{u}) ≅
      (core (fullSubcomplex X P : SSet.{u}) : SSet.{u}) where
  hom :=
    { app := fun _ => ↾fun σ => ⟨⟨σ.1, σ.2.2⟩, fun e =>
        isInvertibleEdge_fullSubcomplex _ (σ.2.1 e)⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun τ => ⟨τ.1.1, fun e =>
        isInvertibleEdge_of_edge_eq rfl ((τ.2 e).map (fullSubcomplex X P).ι), τ.1.2⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

variable {V M N : SSet.{u}} {q : V ⟶ NFin.{u}} (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V)
  (s' : N ⟶ NMarked.{u} Unit) (r' : N ⟶ V)

/-- The maps over the base that are linear functors and preserve small colimits. -/
abbrev linearFunctorVertices : Set ((sHom (Over.mk (lift s r)) (Over.mk (lift s' r'))) _⦋0⦌) :=
  {v | IsCocontinuousModuleFunctor.{w} s r s' r' ((homEquiv' _ _).symm v).left}

/-- The simplices of maps over the base whose vertices are linear functors that preserve small
colimits. -/
noncomputable def linearFunctorsIso :
    (fullSubcomplex _ (linearFunctorVertices.{w} s r s' r') : SSet.{u}) ≅
      (cocontinuousModuleFunctors.{w} s r s' r' : SSet.{u}) where
  hom :=
    { app := fun n => ↾fun σ => ⟨σ.1.1, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
          ⟨n.unop.const ⦋0⦌ 0, Functor.HomObj.ext
            (funext fun m => funext fun g => (σ.1.2 m g).symm)⟩, fun v => σ.2 v⟩
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun n => ↾fun τ => ⟨⟨τ.1, fun m g => by
          obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 τ.2.1
          exact (congrArg (fun φ : ((ihom M).obj (NMarked.{u} Unit ⊗ V)).obj n =>
            φ.app m g) hf).symm⟩,
        fun v => τ.2.2 v⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The space of linear functors that preserve small colimits is the core of their
infinity-category. -/
noncomputable def linearFunctorSpaceIso :
    ((core _ ⊓ fullSubcomplex _ (linearFunctorVertices.{w} s r s' r') : Subcomplex _) : SSet.{u}) ≅
      (core (cocontinuousModuleFunctors.{w} s r s' r' : SSet.{u}) : SSet.{u}) :=
  coreInfIso _ ≪≫ coreIso (linearFunctorsIso s r s' r')

variable {s' r'}

/-- The linear functors that preserve small colimits form an infinity-category. -/
theorem IsCommutativeModule.quasicategory_cocontinuousModuleFunctors
    (h : IsCommutativeModule q s' r') :
    Quasicategory (cocontinuousModuleFunctors.{w} s r s' r' : SSet.{u}) :=
  have := h.innerFibration_lift
  SectionKan.quasicategory_fullSections _ _ _

/-- The space of linear functors that preserve small colimits is a Kan complex. -/
theorem IsCommutativeModule.kanComplex_linearFunctorSpace (h : IsCommutativeModule q s' r') :
    KanComplex ((core _ ⊓ fullSubcomplex _ (linearFunctorVertices.{w} s r s' r') :
      Subcomplex _) : SSet.{u}) :=
  have := h.quasicategory_cocontinuousModuleFunctors s r
  have := kanComplex_core_of_innerHorns (cocontinuousModuleFunctors.{w} s r s' r' : SSet.{u})
  CoherentNerve.AdjoinBottom.kanComplex_of_isIso (linearFunctorSpaceIso s r s' r').hom

end InfinityCat
