/-
The parts of one quantum degree in the homology of the rank two complex along homotopy
equivalences of the graded complexes.
-/
import Canon.Khovanov.RankTwoComplex
import Mathlib.Algebra.Homology.Homotopy

/-!
# The degree parts of homology along graded homotopy equivalences

A homotopy equivalence of cochain complexes of graded modules is one of the complexes of modules
once the degrees are forgotten.  The isomorphism of homology that it gives carries the classes of
the homogeneous cycles of each degree onto each other.

## Main results

* `HomotopyEquiv.map_toHomologyIso_classes`: the classes of the cycles in given subgroups along a
  homotopy equivalence that respects the subgroups.
* `KhovanovB.RankTwo.exists_homologyEquiv_map_part`: the parts of one quantum degree.
-/

open CategoryTheory

universe u w

namespace HomologicalComplex

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat.{u} R) c}

/-- A chain map that sends a subgroup of chains into another sends the classes of the cycles in
the first to classes of cycles in the second. -/
theorem map_classes_le (f : K ⟶ L) (i : ι) {S : AddSubgroup (K.X i)} {T : AddSubgroup (L.X i)}
    (hf : ∀ x ∈ S, (f.f i).hom x ∈ T) :
    ((S.comap (K.iCycles i).hom.toAddMonoidHom).map (K.homologyπ i).hom.toAddMonoidHom).map
        (homologyMap f i).hom.toAddMonoidHom ≤
      (T.comap (L.iCycles i).hom.toAddMonoidHom).map (L.homologyπ i).hom.toAddMonoidHom := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨(cyclesMap f i).hom z, ?_, ?_⟩
  · show (L.iCycles i).hom ((cyclesMap f i).hom z) ∈ T
    rw [← ConcreteCategory.comp_apply, cyclesMap_i]
    exact hf _ hz
  · show (L.homologyπ i).hom ((cyclesMap f i).hom z) =
      (homologyMap f i).hom ((K.homologyπ i).hom z)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, homologyπ_naturality]

end HomologicalComplex

namespace HomotopyEquiv

variable {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat.{u} R) c}

/-- A homotopy equivalence whose maps both ways respect given subgroups of chains carries the
classes of the cycles in the one onto those in the other. -/
theorem map_toHomologyIso_classes (e : HomotopyEquiv K L) (i : ι) {S : AddSubgroup (K.X i)}
    {T : AddSubgroup (L.X i)} (hS : ∀ x ∈ S, (e.hom.f i).hom x ∈ T)
    (hT : ∀ y ∈ T, (e.inv.f i).hom y ∈ S) :
    ((S.comap (K.iCycles i).hom.toAddMonoidHom).map (K.homologyπ i).hom.toAddMonoidHom).map
        (e.toHomologyIso i).toLinearEquiv.toLinearMap.toAddMonoidHom =
      (T.comap (L.iCycles i).hom.toAddMonoidHom).map (L.homologyπ i).hom.toAddMonoidHom := by
  refine le_antisymm (HomologicalComplex.map_classes_le e.hom i hS) fun y hy => ?_
  refine ⟨(HomologicalComplex.homologyMap e.inv i).hom y,
    HomologicalComplex.map_classes_le e.inv i hT ⟨y, hy, rfl⟩, ?_⟩
  exact (e.toHomologyIso i).toLinearEquiv.apply_symm_apply y

end HomotopyEquiv

namespace GradedModuleCatB

variable {A : Type u} [Ring A] {τ : Type w} [SetLike τ A] [AddSubgroupClass τ A]
  (𝒜 : ℤ → τ) [GradedRing 𝒜]

/-- Forgetting the degrees of graded modules. -/
def forgetDegrees : GradedModuleCatB 𝒜 ⥤ ModuleCat.{u} A where
  obj M := ModuleCat.of A M
  map f := ModuleCat.ofHom f.1

/-- Forgetting the degrees is additive. -/
instance : (forgetDegrees 𝒜).Additive where

end GradedModuleCatB

namespace KhovanovB

open Diagram

namespace RankTwo

variable {R : Type u} [CommRing R] {h t : R} {τ : Type w} [SetLike τ R] [AddSubgroupClass τ R]
  (𝒜 : ℤ → τ) [GradedRing 𝒜] (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)

/-- The complex of modules is the graded complex with the degrees forgotten, with identities in
every place. -/
theorem exists_forgetDegreesIso (D : PD) (o : D.Orientation) (σ : D.State → D.Crossing → ℤ)
    (hσ : IsSignAssignment D σ) :
    ∃ φ : ((GradedModuleCatB.forgetDegrees 𝒜).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ) ≅ rankTwoComplex h t D o σ hσ,
      ∀ i, φ.hom.f i = 𝟙 _ ∧ φ.inv.f i = 𝟙 _ := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => Iso.refl _) ?_, fun i => ⟨rfl, rfl⟩⟩
  rintro i j rfl
  simp only [rankTwoComplex, rankTwoGradedComplex, Functor.mapHomologicalComplex_obj_d,
    CochainComplex.of_d, Iso.refl_hom]
  rfl

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {σ : D.State → D.Crossing → ℤ}
  {σ' : D'.State → D'.Crossing → ℤ} {hσ : IsSignAssignment D σ} {hσ' : IsSignAssignment D' σ'}

/-- A homotopy equivalence of the graded complexes of two diagrams gives isomorphisms of the
homology of the complexes of modules that carry the parts of each quantum degree onto each
other. -/
theorem exists_homologyEquiv_map_part
    (e : HomotopyEquiv (rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ)
      (rankTwoGradedComplex h t 𝒜 hh ht D' o' σ' hσ')) (i : ℤ) :
    ∃ E : (rankTwoComplex h t D o σ hσ).homology i ≃ₗ[R]
        (rankTwoComplex h t D' o' σ' hσ').homology i,
      ∀ j, (rankTwoHomologyPart h t 𝒜 hh ht D o σ hσ i j).map E.toLinearMap.toAddMonoidHom =
        rankTwoHomologyPart h t 𝒜 hh ht D' o' σ' hσ' i j := by
  obtain ⟨φ, hφ⟩ := exists_forgetDegreesIso 𝒜 hh ht D o σ hσ
  obtain ⟨ψ, hψ⟩ := exists_forgetDegreesIso 𝒜 hh ht D' o' σ' hσ'
  let e' := ((HomotopyEquiv.ofIso φ.symm).trans
    ((GradedModuleCatB.forgetDegrees 𝒜).mapHomotopyEquiv e)).trans (HomotopyEquiv.ofIso ψ)
  refine ⟨(e'.toHomologyIso i).toLinearEquiv, fun j => ?_⟩
  refine e'.map_toHomologyIso_classes i
    (S := ((rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i).deg j)
    (T := ((rankTwoGradedComplex h t 𝒜 hh ht D' o' σ' hσ').X i).deg j) ?_ ?_
  · intro x hx
    have hf : e'.hom.f i = (φ.inv.f i ≫ _) ≫ ψ.hom.f i := rfl
    rw [hf, (hφ i).2, (hψ i).1]
    exact GradedModuleCatB.hom_mem_deg (e.hom.f i) hx
  · intro y hy
    have hf : e'.inv.f i = ψ.inv.f i ≫ _ ≫ φ.hom.f i := rfl
    rw [hf, (hφ i).1, (hψ i).2]
    exact GradedModuleCatB.hom_mem_deg (e.inv.f i) hy

end RankTwo

end KhovanovB
