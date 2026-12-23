import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Colimits
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.Stable.JointlyConservative
import Canon.Lemmas.LanglandsSpectral.ICN.LegShapes
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.ColimitHomology

/-!
# Filtered colimits of dg algebras are read on homology

Let a filtered diagram of semifree dg algebras over a `ℚ`-algebra have a cocone such that every
class of homology at the end comes from a stage, and classes with one image agree at a later stage.
Then the end is the colimit.  For the homology of a colimit of the diagram is the colimit of the
homology as well, so the map from this colimit to the end is bijective on homology.

This is the converse of the statement that homology commutes with filtered colimits
(`LanglandsSpectral.exists_stage_homology`).

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10.

## Main definitions and results

* `FurtherNotions.LocallyFiniteType.homologyNerveAt`: homology in one degree along simplices.
* `FurtherNotions.LocallyFiniteType.isInvertibleEdge_of_homologyNerveAt`: it detects invertible edges.
* `FurtherNotions.LocallyFiniteType.isColimitCocone_of_homology`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat LanglandsSpectral
open CommDGAlgCat (homogeneousCycles toHomologyModule homologyModuleMap map_mem_cycles
  toHomologyModule_surjective)
open SSet (ι₀ ι₁ small_nerve_asSmall)

attribute [local instance] uliftCategory

noncomputable section

namespace FurtherNotions.LocallyFiniteType

variable {k : Type u} [CommRing k]

variable (k) in
/-- Homology in one degree, as a functor on semifree algebras. -/
def homologyAt (p : ℕ) : (semifreeAlgebras k).Obj ⥤ Type u where
  obj R := R.1.homologyModule (p : ℤ)
  map f := ↾fun x => homologyModuleMap (underlyingAlgMap f) (p : ℤ) x
  map_id R := by
    ext x
    obtain ⟨z, rfl⟩ := toHomologyModule_surjective _ x
    rw [← homOfMap_id, underlyingAlgMap_homOfMap]
    rfl
  map_comp f g := by
    ext x
    obtain ⟨z, rfl⟩ := toHomologyModule_surjective _ x
    rw [underlyingAlgMap_comp]
    rfl

variable [Algebra ℚ k]

/-- Homotopic maps agree on homology. -/
theorem isConstantOnEdges_homologyAt (p : ℕ) :
    CoherentNerve.IsConstantOnEdges (homologyAt k p) := by
  intro R S e
  have h := (homologyClasses_map_eq_iff _ _).1 (isConstantOnEdges_homologyClasses (k := k) e)
  ext x
  exact Subtype.ext (DFunLike.congr_fun h x.1)

variable (k) in
/-- Homology in one degree along the simplices of semifree algebras. -/
abbrev homologyNerveAt (p : ℕ) : DGAlgebra k ⟶ nerve (Type u) :=
  classNerve (isConstantOnEdges_homologyAt p)

/-- **Homology detects invertible edges.** -/
theorem isInvertibleEdge_of_homologyNerveAt {x y : (DGAlgebra k) _⦋0⦌} (e : SSet.Edge x y)
    (he : ∀ p, InfinityCat.IsInvertibleEdge (e.map (homologyNerveAt k p))) :
    InfinityCat.IsInvertibleEdge e := by
  let σ : (DGAlgebra k).obj (op ⦋1⦌) := e.edge
  refine isInvertibleEdge_of_bijective_homotopyGroupMap e (σ := σ) rfl fun p => ?_
  have hb : Function.Bijective
      (homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) (p : ℤ)) :=
    (isIso_iff_bijective _).1 (isIso_map'_of_isInvertibleEdge (e.map (homologyNerveAt k p)) (he p))
  refine (Function.Bijective.of_comp_iff _ (homotopyGroupEquiv σ (0 : Fin 2) p).bijective).1 ?_
  refine (congrArg Function.Bijective (funext fun x => ?_)).mp
    ((homotopyGroupEquiv σ (1 : Fin 2) p).bijective.comp hb)
  exact homotopyGroupEquiv_map σ p (Fin.zero_le (1 : Fin 2)) x

/-- Along legs that generate and separate homology in a degree, that homology is a colimit. -/
theorem isColimitCocone_homologyNerveAt {J : Type (u + 1)} [Category.{u} J] [IsFiltered J]
    {g : nerve J ⊗ Δ[1] ⟶ DGAlgebra k} {R : (DGAlgebra k).obj (op ⦋0⦌)}
    (hg : ι₁ ≫ g = SSet.const R) {p : ℕ} (h₁ : LegsGenerate g hg p) (h₂ : LegsSeparate g hg p) :
    InfinityCat.IsColimitCocone (g ≫ homologyNerveAt k p) ((homologyNerveAt k p).app _ R) := by
  have := IsFiltered.nonempty (C := J)
  obtain ⟨c, hc, hpt⟩ := exists_nerveCocone_eq (g ≫ homologyNerveAt k p)
    ((homologyNerveAt k p).app _ R)
    (nerveMap_functorOfNerveMap (ι₀ ≫ g ≫ homologyNerveAt k p)).symm
    (by rw [reassoc_of% hg, SSet.const_comp])
  rw [← hc, ← hpt, isColimitCocone_nerveCocone_iff]
  have hnat : ∀ {R S : (semifreeAlgebras k).Obj} (f : R ⟶ S) (z : homogeneousCycles R.1 (p : ℤ)),
      (homologyAt k p).map f (toHomologyModule R.1 (p : ℤ) z) = toHomologyModule S.1 (p : ℤ)
        ⟨(underlyingAlgMap f).hom.toAlgHom z.1, map_mem_cycles (underlyingAlgMap f) z.2⟩ :=
    fun f z => CommDGAlgCat.homologyModuleMap_toHomologyModule (underlyingAlgMap f) (p : ℤ) z
  refine ⟨Types.FilteredColimit.isColimitOf' _ c (fun x => ?_) fun i x y h => ?_⟩
  · obtain ⟨j, s, hs⟩ := exists_stage_of_classes (U := fun X : Type u => X) c hg (fun f x => f x)
      (fun R => toHomologyModule R.1 (p : ℤ)) (fun _ _ _ => Iff.rfl)
      (fun R => toHomologyModule_surjective (A := R.1) (p : ℤ)) hnat
      (isConstantOnEdges_homologyAt p) hc h₁ x
    exact ⟨j, s, hs.symm⟩
  · exact exists_eq_later_of_classes (U := fun X : Type u => X) c hg (fun f x => f x)
      (fun R => toHomologyModule R.1 (p : ℤ)) (fun _ _ _ => Iff.rfl)
      (fun R => toHomologyModule_surjective (A := R.1) (p : ℤ)) hnat
      (isConstantOnEdges_homologyAt p) hc h₂ x y h

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {g : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ DGAlgebra k} {R : (DGAlgebra k).obj (op ⦋0⦌)}

/-- The same on the nerve of a small category. -/
theorem isColimitCocone_homologyNerveAt_asSmall (hg : ι₁ ≫ g = SSet.const R) {p : ℕ}
    (h₁ : LegsGenerate g hg p) (h₂ : LegsSeparate g hg p) :
    InfinityCat.IsColimitCocone (g ≫ homologyNerveAt k p) ((homologyNerveAt k p).app _ R) := by
  let χ := liftShape J
  have : IsFiltered (ULift.{u + 1} J) := IsFiltered.of_equivalence ULift.equivalence
  have h := (isColimitCocone_homologyNerveAt _ (h₁.whiskerRight χ) (h₂.whiskerRight χ)).iso_comp
    χ.symm
  rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, Iso.symm_hom, χ.inv_hom_id,
    id_whiskerRight, Category.id_comp] at h
  exact h

/-- **Filtered colimits are read on homology.**  A cocone of dg algebras on a filtered diagram
whose legs generate and separate homology is a colimit of animated algebras. -/
theorem isColimitCocone_of_homology (hg : ι₁ ≫ g = SSet.const R)
    (h₁ : ∀ p, LegsGenerate g hg p) (h₂ : ∀ p, LegsSeparate g hg p) :
    InfinityCat.IsColimitCocone (g ≫ toAnimated k) ((toAnimated k).app _ R) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have hT := isEquivalence_toAnimated k
  obtain ⟨h, x, h₀, hh⟩ : ∃ h x, ι₀ ≫ h = ι₀ ≫ g ∧ InfinityCat.IsColimitCocone h x := by
    obtain ⟨hD, hA, G, hG, hG'⟩ := id hT
    exact IsEquivalence.hasColimitsOfShape (F := G) ⟨hA, hD, toAnimated k, hG'.symm, hG.symm⟩
      (FurtherTheory.AnimatedColimits.hasColimitsOfShape k (small_nerve_asSmall J)) (ι₀ ≫ g)
  have hh' := (hT.isColimitCocone_comp_iff hh.1).2 hh
  have hsep : ∀ p, LegsSeparate h hh.1 p := fun p => by
    unfold LegsSeparate
    refine nerveEquiv.symm.surjective.forall.2 ?_
    intro a y y' hy
    refine (exists_homology_eq_later hh.1 hh' p (a := a) y y' hy).elim fun b hb => ?_
    refine hb.elim fun f hf => ?_
    refine ⟨nerveEquiv.symm b, nerve.edgeMk f, ?_⟩
    exact hf
  exact (hT.isColimitCocone_comp_iff hg).2 ((IsColimitCocone.iff_forall_comp
    isInvertibleEdge_of_homologyNerveAt hh (fun p => isColimitCocone_homologyNerveAt_asSmall hh.1
      (exists_stage_homology hh.1 hh' p) (hsep p)) h₀.symm hg).2 fun p =>
        isColimitCocone_homologyNerveAt_asSmall hg (h₁ p) (h₂ p))

end FurtherNotions.LocallyFiniteType

end
