import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductFlat
import Canon.Lemmas.DerivedGeometry.DG.AlgebraEdgeMap
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.Laft.FormsAlgebras
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsSpectral.LS.Laft.SphereClassEdges

/-!
# Classes of spheres along strict diagrams of dg algebras

In a strict diagram of connective dg algebras the classes along an arrow are isomorphic in every
degree in which the homology is mapped bijectively, and the homotopy groups at an object vanish
in every degree in which the homology does.

## Main results

* `LanglandsSpectral.classesIso_toAnimated_iff`: simplices of semifree algebras.
* `LanglandsSpectral.classesIso_strictDiagram`: strict diagrams.
* `LanglandsSpectral.subsingleton_homotopyGroup_strictDiagram`: vanishing.
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory SSet InfinityCat DerivedGeometry
open DerivedGeometry.animatedAlgebras CommDGAlgCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Along an edge of semifree algebras homotopy groups are mapped bijectively exactly when
homology is. -/
theorem bijective_homotopyGroupMap_toAnimated_iff (σ : (DGAlgebra k).obj (op ⦋1⦌)) (i : ℕ) :
    Function.Bijective (homotopyGroupMap i ((toAnimated k).app _ σ) (Fin.zero_le (1 : Fin 2))) ↔
      Function.Bijective
        (homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) (i : ℤ)) := by
  refine ⟨bijective_homologyModuleMap_of_homotopyGroupMap σ i _, fun h => ?_⟩
  refine (Function.Bijective.of_comp_iff _ (homotopyGroupEquiv σ (0 : Fin 2) i).bijective).1 ?_
  refine (iff_of_eq (congrArg Function.Bijective (funext fun x =>
    (homotopyGroupEquiv_map σ i (Fin.zero_le (1 : Fin 2)) x).symm))).2 ?_
  exact (homotopyGroupEquiv σ (1 : Fin 2) i).bijective.comp h

/-- Along an edge of semifree algebras with bijective homology in degree zero the classes are
isomorphic exactly when homology is mapped bijectively. -/
theorem classesIso_toAnimated_iff (σ : (DGAlgebra k).obj (op ⦋1⦌)) (i : ℕ)
    (h0 : Function.Bijective
      (homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) ((0 : ℕ) : ℤ))) :
    ClassesIso i ((toAnimated k).app _ σ) ↔
      Function.Bijective
        (homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) (i : ℤ)) :=
  (classesIso_iff_bijective i _ (bijective_piZeroChain_map _ _
    ((bijective_homotopyGroupMap_toAnimated_iff σ 0).2 h0))).trans
      (bijective_homotopyGroupMap_toAnimated_iff σ i)

omit [Algebra ℚ k] in
/-- The map along the edge of a functor to semifree algebras is the map of the arrow. -/
theorem simplexMap_ofNerve (F : ComposableArrows (semifreeAlgebras k).Obj 1) :
    simplexMap ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌) F)
        (Fin.zero_le (1 : Fin 2)) =
      underlyingAlgMap (F.map (homOfLE (Fin.zero_le (1 : Fin 2)))) :=
  congrArg underlyingAlgMap (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)

variable {J : Type} [SmallCategory J] (D : J ⥤ CommDGAlgCat.{u} k)

/-- The map along an arrow of a resolved diagram is the map of resolutions. -/
theorem simplexMap_resolvedFunctor {j l : J} (f : j ⟶ l) :
    simplexMap ((CoherentNerve.liftedDiagram.{u, u + 1} (resolvedFunctor D)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (AsSmall.up.map f))) (Fin.zero_le (1 : Fin 2)) =
      resolutionMap (D.map f) :=
  (simplexMap_ofNerve _).trans (underlyingAlgMap_homOfMap _)

/-- The resolutions of a map bijective on homology in one degree are mapped so too. -/
theorem bijective_homologyModuleMap_resolutionMap {A B : CommDGAlgCat.{u} k}
    (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥) (f : A ⟶ B) (q : ℤ)
    (hf : Function.Bijective (homologyModuleMap f q)) :
    Function.Bijective (homologyModuleMap (resolutionMap f) q) := by
  have hproj : ∀ {C : CommDGAlgCat.{u} k}, (∀ i < 0, C.obj.deg i = ⊥) →
      Function.Bijective (homologyModuleMap (resolutionProj C) q) := fun {C} hC =>
    (isHomologyBijective_of_surjective _ (surjective_resolutionProj C fun i hi a ha =>
      (Submodule.mem_bot k).1 (hC i hi ▸ ha))
        (resolutionProj_exists_primitive C)).bijective_homologyModuleMap q
  refine (Function.Bijective.of_comp_iff' (hproj hB) _).1 ?_
  refine (iff_of_eq (congrArg Function.Bijective (funext fun x => ?_))).1 (hf.comp (hproj hA))
  rw [Function.comp_apply, Function.comp_apply, ← homologyModuleMap_comp_apply,
    ← homologyModuleMap_comp_apply, resolutionMap_proj]

/-- Along an arrow of a resolved diagram homology is mapped bijectively where it is along the
arrow. -/
private theorem bijective_homologyModuleMap_simplexMap_resolved
    (hD : ∀ j, ∀ i < 0, (D.obj j).obj.deg i = ⊥) {j l : J} (f : j ⟶ l) (q : ℤ)
    (h : Function.Bijective (homologyModuleMap (D.map f) q)) :
    Function.Bijective (homologyModuleMap (simplexMap
      ((CoherentNerve.liftedDiagram.{u, u + 1} (resolvedFunctor D)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (AsSmall.up.map f))) (Fin.zero_le (1 : Fin 2))) q) := by
  have e := simplexMap_resolvedFunctor D f
  have h' := bijective_homologyModuleMap_resolutionMap (hD j) (hD l) _ q h
  exact (congrArg (fun φ => Function.Bijective (homologyModuleMap φ q)) e).mpr h'

/-- **Classes along an arrow of a strict diagram of connective algebras** are isomorphic in a
degree in which homology, and that in degree zero, is mapped bijectively. -/
theorem classesIso_strictDiagram (hD : ∀ j, ∀ i < 0, (D.obj j).obj.deg i = ⊥) {j l : J}
    (f : j ⟶ l) (i : ℕ) (h0 : Function.Bijective (homologyModuleMap (D.map f) ((0 : ℕ) : ℤ)))
    (hi : Function.Bijective (homologyModuleMap (D.map f) (i : ℤ))) :
    ClassesIso i ((strictDiagram D).app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f))) := by
  refine (classesIso_app_iff_of_areNaturallyEquivalent i
    (areNaturallyEquivalent_resolvedDiagram D hD) _).1 ?_
  let σ : (DGAlgebra k).obj (op ⦋1⦌) := (CoherentNerve.liftedDiagram.{u, u + 1}
    (resolvedFunctor D)).app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f))
  rw [show (resolvedDiagram D).app (op ⦋1⦌) (ComposableArrows.mk₁ (AsSmall.up.map f)) =
    (toAnimated k).app (op ⦋1⦌) σ from NatTrans.comp_app_apply _ (toAnimated k) _ _]
  exact (classesIso_toAnimated_iff σ i
    (bijective_homologyModuleMap_simplexMap_resolved D hD f _ h0)).2
      (bijective_homologyModuleMap_simplexMap_resolved D hD f _ hi)

/-- The homotopy groups of a vertex of semifree algebras vanish where the homology does. -/
theorem subsingleton_homotopyGroup_toAnimated (v : (DGAlgebra k).obj (op ⦋0⦌)) (i : ℕ)
    (h : Subsingleton ((simplexAlgebra v (0 : Fin 1)).1.homologyModule (i : ℤ))) :
    Subsingleton (homotopyGroup i ((toAnimated k).app _ v) (0 : Fin 1)) :=
  (homotopyGroupEquiv v (0 : Fin 1) i).toEquiv.subsingleton_congr.1 h

/-- The homotopy groups at an object of a strict diagram of connective algebras vanish where the
homology does. -/
theorem subsingleton_homotopyGroup_strictDiagram (hD : ∀ j, ∀ i < 0, (D.obj j).obj.deg i = ⊥)
    (j : J) (i : ℕ) (h : Subsingleton ((D.obj j).homologyModule (i : ℤ))) :
    Subsingleton (homotopyGroup i ((strictDiagram D).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (AsSmall.up.obj j))) (0 : Fin 1)) := by
  have := animatedAlgebras.quasicategory k
  have hres := (isHomologyBijective_of_surjective _
    (surjective_resolutionProj (D.obj j) fun q hq a ha => (Submodule.mem_bot k).1 (hD j q hq ▸ ha))
    (resolutionProj_exists_primitive _)).bijective_homologyModuleMap (i : ℤ)
  refine (subsingleton_homotopyGroup_iff_of_areNaturallyEquivalent i
    (areNaturallyEquivalent_resolvedDiagram D hD) _).1 ?_
  exact subsingleton_homotopyGroup_toAnimated _ i ((Equiv.ofBijective _ hres).subsingleton_congr.2
      h)

end LanglandsSpectral

end
