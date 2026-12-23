import Canon.Lemmas.DerivedGeometry.HomotopyGroups.BoundaryExtension
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteGroups
import Canon.Lemmas.FurtherTheory.HomotopyAlgebra.TwoPoints

/-!
# Classes of maps from spheres into the space of an animated algebra

The sphere of dimension zero has two points, so the classes of maps from it that lie over `0` at
the first are the components.  A map from a sphere is homotopic to a constant map exactly when it
extends to the simplex that the sphere bounds, so the homotopy groups of positive degree vanish
exactly when those of the space do.

## Main results

* `FurtherTheory.HomotopyAlgebra.zeroGroupEquiv`: `π_0` of an animated algebra is `π₀`, as a module
  over itself.
* `FurtherTheory.HomotopyAlgebra.homotopyGroup_eq_zero_iff`: a class of spheres is zero exactly
  when a map in it extends to the simplex.
* `FurtherTheory.HomotopyAlgebra.subsingleton_homotopyGroup_iff_loopSpaces`: the comparison with
  the components of the loop spaces.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.animatedAlgebras
  DerivedGeometry.DiscreteValues

noncomputable section

namespace FurtherTheory.HomotopyAlgebra

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)

/-- The space of an animated algebra at one variable, as a Kan complex. -/
abbrev space (i : Fin (m.unop.len + 1)) : Kan.{u} :=
  kanObj (simplexValues σ) (i, op (⟨1⟩ : PolynomialAlgebraCat k))

instance (i : Fin (m.unop.len + 1)) : KanComplex (space σ i).obj :=
  (space σ i).property

/-- In degree zero the homotopy group of an animated algebra is the algebra of components, as a
module over itself: a class goes to its value at the second point of the sphere. -/
def zeroGroupEquiv (i : Fin (m.unop.len + 1)) :
    homotopyGroup 0 σ i ≃ₗ[(piZeroChain σ).obj i] (piZeroChain σ).obj i :=
  LinearEquiv.ofBijective
    { toFun := fun c => ((evaluationAt σ (endPoint 1)).app i).hom c.1
      map_add' := fun _ _ => map_add _ _ _
      map_smul' := fun r c => by
        rw [coe_smul, map_mul, evaluationAt_sphereConstants]
        rfl } (by
    have hp := bijective_evaluateClass_ends (space σ i).obj
    refine ⟨fun a b h => Subtype.ext (hp.1 (Prod.ext ?_ h)), fun y => ?_⟩
    · exact (RingHom.mem_ker.1 a.2).trans (RingHom.mem_ker.1 b.2).symm
    · obtain ⟨c, hc⟩ := hp.2 ((0 : (piZeroChain σ).obj i), y)
      exact ⟨⟨c, RingHom.mem_ker.2 (congrArg Prod.fst hc)⟩, congrArg Prod.snd hc⟩)

/-- In degree zero the map of homotopy groups is the map of components. -/
theorem zeroGroupEquiv_map {i j : Fin (m.unop.len + 1)} (h : i ≤ j) (c : homotopyGroup 0 σ i) :
    zeroGroupEquiv σ j (homotopyGroupMap 0 σ h c) =
      ((piZeroChain σ).map (homOfLE h)).hom (zeroGroupEquiv σ i c) := by
  have hn := congrArg (fun g => g.hom c.1)
    ((evaluationAt σ (endPoint 1)).naturality (homOfLE h))
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hn
  exact hn

/-- A class in a homotopy group is zero exactly when a map in it extends from the sphere to the
simplex. -/
theorem homotopyGroup_eq_zero_iff {n : ℕ} {i : Fin (m.unop.len + 1)} (c : homotopyGroup n σ i)
    {f : sphere.{u} n ⟶ (space σ i).obj} (hf : classOf _ f = c.1) :
    c = 0 ↔ ExtendsToSimplex f := by
  obtain ⟨z, hz⟩ := π₀.mk_surjective
    (show π₀ (space σ i).obj from (0 : (piZeroChain σ).obj i))
  have h0 : classOf (sphere.{u} n) (SSet.const z) = (0 : (sphereClasses n σ).obj i) :=
    (congrArg (constantClass (sphere.{u} n)) hz).trans
      (map_zero ((sphereConstants n σ).app i).hom)
  refine ⟨fun hc => ?_, fun ⟨F, hF⟩ => Subtype.ext ?_⟩
  · exact (extendsToSimplex_iff_of_classOf_eq (hf.trans ((congrArg Subtype.val hc).trans
      h0.symm))).2 ⟨SSet.const z, SSet.comp_const _ _⟩
  · let y := F.app _ (stdSimplex.obj₀Equiv.symm 0)
    have hy : classOf (sphere.{u} n) f = classOf _ (SSet.const y) :=
      (congrArg (classOf _) hF.symm).trans
        (classOf_comp_eq_of_homotopy _ _ (firstVertexHomotopy F)).symm
    have hb : π₀.mk y = π₀.mk z := by
      refine Eq.trans ?_ ((RingHom.mem_ker.1 c.2).trans hz.symm)
      refine Eq.trans ?_ (congrArg (evaluateClass (basePoint.{u} n)) hf)
      rw [evaluateClass_classOf, ← hF]
      rfl
    exact hf.symm.trans (hy.trans ((congrArg (constantClass (sphere.{u} n)) hb).trans h0))

/-- In positive degree a class of spheres that lies over `0` at the base point does so at every
vertex. -/
theorem evaluationAt_homotopyGroup {n : ℕ} {i : Fin (m.unop.len + 1)}
    (c : homotopyGroup (n + 1) σ i) (v : (sphere.{u} (n + 1)) _⦋0⦌) :
    ((evaluationAt σ v).app i).hom c.1 = 0 := by
  refine Eq.trans ?_ (RingHom.mem_ker.1 c.2)
  obtain ⟨f, hf⟩ : ∃ f : sphere.{u} (n + 1) ⟶ (space σ i).obj, classOf _ f = c.1 :=
    classOf_surjective _ c.1
  refine (congrArg (evaluateClass v) hf.symm).trans
    (Eq.trans ?_ (congrArg (evaluateClass (basePoint.{u} (n + 1))) hf))
  exact (evaluateClass_classOf v f).trans ((congrArg (mapπ₀ f) (π₀_sphere n v)).symm.trans
    (evaluateClass_classOf (basePoint.{u} (n + 1)) f).symm)

/-- The homotopy groups of positive degree of an animated algebra vanish exactly when those of its
space at a point over `0` do: the components of the iterated loop spaces. -/
theorem subsingleton_homotopyGroup_iff_loopSpaces (i : Fin (m.unop.len + 1))
    (z : (space σ i).obj _⦋0⦌) (hz : π₀.mk z = (0 : (piZeroChain σ).obj i)) :
    (∀ n, Subsingleton (homotopyGroup (n + 1) σ i)) ↔
      ∀ n, Subsingleton (PointedSSet.homotopyGroup
        (Under.mk ((space σ i).obj.unitHomEquiv.symm z)) (n + 1)).X := by
  refine ⟨fun h n => ?_, fun h n => subsingleton_of_forall_eq 0 fun c => ?_⟩
  · refine subsingleton_homotopyGroup_of_fillers n z fun d s hs => ?_
    let c : homotopyGroup d σ i := ⟨classOf _ s, RingHom.mem_ker.2
      ((evaluateClass_classOf (basePoint.{u} d) s).trans ((hs _).trans hz))⟩
    refine (homotopyGroup_eq_zero_iff σ c rfl).1 ?_
    cases d with
    | zero =>
      refine (zeroGroupEquiv σ i).injective (Eq.trans ?_ (map_zero _).symm)
      exact (evaluateClass_classOf (endPoint 1) s).trans ((hs _).trans hz)
    | succ d => exact (h d).elim _ _
  · obtain ⟨f, hf⟩ : ∃ f : sphere.{u} (n + 1) ⟶ (space σ i).obj, classOf _ f = c.1 :=
      classOf_surjective _ c.1
    refine (homotopyGroup_eq_zero_iff σ c hf).2
      (exists_filler_of_subsingleton_homotopyGroup (n + 1) z h f fun v => ?_)
    exact (evaluateClass_classOf v f).symm.trans ((congrArg (evaluateClass v) hf).trans
      ((evaluationAt_homotopyGroup σ c v).trans hz.symm))

end FurtherTheory.HomotopyAlgebra

end
