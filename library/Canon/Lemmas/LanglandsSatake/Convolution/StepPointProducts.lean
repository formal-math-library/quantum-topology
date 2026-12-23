/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.PointClass
import Canon.Lemmas.LanglandsSatake.Convolution.StepLifts

/-!
# The products with the point of the step, read by inverse images

On the modules of the window `(0, c)` the lift is, naturally, the inverse image along the lattice of
a graph.  So the product of the point at the unit with the inverse image is the direct image along
the section, and a class into the point gives classes from the products with delta to the
products with the point through which the classes of the step lift.

## Main results

* `LanglandsSatake.nonempty_pointProduct_pullback_iso`
* `LanglandsSatake.exists_comp_eq_stepPoint_pullback`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry (ArcGroup JetAlgebra)

namespace LanglandsSatake

section Formal

universe w₃ v₂ v₃ u₂ u₃

variable {C₂ : Type u₂} [Category.{v₂} C₂] {D : Type u₃} [Category.{v₃} D] [Abelian D]
  [HasExt.{w₃} D]

/-- Lifts along a class out of isomorphic objects are lifts along the class followed by the image
of an isomorphism. -/
theorem exists_comp_eq_comp_map_of_iso (F : C₂ ⥤ D) {Y Y' : C₂} (m : Y ⟶ Y') [IsIso m]
    {P P' Q : D} (e : P' ≅ P) {n p q : ℕ} {a : Abelian.Ext.{w₃} Q (F.obj Y) p} (h : n + p = q)
    (hlift : ∀ χ : Abelian.Ext.{w₃} P' (F.obj Y) q,
      ∃ φ : Abelian.Ext.{w₃} P' Q n, φ.comp a h = χ)
    (χ : Abelian.Ext.{w₃} P (F.obj Y') q) :
    ∃ φ : Abelian.Ext.{w₃} P Q n,
      φ.comp (a.comp (Abelian.Ext.mk₀ (F.map m)) (add_zero p)) h = χ := by
  obtain ⟨φ, hφ⟩ := hlift ((Abelian.Ext.mk₀ e.hom).comp
    (χ.comp (Abelian.Ext.mk₀ (F.map (inv m))) (add_zero q)) (zero_add q))
  refine ⟨(Abelian.Ext.mk₀ e.inv).comp φ (zero_add n), ?_⟩
  rw [Abelian.Ext.comp_assoc _ _ _ (zero_add n) h (by omega),
    ← Abelian.Ext.comp_assoc_of_third_deg_zero φ, hφ,
    Abelian.Ext.comp_assoc_of_third_deg_zero, Abelian.Ext.comp_assoc_of_third_deg_zero,
    Abelian.Ext.mk₀_comp_mk₀, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
    Abelian.Ext.comp_mk₀_id, Abelian.Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id,
    Abelian.Ext.mk₀_id_comp]

end Formal

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient_prod
  smooth_graphAmbient SheafOfModules.hasExt smooth_rationalPoint
  enoughInjectives_differentialOperatorSheaf

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) (c : ℕ)
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}

/-- The functions at the graph of the unit of the jets. -/
abbrev stepPointModule :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c (c + 1))) :=
  (pushforwardDModule (stepBasePoint ρ c)).obj
    (structureModule (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))))

/-- The lift of delta at the window `(c, c + 1)`. -/
abbrev stepDeltaModule :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c (c + 1))) :=
  (graphLift ρ c (c + 1)).obj ((pushforwardDModule (ρ.loopPoint (K := k) (c + 1) 1)).obj
    (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj)

/-- **The product of the point with the inverse image is the direct image along the section.** -/
theorem nonempty_pointProduct_pullback_iso (hA : windowModules ρ P 0 c A)
    (l : (windowModules ρ P 0 c).ι ⋙ graphLift ρ 0 c ≅
      (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c)) :
    Nonempty (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
        (stepPointModule ρ c)).obj ((modulePullback (graphLattice ρ 0 c)).obj A) ≅
      (pushforwardDModule (stepPoint ρ c)).obj A) := by
  obtain ⟨e⟩ := nonempty_pointProduct_iso ρ c P hA
  exact ⟨((externalProduct _ _).obj _).mapIso (l.app ⟨A, hA⟩).symm ≪≫ e⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- **The classes of the step lift along a class into the point**, on the products with the lift
of a module, followed by the comparison of the lift with the inverse image. -/
theorem exists_comp_eq_stepPoint_pullback
    (l : (windowModules ρ P 0 c).ι ⋙ graphLift ρ 0 c ≅
      (windowModules ρ P 0 c).ι ⋙ modulePullback (graphLattice ρ 0 c))
    (κ : Abelian.Ext (stepDeltaModule ρ c) (stepPointModule ρ c) (jetsDimension k H (2 * c)))
    (A : (windowModules ρ P 0 c).FullSubcategory)
    (hκ : Function.Injective fun f : A.obj ⟶ A.obj =>
      (Abelian.Ext.mk₀ (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
        (stepDeltaModule ρ c)).map ((graphLift ρ 0 c).map f))).comp
        (κ.mapExactFunctor ((externalProduct (graphAmbient ρ c (c + 1))
          (graphAmbient ρ 0 c)).flip.obj ((graphLift ρ 0 c).obj A.obj)))
        (zero_add (jetsDimension k H (2 * c))))
    {n : ℕ} (hn : n + jetsDimension k H (2 * c) = stepDimension ρ c)
    (χ : Abelian.Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((pushforwardDModule (ρ.ambientInclusion c k) ⋙
          modulePullback (graphLattice ρ 0 (c + 1))).obj A.obj))
        (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          (stepPointModule ρ c)).obj ((modulePullback (graphLattice ρ 0 c)).obj A.obj))
        (stepDimension ρ c)) :
    ∃ φ : Abelian.Ext ((modulePullback (graphComp ρ 0 c (c + 1))).obj
        ((pushforwardDModule (ρ.ambientInclusion c k) ⋙
          modulePullback (graphLattice ρ 0 (c + 1))).obj A.obj))
        (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          (stepDeltaModule ρ c)).obj ((graphLift ρ 0 c).obj A.obj)) n,
      φ.comp ((κ.mapExactFunctor ((externalProduct (graphAmbient ρ c (c + 1))
          (graphAmbient ρ 0 c)).flip.obj ((graphLift ρ 0 c).obj A.obj))).comp
        (Abelian.Ext.mk₀ (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          (stepPointModule ρ c)).map (l.hom.app A))) (add_zero _)) hn = χ := by
  have := isIso_graphLattice_zero ρ (c + 1)
  have hΔ : stepDeltaModule ρ c = (graphLift ρ c (c + 1)).obj
      ((pushforwardDModule (ρ.loopPoint (K := k) (c + 1) 1)).obj (DModule.structureSheaf
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj) := rfl
  revert κ χ
  rw [hΔ]
  intro κ hκ χ
  obtain ⟨e⟩ := nonempty_includedLift_iso P ρ c A.property
  obtain ⟨l₁⟩ := nonempty_graphLift_zero_iso ρ (c + 1) (windowModules ρ P 0 (c + 1))
    fun M h => h.2.1.isZeroOn_compl
  exact exists_comp_eq_comp_map_of_iso
    ((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj (stepPointModule ρ c))
    (l.hom.app A) ((modulePullback (graphComp ρ 0 c (c + 1))).mapIso
      (e.symm ≪≫ l₁.app ⟨_, windowModules_pushforward hG P ρ c A.property⟩)) hn
    (exists_comp_eq_deltaProductLeft hG P ρ c A.property hn _ hκ) χ

end LanglandsSatake

end
