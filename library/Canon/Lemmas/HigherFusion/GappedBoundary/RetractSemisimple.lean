/-
Semisimplicity of a linear category whose identity is a retract of a sum of functors that
factor through semisimple categories.
-/
import Canon.Lemmas.SemisimpleAbelian.Indecomposable
import Canon.Lemmas.TensorCat.VecFusion
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Retracts of functors through semisimple categories

Let `C` be a linear category with finitely many functors `E i : C ⥤ D` and `G i : D ⥤ C` and
natural families `s i X : X ⟶ G i (E i X)`, `p i X : G i (E i X) ⟶ X` with
`∑ i, s i X ≫ p i X = 𝟙 X`. This is how the duality of a 2-dualizable linear category writes
its identity functor. The file shows that `C` inherits regularity, finite morphism spaces and
generators from `D`, so that, with `D` the category of finite-dimensional vector spaces, `C`
is a semisimple finite abelian category.

* `HigherFusion.exists_regular_of_retract`
* `HigherFusion.finite_hom_of_retract`
* `HigherFusion.exists_generator_of_retract`
* `HigherFusion.isFiniteAbelian_and_isSemisimple_of_retract_cover`
* `HigherFusion.isFiniteAbelian_and_isSemisimple_of_retract`
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v v' u u'

section Retract

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  {ι : Type*} [Fintype ι] {E : ι → C ⥤ D} {G : ι → D ⥤ C}
  (s : ∀ i, 𝟭 C ⟶ E i ⋙ G i) (p : ∀ i, E i ⋙ G i ⟶ 𝟭 C)

/-- If the identity of `C` is a retract of a finite sum of functors through a category with
regular morphisms, every morphism of `C` is regular. -/
theorem exists_regular_of_retract (hsp : ∀ X : C, ∑ i, (s i).app X ≫ (p i).app X = 𝟙 X)
    (hreg : ∀ {X Y : D} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f) {X Y : C} (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f := by
  choose h hh using fun i => hreg ((E i).map f)
  refine ⟨∑ i, (s i).app Y ≫ (G i).map (h i) ≫ (p i).app X, ?_⟩
  have hkey : ∀ i, f ≫ ((s i).app Y ≫ (G i).map (h i) ≫ (p i).app X) ≫ f =
      f ≫ (s i).app Y ≫ (p i).app Y := by
    intro i
    have hs := (s i).naturality f
    have hp := (p i).naturality f
    simp only [Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj] at hs hp
    calc f ≫ ((s i).app Y ≫ (G i).map (h i) ≫ (p i).app X) ≫ f
        = (f ≫ (s i).app Y) ≫ (G i).map (h i) ≫ (p i).app X ≫ f := by
          simp only [Category.assoc]
      _ = ((s i).app X ≫ (G i).map ((E i).map f)) ≫ (G i).map (h i) ≫
            (G i).map ((E i).map f) ≫ (p i).app Y := by
          rw [hs, ← hp]
      _ = (s i).app X ≫ (G i).map ((E i).map f ≫ h i ≫ (E i).map f) ≫ (p i).app Y := by
          simp only [Functor.map_comp, Category.assoc]
      _ = f ≫ (s i).app Y ≫ (p i).app Y := by
          rw [hh i, ← Category.assoc, ← Category.assoc, hs]
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_congr rfl fun i _ => hkey i,
    ← Preadditive.comp_sum, hsp Y, Category.comp_id]

/-- If the identity of `C` is a retract of a finite sum of additive functors through a category
in which every object is covered by copies of `d`, then every non-zero object of `C` receives
a non-zero morphism from some `G i d`. -/
theorem exists_generator_of_retract [Preadditive D] [∀ i, (G i).Additive]
    (hsp : ∀ X : C, ∑ i, (s i).app X ≫ (p i).app X = 𝟙 X) {d : D}
    (hcov : ∀ X : D, ∃ (n : ℕ) (a : Fin n → (d ⟶ X)) (b : Fin n → (X ⟶ d)),
      ∑ t, b t ≫ a t = 𝟙 X) {X : C} (hX : 𝟙 X ≠ 0) :
    ∃ (i : ι) (f : (G i).obj d ⟶ X), f ≠ 0 := by
  by_contra! hcon
  refine hX ((hsp X).symm.trans (Finset.sum_eq_zero fun i _ => ?_))
  obtain ⟨n, a, b, hab⟩ := hcov ((E i).obj X)
  have h1 : (G i).map (∑ t, b t ≫ a t) ≫ (p i).app X = 0 := by
    rw [Functor.map_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [Functor.map_comp, Category.assoc, hcon i ((G i).map (a t) ≫ (p i).app X), comp_zero]
  rw [hab, CategoryTheory.Functor.map_id, Category.id_comp] at h1
  rw [h1, comp_zero]

variable (k : Type w) [Field k] [Linear k C] [Preadditive D] [Linear k D]

/-- If the identity of `C` is a retract of a finite sum of functors `E i ⋙ G i` with linear
`E i` into a category with finite-dimensional morphism spaces, then `C` has
finite-dimensional morphism spaces. -/
theorem finite_hom_of_retract [∀ i, (E i).Additive] [∀ i, (E i).Linear k]
    (hsp : ∀ X : C, ∑ i, (s i).app X ≫ (p i).app X = 𝟙 X)
    (hfin : ∀ X Y : D, Module.Finite k (X ⟶ Y)) (X Y : C) : Module.Finite k (X ⟶ Y) := by
  have := fun i => hfin ((E i).obj X) ((E i).obj Y)
  refine FiniteDimensional.of_injective
    (LinearMap.pi fun i => (E i).mapLinearMap k : (X ⟶ Y) →ₗ[k] ∀ i, (E i).obj X ⟶ (E i).obj Y)
    fun f g hfg => ?_
  have hrec : ∀ t : X ⟶ Y, t = ∑ i, (s i).app X ≫ (G i).map ((E i).map t) ≫ (p i).app Y := by
    intro t
    conv_lhs => rw [← Category.comp_id t, ← hsp Y, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (reassoc_of% (s i).naturality t) ((p i).app Y)
  rw [hrec f, hrec g]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrFun hfg i
  change (E i).map f = (E i).map g at this
  rw [this]

end Retract

/-- A category with finite biproducts and split idempotents whose identity is a retract of a
finite sum of linear functors through a locally finite semisimple category covered by copies of
one object is a semisimple finite abelian category. -/
theorem isFiniteAbelian_and_isSemisimple_of_retract_cover (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
    [IsIdempotentComplete C] {V : Type u'} [Category.{v'} V] [Preadditive V] [Linear k V]
    [IsLocallyFinite k V] [IsSemisimple V] {d : V}
    (hcov : ∀ X : V, ∃ (n : ℕ) (a : Fin n → (d ⟶ X)) (b : Fin n → (X ⟶ d)),
      ∑ t, b t ≫ a t = 𝟙 X)
    {ι : Type*} [Fintype ι] (E : ι → C ⥤ V) (G : ι → V ⥤ C)
    [∀ i, (E i).Additive] [∀ i, (E i).Linear k] [∀ i, (G i).Additive]
    (s : ∀ i, 𝟭 C ⟶ E i ⋙ G i) (p : ∀ i, E i ⋙ G i ⟶ 𝟭 C)
    (hsp : ∀ X : C, ∑ i, (s i).app X ≫ (p i).app X = 𝟙 X) :
    IsFiniteAbelian k C ∧ IsSemisimple C := by
  have hreg : ∀ {X Y : C} (f : X ⟶ Y), ∃ g : Y ⟶ X, f ≫ g ≫ f = f := fun f =>
    exists_regular_of_retract s p hsp
      (fun g => SemisimpleAbelian.exists_regular_of_isSemisimple k g) f
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) :=
    finite_hom_of_retract s p k hsp fun X Y => IsLocallyFinite.finite_hom X Y
  exact ⟨SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin (fun i => (G i).obj d)
    fun A hA => exists_generator_of_retract s p hsp hcov hA,
    SemisimpleAbelian.isSemisimple_of_regular k hreg fun X => hfin X X⟩

/-- Every finite-dimensional vector space is covered by copies of the line. -/
theorem exists_cover_fgModuleCat (k : Type w) [Field k] (X : FGModuleCat.{w} k) :
    ∃ (n : ℕ) (a : Fin n → (FGModuleCat.of k k ⟶ X)) (b : Fin n → (X ⟶ FGModuleCat.of k k)),
      ∑ t, b t ≫ a t = 𝟙 X := by
  let B := Module.finBasis k X.obj
  refine ⟨Module.finrank k X.obj,
    fun t => FGModuleCat.ofHom (LinearMap.toSpanSingleton k _ (B t)),
    fun t => FGModuleCat.ofHom (B.coord t), ?_⟩
  apply (forget₂ (FGModuleCat.{w} k) (ModuleCat.{w} k)).map_injective
  rw [Functor.map_sum, CategoryTheory.Functor.map_id]
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  exact B.sum_repr x

/-- A category with finite biproducts and split idempotents whose identity is a retract of a
finite sum of linear functors through finite-dimensional vector spaces is a semisimple finite
abelian category. -/
theorem isFiniteAbelian_and_isSemisimple_of_retract (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [HasFiniteBiproducts C]
    [IsIdempotentComplete C] {ι : Type*} [Fintype ι] (E : ι → C ⥤ FGModuleCat.{w} k)
    (G : ι → FGModuleCat.{w} k ⥤ C) [∀ i, (E i).Additive] [∀ i, (E i).Linear k]
    [∀ i, (G i).Additive] (s : ∀ i, 𝟭 C ⟶ E i ⋙ G i) (p : ∀ i, E i ⋙ G i ⟶ 𝟭 C)
    (hsp : ∀ X : C, ∑ i, (s i).app X ≫ (p i).app X = 𝟙 X) :
    IsFiniteAbelian k C ∧ IsSemisimple C :=
  haveI := fgModuleCat_isFiniteAbelian (k := k)
  haveI := fgModuleCat_isSemisimple (k := k)
  isFiniteAbelian_and_isSemisimple_of_retract_cover k (exists_cover_fgModuleCat k) E G s p hsp

end HigherFusion
