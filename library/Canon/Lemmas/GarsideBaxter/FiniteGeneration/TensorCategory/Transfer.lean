/-
Finite generation of the Ext algebra of a tensor category of modules over a Hopf algebra.
-/
import Canon.Lemmas.Algebra.Homology.ExtAlgebraFunctorial
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Bridge
import Canon.TensorCat.UnitExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-!
# Finite generation for a tensor category of modules

Let `F` be an exact, full and faithful `k`-linear functor from a multitensor category `C` with
enough projectives to the modules over a Hopf algebra `H`, which keeps projectives, sends the unit
object to the trivial module and turns `- ⊗ X` into `- ⊗ F X`.  If `H` has finite cohomology then
both conclusions of the Etingof–Ostrik conjecture hold for `C`.

* `GarsideBaxter.FiniteGeneration.bijective_mapTo`: an exact, full and faithful functor keeping
  projectives gives isomorphisms of Yoneda algebras.
* `GarsideBaxter.FiniteGeneration.HasFiniteCohomology.finiteType_unitExtAlgebra`: the Ext algebra
  of the unit object is finitely generated.
* `GarsideBaxter.FiniteGeneration.HasFiniteCohomology.exists_generators_over_unitExtAlgebra`:
  `Ext^•(X, X)` is finite over it when `F X` is finite-dimensional.
-/

noncomputable section

universe t w w' v v' u u'

open CategoryTheory Abelian Limits MonoidalCategory
open scoped ModuleCat

namespace GarsideBaxter.FiniteGeneration

section Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughProjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]
  (k : Type t) [CommRing k] [Linear k C] [Linear k D]
  {F G : C ⥤ D} [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [G.Linear k] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Naturally isomorphic exact functors give the same homomorphism of Yoneda algebras. -/
theorem mapTo_congr (τ : F ≅ G) {X : C} {Y : D} (e : G.obj X ≅ Y) :
    ExtAlgebra.mapTo k F (τ.app X ≪≫ e) = ExtAlgebra.mapTo k G e := by
  refine ExtAlgebra.algHom_ext k fun n f => ?_
  rw [ExtAlgebra.mapTo_of, ExtAlgebra.mapTo_of]
  congr 1
  rw [Iso.trans_hom, Iso.trans_inv, Iso.app_hom, Iso.app_inv,
    ← Ext.mk₀_comp_mk₀ (τ.hom.app X) e.hom,
    ← Ext.comp_assoc_of_third_deg_zero (f.mapExactFunctor F),
    Ext.mapExactFunctor_natTrans τ.hom f, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- An exact, full and faithful functor that keeps projectives gives an isomorphism of Yoneda
algebras. -/
theorem bijective_mapTo [F.Full] [F.Faithful] [F.PreservesProjectiveObjects] {X : C} {Y : D}
    (e : F.obj X ≅ Y) : Function.Bijective (ExtAlgebra.mapTo k F e) := by
  have hc : ∀ n, Function.Bijective (ExtAlgebra.mapToComponent k F e n).toAddMonoidHom := by
    intro n
    let m : Ext X X n → Ext Y Y n := fun f => (Ext.mk₀ e.inv).comp
      ((f.mapExactFunctor F).comp (Ext.mk₀ e.hom) (add_zero n)) (zero_add n)
    show Function.Bijective m
    have h₁ := F.mapExt_bijective_of_preservesProjectiveObjects X X n
    refine ((Equiv.mk (fun g : Ext (F.obj X) (F.obj X) n => (Ext.mk₀ e.inv).comp
      (g.comp (Ext.mk₀ e.hom) (add_zero n)) (zero_add n))
      (fun g : Ext Y Y n => (Ext.mk₀ e.hom).comp
        (g.comp (Ext.mk₀ e.inv) (add_zero n)) (zero_add n)) (fun g => ?_) fun g => ?_).bijective
      ).comp h₁
    · simp
    · simp
  refine bijective_of_map_of _ _ (fun n f => ?_) hc
  rw [ExtAlgebra.mapTo_of]
  rfl

end Functor

section Modules

variable {k H : Type u'} [Field k] [Ring H] [HopfAlgebra k H]
  {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughProjectives C] [Linear k C]
  [MonoidalCategory C]
  (F : C ⥤ ModuleCat.{u'} H) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] [F.Full] [F.Faithful] [F.PreservesProjectiveObjects]

include F in
/-- A category of modules over a Hopf algebra with finite cohomology has a finitely generated
Ext algebra of the unit object. -/
theorem HasFiniteCohomology.finiteType_unitExtAlgebra (h : HasFiniteCohomology k H)
    (e : F.obj (𝟙_ C) ≅ Bialgebra.trivialModule k H) :
    Algebra.FiniteType k (ExtAlgebra (𝟙_ C)) :=
  h.finiteType.equiv (AlgEquiv.ofBijective _ (bijective_mapTo k e)).symm

include F in
/-- In a category of modules over a Hopf algebra with finite cohomology the self-extensions of an
object with a finite-dimensional module are finite over the Ext algebra of the unit object. -/
theorem HasFiniteCohomology.exists_generators_over_unitExtAlgebra [TensorCat.IsMultitensor k C]
    (h : HasFiniteCohomology k H) (e : F.obj (𝟙_ C) ≅ Bialgebra.trivialModule k H) (X : C)
    [FiniteDimensional k (F.obj X)]
    (τ : tensorRight X ⋙ F ≅ F ⋙ Bialgebra.tensorRightFunctor k (F.obj X)) :
    ∃ (m : ℕ) (g : Fin m → ExtAlgebra X), ∀ x : ExtAlgebra X,
      ∃ a : Fin m → ExtAlgebra (𝟙_ C), x = ∑ i, TensorCat.unitExtAction k X (a i) * g i := by
  have : MonoidalPreadditive C := TensorCat.IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k C := TensorCat.IsMultitensor.monoidalLinear
  have := (TensorCat.preservesFiniteLimits_and_colimits_tensorRight k X).1
  have := (TensorCat.preservesFiniteLimits_and_colimits_tensorRight k X).2
  let T := Bialgebra.tensorRightFunctor k (F.obj X)
  have : (F ⋙ T).Linear k := inferInstance
  have := comp_preservesFiniteLimits F T
  have := comp_preservesFiniteColimits F T
  have := comp_preservesFiniteLimits (tensorRight X) F
  have := comp_preservesFiniteColimits (tensorRight X) F
  let t := T.mapIso e ≪≫ Bialgebra.trivialTensorIso k (F.obj X)
  let s : F.obj X ≅ F.obj X := (F.mapIso (λ_ X)).symm ≪≫ τ.app (𝟙_ C) ≪≫ t
  let φ := ExtAlgebra.mapTo k F e
  let ψ := ExtAlgebra.mapTo k F s
  have hsq : ∀ a, ψ (TensorCat.unitExtAction k X a) = Bialgebra.extAction (F.obj X) (φ a) := by
    rw [unitExtAction_eq_mapTo, extAction_eq_mapTo]
    refine AlgHom.congr_fun (?_ : ψ.comp (ExtAlgebra.mapTo k (tensorRight X) (λ_ X)) =
      (ExtAlgebra.mapTo k T (Bialgebra.trivialTensorIso k (F.obj X))).comp φ)
    rw [ExtAlgebra.mapTo_comp, ExtAlgebra.mapTo_comp, ← mapTo_congr k τ t]
    congr 1
    ext : 1
    simp [s, T, t]
  obtain ⟨m, g, hg⟩ := h.exists_generators (F.obj X)
  choose g' hg' using fun i => (bijective_mapTo k s).2 (g i)
  refine ⟨m, g', fun x => ?_⟩
  obtain ⟨a, ha⟩ := hg (ψ x)
  choose a' ha' using fun i => (bijective_mapTo k e).2 (a i)
  refine ⟨a', (bijective_mapTo k s).1 ?_⟩
  change ψ x = _
  rw [ha, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ = ψ _
  rw [map_mul, hsq, ha']
  exact congrArg _ (hg' i).symm

end Modules

end GarsideBaxter.FiniteGeneration

end
