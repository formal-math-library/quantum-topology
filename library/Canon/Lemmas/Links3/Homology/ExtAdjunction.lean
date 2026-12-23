/-
Extensions and adjoint exact functors.
-/
import Canon.Lemmas.Algebra.Homology.ExtNaturality

/-!
# Extensions and adjoint exact functors

* `Published3.mapExactFunctor_comp_functor`: the map on `Ext` of a composite of exact functors.
* `Published3.bijective_mapExactFunctor_comp_counit`: for adjoint exact functors `F ⊣ G` there is an
  isomorphism `Ext^n(X, G Y) ≅ Ext^n(F X, Y)`.
-/

namespace Published3

universe w w' w'' v v' v'' u u' u''

open CategoryTheory Abelian Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [EnoughProjectives C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D]

/-- The map on `Ext` of a composite of exact functors. -/
theorem mapExactFunctor_comp_functor {E : Type u''} [Category.{v''} E] [Abelian E] [HasExt.{w''} E]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits (F ⋙ G)] [PreservesFiniteColimits (F ⋙ G)] {X Y : C} {n : ℕ}
    (α : Ext X Y n) :
    (α.mapExactFunctor F).mapExactFunctor G = α.mapExactFunctor (F ⋙ G) := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 α
    simp [Ext.mapExactFunctor_mk₀]
  | succ n ih =>
    obtain ⟨L, P, f, g, w, hS, α', -, rfl⟩ := Ext.exists_extClass_comp α
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, ih]
    exact congrArg (Ext.comp · (α'.mapExactFunctor (F ⋙ G)) (add_comm 1 n))
      ((congrArg (Ext.mapExactFunctor G) (Ext.mapExactFunctor_extClass F hS)).trans
        ((Ext.mapExactFunctor_extClass G (hS.map_of_exact F)).trans
          (Ext.mapExactFunctor_extClass (F ⋙ G) hS).symm))

/-- **Extensions and adjoint functors.** For adjoint exact functors `F ⊣ G` the map
`Ext^n(X, G Y) → Ext^n(F X, Y)` given by `F` and the counit is bijective. -/
theorem bijective_mapExactFunctor_comp_counit [EnoughProjectives D] {F : C ⥤ D} {G : D ⥤ C}
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G) (X : C) (Y : D) (n : ℕ) :
    Function.Bijective fun y : Ext X (G.obj Y) n =>
      (y.mapExactFunctor F).comp (Ext.mk₀ (adj.counit.app Y)) (add_zero n) := by
  have := comp_preservesFiniteLimits F G
  have := comp_preservesFiniteColimits F G
  have := comp_preservesFiniteLimits G F
  have := comp_preservesFiniteColimits G F
  refine Function.bijective_iff_has_inverse.2 ⟨fun z =>
    (Ext.mk₀ (adj.unit.app X)).comp (z.mapExactFunctor G) (zero_add n), fun y => ?_, fun z => ?_⟩
  · have h := Ext.mapExactFunctor_natTrans adj.unit y
    rw [Ext.mapExactFunctor_id] at h
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, mapExactFunctor_comp_functor]
    rw [← Ext.comp_assoc_of_third_deg_zero, ← h, Ext.comp_assoc_of_third_deg_zero]
    refine (congrArg (y.comp · (add_zero n)) (Ext.mk₀_comp_mk₀ _ _)).trans ?_
    rw [adj.right_triangle_components, Ext.comp_mk₀_id]
  · have h := Ext.mapExactFunctor_natTrans adj.counit z
    rw [Ext.mapExactFunctor_id] at h
    simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, mapExactFunctor_comp_functor]
    rw [Ext.comp_assoc_of_third_deg_zero]
    refine (congrArg (Ext.comp _ · (zero_add n)) h).trans ?_
    rw [Ext.mk₀_comp_mk₀_assoc, adj.left_triangle_components, Ext.mk₀_id_comp]

end Published3
