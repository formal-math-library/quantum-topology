import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Products with classes and base change

Let a functor `U` commute with endofunctors `T` of its source and its target. A map `U K ⟶ T (U K)`,
for example the product with a class of degree two with values in a twist, and a map `T K ⟶ K'` give
a map `U K ⟶ U K'`. Such maps are natural, and they are compatible with base change for the right
adjoint of `U`.

## Main definitions

* `FurtherNotions.WebsterWilliamson.twistedClass t c τ`: the map `U K ⟶ U K'`.
* `FurtherNotions.WebsterWilliamson.adjointTwist adj t K`: the map `T (V K) ⟶ V (T K)` for the right
  adjoint `V` of `U`.

## Main results

* `FurtherNotions.WebsterWilliamson.map_comp_twistedClass`: the maps are natural.
* `FurtherNotions.WebsterWilliamson.comp_map_twistedClass`: base change.
-/

open CategoryTheory

namespace FurtherNotions.WebsterWilliamson

variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D} {T : C ⥤ C} {T' : D ⥤ D}
  (t : T ⋙ U ≅ U ⋙ T')

section Class

variable {K K' L L' : C}

/-- The map of the values of a functor that a map to a twist gives. -/
def twistedClass (c : U.obj K ⟶ T'.obj (U.obj K)) (τ : T.obj K ⟶ K') : U.obj K ⟶ U.obj K' :=
  c ≫ t.inv.app K ≫ U.map τ

/-- The maps are natural. -/
theorem map_comp_twistedClass {c : U.obj K ⟶ T'.obj (U.obj K)} {d : U.obj L ⟶ T'.obj (U.obj L)}
    {τ : T.obj K ⟶ K'} {σ : T.obj L ⟶ L'} {g : K ⟶ L} {g' : K' ⟶ L'}
    (h : U.map g ≫ d = c ≫ T'.map (U.map g)) (h' : T.map g ≫ σ = τ ≫ g') :
    U.map g ≫ twistedClass t d σ = twistedClass t c τ ≫ U.map g' := by
  have h₁ := congrArg U.map h'
  rw [Functor.map_comp, Functor.map_comp] at h₁
  rw [twistedClass, twistedClass, reassoc_of% h, Category.assoc, Category.assoc, ← h₁]
  exact congrArg (c ≫ ·) (t.inv.naturality_assoc g (U.map σ))

/-- The maps followed by a map to another object. -/
theorem twistedClass_comp {M M' : D} {c : U.obj K ⟶ T'.obj (U.obj K)} {d : M ⟶ T'.obj M}
    {τ : T.obj K ⟶ K'} {σ : T'.obj M ⟶ M'} {i : U.obj K ⟶ M} {i' : U.obj K' ⟶ M'}
    (h : i ≫ d = c ≫ T'.map i) (h' : U.map τ ≫ i' = t.hom.app K ≫ T'.map i ≫ σ) :
    twistedClass t c τ ≫ i' = i ≫ d ≫ σ := by
  rw [twistedClass, Category.assoc, Category.assoc, h', reassoc_of% h]
  exact congrArg (c ≫ ·) (Iso.inv_hom_id_app_assoc t K _)

end Class

variable {V : D ⥤ C} (adj : U ⊣ V)

/-- The map from a twist of a value of the right adjoint. -/
def adjointTwist (K : D) : T.obj (V.obj K) ⟶ V.obj (T'.obj K) :=
  adj.homEquiv _ _ (t.hom.app _ ≫ T'.map (adj.counit.app K))

theorem map_adjointTwist_comp_counit (K : D) :
    U.map (adjointTwist t adj K) ≫ adj.counit.app (T'.obj K) =
      t.hom.app _ ≫ T'.map (adj.counit.app K) :=
  (adj.homEquiv_counit _ _ _).symm.trans ((adj.homEquiv _ _).symm_apply_apply _)

theorem map_comp_adjointTwist {K : D} {M : C} (g : M ⟶ V.obj K) :
    T.map g ≫ adjointTwist t adj K =
      adj.homEquiv _ _ (t.hom.app M ≫ T'.map ((adj.homEquiv _ _).symm g)) := by
  refine (adj.homEquiv _ _).symm.injective ?_
  rw [Equiv.symm_apply_apply, adj.homEquiv_counit, adj.homEquiv_counit, Functor.map_comp,
    Category.assoc, map_adjointTwist_comp_counit, Functor.map_comp]
  exact t.hom.naturality_assoc g _

/-- Twists that are equivalences commute with the right adjoint. -/
instance [T.IsEquivalence] [T'.IsEquivalence] (K : D) : IsIso (adjointTwist t adj K) := by
  refine (isIso_iff_yoneda_map_bijective _).2 fun M ↦ ?_
  let e := T.objObjPreimageIso M
  have h₁ : Function.Bijective fun g : T.objPreimage M ⟶ V.obj K ↦ e.inv ≫ T.map g :=
    e.homFromEquiv.bijective.comp ((Functor.FullyFaithful.ofFullyFaithful T).map_bijective _ _)
  have h₂ : Function.Bijective fun g : T.objPreimage M ⟶ V.obj K ↦ e.inv ≫
      adj.homEquiv _ _ (t.hom.app _ ≫ T'.map ((adj.homEquiv _ _).symm g)) :=
    e.homFromEquiv.bijective.comp ((adj.homEquiv _ _).bijective.comp
      ((t.app _).symm.homFromEquiv.bijective.comp
        (((Functor.FullyFaithful.ofFullyFaithful T').map_bijective _ _).comp
          (adj.homEquiv _ _).symm.bijective)))
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  convert h₂ using 2 with g
  exact (Category.assoc _ _ _).trans (congrArg (e.inv ≫ ·) (map_comp_adjointTwist t adj g))

variable {E : Type*} [Category* E] {P Q : D ⥤ E} {V' : E ⥤ D} (adj' : P ⊣ V') {α : U ⋙ P ≅ U ⋙ Q}
  {β : V ⋙ U ≅ Q ⋙ V'} {T'' : E ⥤ E} (s : T' ⋙ P ≅ P ⋙ T'') (s' : T' ⋙ Q ≅ Q ⋙ T'') {K K' : D}

/-- **Base change** for the maps that a map to a twist gives, if the isomorphism of base change is
the canonical one. -/
theorem comp_map_twistedClass
    (hβ : ∀ K, P.map (β.hom.app K) ≫ adj'.counit.app _ = α.hom.app _ ≫ Q.map (adj.counit.app K))
    (hα : ∀ Y, P.map (t.hom.app Y) ≫ s.hom.app (U.obj Y) ≫ T''.map (α.hom.app Y) =
      α.hom.app (T.obj Y) ≫ Q.map (t.hom.app Y) ≫ s'.hom.app (U.obj Y))
    {c : U.obj (V.obj K) ⟶ T'.obj (U.obj (V.obj K))} {d : Q.obj K ⟶ T''.obj (Q.obj K)}
    (hc : α.hom.app (V.obj K) ≫ Q.map (adj.counit.app K) ≫ d = P.map c ≫ s.hom.app _ ≫
      T''.map (α.hom.app (V.obj K) ≫ Q.map (adj.counit.app K))) (τ : T'.obj K ⟶ K') :
    β.hom.app K ≫ V'.map (twistedClass s' d τ) =
      twistedClass t c (adjointTwist t adj K ≫ V.map τ) ≫ β.hom.app K' := by
  refine (adj'.homEquiv _ _).symm.injective ?_
  rw [adj'.homEquiv_counit, adj'.homEquiv_counit]
  have h₁ {M : E} (f : Q.obj K ⟶ M) : P.map (β.hom.app K) ≫ P.map (V'.map f) ≫
      adj'.counit.app M = α.hom.app _ ≫ Q.map (adj.counit.app K) ≫ f :=
    (congrArg (P.map (β.hom.app K) ≫ ·) (adj'.counit.naturality f)).trans ((reassoc_of% (hβ K)) f)
  have h₂ := α.hom.naturality (adjointTwist t adj K ≫ V.map τ)
  have h₃ := congrArg Q.map (map_adjointTwist_comp_counit t adj K)
  have h₄ := s'.inv.naturality (adj.counit.app K)
  have h₅ := congrArg Q.map (adj.counit.naturality τ)
  have h₆ : P.map (t.inv.app (V.obj K)) ≫ P.map (t.hom.app (V.obj K)) = 𝟙 _ := by
    rw [← P.map_comp, Iso.inv_hom_id_app]
    exact P.map_id _
  have h₇ : α.hom.app (T.obj (V.obj K)) ≫ Q.map (t.hom.app (V.obj K)) =
      P.map (t.hom.app _) ≫ s.hom.app _ ≫ T''.map (α.hom.app _) ≫ s'.inv.app _ := by
    rw [reassoc_of% hα (V.obj K), Iso.hom_inv_id_app]
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map, Functor.map_comp,
    Category.assoc] at h₂ h₃ h₄ h₅ hc
  rw [Functor.map_comp, Category.assoc, h₁, twistedClass, twistedClass, reassoc_of% hc]
  simp only [Functor.map_comp, Category.assoc]
  rw [hβ, reassoc_of% h₂, h₅, reassoc_of% h₃, reassoc_of% h₄, reassoc_of% h₇, reassoc_of% h₆]

end FurtherNotions.WebsterWilliamson
