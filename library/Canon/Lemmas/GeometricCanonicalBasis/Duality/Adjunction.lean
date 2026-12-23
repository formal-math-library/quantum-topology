import Mathlib.CategoryTheory.Functor.FullyFaithful

/-!
# A criterion for bijections between the morphisms to two functors

Let `F : C ⥤ D` and `G : D ⥤ C` be functors, for example the direct and the inverse image along a
projective line bundle. A morphism `e : F (G N) ⟶ S N`, such as a projection to a direct summand,
maps the morphisms `K ⟶ G N` to the morphisms `F K ⟶ S N`. This is a bijection as soon as two
composites like those in the triangle identities of an adjunction are isomorphisms.

All hypotheses are about the two objects `K` and `N`, since the isomorphisms in question do not
exist for all sheaves.

## Main results

* `bijective_map_comp`: the bijection.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

open CategoryTheory Category

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C} {T : C ⥤ C} {S : D ⥤ D}
  {K : C} {N : D}

/-- Let `e`, `e'` and `e''` be the components of a natural transformation `G ⋙ F ⟶ S` at `N`, `S N`
and `F K`, and let `η` and `η'` be the components of a natural transformation `T ⟶ F ⋙ G` at `K` and
`G N`. If the composite `T (G N) ⟶ G (F (G N)) ⟶ G (S N)` is an isomorphism and the composite
`F (T K) ⟶ F (G (F K)) ⟶ S (F K)` an epimorphism, then composition with `e` is a bijection from the
morphisms `K ⟶ G N` to the morphisms `F K ⟶ S N`. -/
theorem bijective_map_comp {e : F.obj (G.obj N) ⟶ S.obj N}
    {e' : F.obj (G.obj (S.obj N)) ⟶ S.obj (S.obj N)}
    {e'' : F.obj (G.obj (F.obj K)) ⟶ S.obj (F.obj K)}
    (he : ∀ g : F.obj K ⟶ S.obj N, F.map (G.map g) ≫ e' = e'' ≫ S.map g)
    {η : T.obj K ⟶ G.obj (F.obj K)} {η' : T.obj (G.obj N) ⟶ G.obj (F.obj (G.obj N))}
    (hη : ∀ h : K ⟶ G.obj N, T.map h ≫ η' = η ≫ G.map (F.map h))
    (h₁ : IsIso (η' ≫ G.map e)) (h₂ : Epi (F.map η ≫ e''))
    (hT : Function.Bijective (T.map : (K ⟶ G.obj N) → _))
    (hS : Function.Injective (S.map : (F.obj K ⟶ S.obj N) → _)) :
    Function.Bijective fun h : K ⟶ G.obj N => F.map h ≫ e := by
  have key (h : K ⟶ G.obj N) : T.map h ≫ η' ≫ G.map e = η ≫ G.map (F.map h ≫ e) := by
    rw [← assoc, hη, assoc, ← G.map_comp]
  constructor
  · intro h h' hh
    refine hT.1 ?_
    rw [← cancel_mono (η' ≫ G.map e), key, key]
    exact congrArg (fun g => η ≫ G.map g) hh
  · intro g
    obtain ⟨h, hh⟩ := hT.2 (η ≫ G.map g ≫ inv (η' ≫ G.map e))
    refine ⟨h, hS ?_⟩
    have h3 : η ≫ G.map (F.map h ≫ e) = η ≫ G.map g := by
      rw [← key, hh, assoc, assoc, IsIso.inv_hom_id, comp_id]
    have h4 (g : F.obj K ⟶ S.obj N) : (F.map η ≫ e'') ≫ S.map g = F.map (η ≫ G.map g) ≫ e' := by
      rw [assoc, ← he, F.map_comp, assoc]
    rw [← cancel_epi (F.map η ≫ e''), h4, h4, h3]

end ComparisonTheorems.GeometricCanonicalBasis
