/-
Associativity of composites of bounded complexes.
-/
import Canon.Lemmas.FoamCategories.Complexes.Composite
import Mathlib.Algebra.Homology.BifunctorAssociator
import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Associativity of composites of bounded complexes

An additive functor carries a coproduct of a family with finite support to a coproduct
(`FoamCat.preservesColimit_of_isZero_of_finite`), so that for bounded cochain complexes the two
ways of composing three complexes along additive bifunctors are defined and, when the bifunctors
are associative up to a natural isomorphism, isomorphic
(`FoamCat.hasGoodTrifunctor₁₂Obj_of_isBounded`, `FoamCat.hasGoodTrifunctor₂₃Obj_of_isBounded`
feed Mathlib's `HomologicalComplex.mapBifunctorAssociator`).
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace FoamCat

section Preserves

variable {C : Type*} [Category C] [Preadditive C] {D : Type*} [Category D] [Preadditive D]
  (G : C ⥤ D) [G.Additive]

open scoped Classical in
/-- An additive functor preserves the coproduct of a family that is zero outside a finite set. -/
theorem preservesColimit_of_isZero_of_finite {J : Type*} (f : J → C) (s : Set J) (hs : s.Finite)
    (hf : ∀ j, j ∉ s → IsZero (f j)) : PreservesColimit (Discrete.functor f) G := by
  refine ⟨fun {c} hc => ⟨?_⟩⟩
  let p (j : J) : c.pt ⟶ f j :=
    Cofan.IsColimit.desc hc fun k => if h : k = j then eqToHom (by rw [h]) else 0
  have hp : ∀ j k, Cofan.inj c k ≫ p j = if h : k = j then eqToHom (by rw [h]) else 0 := by
    intro j k
    exact Cofan.IsColimit.fac hc _ k
  have htot : ∑ j ∈ hs.toFinset, p j ≫ Cofan.inj c j = 𝟙 c.pt := by
    refine Cofan.IsColimit.hom_ext hc _ _ fun k => ?_
    by_cases hk : k ∈ s
    · rw [Preadditive.comp_sum, Finset.sum_eq_single k
        (fun j _ hj => by rw [← Category.assoc, hp, dif_neg (Ne.symm hj), zero_comp])
        (fun h => absurd (hs.mem_toFinset.2 hk) h)]
      simp [reassoc_of% hp]
    · exact (hf k hk).eq_of_src _ _
  refine
    { desc := fun t => ∑ j ∈ hs.toFinset, G.map (p j) ≫ t.ι.app ⟨j⟩
      fac := fun t k => ?_
      uniq := fun t m hm => ?_ }
  · obtain ⟨k⟩ := k
    by_cases hk : k ∈ s
    · rw [Preadditive.comp_sum, Finset.sum_eq_single k
        (fun j _ hj => by
          rw [← Category.assoc]
          change (G.map (Cofan.inj c k) ≫ G.map (p j)) ≫ _ = 0
          rw [← G.map_comp, hp, dif_neg (Ne.symm hj), G.map_zero, zero_comp])
        (fun h => absurd (hs.mem_toFinset.2 hk) h)]
      change G.map (Cofan.inj c k) ≫ G.map (p k) ≫ _ = _
      rw [← Category.assoc, ← G.map_comp, hp]
      simp
    · exact (G.map_isZero (hf k hk)).eq_of_src _ _
  · rw [← Category.id_comp m]
    change 𝟙 (G.obj c.pt) ≫ m = _
    rw [← G.map_id, ← htot, G.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [G.map_comp, Category.assoc]
    exact congrArg (G.map (p j) ≫ ·) (hm ⟨j⟩)

end Preserves

section Trifunctor

variable {C₁ C₂ C₁₂ C₂₃ C₃ C₄ : Type*} [Category C₁] [Category C₂] [Category C₃] [Category C₄]
  [Category C₁₂] [Category C₂₃] [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
  [Preadditive C₁₂] [Preadditive C₂₃] [Preadditive C₄]
  (F₁₂ : C₁ ⥤ C₂ ⥤ C₁₂) [F₁₂.Additive] [∀ X, (F₁₂.obj X).Additive]
  (G : C₁₂ ⥤ C₃ ⥤ C₄) [G.Additive]
  (F : C₁ ⥤ C₂₃ ⥤ C₄) [∀ X, (F.obj X).Additive]
  (G₂₃ : C₂ ⥤ C₃ ⥤ C₂₃) [G₂₃.Additive] [∀ X, (G₂₃.obj X).Additive]
  [TotalComplexShape (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)]
  (K₁ : CochainComplex C₁ ℤ) (K₂ : CochainComplex C₂ ℤ) (K₃ : CochainComplex C₃ ℤ)

/-- Composition on the right with a term of the third complex commutes with the composite of the
first two, when these are bounded. -/
theorem hasGoodTrifunctor₁₂Obj_of_isBounded (h₁ : K₁.IsBounded) (h₂ : K₂.IsBounded) :
    HomologicalComplex.HasGoodTrifunctor₁₂Obj F₁₂ G K₁ K₂ K₃ (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) := by
  intro i₁₂ i₃
  have : ((Functor.flip G).obj (K₃.X i₃)).Additive :=
    ⟨fun {_ _ f g} => by simp⟩
  refine preservesColimit_of_isZero_of_finite ((Functor.flip G).obj (K₃.X i₃)) _
    {p | ¬ IsZero (K₁.X p.1.1) ∧ ¬ IsZero (K₂.X p.1.2)}
    (Set.Finite.preimage Subtype.val_injective.injOn (Set.Finite.prod h₁ h₂)) ?_
  rintro ⟨⟨i, j⟩, hij⟩ h
  by_cases hi : IsZero (K₁.X i)
  · exact isZero_obj_obj F₁₂ (.inl hi)
  · exact isZero_obj_obj F₁₂ (.inr (not_not.1 fun hj => h ⟨hi, hj⟩))

/-- Composition on the left with a term of the first complex commutes with the composite of the
last two, when these are bounded. -/
theorem hasGoodTrifunctor₂₃Obj_of_isBounded (h₂ : K₂.IsBounded) (h₃ : K₃.IsBounded)
    [ComplexShape.Associative (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)] :
    HomologicalComplex.HasGoodTrifunctor₂₃Obj F G₂₃ K₁ K₂ K₃ (ComplexShape.up ℤ)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) := by
  intro i₁ i₂₃
  refine preservesColimit_of_isZero_of_finite (F.obj (K₁.X i₁)) _
    {p | ¬ IsZero (K₂.X p.1.1) ∧ ¬ IsZero (K₃.X p.1.2)}
    (Set.Finite.preimage Subtype.val_injective.injOn (Set.Finite.prod h₂ h₃)) ?_
  rintro ⟨⟨i, j⟩, hij⟩ h
  by_cases hi : IsZero (K₂.X i)
  · exact isZero_obj_obj G₂₃ (.inl hi)
  · exact isZero_obj_obj G₂₃ (.inr (not_not.1 fun hj => h ⟨hi, hj⟩))

end Trifunctor

end FoamCat
