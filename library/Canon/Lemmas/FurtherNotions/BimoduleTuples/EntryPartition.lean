/-
Tuples whose entries are divided between two tuples.
-/
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleExchange
import Canon.Lemmas.LanglandsTheory.Family.RestrictionPieces

/-!
# Tuples divided between two tuples

An entrywise functor takes a tuple to the product of the values at its entries.  So if the entries
of a tuple are divided between two tuples, its value is the product of their values.

## Main results

* `FurtherNotions.BimoduleTuples.isIso_lift_pi`: a product over a disjoint union.
* `FurtherNotions.BimoduleTuples.isEquivalence_lift_of_entries`: the value at the tuple.
-/

universe v w u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.PointedTuple

namespace FurtherNotions.BimoduleTuples

/-- **A product over a disjoint union** is the product of the products over the two pieces. -/
theorem isIso_lift_pi {I J L : Type*} {D : Type w} [Category.{v} D] [CartesianMonoidalCategory D]
    {X : I → D} {X₁ : J → D} {X₂ : L → D} [HasProduct X] [HasProduct X₁] [HasProduct X₂]
    (e : J ⊕ L ≃ I) {a : ∀ j, X (e (Sum.inl j)) ⟶ X₁ j} (ha : ∀ j, IsIso (a j))
    {b : ∀ l, X (e (Sum.inr l)) ⟶ X₂ l} (hb : ∀ l, IsIso (b l)) :
    IsIso (lift (Pi.lift fun j => Pi.π X (e (Sum.inl j)) ≫ a j)
      (Pi.lift fun l => Pi.π X (e (Sum.inr l)) ≫ b l)) := by
  let h : ∀ z, (∏ᶜ X₁) ⊗ (∏ᶜ X₂) ⟶ X (e z) := fun z => z.rec
    (fun j => fst _ _ ≫ Pi.π X₁ j ≫ inv (a j)) fun l => snd _ _ ≫ Pi.π X₂ l ≫ inv (b l)
  let N : (∏ᶜ X₁) ⊗ (∏ᶜ X₂) ⟶ ∏ᶜ X :=
    Pi.lift fun i => h (e.symm i) ≫ eqToHom (congrArg X (e.apply_symm_apply i))
  have hN : ∀ z, N ≫ Pi.π X (e z) = h z := fun z => by
    have key : ∀ {z'} (hz : z' = z), h z' ≫ eqToHom (congrArg (fun z => X (e z)) hz) = h z := by
      rintro _ rfl
      simp
    rw [Pi.lift_π]
    exact key (e.symm_apply_apply z)
  have h₁ : ∀ j, N ≫ Pi.π X (e (Sum.inl j)) = fst _ _ ≫ Pi.π X₁ j ≫ inv (a j) := fun j => hN _
  have h₂ : ∀ l, N ≫ Pi.π X (e (Sum.inr l)) = snd _ _ ≫ Pi.π X₂ l ≫ inv (b l) := fun l => hN _
  refine ⟨N, Pi.hom_ext _ _ fun i => ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · obtain ⟨j | l, rfl⟩ := e.surjective i
    · simp [h₁]
    · simp [h₂]
  · exact Pi.hom_ext _ _ fun j => by simp [reassoc_of% (h₁ j)]
  · exact Pi.hom_ext _ _ fun l => by simp [reassoc_of% (h₂ l)]

/-- **A tuple divided between two tuples**: an entrywise functor takes it to the product. -/
theorem isEquivalence_lift_of_entries {C : Type w} [Category.{v} C] {F : PointedTuple C ⥤ SSet.{u}}
    (hF : IsEntrywise F) {Z Y W : PointedTuple C} (s : Z ⟶ Y) (t : Z ⟶ W)
    (hs : ∀ i j (h : s.index i = some j), IsIso (s.map i j h))
    (ht : ∀ i j (h : t.index i = some j), IsIso (t.map i j h))
    (hs' : ∀ j, ∃! i, s.index i = some j) (ht' : ∀ j, ∃! i, t.index i = some j)
    (hst : ∀ i, s.index i = none ↔ t.index i ≠ none) :
    IsEquivalence (lift (F.map s) (F.map t)) := by
  choose σ hσ hσu using hs'
  choose τ hτ hτu using ht'
  have hne : ∀ j l, σ j ≠ τ l := fun j l h => by
    have h₁ := (hst (τ l)).2 (by simp [hτ l])
    rw [← h, hσ j] at h₁
    exact Option.some_ne_none _ h₁
  have he : Function.Bijective (Sum.elim σ τ) := by
    refine ⟨?_, fun i => ?_⟩
    · rintro (j | l) (j' | l') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg Sum.inl (Option.some.inj ((hσ j).symm.trans (h ▸ hσ j')))
      · exact (hne _ _ h).elim
      · exact (hne _ _ h.symm).elim
      · exact congrArg Sum.inr (Option.some.inj ((hτ l).symm.trans (h ▸ hτ l')))
    · rcases h : s.index i with _ | j
      · obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 ((hst i).1 h)
        exact ⟨Sum.inr l, (hτu l i hl).symm⟩
      · exact ⟨Sum.inl j, (hσu j i h).symm⟩
  have hmap : ∀ {A' A : C} (g : A' ⟶ A), IsIso g → IsIso (entryMap F g) :=
    fun g _ => inferInstance
  have hiso := isIso_lift_pi (X := fun i => F.obj ((constant 1).obj (op (Z.obj i))))
    (Equiv.ofBijective _ he) (fun j => hmap _ (hs _ _ (hσ j))) fun l => hmap _ (ht _ _ (hτ l))
  have key : ∀ {X : PointedTuple C} (f : Z ⟶ X) {i j} (h : f.index i = some j)
      (_ : ∀ i', f.index i' = some j → i' = i),
      F.map f ≫ F.map (X.inert j) = F.map (Z.inert i) ≫ entryMap F (f.map i j h) :=
    fun f i j h hu => by rw [← F.map_comp, ← F.map_comp, inert_natural f h hu]
  -- along the entries the functor is that isomorphism
  obtain ⟨_, _, -⟩ := id (hF.components Z)
  have hZ := (hF.components Z).comp (@isEquivalence_of_isIso _ _ _ hiso _)
  refine (LanglandsTheory.isEquivalence_tensorHom (hF.components Y) (hF.components W)).of_comp_right
    ((congrArg IsEquivalence (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)).mpr hZ)
  · exact Pi.hom_ext _ _ fun j => by simp [key s (hσ j) (hσu j)]
  · exact Pi.hom_ext _ _ fun l => by simp [key t (hτ l) (hτu l)]

end FurtherNotions.BimoduleTuples
