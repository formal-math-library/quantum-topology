import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.DouglasReutter.Moves.Basic

/-!
# Complete families of simple objects and simplicial skeletons

A complete family of representatives of the simple objects, `DouglasReutter.Moves.ObjectFamily`,
is the set of objects of a simplicial skeleton, `DouglasReutter.Skeleton`, with its members numbered
from `0` to `n - 1`.

## Main results

* `Published2.Links.DouglasReutter.objectFamilyEquiv`: the correspondence.
-/

universe w v u

open CategoryTheory Bicategory SemistrictMonoidal DouglasReutter DouglasReutter.Moves

namespace Published2.Links.DouglasReutter

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] (M : SemistrictMonoidal B)

/-- The skeleton whose objects are a complete family of representatives of the simple objects. -/
noncomputable def skeletonOfObjects (O : ObjectFamily B) : DouglasReutter.Skeleton M where
  obj := Set.range O.obj
  hom A X Y := {f | (A ∈ Set.range O.obj ∧ X ∈ Set.range O.obj ∧ Y ∈ Set.range O.obj) ∧ Simple f ∧
    (fromSkeleton _).obj (toSkeleton f) = f}
  isSimple_of_mem := by
    rintro _ ⟨i, rfl⟩
    exact O.isSimple i
  simple_of_mem h := h.2.1
  mem_obj_of_mem_hom h := h.1
  existsUnique_obj A hA := by
    obtain ⟨i, hi⟩ := O.exists_equivalence A hA
    refine ⟨_, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    rw [O.eq_of_equivalence j i (nonempty_equivalence_trans (nonempty_equivalence_symm hj) hi)]
  existsUnique_hom {A X Y} f hA hX hY hf := by
    have e := fromSkeletonToSkeletonIso f
    refine ⟨(fromSkeleton _).obj (toSkeleton f), ⟨⟨⟨hA, hX, hY⟩, Simple.of_iso e, ?_⟩, ⟨e.symm⟩⟩, ?_⟩
    · rw [toSkeleton_eq_toSkeleton_iff.2 ⟨e⟩]
    · rintro g ⟨⟨-, -, hg⟩, hfg⟩
      rw [← hg, toSkeleton_eq_toSkeleton_iff.2 hfg]

/-- Two numberings of equal sets with the same members are equal. -/
theorem heq_numbering {α : Type*} {n : ℕ} {O O' : Set α} (h : O = O') {e : Fin n ≃ O}
    {e' : Fin n ≃ O'} (he : ∀ i, (e i).1 = (e' i).1) :
    HEq (⟨n, e⟩ : Σ n : ℕ, Fin n ≃ O) (⟨n, e'⟩ : Σ n : ℕ, Fin n ≃ O') := by
  subst h
  rw [Equiv.ext fun i => Subtype.ext (he i)]

/-- Complete families of representatives of the simple objects are the same as sets of objects of
simplicial skeletons whose members are numbered. -/
noncomputable def objectFamilyEquiv : ObjectFamily B ≃
    Σ (O : {O : Set B // ∃ ω : DouglasReutter.Skeleton M, ω.obj = O}) (n : ℕ), Fin n ≃ O.1 where
  toFun O := ⟨⟨Set.range O.obj, skeletonOfObjects M O, rfl⟩, O.card,
    Equiv.ofInjective O.obj fun i j h => O.eq_of_equivalence i j (h ▸ ⟨Equivalence.id _⟩)⟩
  invFun e :=
    { card := e.2.1
      obj := fun i => (e.2.2 i).1
      isSimple := fun i => by
        obtain ⟨ω, hω⟩ := e.1.2
        exact ω.isSimple_of_mem (hω.ge (e.2.2 i).2)
      eq_of_equivalence := fun i j h => by
        obtain ⟨ω, hω⟩ := e.1.2
        have hm : ∀ i, (e.2.2 i).1 ∈ ω.obj := fun i => hω.ge (e.2.2 i).2
        exact e.2.2.injective (Subtype.ext
          ((ω.existsUnique_obj _ (ω.isSimple_of_mem (hm i))).unique
            ⟨hm i, ⟨Equivalence.id _⟩⟩ ⟨hm j, h⟩))
      exists_equivalence := fun A hA => by
        obtain ⟨ω, hω⟩ := e.1.2
        obtain ⟨X, ⟨hX, h⟩, -⟩ := ω.existsUnique_obj A hA
        exact ⟨e.2.2.symm ⟨X, hω ▸ hX⟩, by rwa [e.2.2.apply_symm_apply]⟩ }
  left_inv _ := rfl
  right_inv e := by
    have h : Set.range (fun i => (e.2.2 i).1) = e.1.1 := by
      rw [show (fun i => (e.2.2 i).1) = Subtype.val ∘ e.2.2 from rfl, Set.range_comp,
        e.2.2.range_eq_univ, Set.image_univ, Subtype.range_coe]
    exact Sigma.ext (Subtype.ext h) (heq_numbering h fun _ => rfl)

end Published2.Links.DouglasReutter
