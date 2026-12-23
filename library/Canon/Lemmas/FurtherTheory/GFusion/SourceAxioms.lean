/-
Classes of homogeneous objects with a representative set extend to one fusion grading.
-/
import Canon.Lemmas.FurtherTheory.GFusion.SimpleSet
import Canon.TensorCat.FusionGraded

/-!
# `G`-fusion categories from classes of homogeneous objects

A pivotal category over a commutative ring is given with a class of objects for each element of a
group `G`, and with a set of simple objects in these classes that represents the category.  The
classes need not be closed under isomorphisms or direct sums.  They extend to exactly one grading,
and it makes the category a `G`-fusion category.

## Main results

* `FurtherTheory.exists_isFusionGraded_forall_iff`: the only grading that extends such classes.
-/

universe w w' v u

namespace FurtherTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

/-- **`G`-fusion categories from classes of homogeneous objects.**  Let `P g` be the classes of the
homogeneous objects of a `G`-graded category, with no non-zero morphisms between different degrees
and compatible with the tensor product, and let `I` be a representative set of simple objects:
finitely many in each degree, at least one, the unit object among them, no non-zero morphisms
between different ones, and every object is a direct sum of some of them.  Exactly one grading has
all these objects in their degrees, and it makes the category a `G`-fusion category. -/
theorem exists_isFusionGraded_forall_iff {k : Type w} [CommRing k] [Nontrivial k] {G : Type w'}
    [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
    {P : G → ObjectProperty C} {I : Set C}
    (hzero : ∀ {g h}, g ≠ h → ∀ {X Y}, P g X → P h Y → ∀ f : X ⟶ Y, f = 0)
    (htensor : ∀ {g h X Y}, P g X → P h Y → P (g * h) (X ⊗ Y))
    (hI : ∀ X ∈ I, (∃ g, P g X) ∧ Function.Bijective (algebraMap k (End X)))
    (hfin : ∀ g, {X ∈ I | P g X}.Finite ∧ {X ∈ I | P g X}.Nonempty) (hunit : 𝟙_ C ∈ I)
    (horth : ∀ X ∈ I, ∀ Y ∈ I, X ≠ Y → ∀ f : X ⟶ Y, f = 0)
    (hdec : ∀ X : C, ∃ (m : ℕ) (Y : Fin m → C) (b : Bicone Y),
      (∀ a, Y a ∈ I) ∧ Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt)) :
    ∃ γ : Grading G C, IsFusionGraded k γ ∧
      ∀ γ' : Grading G C, (∀ g X, P g X → γ'.component g X) ↔ γ' = γ := by
  have hend := fun X hX => (hI X hX).2
  obtain ⟨γ, hP, hγ⟩ := SimpleSet.exists_grading hend hdec P hzero htensor fun X hX => (hI X hX).1
  have hset : ∀ g, {X ∈ I | γ.component g X} = {X ∈ I | P g X} := fun g =>
    Set.ext fun X => and_congr_right fun hX => ⟨hγ X hX g, hP g X⟩
  refine ⟨γ, ⟨‹MonoidalLinear k C›, I, fun X hX => ⟨(hI X hX).1.imp fun g => hP g X, hend X hX⟩,
    fun g => (hset g).symm ▸ hfin g, hunit, horth, hdec⟩, fun γ' => ⟨fun h => ?_, fun h => h ▸ hP⟩⟩
  -- a homogeneous object is a direct sum of members of its degree
  have key : ∀ γ₁ γ₂ : Grading G C, (∀ g X, P g X → γ₁.component g X) →
      (∀ g X, P g X → γ₂.component g X) → ∀ g X, γ₁.component g X → γ₂.component g X := by
    intro γ₁ γ₂ h₁ h₂ g X hX
    obtain ⟨m, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := hdec X
    have := γ₂.isClosedUnderIsomorphisms g
    refine (γ₂.component g).prop_of_iso e.symm (γ₂.biproduct_mem g b hb fun a => ?_)
    obtain ⟨g', hg'⟩ := (hI _ (hY a)).1
    obtain rfl : g' = g := by
      by_contra hne
      refine SimpleSet.id_ne_zero (hend _ (hY a)) ?_
      rw [show 𝟙 (Y a) = (b.ι a ≫ e.inv) ≫ e.hom ≫ b.π a by simp,
        γ₁.eq_zero_of_ne hne (h₁ _ _ hg') hX (b.ι a ≫ e.inv), zero_comp]
    exact h₂ _ _ hg'
  have hc : γ'.component = γ.component :=
    funext fun g => funext fun X => propext ⟨key γ' γ h hP g X, key γ γ' hP h g X⟩
  cases γ'
  cases γ
  congr

end FurtherTheory
