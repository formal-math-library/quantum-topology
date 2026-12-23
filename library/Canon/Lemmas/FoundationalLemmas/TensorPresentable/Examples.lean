import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.MeetLattice

/-!
# Lattices as ⊗-presentable symmetric monoidal infinity-categories

A frame with the meet as tensor product is ⊗-presentable relative to every uncountable regular
cardinal above its number of elements.  The cardinal matters: the open sets of sequences in an
uncountable discrete space are not ⊗-presentable relative to `ℵ₁`.  All small colimits matter:
a countable distributive lattice that is no frame is presentable relative to `ℵ₁`, the meet
preserves the colimits of diagrams with finitely many objects, and it is not ⊗-presentable.

## Main results

* `isTensorPresentable_meetCat`: frames.
* `not_isTensorPresentable_aleph_one_opens`, `exists_isTensorPresentable_opens`: the cardinal.
* `not_isTensorPresentable_countableLattice`: the lattice that is no frame.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat SymmetricMonoidalInfinityCategory
open scoped Cardinal

noncomputable section

namespace FoundationalLemmas.TensorPresentable

/-- A complete lattice with the meet as tensor product, as a symmetric monoidal
infinity-category. -/
abbrev meetCat (L : Type u) [CompleteLattice L] : SymmetricMonoidalInfinityCategory.{u} :=
  ⟨_, MeetFam.proj L, inferInstance⟩

/-- A complete lattice with fewer than `κ` elements is presentable relative to `κ`. -/
theorem isPresentableRelativeTo_meetCat {L : Type u} [CompleteLattice L] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hL : Cardinal.mk L < κ) :
    IsPresentableRelativeTo κ (underlying (MeetFam.proj L) : SSet.{u}) :=
  ⟨exists_isColimitCocone_underlying, exists_small_homSpace_underlying,
    generators_underlying_of_mk_lt hκ hL⟩

/-- Example: a frame with the meet is ⊗-presentable relative to every uncountable regular
cardinal above its number of elements. -/
theorem isTensorPresentable_meetCat {L : Type u} [Order.Frame L] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (h0 : ℵ₀ < κ) (hL : Cardinal.mk L < κ) : IsTensorPresentable κ (meetCat L) :=
  ⟨hκ, h0, isPresentableRelativeTo_meetCat hκ.1 hL,
    fun _ _ hG => preservesSmallColimits_of_frame hG⟩

/-- The open sets of sequences of letters with the intersection are ⊗-presentable relative to
some cardinal. -/
theorem exists_isTensorPresentable_opens :
    ∃ κ : Cardinal.{0}, IsTensorPresentable κ (meetCat (TopologicalSpace.Opens Sequences)) :=
  ⟨Order.succ (max ℵ₀ (Cardinal.mk (TopologicalSpace.Opens Sequences))),
    isTensorPresentable_meetCat (Cardinal.isRegular_succ (le_max_left _ _))
      ((le_max_left _ _).trans_lt (Order.lt_succ _))
      ((le_max_right _ _).trans_lt (Order.lt_succ _))⟩

/-- Non-example: the open sets of sequences of letters with the intersection are not
⊗-presentable relative to `ℵ₁`, although they are relative to a larger cardinal. -/
theorem not_isTensorPresentable_aleph_one_opens :
    ¬ IsTensorPresentable.{0} ℵ₁ (meetCat (TopologicalSpace.Opens Sequences)) :=
  fun h => not_generators_underlying_opens h.2.2.1.2.2

/-- The countable lattice that is no frame is presentable relative to `ℵ₁`. -/
theorem isPresentableRelativeTo_countableLattice :
    IsPresentableRelativeTo.{0} ℵ₁ (underlying (MeetFam.proj CountableLattice) : SSet.{0}) :=
  isPresentableRelativeTo_meetCat Cardinal.aleph0_lt_aleph_one.le mk_countableLattice_lt

/-- Non-example: the countable lattice that is no frame, with the meet, is ⊗-presentable
relative to no cardinal, although the meet preserves finite coproducts. -/
theorem not_isTensorPresentable_countableLattice (κ : Cardinal.{0}) :
    ¬ IsTensorPresentable κ (meetCat CountableLattice) := fun h => by
  obtain ⟨V, G, hG, hnot⟩ := exists_not_preservesSmallColimits_countableLattice
  exact hnot (h.2.2.2 V G hG)

end FoundationalLemmas.TensorPresentable
