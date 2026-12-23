import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.Stable.DetectsInvertible

/-!
# Compactly generated from the homotopy category

A cocomplete locally small quasicategory with triangulated homotopy category is compactly
generated if the homotopy category has a small family of compact generators and each compact
object of the homotopy category is a compact object.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.2.

## Main results

* `InfinityCat.isCompactlyGenerated_of_homotopy_generators`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial Limits CategoryTheory.Triangulated.CompactThick
open scoped Cardinal

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- Compact generators of the triangulated homotopy category give compact generation. -/
theorem isCompactlyGenerated_of_homotopy_generators [UnivLE.{w, u}]
    [HasZeroObject ((truncation 2).obj C).HomotopyCategory]
    [HasShift ((truncation 2).obj C).HomotopyCategory ℤ]
    [Preadditive ((truncation 2).obj C).HomotopyCategory]
    [∀ n : ℤ, (shiftFunctor ((truncation 2).obj C).HomotopyCategory n).Additive]
    [Pretriangulated ((truncation 2).obj C).HomotopyCategory]
    (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ SSet.homSpace C a b), SSet.IsWeakEquivalence f)
    (hcpt : ∀ x : C _⦋0⦌, factorsFiniteSums.{w} _
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) x) →
        SSet.IsCardinalCompact.{w} ℵ₀ x)
    {ι : Type w} (G : ι → ((truncation 2).obj C).HomotopyCategory)
    (hG : ∀ i, factorsFiniteSums.{w} _ (G i))
    (hgen : ∀ Z, (∀ (i : ι) (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) :
    IsCompactlyGenerated.{w} C := by
  have := DiscreteDiagram.hasCoproducts hC
  choose r hr using fun p : ι × ℤ =>
    Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C) ((G p.1)⟦p.2⟧)
  let S : Set (C _⦋0⦌) := Set.range r
  have : Small.{w} (ι × ℤ) := inferInstance
  have : Small.{w} S := small_of_surjective (Set.rangeFactorization_surjective (f := r))
  refine isCompactlyGenerated_of_detecting hC hloc S ?_
    (detectsInvertible_of_isZero S ?_ fun Z hZ => hgen Z fun i n f => ?_)
  · rintro _ ⟨p, rfl⟩
    refine hcpt _ ?_
    rw [hr p]
    exact (factorsFiniteSums.{w} _).le_shift p.2 _ (hG p.1)
  · rintro _ ⟨⟨i, n⟩, rfl⟩
    exact ⟨r (i, n - 1), ⟨_, rfl⟩, ⟨(shiftFunctor _ (1 : ℤ)).mapIso (eqToIso (hr (i, n - 1))) ≪≫
      ((shiftFunctorAdd' _ (n - 1) (1 : ℤ) n (by omega)).app (G i)).symm ≪≫
      eqToIso (hr (i, n)).symm⟩⟩
  · have := hZ (r (i, n)) ⟨_, rfl⟩ (eqToHom (hr (i, n)) ≫ f)
    rwa [← cancel_epi (eqToHom (hr (i, n))), comp_zero]

end InfinityCat
