import Canon.Lemmas.CategoryTheory.Triangulated.LocallySmallGenerated
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration
import Canon.Lemmas.InfinityCat.SmallHomotopySubcategory
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.GenerationOrthogonal
import Canon.Lemmas.InfinityCat.Stable.Octahedron
import Canon.Lemmas.InfinityCat.Stable.PretriangulatedStructure
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift

/-!
# Local smallness from a detecting set of compact objects

Let a cocomplete stable infinity-category have a small set of compact objects which detects
invertible edges and out of which the morphisms to each object in the homotopy category form
small sets.  The homotopy category is then locally small, being generated as a localising
subcategory by the set, and so all mapping spaces are essentially small.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.2.

## Main results

* `InfinityCat.exists_small_homSpace_of_detecting`: the statement.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  InfinityFoundations
open CategoryTheory.Triangulated
open scoped Cardinal

namespace InfinityCat

variable {C : SSet.{u}}

/-- **A stable cocomplete infinity-category with a detecting set of compact objects from which
the homotopy classes of maps form small sets has essentially small mapping spaces.** -/
theorem exists_small_homSpace_of_detecting [UnivLE.{w, u}] [Quasicategory C]
    (hC : IsStableCategory C) (hcol : SSet.IsCocomplete.{w} C)
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ s)
    (hdet : DetectsInvertible S)
    (hsmall : ∀ s ∈ S, ∀ b : C _⦋0⦌, Small.{w} (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj C) s ⟶ Truncated.HomotopyCategory.mk b))
    (a b : C _⦋0⦌) :
    ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n)) (f : Y ⟶ homSpace C a b),
      SSet.IsWeakEquivalence f := by
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    fun n => additive_shiftFunctor_hoFunctor hC n
  let φ := suspensionShiftIso hC
  let _ : Pretriangulated (hoFunctor.obj C) := cofiberPretriangulated hC φ
  have : CategoryTheory.IsTriangulated (hoFunctor.obj C) :=
    isTriangulated_of_isCofiberTriangle φ hC fun _ => Iff.rfl
  have : HasCoproducts.{w} (hoFunctor.obj C) := DiscreteDiagram.hasCoproducts hcol
  let G : Shrink.{w} S → hoFunctor.obj C := fun i => hoObj ((equivShrink S).symm i).1
  have : ∀ (i : Shrink.{w} S) (n : ℤ) (Y : hoFunctor.obj C), Small.{w} ((G i)⟦n⟧ ⟶ Y) :=
    fun i n Y => by
      let W := (shiftEquiv (hoFunctor.obj C) n).inverse.obj Y
      have hW : hoObj W.as.as = W := rfl
      have : Small.{w} (G i ⟶ W) := hW ▸ hsmall _ ((equivShrink S).symm i).2 W.as.as
      exact small_map ((shiftEquiv (hoFunctor.obj C) n).toAdjunction.homEquiv (G i) Y)
  have hfin : ∀ (i : Shrink.{w} S) (n : ℤ),
      CompactLocalizing.finitelySupported.{w} (hoFunctor.obj C) ((G i)⟦n⟧) := fun i n J Y f => by
    have hG : CompactThick.factorsFiniteSums.{w} (hoFunctor.obj C) (G i) :=
      @StableGeneration.factorsFiniteSums_of_isCardinalCompact C _ _
        (show Preadditive (hoFunctor.obj C) from inferInstance)
        (inferInstanceAs (HasZeroObject (hoFunctor.obj C))) hcol _
        (hS _ ((equivShrink S).symm i).2)
    obtain ⟨s, hs⟩ := (CompactThick.factorsFiniteSums.{w} (hoFunctor.obj C)).le_shift n _ hG Y f
    exact ⟨s, hs.symm.trans ((Preadditive.comp_sum _ f _).trans
      (Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm))⟩
  have hgen : ∀ X : hoFunctor.obj C,
      (∀ (i : Shrink.{w} S) (n : ℤ) (f : (G i)⟦n⟧ ⟶ X), f = 0) → IsZero X := fun X hX => by
    obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
    refine isZero_of_forall_hom_eq_zero_of_detectsInvertible φ hC hdet fun s hs n f => ?_
    have key : G (equivShrink S ⟨s, hs⟩) = hoObj s :=
      congrArg (fun t : S => hoObj t.1) ((equivShrink S).symm_apply_apply _)
    have h := hX (equivShrink S ⟨s, hs⟩) n
    rw [key] at h
    exact h f
  have := CompactLocalizing.locallySmall_of_compact_generators G hfin hgen
  exact exists_small_homSpace_of_small_hom
    (fun n => hasColimitsOfShape_of_isCocomplete hcol fun _ => inferInstance)
    (fun x y => inferInstanceAs (Small.{w} (hoObj x ⟶ hoObj y))) a b

end InfinityCat
