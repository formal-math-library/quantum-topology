/-
Equivalent objects of the 2-category of `sl_2` foams.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FreeWebs
import Canon.Lemmas.FoamCategories.Sl2.SortingLadders
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Equivalent objects of `Foam`

Uprights labelled `0` and `2` can be carried past the others by ladders with an inverse, so that
sequences with the same labels in another order are equivalent objects of `FoamCat.Sl2.Foam`.

* `FurtherTheory.FreeFoam.compIso`: the composite of two shifted ladders.
* `FurtherTheory.FreeFoam.nonempty_equivalence`: ladders that are inverse up to isomorphism.
* `FurtherTheory.FreeFoam.nonempty_equivalence_comp_perm`: labels in another order.
-/

open CategoryTheory Bicategory PresentedBicategory FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {x y z : Option (Labels m)} {u v : List (Rung m)}

/-- The composite of two shifted ladders is the shifted ladder of both, the second one on top. -/
def compIso (hu : wordAct Rung.act u x = y) (t : ℤ) (hv : wordAct Rung.act v y = z) (s : ℤ) :
    Foam.web u t hu ≫ Foam.web v s hv ≅ Foam.web (v ++ u) (t + s) (wordAct_append_of_eq hu hv) where
  hom := fun _ _ => 𝟙 (Shifted.shift (homMk (v ++ u) (wordAct_append_of_eq hu hv) :
    (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk z) (t + s))
  inv := fun _ _ => 𝟙 (Shifted.shift (homMk (v ++ u) (wordAct_append_of_eq hu hv) :
    (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk z) (t + s))
  hom_inv_id := by
    funext i j
    refine Subtype.ext ((comp_apply_oneSum (g := Shifted.shift (homMk (v ++ u)
      (wordAct_append_of_eq hu hv) : (PresentedBicategory.mk x : FoamDiagrams m) ⟶ .mk z)
        (t + s)) _ _ i j).trans ?_)
    obtain ⟨⟨⟩, ⟨⟩⟩ := i
    obtain ⟨⟨⟩, ⟨⟩⟩ := j
    exact (Category.id_comp _).trans (congrArg Subtype.val (Mat_.id_apply_self
      (Foam.web u t hu ≫ Foam.web v s hv :) (PUnit.unit, PUnit.unit))).symm
  inv_hom_id := by
    funext i j
    refine Subtype.ext ((comp_apply_oneSum_comp _ _ i j).trans ?_)
    exact (Category.id_comp _).trans (oneSum_id_apply _ i j).symm

/-- **Inverse ladders are equivalences.** -/
theorem nonempty_equivalence {Q Q' : List (Rung m)} (h : InversePair x y Q Q') :
    Nonempty (Bicategory.Equivalence (Foam.obj m x) (Foam.obj m y)) := by
  obtain ⟨e⟩ := nonempty_iso (hu := wordAct_append_of_eq h.act h.act') (hv := rfl) h.iso (0 + 0)
  obtain ⟨e'⟩ := nonempty_iso (hu := wordAct_append_of_eq h.act' h.act) (hv := rfl) h.iso' (0 + 0)
  exact ⟨.mkOfAdjointifyCounit (f := Foam.web Q 0 h.act) (g := Foam.web Q' 0 h.act')
    (compIso h.act 0 h.act' 0 ≪≫ e).symm (compIso h.act' 0 h.act 0 ≪≫ e')⟩

/-- Sorting permutes the labels. -/
theorem exists_perm_of_sorting {ℓ r : Labels m} {Q : List (Rung m)} (h : Sorting ℓ r Q) :
    ∃ σ : Equiv.Perm (Fin m), r = ℓ ∘ σ := by
  induction h with
  | nil _ => exact ⟨1, rfl⟩
  | step i _ _ ih =>
    obtain ⟨σ, rfl⟩ := ih
    exact ⟨Equiv.swap (upStep i).source (upStep i).target * σ, rfl⟩

/-- Sorted labels decrease to the right. -/
theorem antitone_of_isSorted {ℓ : Labels m} (h : IsSorted ℓ) : Antitone ℓ := by
  rcases m with _ | m
  · exact fun i => i.elim0
  · exact Fin.antitone_iff_succ_le.2 fun i => not_lt.1 (h i)

/-- **Labels in another order.** Sequences with the same labels in another order are equivalent
objects of `Foam`. -/
theorem nonempty_equivalence_comp_perm (ℓ : Labels m) (σ : Equiv.Perm (Fin m)) :
    Nonempty (Bicategory.Equivalence (Foam.obj m (some ℓ)) (Foam.obj m (some (ℓ ∘ σ)))) := by
  obtain ⟨r, Q, hQ⟩ := exists_sorting ℓ
  obtain ⟨r', Q', hQ'⟩ := exists_sorting (ℓ ∘ σ)
  obtain ⟨τ, hτ⟩ := exists_perm_of_sorting hQ
  obtain ⟨τ', hτ'⟩ := exists_perm_of_sorting hQ'
  obtain rfl : r = r' := by
    have h := antitone_of_isSorted hQ.isSorted
    have h' := antitone_of_isSorted hQ'.isSorted
    rw [hτ] at h
    rw [hτ'] at h'
    rw [hτ, hτ']
    exact congrArg (OrderDual.ofDual ∘ ·) (Tuple.unique_monotone (f := OrderDual.toDual ∘ ℓ)
      (σ := τ) (τ := σ * τ') h h')
  exact nonempty_equivalence (hQ.inversePair.comp hQ'.inversePair.symm)

end FurtherTheory.FreeFoam
