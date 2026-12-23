/-
Khovanov homology of oriented closed composites of ladders and crossings.
-/
import Canon.Khovanov.KhovanovHomology
import Canon.FoamCategories.Sl2.LinkHomology
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.MovedComplex

/-!
# The link homology of an oriented closed composite

The homology `FoamCat.Sl2.linkHomology`, which is defined for composites from a sequence of
labels without `1` to itself, compared with Khovanov homology.

* `FurtherTheory.Sl2Homology.nonempty_equiv_khovanov`: it is Khovanov homology in every bidegree.
-/

open CategoryTheory Bicategory PresentedBicategory Diagram KhovanovB FoamCat.Sl2

noncomputable section

namespace FurtherTheory.Sl2Homology

variable {m : ℕ}

/-- **The link homology is the Khovanov homology of the oriented diagram**, bidegree by
bidegree. -/
theorem nonempty_equiv_khovanov {ℓ : Labels m} (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ)
    (o : (linkDiagram ℓ w).Orientation) (h k : ℤ) :
    Nonempty (linkHomology hℓ w hw o h k ≃+
      khovanovHomology (linkDiagram ℓ w) o h k) := by
  set p : ℤ :=
    ((Finset.univ.filter fun c : (linkDiagram ℓ w).Crossing =>
      (linkDiagram ℓ w).sign o c = 1).card : ℤ) with hp
  have hwr : (linkDiagram ℓ w).writhe o = p - negatives _ o := by
    simp only [hp, negatives, PD.writhe, Finset.card_filter, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    obtain hs | hs : (linkDiagram ℓ w).sign o c = 1 ∨ (linkDiagram ℓ w).sign o c = -1 := by
      unfold PD.sign
      split <;> simp
    all_goals simp [hs]
  obtain ⟨e⟩ := nonempty_homology_bracket hℓ w hw o h (k - (linkDiagram ℓ w).writhe o)
  rw [show k - (linkDiagram ℓ w).writhe o + negatives _ o = k - (p - 2 * negatives _ o) by
    rw [hwr]
    ring] at e
  exact ⟨e⟩

end FurtherTheory.Sl2Homology

end
