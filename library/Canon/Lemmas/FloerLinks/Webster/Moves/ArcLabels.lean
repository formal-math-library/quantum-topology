/-
The labels of the ends of an arc.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.MoveDiagrams
import Canon.Lemmas.FoamCategories.Webster.LongestWords

/-!
# The labels of the ends of an arc

For a reduced word of the longest element the dual weight is an involution that keeps the black
labels of a cap. So the right end of an arc is labelled by the dual of the left one in both
orientations.

## Main results

* `FloerLinks.Webster.dualWeight_involutive`, `FloerLinks.Webster.content_dualWeight`.
* `FloerLinks.Webster.labels_arc`: the labels of the two ends of an arc.
-/

universe u

open CategoryTheory

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {w : List I}

/-- The dual weight is an involution. -/
theorem dualWeight_involutive (hw : C.IsLongestWord w) (lam : I → ℕ) :
    dualWeight C w (dualWeight C w lam) = lam := by
  funext j
  have h : (fun i => (dualWeight C w lam i : ℤ)) =
      -C.weightWord w.reverse (fun i => (lam i : ℤ)) := funext (natCast_dualWeight C hw lam)
  have h' := natCast_dualWeight C hw (dualWeight C w lam) j
  have hneg : ∀ x : I → ℤ, C.weightWord w.reverse (-x) = -C.weightWord w.reverse x := fun x => by
    have h0 := C.weightWord_sub w.reverse x x
    have h1 := C.weightWord_sub w.reverse (x - x) x
    simp only [sub_self] at h0 h1
    simpa [h0] using h1
  rw [h, hneg, weightWord_eq_of_isLongestWord C (CartanDatum.IsLongestWord.reverse C hw) hw
    (C.weightWord w.reverse fun i => (lam i : ℤ)), C.weightWord_weightWord_reverse,
    Pi.neg_apply, neg_neg] at h'
  exact_mod_cast h'

/-- A weight and its dual have the same black labels at a cap. -/
theorem content_dualWeight (hw : C.IsLongestWord w) (lam : I → ℕ) :
    content C w (dualWeight C w lam) = content C w lam := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw
  have e : ∀ μ : I → ℕ, C.toWeight (fun i => ((content C w μ).count i : ℤ)) =
      fun i => (μ i : ℤ) + (dualWeight C w μ i : ℤ) := fun μ => by
    rw [content_eq_divContent, toWeight_count_divContent]
    refine (sum_extremalSequence C hC μ [] w hw.1).trans (funext fun i => ?_)
    rw [natCast_dualWeight C hw μ i, List.nil_append, ← sub_eq_add_neg]
    rfl
  have h := hC.toWeight_injective ((e (dualWeight C w lam)).trans ((funext fun i => by
    rw [dualWeight_involutive hw, add_comm]).trans (e lam).symm))
  exact Multiset.ext.2 fun i => by exact_mod_cast congrFun h i

/-- The right end of an arc is labelled by the dual of the left one. -/
theorem labels_arc (hw : C.IsLongestWord w) {n : ℕ} {r : Fin (n + 2) → (I → ℕ) × Bool}
    {j : Fin (n + 1)} (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    labels C w r j.succ = dualWeight C w (labels C w r j.castSucc) := by
  simp only [labels, h]
  cases (r j.castSucc).2 <;> simp [dualWeight_involutive hw]

end FloerLinks.Webster
