/-
A gap among the lengths of finitely many short curves.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic

/-!
# Chains of short curves

Along an orbit segment of bounded steps the curves have lengths in bounded ratio.  Boundedly many
of them are short, so some pair of thresholds is separated by a gap in all the lengths at once and
the short curves are the same at every point of the segment.

## Main results

* `Kleinian.Gluing.exists_gap`: among `N + 1` successive intervals one misses the lengths.
-/

namespace Kleinian.Gluing

/-- If at most `N` members have a value below `e 0`, then one of the first `N + 1` intervals
`[e (k + 1), e k)` of a non-increasing sequence contains no value. -/
theorem exists_gap {C : Type*} {f : C → ℝ} {e : ℕ → ℝ} (he : Antitone e) {N : ℕ}
    {s : Finset C} (hcard : s.card ≤ N) (hs : ∀ c, f c < e 0 → c ∈ s) :
    ∃ k ≤ N, ∀ c, f c < e k → f c < e (k + 1) := by
  by_contra h
  push Not at h
  choose g hg using fun k : Fin (N + 1) => h k (by omega)
  have hmem : ∀ k, g k ∈ s := fun k => hs _ ((hg k).1.trans_le (he (Nat.zero_le _)))
  have hinj : Function.Injective g := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact absurd ((hg b).1.trans_le ((he hlt).trans ((hg a).2.trans_eq (congrArg f hab))))
        (lt_irrefl _)
    · exact absurd ((hg a).1.trans_le ((he hlt).trans ((hg b).2.trans_eq (congrArg f hab.symm))))
        (lt_irrefl _)
  have hle := Finset.card_le_card_of_injOn g (fun k _ => hmem k)
    (hinj.injOn (s := ((Finset.univ : Finset (Fin (N + 1))) : Set (Fin (N + 1)))))
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

end Kleinian.Gluing
