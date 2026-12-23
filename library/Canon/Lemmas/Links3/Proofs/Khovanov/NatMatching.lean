/-
Crossingless matchings of the first numbers: two versions.
-/
import Canon.Lemmas.Khovanov.SpringerFibre.Matched
import Canon.Skein.Spider.TemperleyLieb

/-!
# Crossingless matchings

A crossingless matching of `m` points on a line is written in two ways: as a structure on the
points `0, …, m - 1`, and as a function on all natural numbers that pairs the numbers below `m`
without crossings.  The two are the same, apart from the values of the function from `m` on.

## Main results

* `Published3.Links.isNatMatching_iff_existsUnique_crossinglessMatching`.
-/

open Khovanov.SpringerFibre

namespace Published3.Links

/-- **Crossingless matchings.**  A function on the natural numbers pairs the numbers below `m`
without crossings exactly when it is, below `m`, the function of a crossingless matching of `m`
points, which it then determines. -/
theorem isNatMatching_iff_existsUnique_crossinglessMatching (m : ℕ) (a : ℕ → ℕ) :
    IsNatMatching m a ↔
      ∃! M : Spider.CrossinglessMatching m, ∀ i : Fin m, (M.partner i : ℕ) = a i := by
  constructor
  · intro h
    refine ⟨{ partner := fun i => ⟨a i, h.lt i i.2⟩
              involutive := fun i => Fin.ext (h.inv i i.2)
              ne_self := fun i e => h.ne i i.2 (congrArg Fin.val e)
              noncrossing := fun i j e => h.noncrossing i i.2 j j.2 e.1 e.2.1 e.2.2 },
      fun _ => rfl, fun M hM => ?_⟩
    exact Spider.CrossinglessMatching.ext (funext fun i => Fin.ext (hM i))
  · rintro ⟨M, hM, -⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi e => ?_, fun i hi j hj hij hja haa => ?_⟩
    · exact hM ⟨i, hi⟩ ▸ (M.partner ⟨i, hi⟩).2
    · have := hM (M.partner ⟨i, hi⟩)
      rw [M.involutive, hM ⟨i, hi⟩] at this
      exact this.symm
    · exact M.ne_self ⟨i, hi⟩ (Fin.ext ((hM ⟨i, hi⟩).trans e))
    · refine M.noncrossing ⟨i, hi⟩ ⟨j, hj⟩ ⟨hij, ?_, ?_⟩
      · exact Fin.lt_def.2 ((hM ⟨i, hi⟩).symm ▸ hja)
      · exact Fin.lt_def.2 ((hM ⟨i, hi⟩).symm ▸ (hM ⟨j, hj⟩).symm ▸ haa)

end Published3.Links
