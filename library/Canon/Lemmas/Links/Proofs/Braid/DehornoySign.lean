/-
Artin's representation and the Dehornoy ordering on braid words.
-/
import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.Dehornoy.Order
import Canon.Lemmas.Links.Proofs.Braid.ArtinLetterWord

/-!
# Artin's representation and the Dehornoy ordering, computed on words

A braid word, a list of letters `(i, true)` for `σ i` and `(i, false)` for its inverse, acts on the
words of the free group by substitution. These computations give Artin's representation, and the
sign that is read off them is the sign of the braid in the Dehornoy ordering.

## Main results

* `Published.Links.DehornoySign.mk_artinWordStep`: the action of one letter on words.
* `Published.Links.DehornoySign.artinWordImage_eq`: the reduced word of the image of a generator.
* `Published.Links.DehornoySign.dehornoySign_iff`: the sign of a braid word.
-/

namespace Published.Links.DehornoySign

open _root_.Braid BraidGroup FreeGroup

variable {n : ℕ}

/-- The braid of a word in the Artin generators: the product of its letters. -/
def braidOf (w : List (Fin (n - 1) × Bool)) : BraidGroup n :=
  (w.map fun p => cond p.2 (σ p.1) (σ p.1)⁻¹).prod

/-- Artin's representation on the letters `x_0, …, x_{n-1}` of the free group on `x_0, x_1, …`. -/
theorem map_val_artinRepresentation (w : List (Fin (n - 1) × Bool)) (g : FreeGroup (Fin n)) :
    FreeGroup.map Fin.val (artinRepresentation n (braidOf w) g) =
      ((w.map (Prod.map Fin.val id)).map artinLetter).prod (FreeGroup.map Fin.val g) := by
  rw [Braid.map_val_artinRepresentation (fun i x => ?_), braidOf, ← mk_mk_eq_prod,
    artinAction_mk_mk]
  · rfl
  · rw [artinRepresentation, lift_σ]
    rfl

/-- **One letter.**  The substitution `Braid.artinWordStep` of a braid letter in a word of the free
group gives a word for the image under `Braid.artinRepresentation`: the generator `σ i` acts by its
automorphism, the letter for its inverse by the inverse automorphism. -/
theorem mk_artinWordStep (l : Fin (n - 1) × Bool) (L : List (Fin n × Bool)) :
    FreeGroup.mk (artinWordStep (Prod.map Fin.val id l) (L.map (Prod.map Fin.val id))) =
      FreeGroup.map Fin.val
        (artinRepresentation n (cond l.2 (σ l.1) (σ l.1)⁻¹) (FreeGroup.mk L)) := by
  have h := map_val_artinRepresentation [l] (FreeGroup.mk L)
  simp only [braidOf, List.map_cons, List.map_nil, List.prod_singleton] at h
  rw [h, Braid.mk_artinWordStep, SharedLemmasB.map_val_mk]

/-- **Images of generators.**  The word `Braid.artinWordImage` of a braid word and a free generator
is the reduced word of the image of the generator under `Braid.artinRepresentation` of the braid. -/
theorem artinWordImage_eq (w : List (Fin (n - 1) × Bool)) (j : Fin n) :
    artinWordImage (w.map (Prod.map Fin.val id)) j =
      (artinRepresentation n (braidOf w) (of j)).toWord.map (Prod.map Fin.val id) := by
  rw [← Links.Braid.toWord_map_val, map_val_artinRepresentation, FreeGroup.map.of,
    Braid.artinWordImage_eq]

/-- **The sign of a braid word.**  The sign `Braid.dehornoySign` of a braid word is `1` exactly when
its braid is positive in the Dehornoy ordering (`Braid.BraidGroup.IsSigmaPositive`), `-1` exactly
when it is negative (`Braid.BraidGroup.IsSigmaNegative`) and `0` exactly when it is trivial. -/
theorem dehornoySign_iff (w : List (Fin (n - 1) × Bool)) :
    (dehornoySign n (w.map (Prod.map Fin.val id)) = 1 ↔ (braidOf w).IsSigmaPositive) ∧
      (dehornoySign n (w.map (Prod.map Fin.val id)) = -1 ↔ (braidOf w).IsSigmaNegative) ∧
      (dehornoySign n (w.map (Prod.map Fin.val id)) = 0 ↔ braidOf w = 1) := by
  have hw : mk n (FreeGroup.mk w) = braidOf w := mk_mk_eq_prod w
  have hneg : (braidOf w).IsSigmaNegative →
      dehornoySign n (w.map (Prod.map Fin.val id)) = -1 := fun h => by
    obtain ⟨i, w', ⟨hpos, hneg, hge⟩, hw'⟩ := isSigmaPositive_iff_exists_mk.1 h
    exact dehornoySign_eq_neg_one hge hpos hneg (hw'.trans (congrArg _ hw.symm))
  have hpos := (dehornoySign_eq_one_iff w).2
  have hone := dehornoySign_eq_zero (w := w)
  rw [hw] at hpos hone
  rcases isSigmaPositive_or_isSigmaNegative_or_eq_one (braidOf w) with h | h | h
  · simp [hpos h, h, h.not_isSigmaNegative, h.ne_one]
  · simp [hneg h, h, h.not_isSigmaPositive, h.ne_one]
  · simp [hone h, h, not_isSigmaPositive_one, not_isSigmaNegative_one]

end Published.Links.DehornoySign
