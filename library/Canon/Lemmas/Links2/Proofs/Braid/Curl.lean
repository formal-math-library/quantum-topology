import Canon.Braid.PositiveStabilisation
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.Links2.Proofs.Braid.Markov
import Canon.Other.Proofs.Lemmas.Braid.Closure.SplitCurl

/-!
# The braid beside a curl is a stabilisation

`Canon.BraidWord.withCurl w o` adds to a braid word on `n` strands two strands on the right and one
crossing of them, positive if `o` is true and negative if it is false. Its braid is a stabilisation
of the braid of `w` with one straight strand added, and for the positive crossing it is the one and
only braid that a positive Markov move makes of that braid.

## Main results

* `Published2.Links.Braid.positiveMarkovMove_iff_withCurl`: the positive Markov moves.
* `Published2.Links.Braid.positiveMarkovMove_withCurl_iff`: the sign of the crossing.
* `Published2.Links.Braid.isStabilisation_withCurl`: both signs are stabilisations.
-/

namespace Published2.Links.Braid

open _root_.Braid (BraidGroup PositiveMarkovMove IsStabilisation)

variable {n : ℕ}

/-- The braid of a word with two more strands and one crossing of them. -/
theorem mk_withCurl (w : Canon.BraidWord n) (o : Bool) :
    BraidGroup.mk (n + 2) (FreeGroup.mk (w.withCurl o)) =
      BraidGroup.inclSucc (n + 1) (BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w))) *
        cond o (BraidGroup.σ (n := n + 2) (Fin.last n))
          (BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹ := by
  apply (Bridge.Braid.groupEquiv (n + 2)).injective
  rw [_root_.Braid.groupEquiv_mk, Canon.BraidWord.ofWord_withCurl, Canon.BraidGroup.stabilization,
    map_mul, groupEquiv_inclSucc, groupEquiv_inclSucc, _root_.Braid.groupEquiv_mk]
  congr 1
  cases o
  · exact ((map_inv _ _).trans (congrArg _ (Bridge.Braid.groupEquiv_σ _))).symm
  · exact (Bridge.Braid.groupEquiv_σ _).symm

/-- The positive crossing and the negative one of two strands are different braids. -/
private theorem σ_ne_inv {m : ℕ} (i : Fin (m - 1)) : BraidGroup.σ i ≠ (BraidGroup.σ i)⁻¹ := by
  intro h
  have := congrArg (fun β => Multiplicative.toAdd (BraidGroup.exponentSum m β)) h
  simp at this

/-- **The positive Markov moves.** A positive Markov move turns the braid of a word `w` with one
more strand into the braid of `w.withCurl true` and into no other braid. -/
theorem positiveMarkovMove_iff_withCurl (w : Canon.BraidWord n) (y : Σ n, BraidGroup n) :
    PositiveMarkovMove ⟨n + 1, BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w))⟩ y ↔
      y = ⟨n + 2, BraidGroup.mk (n + 2) (FreeGroup.mk (w.withCurl true))⟩ := by
  rw [mk_withCurl]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain rfl : i = Fin.last n := Fin.ext (Nat.succ.inj hi)
    rfl
  · rintro rfl
    exact ⟨Fin.last n, rfl, rfl⟩

/-- **The sign of the crossing.** The braid of `w.withCurl o` comes by a positive Markov move from
the braid of `w` with one more strand exactly when the crossing is positive. -/
theorem positiveMarkovMove_withCurl_iff (w : Canon.BraidWord n) (o : Bool) :
    PositiveMarkovMove ⟨n + 1, BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w))⟩
        ⟨n + 2, BraidGroup.mk (n + 2) (FreeGroup.mk (w.withCurl o))⟩ ↔ o = true := by
  rw [positiveMarkovMove_iff_withCurl, Sigma.mk.injEq, heq_eq_eq, mk_withCurl, mk_withCurl,
    mul_right_inj]
  cases o
  · simpa using (σ_ne_inv (m := n + 2) (Fin.last n)).symm
  · simp

/-- **Both signs are stabilisations.** For either sign of the crossing the braid of `w.withCurl o`
is a stabilisation of the braid of `w` with one more strand. -/
theorem isStabilisation_withCurl (w : Canon.BraidWord n) (o : Bool) :
    IsStabilisation ⟨n + 1, BraidGroup.inclSucc n (BraidGroup.mk n (FreeGroup.mk w))⟩
      ⟨n + 2, BraidGroup.mk (n + 2) (FreeGroup.mk (w.withCurl o))⟩ := by
  rw [mk_withCurl]
  refine ⟨Fin.last n, rfl, ?_⟩
  cases o
  · exact Or.inr rfl
  · exact Or.inl rfl

end Published2.Links.Braid
