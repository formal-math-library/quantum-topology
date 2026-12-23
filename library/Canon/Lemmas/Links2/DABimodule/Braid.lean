import Canon.Lemmas.BorderedKnot.Invariance.CrossingWord
import Canon.Lemmas.BorderedKnot.Invariance.Windows
import Canon.Published2.DABimodule.Braid

/-!
# The bimodule of a braid and words of crossings

The official bimodule of a braid is that of the word of crossings of the proofs, which names the
upward points in another way.

## Main results

* `Published2.DABimodule.braidBimodule_eq`
-/

namespace Published2.DABimodule

open BorderedKnot DAOperations

variable {m k : ℕ} {S : Finset ℕ}

/-- The upward points below a word of crossings. -/
theorem upwardBelow_eq (S : Finset ℕ) : ∀ w : List (Bool × ℕ), upwardBelow w S = upwardPoints S w
  | [] => rfl
  | x :: w => congrArg (Finset.image (Equiv.swap x.2 (x.2 + 1))) (upwardBelow_eq S w)

/-- Another name for the upward points passes through a crossing. -/
theorem retarget_box {T T' : Finset ℕ} (h : T = T') (p : Bool) (i : ℕ)
    (X : DAOperations m k T m k S) :
    ((crossingOf p m k T i).box X).retarget (congrArg (Finset.image (Equiv.swap i (i + 1))) h) =
      (crossingOf p m k T' i).box (X.retarget h) := by
  subst h
  rfl

/-- The bimodule of a word of crossings is that of the braid. -/
theorem braidBimodule_eq : ∀ w : List (Bool × ℕ),
    (crossingWord m k S w).retarget (upwardBelow_eq S w) = braidBimodule m k S w
  | [] => by
    change straight m k S = identityBimodule m k S
    unfold straight identityBimodule
    congr 1
    funext s as s'
    rcases as with _ | ⟨a, _ | ⟨b, r⟩⟩
    · rfl
    · exact if_congr Iff.rfl rfl rfl
    · rfl
  | (true, i) :: w =>
    (retarget_box (upwardBelow_eq S w) true i _).trans (congrArg _ (braidBimodule_eq w))
  | (false, i) :: w =>
    (retarget_box (upwardBelow_eq S w) false i _).trans (congrArg _ (braidBimodule_eq w))

end Published2.DABimodule
