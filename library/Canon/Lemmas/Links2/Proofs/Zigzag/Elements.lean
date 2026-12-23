import Canon.Lemmas.Zigzag.Faithful.Elements

/-!
# The basis elements of the zigzag algebra

The proofs write the arrow between two vertices for all pairs of vertices, and the idempotents and
loops as elements of the left ideals that they generate.  These are the official basis elements
`ZigzagAlgebra.path`, `ZigzagAlgebra.e` and `ZigzagAlgebra.X`.

## Main results

* `Published2.Links.Zigzag.arrowVec_eq`
* `Published2.Links.Zigzag.coe_idemVec`, `Published2.Links.Zigzag.coe_loopVec`
-/

open ZigzagAlgebra

universe u

namespace Published2.Links.Zigzag

variable {k : Type u} [Field k] {m : ℕ}

/-- **Arrows.**  For every pair of vertices, the arrow `(v | i)` of the proofs is the official arrow
if `v` and `i` are neighbours, and zero if not. -/
theorem arrowVec_eq (v i : Fin m) : (arrowVec v i : ZigzagAlgebra k m) =
    if h : (v : ℕ) + 1 = i ∨ (i : ℕ) + 1 = v then path ⟨(v, i), h⟩ else 0 := by
  split_ifs with h
  · refine ZigzagAlgebra.ext rfl (funext fun p => ?_) rfl
    simp [arrowVec, path, Pi.single_apply, Subtype.ext_iff]
  · refine ZigzagAlgebra.ext rfl (funext fun p => if_neg fun hp => h ?_) rfl
    have := p.2
    rwa [hp] at this

/-- **Idempotents.**  The generator of the left ideal of a vertex is the official idempotent. -/
theorem coe_idemVec (i : Fin m) : (idemVec (k := k) i : ZigzagAlgebra k m) = e i :=
  rfl

/-- **Loops.**  The loop in the left ideal of a vertex is the official loop. -/
theorem coe_loopVec (i : Fin m) : (loopVec (k := k) i : ZigzagAlgebra k m) = X i :=
  rfl

end Published2.Links.Zigzag
