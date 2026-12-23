import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Exchange
import Canon.Published2.Braid.Exchange

/-!
# The exchange of two points

The exchange of two points of the line by a half turn is the exchange of two points of the plane,
for points that lie on the real axis.

## Main results

* `Published2.Links.Braid.exchangePath_eq_exchange`
-/

namespace Published2.Links.Braid

/-- **The exchanges of two points agree.** For points `x k` of the real line the motion
`Canon.Kontsevich.exchangePath` is the motion `Published2.Braid.exchange` of these points of the
plane; the sense of the turn `true` is the sign `1`, and `false` is `-1`. -/
theorem exchangePath_eq_exchange {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) (ccw : Bool) (k : Fin N)
    (t : ℝ) :
    Canon.Kontsevich.exchangePath x i j ccw k t =
      Published2.Braid.exchange (fun k => x k) i j (bif ccw then 1 else -1) t k := by
  have h : ((((if ccw then Real.pi else -Real.pi) * t : ℝ) : ℂ) * Complex.I) =
      ((bif ccw then 1 else -1 : ℤˣ) : ℤ) * t * Real.pi * Complex.I := by
    cases ccw <;> simp <;> ring
  rw [Canon.Kontsevich.exchangePath, Published2.Braid.exchange, h]
  by_cases h₁ : k = i
  · subst h₁
    simp only [true_or, if_true]
    push_cast
    ring
  · by_cases h₂ : k = j
    · subst h₂
      simp only [h₁, or_true, if_true, if_false]
      push_cast
      ring
    · simp [h₁, h₂]

end Published2.Links.Braid
