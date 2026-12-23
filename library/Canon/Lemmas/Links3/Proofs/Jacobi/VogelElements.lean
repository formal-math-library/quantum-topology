import Canon.Jacobi.VogelElements
import Canon.Lemmas.Jacobi.VogelElement

/-!
# Vogel's elements as diagrams and as elements of his algebra

Vogel's `t` and `x_k` are the classes `Jacobi.vogelT` and `Jacobi.vogelX k` of the triangle and of
the ladders, in the space of connected diagrams with three legs. The proofs use them as elements
`Jacobi.Lambda.T` and `Jacobi.Lambda.X k` of Vogel's algebra `Λ`, whose elements are the
alternating ones among these classes.

## Main results

* `eq_T_iff`, `eq_X_iff`: an element of `Λ` is `T`, or `X k`, exactly when its class is `t`, or
  `x_k`.
-/

namespace Published3.Links.VogelElements

/-- An element of Vogel's algebra is `T` exactly when its class of diagrams is Vogel's `t`. -/
theorem eq_T_iff (u : Jacobi.Lambda) :
    u = Jacobi.Lambda.T ↔
      Jacobi.Lambda.val u = (Jacobi.vogelT : Jacobi.Space ℚ (Fin 3)) :=
  ⟨fun h => h ▸ rfl, fun h => Jacobi.Lambda.val_injective h⟩

/-- An element of Vogel's algebra is `X k` exactly when its class of diagrams is Vogel's `x_k`. -/
theorem eq_X_iff (k : ℕ) (u : Jacobi.Lambda) :
    u = Jacobi.Lambda.X k ↔
      Jacobi.Lambda.val u = (Jacobi.vogelX k : Jacobi.Space ℚ (Fin 3)) :=
  ⟨fun h => h ▸ rfl, fun h => Jacobi.Lambda.val_injective h⟩

end Published3.Links.VogelElements
