/-
Hitchin's connection with the derivative of the Ricci potential along real tangent vectors: the
formula, as we read and formalise it, fails in Lean.
-/
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.HitchinPotential.Multiplier
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.HitchinPotential.RotatedVector
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.HitchinPotential.VaryingPotential

/-!
# Our reading of Hitchin's connection with the real derivative of the Ricci potential fails in Lean

A formula for Hitchin's connection in the Verlinde bundle `V_k` is

`∇_v s = v[s] - (Δ_G s - 2 ∇_{G∂F} s + k v[F] s) / 2(k + n)`, where `v[I] = G·ω`,

for all real tangent vectors `v` of Teichmüller space.  For `(g, n, d) = (2, 2, 0)`, where the Ricci
potentials `F` exist, our reading of it in Lean gives no connection in `V_k`, at no level `k`.  This stays so if the terms
get any other factors, the last one not zero.  So no normalisation of `ω`, `G` and `F` and no other
meaning of the level makes our reading of the formula hold in Lean.

**The reason.**  Let `v'` be the tangent vector `v` turned by `√-1`.  Its tensor is `√-1 G`, so the
terms with `G` cancel in `u(v') - √-1 u(v)`, and the function `v'[F] - √-1 v[F]` multiplies the
holomorphic sections of `L^k`.  These form a space of finite dimension, so the function is constant,
and with it `v[F]`.  But `v[F]` is not constant for every `v`, because the potentials depend on the
complex structure.

In the true formula, `StatementNotions.exists_hitchinConnection_projectivelyFlat`, the derivative of
`F` is taken along the part of type `(1, 0)` of `v`.

## Main results

* `FurtherProofs.not_preservesFibres_of_realDerivative`: **the formula with the real derivative
  `v[F]` gives no connection in the Verlinde bundle.**
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open FurtherProofs.HitchinFlatness
open scoped MatrixGroups

noncomputable section

namespace FurtherProofs

/-- **Our formalisation of Hitchin's connection with the real derivative of the potential fails in Lean** for
`(g, n, d) = (2, 2, 0)`: with the Ricci potentials `F`, no operators
`u(v)s = (Δ_G s + a ∇_{G∂F} s + b k v[F] s) / r(k + l)` give a connection `v[s] - u(v)s` in the
Verlinde bundle of level `k`. -/
theorem not_preservesFibres_of_realDerivative {Q : QuantumModuli 2 2 0}
    {F : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → irreducibleModuli 2 2 0 → ℝ}
    (hF : Q.AreRicciPotentials F) {r b : ℂ} (hr : r ≠ 0) (hb : b ≠ 0) (a : ℂ) (l : ℕ) (k : ℕ+) :
    ¬ ∃ u, IsFormulaWithFactors Q r a b l F
        (fun c t m => ((deriv (fun τ => F (c τ) m) t : ℝ) : ℂ)) k u ∧
      PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
        (fun h hh => Q.verlindeFibre k h hh) markingVelocity u (Q.IsSmoothVerlindeSection k) := by
  rintro ⟨u, hu, hp⟩
  obtain ⟨c, hc, t, m, m', hne⟩ := exists_deriv_potential_ne hF
  obtain ⟨c', hc', hct, hrot⟩ := FurtherNotions.HitchinFormula.exists_isRotatedVariation Q hc t
  obtain ⟨x, hx⟩ := exists_forall_eq_of_mul_mem_verlindeFibre (hc.1 t)
    (ψ := fun m => (deriv (fun τ => F (c' τ) m) t : ℝ) -
      Complex.I * (deriv (fun τ => F (c τ) m) t : ℝ))
    fun s hs => mul_mem_verlindeFibre_of_isFormulaWithFactors hr hb hu hp hc hc' hct hrot hs
  have h1 := congrArg Complex.im ((hx m).trans (hx m').symm)
  simp at h1
  exact hne h1

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
