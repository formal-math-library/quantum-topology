/-
The theorem on Hitchin's connection, read with the other sign of the curvature, fails in Lean as we formalise it.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.HitchinDerivative
import Canon.Lemmas.StatementNotions.BivectorSign
import Canon.Lemmas.StatementNotions.PublishedPotentials
import Canon.StatementNotions.AtiyahBottCurvature

/-!
# Hitchin's connection with the other sign of the curvature, as we formalise it, fails in Lean

Andersen's paper on asymptotic faithfulness gives Hitchin's connection in the Verlinde bundle `V_k`
by the formula

`∇_v s = v[s] - (Δ_G s - 2 ∇_{G∂F} s + k v[F] s) / 2(k + n)`

for the moduli space of flat `SU(n)`-connections on a surface of genus `g` with holonomy
`exp (2πi d/n)` around a point.  Here `n` and `d` are coprime, or `(g, n, d) = (2, 2, 0)`.

In this file the line bundle `L` has the curvature `-√-1 λω` with `λ = n / gcd (n, d)`, the level of
`L^k` is `λk`, and `v[F]` is the derivative of `F` along the real tangent vector `v`.  As we read it, the
claim that the formula gives a connection with scalar curvature at every level fails.  It is true
when the curvature of `L` is `√-1 λω` and `v[F]` is taken along the vector of type `(1, 0)`:
`QuantumRep.SUn.exists_hitchinConnection_projectivelyFlat`.

**The witness** is `(2, 2, 0)`, with any tangent vector `v` of Teichmüller space for which `v[F]` is
not constant, and the vector `v'` that it becomes when it is turned by `√-1`.  Its tensor is `√-1 G`,
so if both operators gave a connection, `v'[F] - √-1 v[F]` would multiply `V_k` into itself and be
constant.

## Main results

* `FurtherProofs.not_preservesVerlindeBundle_of_hasPublishedFormula`: for `(2, 2, 0)` our reading of the formula
  with this sign fails in Lean: it gives no connection in any Verlinde bundle.
* `FurtherProofs.not_forall_exists_hitchinConnection_projectivelyFlat`: **with this sign our
  formalisation of the theorem fails in Lean.**
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open FurtherProofs.HitchinFlatness StatementNotions
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs

variable {g n : ℕ} {d : ZMod n}

/-- The published operators in terms of factors. -/
theorem isFormulaWithFactors_of_hasPublishedFormula {Q : QuantumModuli g n d} {k : ℕ+}
    {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}
    (hu : HasPublishedFormula Q k u) :
    ∃ F, Q.AreRicciPotentials F ∧ IsFormulaWithFactors Q (-2) (-2) (-1) (ricciConstant n d) F
      (fun c t m => ((deriv (fun τ => F (c τ) m) t : ℝ) : ℂ)) k u := by
  let := Q.charted
  obtain ⟨F, hF⟩ := hu
  refine ⟨F, fun h hh => (hF (fun _ => h) ⟨fun _ => hh, fun _ _ _ => contDiff_const⟩ 0).1 ⟨h, hh⟩,
    fun c hc t => ?_⟩
  obtain ⟨-, J', F', G, hJ, hF', hG, hB⟩ := hF c hc t
  obtain rfl : F' = fun m => deriv (fun τ => F (c τ) m) t := funext fun m => (hF' m).deriv.symm
  have hJ' : ∀ m, J' m = Q.complexStructureVariation c hc t m := fun m => funext fun Y =>
    (hJ m Y).unique (hasDerivAt_complexStructure hc t m Y)
  have hswap : ∀ m v w, curvatureBilin Q m v w = -curvatureBilin Q m w v := fun m v w =>
    (congrArg (2 * Real.pi * ·) (form_swap m v w)).trans (mul_neg _ _)
  refine ⟨-G, fun m => (isContractedBivector_flip_iff (hswap m)).1 (hJ' m ▸ hG m),
    fun s hs p N a H W ha hH hW hGa => ?_⟩
  have h1 : ∀ i j, Q.cov k (fun q => -a i j (Q.projIrr q) * Q.cov k s q (W j q)) p (W i p) =
      -Q.cov k (fun q => a i j (Q.projIrr q) * Q.cov k s q (W j q)) p (W i p) := fun i j => by
    simpa only [neg_mul, one_mul] using cov_const_mul (-1)
      (fun q => a i j (Q.projIrr q) * Q.cov k s q (W j q)) p (W i p)
  refine (hB s ⟨hs.1, fun c p => hs.2 c p _ rfl⟩ p N (fun i j m => -a i j m) H W
    ⟨fun i j => (FurtherNotions.HitchinFormula.contMDiff_of_re_im (ha i j)).neg, hH,
      hW.mono fun q hq i => ContinuousLinearMap.ext fun Y => hq i Y,
      hGa.mono fun q hq => isBivectorDecomposition_neg hq⟩).trans ?_
  refine (congrArg₂ (fun x y => 1 / (2 * ((k : ℂ) + ricciConstant n d)) *
    (x - 2 * y + k * _ * s p))
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      (congrArg (· * _) (neg_mul _ _)).trans (neg_mul _ _))).trans ?_
  have h2 : ∀ A B f z x : ℂ, 1 / (2 * x) * (-A - 2 * -B + k * f * z) =
      (A + -2 * B + -1 * k * f * z) / (-2 * x) := fun A B f z x => by ring
  simp only [Finset.sum_neg_distrib]
  exact h2 _ _ _ _ _

/-- **The published formula gives no connection** in any Verlinde bundle for `(2, 2, 0)`. -/
theorem not_preservesVerlindeBundle_of_hasPublishedFormula (Q : QuantumModuli 2 2 0) (k : ℕ+) :
    ¬ ∃ u, HasPublishedFormula Q k u ∧ Q.PreservesVerlindeBundle k u := by
  rintro ⟨u, hu, hp⟩
  obtain ⟨F, hF, h⟩ := isFormulaWithFactors_of_hasPublishedFormula hu
  exact not_preservesFibres_of_realDerivative (Q := Q) (F := F) hF (neg_ne_zero.2 two_ne_zero)
    (neg_ne_zero.2 one_ne_zero) _ _ k ⟨u, h, hp.2⟩

/-- **With the curvature `-√-1 ω` the theorem, as we read and formalise it, fails in Lean.**
This is the negation of the claim with `HasPublishedFormula` in place of the formula of
`QuantumRep.SUn.exists_hitchinConnection_projectivelyFlat`. -/
theorem not_forall_exists_hitchinConnection_projectivelyFlat :
    ¬ ∀ {g n : ℕ} (_ : 2 ≤ g) (_ : 2 ≤ n) (d : ZMod n)
    (_ : Nat.Coprime d.val n ∨ (g = 2 ∧ n = 2 ∧ d = 0)),
    CompactSpace (SpecialUnitaryModuli g n d) ∧ T2Space (SpecialUnitaryModuli g n d) ∧
    (Nat.Coprime d.val n → irreducibleModuli g n d = Set.univ) ∧
    (∃ Q : QuantumModuli g n d, Q.IsAmple) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ Q : QuantumModuli g n d, HasAtiyahBottCurvature Q c) ∧
    ∀ (Q : QuantumModuli g n d) (k : ℕ+),
      (letI := Q.charted
        ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin (2 * ((n ^ 2 - 1) * (g - 1)))))
            (SpecialUnitaryModuli g n d),
          IsManifold (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) ∞ (SpecialUnitaryModuli g n d) ∧
          IsLocalDiffeomorph (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) (𝓡 (2 * ((n ^ 2 - 1) * (g - 1)))) ∞
            (Subtype.val : irreducibleModuli g n d → SpecialUnitaryModuli g n d)) ∧
      (∃ N : ℕ, ∀ h hh, FiniteDimensional ℂ (Q.verlindeFibre k h hh) ∧
        Module.finrank ℂ (Q.verlindeFibre k h hh) = N) ∧
      (∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh,
        ∃ S, Q.IsSmoothVerlindeSection k S ∧ S h = s) ∧
      (∃ u, HasPublishedFormula Q k u) ∧
      ∀ u, HasPublishedFormula Q k u →
        Q.PreservesVerlindeBundle k u ∧
        Q.HasScalarCurvature k u ∧
        ∃ hop : Q.IsHitchinOperator k u, ∀ h hh, ∀ s ∈ Q.verlindeFibre k h hh, s ≠ 0 →
          ∃ T, Q.IsCovariantConstant k u hop T ∧ T h = s := by
  intro h
  obtain ⟨-, -, -, ⟨Q, -⟩, -, hall⟩ := h (g := 2) (n := 2) le_rfl le_rfl 0 (Or.inr ⟨rfl, rfl, rfl⟩)
  obtain ⟨-, -, -, ⟨u, hu⟩, hu'⟩ := hall Q 1
  exact not_preservesVerlindeBundle_of_hasPublishedFormula Q 1 ⟨u, hu, (hu' u hu).1⟩

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
