/-
A von Neumann algebra with a trace is a finite von Neumann algebra.
-/
import Canon.Lemmas.Links2.VonNeumann.CompleteBall
import Canon.Published2.FiniteVonNeumann
import Canon.Published2.GNS.Trace
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Von Neumann algebras with a trace

A von Neumann algebra of operators on a Hilbert space with a faithful normal tracial state is a
finite von Neumann algebra in the abstract sense: its unit ball is complete for the 2-norm.

## Main definition

* `Published2.FiniteVonNeumannAlgebra.ofIsTrace`
-/

open scoped InnerProductSpace Topology ComplexOrder
open Filter

noncomputable section

namespace Published2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The elements of a von Neumann algebra form a C*-algebra. -/
@[implicit_reducible]
def VonNeumann.cstarAlgebra (M : VonNeumannAlgebra H) : CStarAlgebra M.toStarSubalgebra :=
  have h : IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
    have h1 := Set.isClosed_centralizer (Set.centralizer (M : Set (H →L[ℂ] H)))
    rwa [M.centralizer_centralizer] at h1
  StarSubalgebra.cstarAlgebra M.toStarSubalgebra (h_closed := h)

attribute [local instance] VonNeumann.cstarAlgebra

variable {M : VonNeumannAlgebra H} {τ : (H →L[ℂ] H) → ℂ}

omit [CompleteSpace H] in
/-- For vectors of summable squared lengths, the squared lengths of their images under a bounded
operator are summable. -/
private theorem summable_norm_sq {ξ : ℕ → H} (hξ : Summable fun n => ‖ξ n‖ ^ 2) (x : H →L[ℂ] H) :
    Summable fun n => ‖x (ξ n)‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_) (hξ.mul_left (‖x‖ ^ 2))
  rw [← mul_pow]
  gcongr
  exact x.le_opNorm _

/-- The squared 2-norm is the sum of the squared lengths of the images of the vectors. -/
private theorem twoNorm_sq (h : M.IsTrace τ) {ξ : ℕ → H}
    (hτ : ∀ x ∈ M, τ x = ∑' n, ⟪ξ n, x (ξ n)⟫_ℂ) (x : M.toStarSubalgebra) :
    (TracialState.ofIsTrace h).twoNorm x ^ 2 = ∑' n, ‖(x : H →L[ℂ] H) (ξ n)‖ ^ 2 := by
  have h1 : TracialState.ofIsTrace h (star x * x) =
      ((∑' n, ‖(x : H →L[ℂ] H) (ξ n)‖ ^ 2 : ℝ) : ℂ) := by
    refine (hτ _ (star x * x).2).trans ?_
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    have h2 : ((star x * x : M.toStarSubalgebra) : H →L[ℂ] H) (ξ n) =
      star (x : H →L[ℂ] H) ((x : H →L[ℂ] H) (ξ n)) := rfl
    rw [h2, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [TracialState.twoNorm, h1, Complex.ofReal_re, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]

/-- A von Neumann algebra with a trace is a finite von Neumann algebra. -/
def FiniteVonNeumannAlgebra.ofIsTrace (h : M.IsTrace τ) :
    FiniteVonNeumannAlgebra M.toStarSubalgebra where
  toTracialState := TracialState.ofIsTrace h
  pos a ha := by
    refine lt_of_le_of_ne ((TracialState.ofIsTrace h).nonneg a) fun h0 => ha ?_
    exact Subtype.ext (h.2.2.2 a a.2 h0.symm)
  complete u hu hc := by
    obtain ⟨⟨ξ, hξ, hτ⟩, -, -, hfaith⟩ := id h
    have hsq := twoNorm_sq h hτ
    have hnn : ∀ y, 0 ≤ (TracialState.ofIsTrace h).twoNorm y := fun _ => Real.sqrt_nonneg _
    have hsep : ∀ x ∈ M, (∀ n, x (ξ n) = 0) → x = 0 := fun x hx h0 => by
      refine hfaith x hx ((hτ _ (mul_mem (star_mem hx) hx)).trans ?_)
      have h1 : ∀ n, ⟪ξ n, (star x * x) (ξ n)⟫_ℂ = 0 := fun n => by
        have h2 : (star x * x) (ξ n) = star x (x (ξ n)) := rfl
        rw [h2, h0 n, map_zero, inner_zero_right]
      rw [tsum_congr h1, tsum_zero]
    have hle : ∀ (y : M.toStarSubalgebra) n,
        ‖(y : H →L[ℂ] H) (ξ n)‖ ≤ (TracialState.ofIsTrace h).twoNorm y := fun y n => by
      refine le_of_sq_le_sq ?_ (hnn _)
      rw [hsq]
      exact (summable_norm_sq hξ y).le_tsum n fun _ _ => sq_nonneg _
    obtain ⟨x, hxM, hx1, hx⟩ := VonNeumann.exists_tendsto_of_cauchy hsep
      (u := fun i => (u i : H →L[ℂ] H)) (fun i => (u i).2) hu fun n =>
        Metric.cauchySeq_iff.2 fun ε hε => by
          obtain ⟨N, hN⟩ := hc ε hε
          refine ⟨N, fun i hi j hj => ?_⟩
          rw [dist_eq_norm]
          exact (hle (u i - u j) n).trans_lt (hN i hi j hj)
    refine ⟨⟨x, hxM⟩, hx1, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hc (ε / 2) (by positivity)
    refine ⟨N, fun i hi => ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hnn _)]
    refine lt_of_le_of_lt (le_of_sq_le_sq ?_ (by positivity)) (half_lt_self hε)
    rw [hsq]
    refine Real.tsum_le_of_sum_le (fun n => sq_nonneg _) fun s => ?_
    have h1 : Tendsto (fun j => ∑ n ∈ s, ‖((u i - u j : M.toStarSubalgebra) : H →L[ℂ] H) (ξ n)‖ ^ 2)
        atTop (𝓝 (∑ n ∈ s, ‖((u i : H →L[ℂ] H) - x) (ξ n)‖ ^ 2)) :=
      tendsto_finsetSum _ fun n _ => ((tendsto_const_nhds.sub (hx (ξ n))).norm).pow 2
    refine le_of_tendsto h1 (eventually_atTop.2 ⟨N, fun j hj => ?_⟩)
    refine ((summable_norm_sq hξ _).sum_le_tsum s fun _ _ => sq_nonneg _).trans ?_
    rw [← hsq]
    exact pow_le_pow_left₀ (hnn _) (hN i hi j hj).le 2

end Published2

end
