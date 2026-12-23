/-
Generic small combinations of slice terms are regular perturbations, over a closed orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Nondegenerate
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.TermCombination

/-!
# Regular combinations of slice terms

If smooth slice terms detect the kernels of the extended Hessians at the critical connections of a
perturbed Chern-Simons function, then small combinations of finitely many of them make all critical
connections of near functions non-degenerate.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.exists_isRegular`.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open Set MeasureTheory

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] [ConnectedSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {𝓕 : Set (SliceTerm F)}

/-- **Generic perturbations are regular.**  If the terms in `𝓕` detect the kernels of the extended
Hessian at the critical connections of `S`, then finitely many of them make regular all smooth
perturbations near `S`, with coefficients as small as one likes. -/
theorem exists_isRegular (h𝓕 : ∀ R ∈ 𝓕, R.IsSmoothTerm)
    (h : ∀ A (hA : S.IsCritical A), ∀ u, S.hessian hA.1 u = 0 →
      (∀ R ∈ 𝓕, ∫ x, ⟪R.toFun A x, (u x).1.snd⟫ ∂T.volume = 0) → u = 0) :
    ∃ (k : ℕ) (R : Fin k → SliceTerm F), (∀ j, R j ∈ 𝓕) ∧ ∃ r > 0, ∀ Q : SliceTerm F,
      Q.IsSmoothTerm → Q.IsNear S r → ∀ ε > 0, ∃ (c : Fin k → ℝ) (P : SliceTerm F), ‖c‖ ≤ ε ∧
        P.IsSmoothTerm ∧ P.IsRegular ∧
          ∀ A, P.function A = Q.function A + ∑ j, c j * (R j).function A := by
  obtain ⟨k, R, hR, r, hr, hd⟩ := exists_finite_detecting h
  obtain ⟨K, hK, hK'⟩ := exists_isNear R
  refine ⟨k, R, hR, r / 2, half_pos hr, fun Q hQ hQS ε hε => ?_⟩
  have hP (c : Fin k → ℝ) (A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      (Q + combination R c).function A = Q.function A + ∑ j, c j * (R j).function A :=
    congrArg (_ + ·) (combination_function R c A)
  obtain ⟨c, hc, hcr⟩ := (Measure.dense_of_ae (ae_hessian_eq_zero fun c A _ =>
    hP c A)).exists_mem_open Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self (lt_min (div_pos (half_pos hr) hK) hε)⟩
  rw [mem_ball_zero_iff, lt_min_iff, lt_div_iff₀ hK] at hcr
  exact ⟨c, _, hcr.2.le, isSmoothTerm_ofField (hQ.add (isSmoothTerm_combination c fun j =>
    h𝓕 _ (hR j))), fun A hA => hc A hA (hd _ ((hK' c _ Q (fun A _ => hP c A) _ hcr.1.le).trans hQS
      (add_halves r).le) A hA), hP c⟩

end FurtherProofs.Orbifold.SliceTerm
