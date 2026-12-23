/-
Parallel sections of the adjoint bundle on the real line.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Gauge.SpecialUnitary
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Gauge.ReidemeisterTorsion.LineConnection
import Canon.Gauge.ReidemeisterTorsion

/-!
# Parallel sections on the real line

The connection `X dt` on the real line and its parallel sections
(`Gauge.IsReidemeisterTorsion.parallelSections`): a function `s` is parallel exactly when
`s' = s * X - X * s`, with an explicit parallel section for `SU(2)`.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

section Line

open IsReidemeisterTorsion

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- On the real line with the connection `X dt`, a differentiable function `s` with values in the
Lie algebra is a parallel section exactly when `s' = s * X - X * s`. -/
theorem mem_parallelSections_lineConnection_iff (X : 𝔸) (hX : X ∈ lieAlgebra G) (s s' : ℝ → 𝔸)
    (hs : ∀ t, HasDerivAt s (s' t) t) (hval : ∀ t, s t ∈ Submodule.span ℝ (lieAlgebra G)) :
    s ∈ parallelSections (lineConnection X hX) Set.univ ↔ ∀ t, s' t = s t * X - X * s t := by
  have hmf : ∀ t v : ℝ, NormedSpace.fromTangentSpace (s t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔸) s t v) =
      v • s' t := by
    intro t v
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, 𝔸) s t = ContinuousLinearMap.toSpanSingleton ℝ (s' t) :=
      (hs t).hasFDerivAt.hasMFDerivAt.mfderiv
    exact (congrArg (fun L : ℝ →L[ℝ] 𝔸 => L v) h1).trans
      (ContinuousLinearMap.toSpanSingleton_apply ℝ (s' t) v)
  constructor
  · intro h t
    have h1 := ((h t).2 (Set.mem_univ t)).2.2 (show ℝ from 1)
    have h2 := (hmf t 1).symm.trans h1
    rw [lineConnection_apply] at h2
    simpa using h2
  · intro h t
    refine ⟨fun ht => absurd (Set.mem_univ t) ht, fun _ => ⟨hval t, ?_, fun (v : ℝ) => ?_⟩⟩
    · exact (hs t).differentiableAt.mdifferentiableAt
    · have h3 := lineConnection_apply X hX t v
      refine (hmf t v).trans ?_
      refine Eq.trans ?_ (congrArg₂ (fun a b : 𝔸 => s t * a - b * s t) h3 h3).symm
      rw [h t, smul_sub, mul_smul_comm, smul_mul_assoc]

/-- A parallel section for a flat `SU(2)`-connection that is not trivial: on the real line with
the connection `X dt`, `X` diagonal with entries `i` and `-i`, the function with the
off-diagonal entries `exp (-2 i t)` and `-exp (2 i t)` is parallel.  This fixes the sign of the
bracket in `d_A s = ds + [A, s]`. -/
theorem mem_parallelSections_lineConnection_diagonal :
    (fun t : ℝ => !![0, Complex.exp (-2 * Complex.I * t); -Complex.exp (2 * Complex.I * t), 0]) ∈
      parallelSections (lineConnection !![Complex.I, 0; 0, -Complex.I]
        diagonal_mem_lieAlgebra_specialUnitaryGroup) Set.univ := by
  rw [mem_parallelSections_lineConnection_iff _ _ _ (fun t : ℝ =>
    !![0, -2 * Complex.I * Complex.exp (-2 * Complex.I * t);
      -(2 * Complex.I * Complex.exp (2 * Complex.I * t)), 0])]
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · intro t
    have h1 : HasDerivAt (fun t : ℝ => Complex.exp (-2 * Complex.I * t))
        (-2 * Complex.I * Complex.exp (-2 * Complex.I * t)) t := by
      have h : HasDerivAt (fun t : ℝ => -2 * Complex.I * (t : ℂ)) (-2 * Complex.I) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-2 * Complex.I)
      simpa [mul_comm] using h.cexp
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (2 * Complex.I * t))
        (2 * Complex.I * Complex.exp (2 * Complex.I * t)) t := by
      have h : HasDerivAt (fun t : ℝ => 2 * Complex.I * (t : ℂ)) (2 * Complex.I) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (2 * Complex.I)
      simpa [mul_comm] using h.cexp
    have e1 : (fun t : ℝ =>
        !![0, Complex.exp (-2 * Complex.I * t); -Complex.exp (2 * Complex.I * t), 0]) =
        fun t : ℝ =>
          Complex.exp (-2 * Complex.I * t) • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
            Complex.exp (2 * Complex.I * t) • (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
      funext t
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have e2 : !![0, -2 * Complex.I * Complex.exp (-2 * Complex.I * t);
        -(2 * Complex.I * Complex.exp (2 * Complex.I * t)), 0] =
        (-2 * Complex.I * Complex.exp (-2 * Complex.I * t)) •
            (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) +
          (2 * Complex.I * Complex.exp (2 * Complex.I * t)) •
            (!![0, 0; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [e1, e2]
    exact (h1.smul_const _).add (h2.smul_const _)
  · intro t
    refine Submodule.subset_span ?_
    rw [mem_lieAlgebra_specialUnitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.conjTranspose_apply, ← Complex.exp_conj, map_ofNat]
    · simp [Matrix.trace_fin_two]

end Line

end Gauge
