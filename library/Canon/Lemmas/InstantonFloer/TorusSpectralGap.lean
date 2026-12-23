/-
The spectral gap of the extended Hessian at the trivial connection of the flat three-torus.
-/
import Canon.Lemmas.Analysis.TorusFourierDeriv
import Canon.Lemmas.InstantonFloer.ClosedModels
import Canon.Lemmas.Manifold.Divergence.WeakDerivative
import Canon.Lemmas.Manifold.TorusFourierWeak

/-!
# The spectral gap at the trivial connection of the torus

The extended Hessian at the trivial connection squares to the Laplacian on every component, so a
smooth eigenpair with eigenvalue `μ`, `0 < |μ| < 2π`, vanishes: its Fourier coefficients do.

* `InstantonFloer.Closed.eq_zero_of_extendedHessian_zero_eq_smul`: the statement.
-/

open scoped Manifold ContDiff Quaternion Real
open MeasureTheory
open Manifold.FlatTorus (proj torusPhase haar)

noncomputable section

namespace InstantonFloer.Closed

/-- The algebra of the symbol: four numbers with the equations of an eigenpair vanish. -/
theorem symbol_eq_zero {k : Fin 3 → ℂ} {m : ℂ} {F : ℂ} {G : Fin 3 → ℂ}
    (hm : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + m ^ 2 ≠ 0)
    (h : -(k 0 * G 0 + k 1 * G 1 + k 2 * G 2) = m * F)
    (h0 : k 0 * F + (k 1 * G 2 - k 2 * G 1) = m * G 0)
    (h1 : k 1 * F + (k 2 * G 0 - k 0 * G 2) = m * G 1)
    (h2 : k 2 * F + (k 0 * G 1 - k 1 * G 0) = m * G 2) :
    F = 0 ∧ ∀ a, G a = 0 := by
  have hF : (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + m ^ 2) * F = 0 := by
    linear_combination k 0 * h0 + k 1 * h1 + k 2 * h2 - m * h
  have hF0 : F = 0 := (mul_eq_zero.1 hF).resolve_left hm
  subst hF0
  have hG : ∀ a, (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 + m ^ 2) * G a = 0 := by
    intro a
    fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination -m * h0 - (k 1 * h2 - k 2 * h1) - k 0 * h
    · linear_combination -m * h1 - (k 2 * h0 - k 0 * h2) - k 1 * h
    · linear_combination -m * h2 - (k 0 * h1 - k 1 * h0) - k 2 * h
  exact ⟨rfl, fun a => (mul_eq_zero.1 (hG a)).resolve_left hm⟩

/-- The characters are integrable against continuous functions. -/
theorem integrable_torusPhase_mul {f : Manifold.FlatTorus 3 → ℂ} (hf : Continuous f)
    (n : Fin 3 → ℤ) : Integrable (fun q => torusPhase n q * f q) (haar 3) :=
  (Manifold.FlatTorus.memLp_haar_of_continuous
    ((Manifold.FlatTorus.continuous_torusPhase n).mul hf) 1).integrable le_rfl

/-- **The spectral gap.**  A smooth pair with eigenvalue of absolute value in `(0, 2π)` of the
extended Hessian at the trivial connection of the torus is zero. -/
theorem eq_zero_of_extendedHessian_zero_eq_smul {u : Pair (Manifold.FlatTorus 3)} {μ : ℝ}
    (hu1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1)
    (hu2 : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u.2 a))
    (h : extendedHessian torusModel 0 u = μ • u) (hμ : μ ≠ 0) (hμ' : |μ| < 2 * π) : u = 0 := by
  suffices key : ∀ L : ℍ[ℝ] →L[ℝ] ℂ, ∀ q, L (u.1 q) = 0 ∧ ∀ a, L (u.2 a q) = 0 by
    have hz : ∀ v : ℍ[ℝ], (∀ L : ℍ[ℝ] →L[ℝ] ℂ, L v = 0) → v = 0 := fun v hv => by
      refine ext_inner_right ℝ fun w => ?_
      have := congrArg Complex.re (hv (Complex.ofRealCLM.comp (innerSL ℝ w)))
      simpa [real_inner_comm] using this
    exact Prod.ext (funext fun q => hz _ fun L => (key L q).1)
      (funext fun a => funext fun q => hz _ fun L => (key L q).2 a)
  intro L
  -- the components and their derivatives
  let f : Manifold.FlatTorus 3 → ℂ := fun q => L (u.1 q)
  let g : Fin 3 → Manifold.FlatTorus 3 → ℂ := fun a q => L (u.2 a q)
  let D : Fin 3 → (Manifold.FlatTorus 3 → ℂ) → Manifold.FlatTorus 3 → ℂ := fun j =>
    Manifold.frameDeriv Manifold.FlatTorus.torusFrame j
  have hsm : ∀ {w : Manifold.FlatTorus 3 → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w →
      ContDiff ℝ 1 (w ∘ proj) := fun hw =>
    ((Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _).1 hw).of_le (by simp)
  have hL : ∀ {w : Manifold.FlatTorus 3 → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w → ∀ j q,
      L (torusModel.deriv j w q) = D j (fun y => L (w y)) q := fun hw j q =>
    (Manifold.FlatTorus.frameDeriv_torusFrame_clm_comp L (hsm hw) j q).symm
  have hcd : ∀ {w : Manifold.FlatTorus 3 → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w →
      ContDiff ℝ 1 ((fun y => L (w y)) ∘ proj) := fun hw => L.contDiff.comp (hsm hw)
  have hcD : ∀ {w : Manifold.FlatTorus 3 → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w → ∀ j,
      Continuous (D j fun y => L (w y)) := fun hw j =>
    Manifold.FlatTorus.continuous_frameDeriv_torusFrame (hcd hw) j
  have hc : ∀ {w : Manifold.FlatTorus 3 → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w →
      Continuous fun y => L (w y) := fun hw => L.continuous.comp hw.continuous
  -- the equations
  have e : ∀ q, -(D 0 (g 0) q + D 1 (g 1) q + D 2 (g 2) q) = μ • f q := fun q => by
    have h' := congrArg L (congrFun (congrArg Prod.fst h) q)
    simpa [extendedHessian, covAdjoint, Ring.lie_def, torusModel_frameDivergence, Fin.sum_univ_three,
      hL (hu2 0), hL (hu2 1), hL (hu2 2), f, g] using h'
  have e' : ∀ a q, D a f q + (D (a + 1) (g (a + 2)) q - D (a + 2) (g (a + 1)) q) = μ • g a q :=
    fun a q => by
    have h' := congrArg L (congrFun (congrFun (congrArg Prod.snd h) a) q)
    simpa [extendedHessian, covDeriv, starCovCurl, Ring.lie_def, torusModel_structureFunction,
      hL hu1, hL (hu2 (a + 1)), hL (hu2 (a + 2)), f, g] using h'
  -- the coefficients
  let C : (Manifold.FlatTorus 3 → ℂ) → (Fin 3 → ℤ) → ℂ := fun w n =>
    UnitAddTorus.mFourierCoeff w n
  have hD : ∀ {w : Manifold.FlatTorus 3 → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ w → ∀ j n,
      C (D j fun y => L (w y)) n = (2 * π * Complex.I * n j) * C (fun y => L (w y)) n :=
    fun hw j n => Manifold.FlatTorus.mFourierCoeff_of_isWeakFrameDeriv
      (Manifold.isWeakFrameDeriv_frameDeriv Manifold.FlatTorus.isLocalFrameOn_torusFrame j
        ((L.contMDiff.comp hw).of_le (by simp))) n
  have hzero : ∀ n, C f n = 0 ∧ ∀ a, C (g a) n = 0 := by
    intro n
    have hI : ∀ {w : Manifold.FlatTorus 3 → ℂ}, Continuous w →
        Integrable (fun q => torusPhase (-n) q * w q) (haar 3) := fun hw =>
      integrable_torusPhase_mul hw (-n)
    have hsmul : ∀ w : Manifold.FlatTorus 3 → ℂ, C (fun q => μ • w q) n = μ * C w n := fun w => by
      simp only [C, Manifold.FlatTorus.mFourierCoeff_eq_integral_haar, Complex.real_smul]
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun q => by ring)
    have E : -((2 * π * Complex.I * n 0) * C (g 0) n + (2 * π * Complex.I * n 1) * C (g 1) n +
        (2 * π * Complex.I * n 2) * C (g 2) n) = μ * C f n := by
      rw [← hsmul, ← hD (hu2 0), ← hD (hu2 1), ← hD (hu2 2)]
      simp only [C, Manifold.FlatTorus.mFourierCoeff_eq_integral_haar, ← e]
      have h01 : Integrable (fun q => torusPhase (-n) q * D 0 (fun y => L (u.2 0 y)) q +
          torusPhase (-n) q * D 1 (fun y => L (u.2 1 y)) q) (haar 3) :=
        (hI (hcD (hu2 0) 0)).add (hI (hcD (hu2 1) 1))
      rw [← integral_add (hI (hcD (hu2 0) 0)) (hI (hcD (hu2 1) 1)),
        ← integral_add h01 (hI (hcD (hu2 2) 2)), ← integral_neg]
      exact integral_congr_ae (ae_of_all _ fun q => by ring)
    have E' : ∀ a, (2 * π * Complex.I * n a) * C f n +
        ((2 * π * Complex.I * n (a + 1)) * C (g (a + 2)) n -
          (2 * π * Complex.I * n (a + 2)) * C (g (a + 1)) n) = μ * C (g a) n := fun a => by
      rw [← hsmul, ← hD hu1, ← hD (hu2 (a + 2)), ← hD (hu2 (a + 1))]
      simp only [C, Manifold.FlatTorus.mFourierCoeff_eq_integral_haar, ← e']
      have h12 : Integrable (fun q =>
          torusPhase (-n) q * D (a + 1) (fun y => L (u.2 (a + 2) y)) q -
            torusPhase (-n) q * D (a + 2) (fun y => L (u.2 (a + 1) y)) q) (haar 3) :=
        (hI (hcD (hu2 (a + 2)) (a + 1))).sub (hI (hcD (hu2 (a + 1)) (a + 2)))
      rw [← integral_sub (hI (hcD (hu2 (a + 2)) (a + 1))) (hI (hcD (hu2 (a + 1)) (a + 2))),
        ← integral_add (hI (hcD hu1 a)) h12]
      exact integral_congr_ae (ae_of_all _ fun q => by ring)
    refine symbol_eq_zero (k := fun j => 2 * π * Complex.I * n j) (m := (μ : ℂ)) ?_ E
      (E' 0) (E' 1) (E' 2)
    intro hk
    have hk' : ((μ ^ 2 - (2 * π) ^ 2 * ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) = 0 := by
      rw [← hk]
      push_cast
      linear_combination -(2 * (π : ℂ)) ^ 2 * ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) *
        Complex.I_sq
    norm_cast at hk'
    rcases eq_or_ne (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) 0 with h0 | h0
    · rw [h0] at hk'
      simp at hk'
      exact hμ hk'
    · have h1 : (1 : ℝ) ≤ ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 : ℤ) : ℝ) := by
        have : 0 < n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
        exact_mod_cast this
      have h2 : μ ^ 2 < (2 * π) ^ 2 := sq_lt_sq.2 (by rwa [abs_of_pos Real.two_pi_pos])
      push_cast at hk' h1
      nlinarith [Real.pi_pos]
  intro q
  exact ⟨UnitAddTorus.eq_zero_of_mFourierCoeff_eq_zero ⟨f, hc hu1⟩ (fun n => (hzero n).1) q,
    fun a => UnitAddTorus.eq_zero_of_mFourierCoeff_eq_zero ⟨g a, hc (hu2 a)⟩
      (fun n => (hzero n).2 a) q⟩

end InstantonFloer.Closed
