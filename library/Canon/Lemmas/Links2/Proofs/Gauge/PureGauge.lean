/-
Pure gauge forms of maps to the unitary matrices.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PureGauge
import Canon.Published2.GaugeTheory.PureGauge
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Pure gauge forms

For a map `g` from a vector space to the complex matrices `Canon.pureGauge` is the form `gᴴ dg`,
with the adjoint of `g`.  The official `Published2.GaugeTheory.pureGauge` is `g⁻¹ dg`, for every
group of matrices.  The two agree for maps to the unitary group, the maps for which the first one is
used.  For a value that is neither unitary nor zero they differ for some map with this value.
-/

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

noncomputable section

namespace Published2.Links.Gauge

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- The derivative of a matrix-valued map, taken entry by entry. -/
theorem matrixDeriv_eq_fderiv {g : V → Matrix (Fin n) (Fin n) ℂ} {y : V}
    (hg : DifferentiableAt ℝ g y) (v : V) : Canon.matrixDeriv g y v = fderiv ℝ g y v := by
  ext i j
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact congrArg (fun l : V →L[ℝ] ℂ => l v) ((L.hasFDerivAt.comp y hg.hasFDerivAt).fderiv)

/-- The value of the official form on a vector space. -/
theorem pureGauge_apply (g : V → Matrix (Fin n) (Fin n) ℂ) (y v : V) :
    GaugeTheory.pureGauge 𝓘(ℝ, V) g y ![v] = Ring.inverse (g y) * fderiv ℝ g y v := by
  have h : mvfderiv 𝓘(ℝ, V) g y = fderiv ℝ g y := by
    rw [mvfderiv, mfderiv_eq_fderiv]
    rfl
  exact congrArg (fun l : V →L[ℝ] Matrix (Fin n) (Fin n) ℂ => Ring.inverse (g y) * l v) h

/-- The inverse of a unitary matrix is its adjoint. -/
theorem ringInverse_eq_conjTranspose {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : Ring.inverse U = Uᴴ :=
  Ring.inverse_unit (⟨U, Uᴴ, Matrix.mem_unitaryGroup_iff.1 hU, Matrix.mem_unitaryGroup_iff'.1 hU⟩ :
    (Matrix (Fin n) (Fin n) ℂ)ˣ)

/-- **Pure gauge forms.**  For every map from a vector space to the complex matrices that is
differentiable at a point and has a unitary value there, the two pure gauge forms agree at this
point. -/
theorem pureGauge_eq {g : V → Matrix (Fin n) (Fin n) ℂ} {y : V} (hg : DifferentiableAt ℝ g y)
    (hu : g y ∈ Matrix.unitaryGroup (Fin n) ℂ) (v : V) :
    Canon.pureGauge g y v = GaugeTheory.pureGauge 𝓘(ℝ, V) g y ![v] := by
  rw [pureGauge_apply, ringInverse_eq_conjTranspose hu, Canon.pureGauge, matrixDeriv_eq_fderiv hg]

/-- **For which values the forms agree.**  Let `U` be a complex matrix.  The two pure gauge forms
agree at the point `y` for all maps that are differentiable at `y` with the value `U` there exactly
when `U` is unitary or zero. -/
theorem forall_pureGauge_eq_iff [Nontrivial V] (y : V) (U : Matrix (Fin n) (Fin n) ℂ) :
    (∀ g : V → Matrix (Fin n) (Fin n) ℂ, DifferentiableAt ℝ g y → g y = U → ∀ v,
      Canon.pureGauge g y v = GaugeTheory.pureGauge 𝓘(ℝ, V) g y ![v]) ↔
      U ∈ Matrix.unitaryGroup (Fin n) ℂ ∨ U = 0 := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
    let L : V →L[ℝ] Matrix (Fin n) (Fin n) ℂ := l.smulRight (1 : Matrix (Fin n) (Fin n) ℂ)
    have hd : HasFDerivAt (fun z => U + L (z - y)) L y := by
      simpa using (L.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)).const_add U
    have h1 := h _ hd.differentiableAt (by simp) v
    rw [pureGauge_apply, Canon.pureGauge, matrixDeriv_eq_fderiv hd.differentiableAt,
      hd.fderiv] at h1
    have h2 : Uᴴ = Ring.inverse U := by simpa [L, hl] using h1
    by_cases hU : IsUnit U
    · exact Or.inl (Matrix.mem_unitaryGroup_iff.2 (by
        rw [Matrix.star_eq_conjTranspose, h2, Ring.mul_inverse_cancel _ hU]))
    · rw [Ring.inverse_non_unit _ hU] at h2
      exact Or.inr (Matrix.conjTranspose_eq_zero.1 h2)
  · rintro (hU | hU) g hg hgy v
    · exact pureGauge_eq hg (hgy ▸ hU) v
    · rw [pureGauge_apply, Canon.pureGauge, hgy, hU, Matrix.conjTranspose_zero, Ring.inverse_zero,
        zero_mul, zero_mul]

end Published2.Links.Gauge
