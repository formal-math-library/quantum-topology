import Canon.Lemmas.Links2.Proofs.Gauge.FlatConnection
import Canon.Other.Proofs.Manifold.Torsion.FlatConnection
import Canon.Published2.GaugeTheory.PureGauge

/-!
# Gauges of a matrix of one-forms

A gauge of a connection form `A` on an open set is a smooth invertible matrix `h` of functions with
`dh = h A`.  The proofs write this with the entries of the matrices.  This file proves that it is
the official notion: the form `A` is pure gauge on the open set, by the map `h` to the group of all
invertible matrices.
-/

open Canon
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.LocalGauge

open Published2.GaugeTheory Published2.Links.FlatConnection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- An entry of a matrix as a continuous linear map. -/
def entry (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

omit [FiniteDimensional ℝ E] in
/-- A map to matrices is smooth exactly when its entries are. -/
theorem contMDiffOn_iff {h : M → Matrix (Fin n) (Fin n) ℂ} {U : Set M} :
    ContMDiffOn I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ h U ↔
      ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => h x i j) U := by
  refine ⟨fun hh i j => (entry i j).contMDiff.comp_contMDiffOn hh, fun hh => ?_⟩
  let Φ : (Fin n → Fin n → ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap
  exact Φ.contMDiff.comp_contMDiffOn
    (contMDiffOn_pi_space.2 fun i => contMDiffOn_pi_space.2 fun j => hh i j)

/-- **Gauges.**  For every matrix `A` of one-forms on a manifold, every set `U` and every matrix `h`
of functions, `h` is a gauge of `A` on `U`, `Canon.IsLocalGauge`, exactly when the form `A` is pure
gauge on `U` by the map `h` to the group of all invertible matrices. -/
theorem isLocalGauge_iff (A : MatrixOneForm I M n) (U : Set M)
    (h : M → Matrix (Fin n) (Fin n) ℂ) :
    IsLocalGauge A U h ↔ IsPureGaugeOn I ⊤ (toForm A) U h := by
  have key : IsOpen U → ContMDiffOn I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ h U → ∀ x ∈ U,
      ∀ (v : TangentSpace I x) (i j : Fin n),
        mfderiv I 𝓘(ℝ, ℂ) (fun y => h y i j) x v = (mvfderiv I h x v) i j := by
    intro hU hh x hx v i j
    have hd : MDifferentiableAt I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) h x :=
      ((hh x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
    have h1 := ((entry i j).hasMFDerivAt (x := h x)).comp x hd.hasMFDerivAt
    exact congrArg (fun T : TangentSpace I x →L[ℝ] ℂ => T v) h1.mfderiv
  constructor
  · rintro ⟨hU, hu, hs, hd⟩
    have hh := contMDiffOn_iff.2 hs
    refine ⟨hU, hh, hu, fun _ _ => trivial, fun _ _ => trivial, fun x hx => ?_⟩
    refine ContinuousAlternatingMap.ext fun v => ?_
    show A x (v 0) = Ring.inverse (h x) * mvfderiv I h x (v 0)
    have e : mvfderiv I h x (v 0) = h x * A x (v 0) :=
      Matrix.ext fun i j => (key hU hh x hx (v 0) i j).symm.trans (hd x hx (v 0) i j)
    rw [e, ← mul_assoc, Ring.inverse_mul_cancel _ (hu x hx), one_mul]
  · rintro ⟨hU, hh, hu, -, -, hA⟩
    refine ⟨hU, hu, contMDiffOn_iff.1 hh, fun x hx v i j => ?_⟩
    have e : A x v = Ring.inverse (h x) * mvfderiv I h x v :=
      congrArg (fun η : TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ => η ![v])
        (hA x hx)
    rw [e, ← mul_assoc, Ring.mul_inverse_cancel _ (hu x hx), one_mul]
    exact key hU hh x hx v i j

end Published2.Links.LocalGauge
