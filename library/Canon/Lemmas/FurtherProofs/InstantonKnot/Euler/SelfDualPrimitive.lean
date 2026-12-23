/-
Closed self-dual two-forms are exact near each point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.ClosedForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation

/-!
# Closed self-dual two-forms

A self-dual two-form on an oriented Riemannian four-manifold is given by three functions, its
components with the indices `0` and `1`, `2`, `3`.  The formal adjoint of the operator `(d*, d⁺)` on
such a form is its codifferential, so its solutions are closed and have primitives near each point.

## Main results

* `FurtherProofs.InstantonKnot.adjoint_valueSymbol_apply`: the symbol of the formal adjoint.
* `FurtherProofs.InstantonKnot.exists_extDeriv_eventuallyEq`: the primitives.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

/-- The adjoint of the symbol of the deformation operator. -/
theorem adjoint_valueSymbol_apply (k : Fin 4) (q : PiLp 2 fun _ : Fin 4 => ℝ) (j : Fin 4) :
    ContinuousLinearMap.adjoint (valueSymbol ℝ k) q j = ∑ m, symbolMatrix k m j * q m := by
  have h := ContinuousLinearMap.adjoint_inner_left (valueSymbol ℝ k)
    (WithLp.toLp 2 (Pi.single j 1) : PiLp 2 fun _ : Fin 4 => ℝ) q
  simpa [PiLp.inner_apply, valueSymbol_apply, Pi.single_apply] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  {T : MetricFrame I M 4}

/-- **Closed self-dual two-forms are exact near each point.** -/
theorem exists_extDeriv_eventuallyEq {b} (hb : (trivial T ℝ).values.IsSmooth b)
    (h0 : ∀ x, b x 0 = 0) (h : ∀ x, ∑ k, ContinuousLinearMap.adjoint (valueSymbol ℝ k)
      ((trivial T ℝ).values.deriv k b x) = 0) (x : M) :
    ∃ a, (trivial T ℝ).forms.IsSmooth a ∧ ∀ᶠ y in 𝓝 x, ∀ i : Fin 3,
      (trivial T ℝ).extDeriv a 0 i.succ y = b y i.succ ∧
        (trivial T ℝ).extDeriv a (i + 1).succ (i + 2).succ y = b y i.succ := by
  set L := ContinuousLinearMap.adjoint (symbolMap (valueSymbol ℝ))
  have hL : IsParallel (trivial T ℝ).values (trivial T ℝ).forms.forms L :=
    (isParallelSymbol_iff.1 (trivial T ℝ).isParallelSymbol_valueSymbol).adjoint
  have hLa (q : PiLp 2 fun _ : Fin 4 => ℝ) (i j : Fin 4) :
      L q i j = ∑ m, symbolMatrix i m j * q m := by
    rw [adjoint_symbolMap_apply, adjoint_valueSymbol_apply]
  obtain ⟨a, ha, had⟩ := exists_extDeriv_eventuallyEq_of_closed (hL.isSmooth hb)
    (fun x i j => by
      simp only [ContinuousLinearMap.coe_coe, hLa, Fin.sum_univ_four, h0]
      fin_cases i <;> fin_cases j <;> simp [symbolMatrix])
    (fun x i j l => by
      have h1 (i : Fin 4) : (trivial T ℝ).values.deriv i b x 0 = 0 := by
        have h2 := (trivial T ℝ).isParallel_values_proj.deriv (hb.isDiffAt x) i
        simp only [PiLp.projₗ_apply, h0, deriv_trivial, frameDeriv_fun_const] at h2
        exact h2.symm
      have h2 (i : Fin 4) : (trivial T ℝ).forms.forms.deriv i (fun x => L (b x)) x =
        L ((trivial T ℝ).values.deriv i b x) := hL.deriv (hb.isDiffAt x) i
      have h3 (j : Fin 4) := congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℝ => v j) (h x)
      simp only [Fin.sum_univ_four, PiLp.add_apply, adjoint_valueSymbol_apply, h1] at h3
      simp only [ContinuousLinearMap.coe_coe, h2, hLa, Fin.sum_univ_four, h1]
      generalize (trivial T ℝ).values.deriv = d at h3 ⊢
      have h4 := h3 0
      have h5 := h3 1
      have h6 := h3 2
      have h7 := h3 3
      simp [symbolMatrix] at h4 h5 h6 h7
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [symbolMatrix] <;> linarith) x
  refine ⟨a, ha, had.mono fun y hy i => ?_⟩
  simp only [hy, ContinuousLinearMap.coe_coe, hLa, Fin.sum_univ_four, h0]
  fin_cases i <;> simp [symbolMatrix]

end FurtherProofs.InstantonKnot
