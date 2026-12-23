/-
The complex trace of the Chern–Simons three-form, and its reality for unitary groups.
-/
import Canon.Lemmas.Gauge.ChernSimons.Form
import Canon.Lemmas.Gauge.SpecialUnitary

/-!
# The complex Chern–Simons form and unitary groups

The trace of complex `n × n` matrices is a continuous real-linear map `Gauge.traceCLM n` with
`trace (X Y) = trace (Y X)`, and the complex three-form `trace (A ∧ dA + κ A ∧ A ∧ A)` of a
connection `A` is `Gauge.Connection.csFormOf` for this map.

## Main results

* `Gauge.Connection.csFormOf_traceCLM_of_le_unitaryGroup`: for a group of unitary matrices the
  values of `A` and of `dA` are skew-Hermitian, the complex form is real, and it is the form
  `Re trace (A ∧ dA + κ A ∧ A ∧ A)` (`Gauge.Connection.csForm`).
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}

/-- The trace of a complex `n × n` matrix, as a continuous real-linear map. -/
def traceCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℝ ℂ)

theorem traceCLM_apply (X : Matrix (Fin n) (Fin n) ℂ) : traceCLM n X = X.trace := rfl

/-- The trace of a product does not depend on the order of the factors. -/
theorem traceCLM_mul_comm (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceCLM n (X * Y) = traceCLM n (Y * X) :=
  Matrix.trace_mul_comm X Y

section Unitary

open Matrix

/-- For a group of unitary matrices the values of a connection form are skew-Hermitian. -/
theorem Connection.conjTranspose_apply_of_le_unitaryGroup
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (A : Connection I M G) (x : M)
    (v : Fin 1 → TangentSpace I x) : (A x v)ᴴ = -A x v :=
  (mem_lieAlgebra_unitaryGroup_iff _).mp fun t => hG (A.mem_lieAlgebra' x v t)

/-- For a group of unitary matrices the values of the exterior derivative of a connection form
are skew-Hermitian. -/
theorem Connection.conjTranspose_extDeriv_apply_of_le_unitaryGroup
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (A : Connection I M G) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    (Manifold.extDeriv I A.toFun x v)ᴴ = -Manifold.extDeriv I A.toFun x v := by
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ,
      ∀ X, L X = X + Xᴴ :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun X => X + Xᴴ
        map_add' := fun X Y => by rw [Matrix.conjTranspose_add]; abel
        map_smul' := fun c X => by
          rw [Matrix.conjTranspose_smul, star_trivial, RingHom.id_apply, smul_add] },
      fun X => rfl⟩
  have h1 := Manifold.extDeriv_comp_continuousLinearMap L A.smooth' x
  have h0 : (fun y => L.compContinuousAlternatingMap (A.toFun y)) = (0 : ℝ) • A.toFun := by
    funext y
    refine ContinuousAlternatingMap.ext fun w => ?_
    have hw := A.conjTranspose_apply_of_le_unitaryGroup hG y w
    show L (A.toFun y w) = (0 : ℝ) • A.toFun y w
    rw [zero_smul, hL]
    exact (congrArg (fun Z => A.toFun y w + Z) hw).trans (add_neg_cancel _)
  rw [h0, Manifold.extDeriv_smul, zero_smul] at h1
  have h2 := congrArg (fun f : TangentSpace I x [⋀^Fin 2]→L[ℝ] Matrix (Fin n) (Fin n) ℂ => f v) h1
  have h3 : (0 : Matrix (Fin n) (Fin n) ℂ) = L (Manifold.extDeriv I A.toFun x v) := h2
  rw [hL] at h3
  exact eq_neg_of_add_eq_zero_right h3.symm

/-- The trace of a product of two skew-Hermitian matrices is real. -/
theorem star_trace_mul_of_conjTranspose_eq_neg {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X)
    (hY : Yᴴ = -Y) : star (X * Y).trace = (X * Y).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX, hY, neg_mul_neg,
    Matrix.trace_mul_comm]

/-- The trace of `X (Y Z - Z Y)` is real for skew-Hermitian matrices `X`, `Y`, `Z`. -/
theorem star_trace_mul_commutator_of_conjTranspose_eq_neg {X Y Z : Matrix (Fin n) (Fin n) ℂ}
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (hZ : Zᴴ = -Z) :
    star (X * (Y * Z - Z * Y)).trace = (X * (Y * Z - Z * Y)).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, hY, hZ, Matrix.trace_mul_comm]
  congr 1
  noncomm_ring

/-- **Unitary groups.**  For a group `G` of unitary matrices, such as `SU(n)`, the complex form
`trace (A ∧ dA + κ A ∧ A ∧ A)` is real: it is the form `Re trace (A ∧ dA + κ A ∧ A ∧ A)`. -/
theorem Connection.csFormOf_traceCLM_of_le_unitaryGroup
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (κ : ℝ) (A : Connection I M G) (x : M) :
    A.csFormOf (traceCLM n) κ x =
      Complex.ofRealCLM.compContinuousAlternatingMap (A.csForm κ x) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨u, v', w, rfl⟩ : ∃ u v' w, v = ![u, v', w] := ⟨v 0, v 1, v 2, eq_vecCons_three v⟩
  rw [A.csFormOf_apply traceCLM_mul_comm]
  show _ = ((A.csForm κ x ![u, v', w] : ℝ) : ℂ)
  rw [A.csForm_apply]
  have a0 := A.conjTranspose_apply_of_le_unitaryGroup hG x ![u]
  have a1 := A.conjTranspose_apply_of_le_unitaryGroup hG x ![v']
  have a2 := A.conjTranspose_apply_of_le_unitaryGroup hG x ![w]
  have q0 := Complex.conj_eq_iff_re.mp (star_trace_mul_of_conjTranspose_eq_neg a0
    (A.conjTranspose_extDeriv_apply_of_le_unitaryGroup hG x ![v', w]))
  have q1 := Complex.conj_eq_iff_re.mp (star_trace_mul_of_conjTranspose_eq_neg a1
    (A.conjTranspose_extDeriv_apply_of_le_unitaryGroup hG x ![u, w]))
  have q2 := Complex.conj_eq_iff_re.mp (star_trace_mul_of_conjTranspose_eq_neg a2
    (A.conjTranspose_extDeriv_apply_of_le_unitaryGroup hG x ![u, v']))
  have c0 := Complex.conj_eq_iff_re.mp
    (star_trace_mul_commutator_of_conjTranspose_eq_neg a0 a1 a2)
  simp only [traceCLM_apply, reTrace_apply, Matrix.trace_add, Matrix.trace_sub,
    Complex.add_re, Complex.sub_re, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_mul, q0, q1, q2, c0]

end Unitary

end Gauge
