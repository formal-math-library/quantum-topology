/-
The cubic trace form of the Maurer–Cartan form is closed.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.CubicPeriods

/-!
# The form `trace (g⁻¹ dg)³` is closed

The form is the pull-back of the three-form `τ (θ ∧ θ ∧ θ)`, `θ = X⁻¹ dX`, on the units of an
algebra with a trace `τ`.  The derivative of `X⁻¹` makes its exterior derivative a multiple of
`τ (θ ∧ θ ∧ θ ∧ θ)`, which vanishes as a cyclic permutation of four letters is odd.

## Main results

* `Gauge.extDeriv_unitCubicForm`: the form on an algebra is closed at the units.
* `Gauge.extDeriv_realCubicForm`: the form of a gauge transformation is closed.
-/

open Set Filter Function Matrix
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

section Algebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The three-form `τ (θ ∧ θ ∧ θ)`, `θ = X⁻¹ dX`, on an algebra with a functional `τ`. -/
def unitCubicForm (τ : 𝔸 →L[ℝ] ℝ) (X : 𝔸) : 𝔸 [⋀^Fin 3]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.alternatization (τ.compContinuousMultilinearMap
    (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 𝔸))).compContinuousLinearMap
      (ContinuousLinearMap.mul ℝ 𝔸 (Ring.inverse X))

variable {τ : 𝔸 →L[ℝ] ℝ} (hτ : ∀ X Y, τ (X * Y) = τ (Y * X))

include hτ in
/-- The values of the three-form for a trace `τ`. -/
theorem unitCubicForm_apply (X : 𝔸) (v : Fin 3 → 𝔸) :
    unitCubicForm τ X v = 3 * τ (Ring.inverse X * v 0 *
      (Ring.inverse X * v 1 * (Ring.inverse X * v 2) -
        Ring.inverse X * v 2 * (Ring.inverse X * v 1))) := by
  set w : Fin 3 → 𝔸 := fun i => Ring.inverse X * v i
  have hc : ∀ a b c : 𝔸, τ (a * (b * c)) = τ (b * (c * a)) := fun a b c => by
    rw [hτ, mul_assoc]
  have hv : ∀ e : Equiv.Perm (Fin 3), τ.compContinuousMultilinearMap
      (ContinuousMultilinearMap.mkPiAlgebraFin ℝ 3 𝔸) (w ∘ e) =
        τ (w (e 0) * (w (e 1) * w (e 2))) := fun e => by
    simp [List.ofFn_succ]
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2,
      Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
    decide
  show ContinuousMultilinearMap.alternatization _ w = _
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  simp only [hv]
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp [Equiv.swap_apply_def, mul_sub]
  have h1 := hc (w 0) (w 1) (w 2)
  have h2 := hc (w 1) (w 2) (w 0)
  have h3 := hc (w 0) (w 2) (w 1)
  have h4 := hc (w 2) (w 1) (w 0)
  linarith

variable [HasSummableGeomSeries 𝔸]

/-- The three-form is smooth at the units. -/
theorem contDiffAt_unitCubicForm (τ : 𝔸 →L[ℝ] ℝ) (u : 𝔸ˣ) :
    ContDiffAt ℝ ∞ (unitCubicForm τ) u :=
  Manifold.contDiff_alternating_compContinuousLinearMap.contDiffAt.comp (u : 𝔸)
    (contDiffAt_const.prodMk
      ((ContinuousLinearMap.mul ℝ 𝔸).contDiff.contDiffAt.comp (u : 𝔸) (contDiffAt_ringInverse ℝ u)))

include hτ in
/-- The derivative of the three-form is a signed sum of traces of products of four factors. -/
theorem fderiv_unitCubicForm (u : 𝔸ˣ) (x a b c : 𝔸) :
    fderiv ℝ (fun X => unitCubicForm τ X ![a, b, c]) u x =
      -3 * (τ (↑u⁻¹ * x * (↑u⁻¹ * a) * (↑u⁻¹ * b * (↑u⁻¹ * c) - ↑u⁻¹ * c * (↑u⁻¹ * b))) +
        τ (↑u⁻¹ * a * (↑u⁻¹ * x * (↑u⁻¹ * b * (↑u⁻¹ * c)) + ↑u⁻¹ * b * (↑u⁻¹ * x * (↑u⁻¹ * c)) -
          (↑u⁻¹ * x * (↑u⁻¹ * c * (↑u⁻¹ * b)) + ↑u⁻¹ * c * (↑u⁻¹ * x * (↑u⁻¹ * b)))))) := by
  have hl : HasDerivAt (fun t : ℝ => (u : 𝔸) + t • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add (u : 𝔸)
  have hY : HasDerivAt (fun t : ℝ => Ring.inverse ((u : 𝔸) + t • x)) (-(↑u⁻¹ * x * ↑u⁻¹)) 0 := by
    have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [show (u : 𝔸) = u + (0 : ℝ) • x by simp] at h
    simpa using! h.comp_hasDerivAt (0 : ℝ) hl
  have hθ : ∀ y : 𝔸, HasDerivAt (fun t : ℝ => Ring.inverse ((u : 𝔸) + t • x) * y)
      (-(↑u⁻¹ * x * (↑u⁻¹ * y))) 0 := fun y => by
    simpa [mul_assoc] using hY.mul_const y
  have hf := (τ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hθ a).mul
    (((hθ b).mul (hθ c)).sub ((hθ c).mul (hθ b))))).const_mul 3
  have hd : DifferentiableAt ℝ (fun X => unitCubicForm τ X ![a, b, c]) ((u : 𝔸) + (0 : ℝ) • x) := by
    rw [zero_smul, add_zero]
    exact ((contDiffAt_unitCubicForm τ u).differentiableAt
      (by simp)).continuousAlternatingMap_apply_const _
  have h1 := (hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).unique (hf.congr_of_eventuallyEq
    (Eventually.of_forall fun t => by simp [unitCubicForm_apply hτ]))
  rw [zero_smul, add_zero] at h1
  rw [h1]
  simp only [Pi.sub_apply, Pi.mul_apply, zero_smul, add_zero, Ring.inverse_unit, mul_add, mul_sub,
    neg_mul, mul_neg, map_add, map_sub, map_neg, mul_assoc]

include hτ in
/-- **The three-form on an algebra is closed** at the units. -/
theorem extDeriv_unitCubicForm (u : 𝔸ˣ) : _root_.extDeriv (unitCubicForm τ) (u : 𝔸) = 0 := by
  ext v
  rw [extDeriv_apply ((contDiffAt_unitCubicForm τ u).differentiableAt (by simp))]
  have r0 : Fin.removeNth (0 : Fin 4) v = ![v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  have r1 : Fin.removeNth (1 : Fin 4) v = ![v 0, v 2, v 3] := by funext i; fin_cases i <;> rfl
  have r2 : Fin.removeNth (2 : Fin 4) v = ![v 0, v 1, v 3] := by funext i; fin_cases i <;> rfl
  have r3 : Fin.removeNth (3 : Fin 4) v = ![v 0, v 1, v 2] := by funext i; fin_cases i <;> rfl
  rw [Fin.sum_univ_four, r0, r1, r2, r3, fderiv_unitCubicForm hτ, fderiv_unitCubicForm hτ,
    fderiv_unitCubicForm hτ, fderiv_unitCubicForm hτ]
  generalize (↑u⁻¹ * v 0 : 𝔸) = a
  generalize (↑u⁻¹ * v 1 : 𝔸) = b
  generalize (↑u⁻¹ * v 2 : 𝔸) = c
  generalize (↑u⁻¹ * v 3 : 𝔸) = d
  have hc : ∀ p q r s : 𝔸, τ (p * (q * (r * s))) = τ (q * (r * (s * p))) := fun p q r s => by
    rw [hτ, mul_assoc, mul_assoc]
  simp only [mul_sub, mul_add, map_sub, map_add, mul_assoc]
  have h := fun p q r s => And.intro (hc p q r s) (And.intro (hc q r s p) (hc r s p q))
  obtain ⟨h1, h2, h3⟩ := h a b c d
  obtain ⟨h4, h5, h6⟩ := h a b d c
  obtain ⟨h7, h8, h9⟩ := h a c b d
  obtain ⟨h10, h11, h12⟩ := h a c d b
  obtain ⟨h13, h14, h15⟩ := h a d b c
  obtain ⟨h16, h17, h18⟩ := h a d c b
  simp
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

include hτ in
/-- The pull-back of the three-form by a smooth map to the units is closed. -/
theorem extDeriv_pullback_unitCubicForm {g : M → 𝔸} (hg : ContMDiff I 𝓘(ℝ, 𝔸) ∞ g)
    (hu : ∀ x, IsUnit (g x)) :
    Manifold.extDeriv I (Manifold.pullback I 𝓘(ℝ, 𝔸) g (unitCubicForm τ)) = 0 := by
  funext x
  obtain ⟨u, hu⟩ := hu x
  have hd := (contDiffAt_unitCubicForm τ u).differentiableAt (by simp)
  refine (Manifold.extDeriv_pullback_apply (Eventually.of_forall fun y => hg y) ?_).trans ?_
  · refine (congrArg (fun F => DifferentiableWithinAt ℝ F _ _)
      (Manifold.formInChart_modelSpace 𝓘(ℝ, 𝔸) (g x) (unitCubicForm τ))).mpr ?_
    rw [← hu]
    exact hd.differentiableWithinAt
  · have h : Manifold.extDeriv 𝓘(ℝ, 𝔸) (unitCubicForm τ) (g x) = 0 :=
      (congrFun (Manifold.extDeriv_self _) _).trans (hu ▸ extDeriv_unitCubicForm hτ u)
    ext v
    exact DFunLike.congr_fun h _

end Algebra

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The cubic form of a gauge transformation is the pull-back of the form on matrices. -/
theorem realCubicForm_eq_pullback (L : ℂ →L[ℝ] ℝ)
    (g : GaugeTransformation I M (specialLinearMker n)) :
    realCubicForm L g = Manifold.pullback I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g
      (unitCubicForm (L.comp (traceCLM n))) := by
  funext x
  ext v
  have hτ : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      L.comp (traceCLM n) (X * Y) = L.comp (traceCLM n) (Y * X) := fun X Y =>
    congrArg L (traceCLM_mul_comm X Y)
  have hθ : ∀ i, g.maurerCartan x ![v i] = Ring.inverse (g x) *
      (show Matrix (Fin n) (Fin n) ℂ from mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x (v i)) :=
    fun i => by
      rw [GaugeTransformation.maurerCartan_apply, GaugeTransformation.differentialForm_apply,
        g.inverse_eq_adjugate]
      rfl
  refine Eq.trans ?_ (unitCubicForm_apply hτ (g x) fun i =>
    (show Matrix (Fin n) (Fin n) ℂ from
      mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) g x (v i))).symm
  rw [realCubicForm_apply, hθ, hθ, hθ, map_smul, smul_eq_mul]
  rfl

/-- **The form `trace (g⁻¹ dg)³` is closed.** -/
theorem extDeriv_realCubicForm (L : ℂ →L[ℝ] ℝ)
    (g : GaugeTransformation I M (specialLinearMker n)) :
    Manifold.extDeriv I (realCubicForm L g) = 0 := by
  have hτ : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      L.comp (traceCLM n) (X * Y) = L.comp (traceCLM n) (Y * X) := fun X Y =>
    congrArg L (traceCLM_mul_comm X Y)
  have h := extDeriv_pullback_unitCubicForm (I := I) hτ g.smooth' g.isUnit'
  exact (congrArg (Manifold.extDeriv I) (realCubicForm_eq_pullback L g)).trans h

end Gauge

end
