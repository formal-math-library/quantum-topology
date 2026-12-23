/-
The linearised equation of anti-self-duality with a weight on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndWeight

/-!
# The equation with a weight on cylindrical ends

Let a connection on a four-manifold with cylindrical ends be constant far out.  The linearised
equation of anti-self-duality with a weight has the form `d/dt + H + c` there, where `H` is the
extended Hessian at the limit and `c` is the slope of the exponent.  The Hessian need not be
injective, but `H + c` is bounded below if `c` is small and not zero.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isSliceOperator_hessian`: the Hessian with
  a small shift.
* `FurtherProofs.InstantonKnot.IsEndSystem.isEndOperator_weightTerm`: the form on the ends.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The Hessian with a small shift** is bounded below. -/
theorem QuaternionBundle.exists_isSliceOperator_hessian (hA : F.forms.IsSmooth A) :
    ∃ m > 0, ∀ s : ℝ, s ≠ 0 → |s| < m → ∃ c > 0, IsSliceOperator (F.hessian hA + s • LinearMap.id)
      (F.hessian hA + s • LinearMap.id) c := by
  obtain ⟨m, hm, h⟩ := exists_gap_add_smul (solvableOperator_hessian hA).toRegularOperator
  refine ⟨m, hm, fun s hs hsm => ?_⟩
  obtain ⟨c, hc, h1⟩ := h s hs hsm
  have h2 := (isSymmetric_hessian hA).add (LinearMap.IsSymmetric.id.smul (conj_trivial s))
  have h3 {u : ℝ × N → pairsIn imaginary (valuesIn 3 imaginary)}
      (hu : F.imaginaryPairs.cylinder.IsSmooth u) : F.imaginaryPairs.cylinder.IsSmooth fun p =>
        (F.hessian hA + s • LinearMap.id : Module.End ℝ _) (hu.path p.1) p.2 :=
    (isSmooth_hessian_path hA hu).add (hu.const_smul s)
  exact ⟨c, hc, (isNormalPair_of_isSymmetric h2 h1).isPathBounded hc.le, h3, h3⟩

end Hessian

section Equation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace} {C : ℝ≥0}

/-- The derivative of the perturbation zero. -/
private theorem valueDeriv_zero (hA : F.IsConnection A) (hC : F.imaginaryForms.IsEmbedded C) :
    (0 : Perturbation F).valueDeriv hA hC = 0 := by
  refine ContinuousLinearMap.ext fun f => ?_
  refine F.imaginaryForms.denseRange_jetValue.induction_on f
    (isClosed_eq (by fun_prop) continuous_const) fun K => ?_
  refine MetricBundle.jets_induction (P := fun K => (0 : Perturbation F).valueDeriv hA hC
    (F.imaginaryForms.jetValue K) = 0) (isClosed_eq (by fun_prop) continuous_const)
      (fun K v _ hK => Lp.ext ?_) K
  filter_upwards [Perturbation.toForm_valueDeriv (P := 0) hA hC hK,
    Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h1 h2
  rw [h2]
  exact toForm.injective (h1.trans (map_zero toForm).symm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ} {Φ : κ → F.End J}
  {R : ℝ} {b : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {φ : M → ℝ} {c : κ → ℝ}

/-- **The linearised equation with a weight on the ends**, at a connection which is constant far
out. -/
theorem IsEndSystem.isEndOperator_weightTerm (h : IsEndSystem τ fun k => (Φ k).toEnd) (hR : 0 < R)
    (hA : F.IsConnection A) (hC : F.imaginaryForms.IsEmbedded C) (hA' : ∃ K, ∀ x, ‖A x‖ ≤ K)
    (hb : ∀ k, (Φ k).bundle.IsConnection (b k))
    (hAb : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (b k y))
    (hm : MemLp (fun x => imaginaryBracket (imaginaryPart (A x))) ∞ T.volume) (hφ : T.IsExponent φ)
    (hφc : ∀ k (p : ℝ × (Φ k).toEnd.Slice), R < (Φ k).toEnd.sign * p.1 → ∀ i,
      frameDeriv T.frame i φ ((Φ k).toEnd.map p) = (Pi.single 0 (c k) : Fin 4 → ℝ) i) :
    IsEndOperator τ (fun k => (Φ k).toEnd)
      (fun k => (Φ k).bundle.hessian (hb k).1 + c k • LinearMap.id) R imaginaryPair imaginaryPair
        (F.imaginaryForms.diracOperator imaginarySymbol
          (fieldMulL T.volume _ hm + T.weightTerm imaginarySymbol hφ)) := by
  let Φ' (k : κ) : F.End J := { Φ k with term := 0 }
  have h1 := isEndOperator_sliceDeriv (Φ := Φ') (P := 0) (b := b) h hR (fun k A _ t y _ => ?_) hA hC
    hb hA' hAb
  · obtain ⟨hm', e⟩ := Perturbation.exists_sliceDeriv_eq (P := 0) hA hC hA'
    rw [e, valueDeriv_zero, add_zero] at h1
    have h2 (k : κ) : (Φ' k).term.hessian (hb k) = (Φ k).bundle.hessian (hb k).1 :=
      add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
    rw [funext h2] at h1
    exact h1.add_weightTerm hR (fun p => by rw [imaginarySymbol_zero]) hφ hφc
  · exact PiLp.ext (Fin.cases rfl fun _ => rfl)

end Equation

end FurtherProofs.InstantonKnot
