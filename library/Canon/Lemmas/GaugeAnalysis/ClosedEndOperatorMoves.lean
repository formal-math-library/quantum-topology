/-
The operator of a critical point under gauge transformations and translations of time.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance

/-!
# Moving the operator of a critical point

A gauge transformation `g` carries the operator of `α` to that of `g · α` by conjugation of the
paths, and the two ends of the switch between the complex linear operator and the linearised one
are the operator of the point moved late and moved early.

* `GaugeAnalysis.ClosedEndOperator.endOperator_gaugeTransform`: the gauge transformations.
* `GaugeAnalysis.ClosedEndOperator.pathOperator_switch_ends`: the ends of the switch.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace GaugeAnalysis.ClosedEndOperator

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

omit [TopologicalSpace M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The complex structure commutes with conjugation. -/
theorem pairI_conj (g : M → ℍ[ℝ]) (v : Pair M) :
    pairI (fun x => (g x)⁻¹ * v.1 x * g x, fun a x => (g x)⁻¹ * v.2 a x * g x) =
      (fun x => (g x)⁻¹ * (pairI v).1 x * g x, fun a x => (g x)⁻¹ * (pairI v).2 a x * g x) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [pairI]
  · fin_cases a <;> simp [pairI]

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The complex structure keeps smooth pairs smooth. -/
theorem isSmoothPair_pairI {v : Pair M} (hv : IsSmoothPair v) : IsSmoothPair (pairI v) := by
  have hn : ∀ {f : M → ℍ[ℝ]}, (ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f ∧ ∀ x, (f x).re = 0) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (-f) ∧ ∀ x, ((-f) x).re = 0 :=
    fun hf => ⟨hf.1.neg, fun x => by simp [hf.2 x]⟩
  refine ⟨(hn (hv.2.2 0)).1, (hn (hv.2.2 0)).2, fun a => ?_⟩
  fin_cases a
  · exact ⟨hv.1, hv.2.1⟩
  · exact hv.2.2 2
  · exact hn (hv.2.2 1)

omit [T2Space M] in
/-- Conjugation carries the Hessian at `α` to the Hessian at `g · α`. -/
theorem hessian_conj {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {α : Form M} (hα : IsConnection α)
    {v : Pair M} (hv : IsSmoothPair v) :
    hessian P π (gaugeTransform e g α)
        (fun x => (g x)⁻¹ * v.1 x * g x, fun a x => (g x)⁻¹ * v.2 a x * g x) =
      (fun x => (g x)⁻¹ * (hessian P π α v).1 x * g x,
        fun a x => (g x)⁻¹ * (hessian P π α v).2 a x * g x) := by
  simp only [inv_eq_star_of_mem_gaugeGroup hg]
  exact hessian_gaugeTransform P π hg hα hv

omit [T2Space M] in
/-- **A gauge transformation carries the operator of `α` to that of `g · α`.** -/
theorem endOperator_gaugeTransform {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {α : Form M}
    (hα : IsConnection α) (u : PairPath M) (hu : ∀ t, IsSmoothPair (u t))
    (hd : ∀ x, Differentiable ℝ (fun t => (u t).1 x) ∧
      ∀ a, Differentiable ℝ fun t => (u t).2 a x) :
    endOperator P π (gaugeTransform e g α) (gaugeConj g u) = gaugeConj g (endOperator P π α u) := by
  funext t
  have hH := hessian_conj P π hg hα (hu t)
  have hI := hessian_conj P π hg hα (isSmoothPair_pairI (hu t))
  simp only [endOperator, pathOperator, gaugeConj, deformedOperator, timeDeriv, pairI_conj, hH, hI]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · have h := ((((hd x).1 t).hasDerivAt.const_mul ((g x)⁻¹)).mul_const (g x)).deriv
    simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, h, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  · have h := (((((hd x).2 a) t).hasDerivAt.const_mul ((g x)⁻¹)).mul_const (g x)).deriv
    simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, h, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]

omit [T2Space M] [CompactSpace M] in
/-- **The ends of the switch**: along a constant path the switch starts at the operator of the
point moved to the time `-T` and finishes at the one moved to the time `T`. -/
theorem pathOperator_switch_ends (α : Form M) (u : PairPath M) (T : ℝ) :
    pathOperator (fun _ => hessian P π α) (fun t => Real.smoothTransition (-switchTime (-T) 0 t))
        (shift (-T) u) = shift (-T) (endOperator P π α u) ∧
      pathOperator (fun _ => hessian P π α) (fun t => Real.smoothTransition (-switchTime (-T) 1 t))
        (shift T u) = shift T (endOperator P π α u) := by
  have hd : ∀ c t, timeDeriv (shift c u) t = timeDeriv u (t - c) := fun c t =>
    Prod.ext (funext fun x => deriv_comp_sub_const (f := fun s => (u s).1 x) c t)
      (funext fun a => funext fun x => deriv_comp_sub_const (f := fun s => (u s).2 a x) c t)
  constructor <;> funext t
  · show _ = endOperator P π α u (t - -T)
    simp only [pathOperator, endOperator, hd]
    rw [show switchTime (-T) 0 t = t - -T by simp [switchTime]]
    rfl
  · show _ = endOperator P π α u (t - T)
    simp only [pathOperator, endOperator, hd]
    rw [show switchTime (-T) 1 t = t - T by simp [switchTime]; ring]
    rfl

end GaugeAnalysis.ClosedEndOperator
