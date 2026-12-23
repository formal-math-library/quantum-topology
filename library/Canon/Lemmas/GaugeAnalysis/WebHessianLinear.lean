/-
Linearity of the perturbed extended Hessian and of the linearised operator along a path where the
gradient of the perturbation is differentiable.
-/
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Canon.Lemmas.GaugeAnalysis.WebFlowLinesHessian

/-!
# Linearity of the perturbed extended Hessian

Where the gradient of a perturbation is differentiable on the planes `B + s b + t b'` of 1-forms
its derivative is linear in the direction.  Then the extended Hessian is linear on pairs of forms
and the linearised operator on decaying sections, so the index is unique.

## Main results

* `GaugeAnalysis.gradientDeriv_add_smul`: the derivative of the gradient is linear in the direction.
* `GaugeAnalysis.extendedHessian_add_smul`, `GaugeAnalysis.linearizedOperator_add_smul`: linearity.
* `GaugeAnalysis.hasIndex_unique_of_differentiableAt`: the index is unique.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) (π : Perturbation A U w)
  {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))

/-- The derivative of the gradient is linear in the direction where the gradient is differentiable
on the plane of the two directions. -/
theorem gradientDeriv_add_smul {B b b' : FrameOneForm A} {i : A.Index} {x : Coord 3} {μ : Fin 3}
    (h : DifferentiableAt ℝ
      (fun z : ℝ × ℝ => π.gradient g L (B + z.1 • b + z.2 • b') i x μ) 0) (c : ℝ) :
    π.gradientDeriv g L B (b + c • b') i x μ =
      π.gradientDeriv g L B b i x μ + c • π.gradientDeriv g L B b' i x μ := by
  set G := fun z : ℝ × ℝ => π.gradient g L (B + z.1 • b + z.2 • b') i x μ
  have key : ∀ p q : ℝ, π.gradientDeriv g L B (p • b + q • b') i x μ =
      fderiv ℝ G 0 (p, q) := fun p q => by
    have hl : HasDerivAt (fun s : ℝ => (s * p, s * q)) (p, q) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const p).prodMk
        ((hasDerivAt_id (0 : ℝ)).mul_const q)
    have hG : HasFDerivAt G (fderiv ℝ G 0) ((fun s : ℝ => (s * p, s * q)) 0) := by
      rw [show ((fun s : ℝ => (s * p, s * q)) 0) = (0 : ℝ × ℝ) by simp]
      exact h.hasFDerivAt
    have e : (fun s : ℝ => π.gradient g L (B + s • (p • b + q • b')) i x μ) =
        G ∘ fun s => (s * p, s * q) := funext fun s => by
      have e' : B + s • (p • b + q • b') = B + (s * p) • b + (s * q) • b' :=
        funext fun _ => funext fun _ => funext fun _ => by
          simp only [Pi.add_apply, Pi.smul_apply]
          rw [smul_add, smul_smul, smul_smul, add_assoc]
      simp only [G, Function.comp_apply, e']
    show deriv _ 0 = _
    rw [e]
    exact (hG.comp_hasDerivAt (0 : ℝ) hl).deriv
  have e₁ : b + c • b' = (1 : ℝ) • b + c • b' := funext fun _ => funext fun _ => funext fun _ => by
    simp
  have e₂ : b = (1 : ℝ) • b + (0 : ℝ) • b' := funext fun _ => funext fun _ => funext fun _ => by
    simp [zero_smul_end3]
  have e₃ : b' = (0 : ℝ) • b + (1 : ℝ) • b' := funext fun _ => funext fun _ => funext fun _ => by
    simp [zero_smul_end3]
  conv_lhs => rw [e₁, key]
  conv_rhs => rw [congrArg (π.gradientDeriv g L B) e₂, congrArg (π.gradientDeriv g L B) e₃, key, key]
  rw [← map_smul, ← map_add]
  simp

/-- The extended Hessian is linear on pairs of forms where the derivative of the gradient is. -/
theorem extendedHessian_add_smul (B : FrameOneForm A) {u u' : FramePair A}
    (hu : u ∈ pairForms P) (hu' : u' ∈ pairForms P) (c : ℝ) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i)
    (h : ∀ μ, DifferentiableAt ℝ
      (fun z : ℝ × ℝ => π.gradient g L (B + z.1 • u.2 + z.2 • u'.2) i x μ) 0) :
    (extendedHessian g π L B (u + c • u')).1 i x =
        (extendedHessian g π L B u).1 i x + c • (extendedHessian g π L B u').1 i x ∧
      (extendedHessian g π L B (u + c • u')).2 i x =
        (extendedHessian g π L B u).2 i x + c • (extendedHessian g π L B u').2 i x := by
  have e₁ : ∀ v : FramePair A, (extendedHessian g π L B v).1 i x =
      (extendedHessian g ([] : Perturbation A U w) L B v).1 i x := fun v => rfl
  have e₂ : ∀ (v : FramePair A) (μ), (extendedHessian g π L B v).2 i x μ =
      (extendedHessian g ([] : Perturbation A U w) L B v).2 i x μ +
        π.gradientDeriv g L B v.2 i x μ := fun v μ => by
    simp [extendedHessian, gradientDeriv_nil_eq]
    abel
  obtain ⟨h₁, h₂⟩ := extendedHessian_nil_add_smul g L B hu hu' c i hx
  refine ⟨by simpa only [e₁] using h₁, funext fun μ => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, e₂, smul_add]
  rw [congrFun h₂ μ, show (u + c • u').2 = u.2 + c • u'.2 from rfl,
    gradientDeriv_add_smul g π L (h μ) c]
  simp only [Pi.add_apply, Pi.smul_apply]
  abel

/-- The linearised operator is linear on decaying sections along a path where the gradient is
differentiable on the planes of 1-forms. -/
theorem linearizedOperator_add_smul {B : ℝ → FrameOneForm A}
    (hd : ∀ t, ∀ b b' : FrameOneForm A, P.IsOneForm b → P.IsOneForm b' →
      ∀ i, ∀ x ∈ A.domain i, ∀ μ, DifferentiableAt ℝ
        (fun z : ℝ × ℝ => π.gradient g L (B t + z.1 • b + z.2 • b') i x μ) 0)
    {v v' : ℝ → FramePair A} (hv : v ∈ cylinderSections P) (hv' : v' ∈ cylinderSections P)
    (c : ℝ) :
    AgreeOnCharts (linearizedOperator g π L B (v + c • v'))
      (linearizedOperator g π L B v + c • linearizedOperator g π L B v') := by
  intro t i x hx
  have h₀ := linearizedOperator_nil_add_smul g L B hv hv' c t i x hx
  obtain ⟨h₁, h₂⟩ := extendedHessian_add_smul g π L (B t) (hv.1 t) (hv'.1 t) c hx
    (hd t _ _ (hv.1 t).2 (hv'.1 t).2 i x hx)
  obtain ⟨n₁, n₂⟩ := extendedHessian_nil_add_smul g L (B t) (hv.1 t) (hv'.1 t) c i hx
  simp only [linearizedOperator, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply] at h₀ h₁ h₂ n₁ n₂ ⊢
  refine ⟨?_, ?_⟩
  · rw [h₁]
    rw [n₁] at h₀
    simp only [smul_add] at h₀ ⊢
    linear_combination (norm := abel) h₀.1
  · rw [h₂]
    rw [n₂] at h₀
    simp only [smul_add] at h₀ ⊢
    linear_combination (norm := abel) h₀.2

/-- **The index is unique** along a path where the gradient of the perturbation is differentiable
on the planes of 1-forms. -/
theorem hasIndex_unique_of_differentiableAt {B : ℝ → FrameOneForm A} {d d' : ℤ}
    (hd : ∀ t, ∀ b b' : FrameOneForm A, P.IsOneForm b → P.IsOneForm b' →
      ∀ i, ∀ x ∈ A.domain i, ∀ μ, DifferentiableAt ℝ
        (fun z : ℝ × ℝ => π.gradient g L (B t + z.1 • b + z.2 • b') i x μ) 0)
    (h : HasIndex g π L B d) (h' : HasIndex g π L B d') : d = d' :=
  hasIndex_unique g π L (fun _ hv _ hv' c => linearizedOperator_add_smul g π L hd hv hv' c) h h'

end GaugeAnalysis

end
