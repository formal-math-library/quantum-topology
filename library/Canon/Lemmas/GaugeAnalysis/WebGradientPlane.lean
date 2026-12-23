/-
Linearity of the perturbed extended Hessian and uniqueness of the index on paths of connections.
-/
import Canon.Lemmas.GaugeAnalysis.WebGradientExists
import Canon.Lemmas.GaugeAnalysis.WebHessianLinear

/-!
# The gradient on planes of connections

The gradient of a perturbation is smooth along the planes `B + s b + t b'` of connections.  So at
every connection the derivative of the gradient is linear in the direction, the extended Hessian
is linear on pairs of forms, and along every path of connections the index is unique.

## Main results

* `GaugeAnalysis.differentiableAt_gradient_plane`: the gradient is differentiable on planes.
* `GaugeAnalysis.gradientDeriv_linear`, `GaugeAnalysis.extendedHessian_linear`,
  `GaugeAnalysis.linearizedOperator_linear`: linearity at connections.
* `GaugeAnalysis.hasIndex_unique_of_isConnection`: the index is unique.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S} (g : BifoldMetric A)
  (π : Perturbation A U w) {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w)))
  {B b b' : FrameOneForm A}

/-- **The gradient is differentiable on planes of connections.** -/
theorem differentiableAt_gradient_plane (hB : P.IsConnection B) (hb : P.IsOneForm b)
    (hb' : P.IsOneForm b') {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    DifferentiableAt ℝ
      (fun z : ℝ × ℝ => π.gradient g L (B + z.1 • b + z.2 • b') i x μ) 0 := by
  have hBc : ∀ z : ℝ × ℝ, P.IsConnection (B + z.1 • b + z.2 • b') := fun z =>
    isConnection_add (isConnection_add hB (isOneForm_smul z.1 hb)) (isOneForm_smul z.2 hb')
  have hBs : IsSmoothFormFamily fun z : ℝ × ℝ => B + z.1 • b + z.2 • b' := fun j ν => by
    simp only [Pi.add_apply, Pi.smul_apply]
    exact (((hB.1 j ν).comp contDiffOn_snd fun p hp => hp.2).add
      (contDiff_fst.fst.contDiffOn.smul ((hb.1 j ν).comp contDiffOn_snd fun p hp => hp.2))).add
        (contDiff_fst.snd.contDiffOn.smul ((hb'.1 j ν).comp contDiffOn_snd fun p hp => hp.2))
  exact (((contDiffOn_gradient hBc hBs π g L i μ).contDiffAt
    ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
      (⟨mem_univ _, hx⟩ : ((0 : ℝ × ℝ), x) ∈ univ ×ˢ A.domain i))).comp (0 : ℝ × ℝ)
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)

/-- **The derivative of the gradient at a connection is linear in the direction.** -/
theorem gradientDeriv_linear (hB : P.IsConnection B) (hb : P.IsOneForm b) (hb' : P.IsOneForm b')
    (c : ℝ) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (μ : Fin 3) :
    π.gradientDeriv g L B (b + c • b') i x μ =
      π.gradientDeriv g L B b i x μ + c • π.gradientDeriv g L B b' i x μ :=
  gradientDeriv_add_smul g π L (differentiableAt_gradient_plane g π L hB hb hb' hx μ) c

/-- **The extended Hessian at a connection is linear on pairs of forms.** -/
theorem extendedHessian_linear (hB : P.IsConnection B) {u u' : FramePair A}
    (hu : u ∈ pairForms P) (hu' : u' ∈ pairForms P) (c : ℝ) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) :
    (extendedHessian g π L B (u + c • u')).1 i x =
        (extendedHessian g π L B u).1 i x + c • (extendedHessian g π L B u').1 i x ∧
      (extendedHessian g π L B (u + c • u')).2 i x =
        (extendedHessian g π L B u).2 i x + c • (extendedHessian g π L B u').2 i x :=
  extendedHessian_add_smul g π L B hu hu' c hx fun μ =>
    differentiableAt_gradient_plane g π L hB hu.2 hu'.2 hx μ

/-- **The linearised operator along connections is linear on decaying sections.** -/
theorem linearizedOperator_linear {B : ℝ → FrameOneForm A} (hB : ∀ t, P.IsConnection (B t))
    {v v' : ℝ → FramePair A} (hv : v ∈ cylinderSections P) (hv' : v' ∈ cylinderSections P)
    (c : ℝ) :
    AgreeOnCharts (linearizedOperator g π L B (v + c • v'))
      (linearizedOperator g π L B v + c • linearizedOperator g π L B v') :=
  linearizedOperator_add_smul g π L (fun t _ _ hb hb' _ _ hx μ =>
    differentiableAt_gradient_plane g π L (hB t) hb hb' hx μ) hv hv' c

/-- **The index along a path of connections is unique**, for every perturbation. -/
theorem hasIndex_unique_of_isConnection {B : ℝ → FrameOneForm A} {d d' : ℤ}
    (hB : ∀ t, P.IsConnection (B t)) (h : HasIndex g π L B d) (h' : HasIndex g π L B d') :
    d = d' :=
  hasIndex_unique_of_differentiableAt g π L (fun t _ _ hb hb' _ _ hx μ =>
    differentiableAt_gradient_plane g π L (hB t) hb hb' hx μ) h h'

end GaugeAnalysis

end
