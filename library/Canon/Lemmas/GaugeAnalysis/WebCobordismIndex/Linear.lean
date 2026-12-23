/-
Linearity of the linearised instanton operator on a cobordism.
-/
import Canon.Lemmas.GaugeAnalysis.WebCobordismIndex.Slices
import Canon.Lemmas.GaugeAnalysis.WebGradientPlane

/-!
# The linearised equation is linear in the variation

The adjoint and the curl of a connection are linear on 1-forms of a bundle.  At a triple whose
connection has the frames of its two limits on the ends the slices are connections and 1-forms of
the limit bundles, so the derivatives of the perturbations are linear there, and the linearised
equation sends linear combinations of variations to those of the right hand sides.

## Main results

* `GaugeAnalysis.WebCobordismIndex.covAdjoint_add_smul`, `GaugeAnalysis.WebCobordismIndex.covCurl_add_smul`:
  linearity of the operators on 1-forms.
* `GaugeAnalysis.WebCobordismIndex.solvesLinearized_add_smul`: linearity of the linearised equation.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.CylinderModel

noncomputable section

namespace GaugeAnalysis.WebCobordismIndex

/-- The partial derivative of a linear combination. -/
theorem pderiv_combination {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Fin n} {f f' : Coord n → F} {x : Coord n} (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ f' x) (a : ℝ) :
    pderiv μ (f + a • f') x = pderiv μ f x + a • pderiv μ f' x := by
  simp only [pderiv]
  rw [fderiv_add hf (hf'.const_smul a), fderiv_const_smul hf' a]
  rfl

section Operators

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}

/-- The curl of a connection is linear on 1-forms that are differentiable at the point. -/
theorem covCurl_add_smul (B : FrameOneForm A) {u u' : FrameOneForm A} (a : ℝ) {i : A.Index}
    {x : Coord n} (hu : ∀ ν, DifferentiableAt ℝ (fun y => u i y ν) x)
    (hu' : ∀ ν, DifferentiableAt ℝ (fun y => u' i y ν) x) (μ ν : Fin n) :
    covCurl B (u + a • u') i x μ ν = covCurl B u i x μ ν + a • covCurl B u' i x μ ν := by
  have e : ∀ k l, pderiv k (fun y => (u + a • u') i y l) x =
      pderiv k (fun y => u i y l) x + a • pderiv k (fun y => u' i y l) x := fun k l =>
    pderiv_combination (hu l) (hu' l) a
  simp only [covCurl, e]
  simp only [Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_end3, smul_mul_end3,
    smul_add, smul_sub_end3]
  abel

/-- The adjoint of the covariant derivative is linear on 1-forms. -/
theorem covAdjoint_add_smul (g : BifoldMetric A) (B : FrameOneForm A) {u u' : FrameOneForm A}
    (hu : P.IsOneForm u) (hu' : P.IsOneForm u') (a : ℝ) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) :
    covAdjoint g B (u + a • u') i x = covAdjoint g B u i x + a • covAdjoint g B u' i x := by
  have d : ∀ {b : FrameOneForm A}, P.IsOneForm b → ∀ μ, DifferentiableAt ℝ (raised g b i μ) x :=
    fun hb μ => (((contDiffOn_sqrt_det g i).smul (ContDiffOn.sum fun ν _ =>
      (contDiffOn_inv_gram g i μ ν).smul (hb.1 i ν))).contDiffAt
        ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  have er : ∀ μ, raised g (u + a • u') i μ = raised g u i μ + a • raised g u' i μ := fun μ => by
    funext y
    simp only [raised, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
      smul_comm _ a, ← Finset.smul_sum]
  simp only [covAdjoint, er, pderiv_combination (d hu _) (d hu' _) a, Pi.add_apply, Pi.smul_apply,
    mul_add, add_mul, mul_smul_end3, smul_mul_end3]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub_end3, smul_neg,
    ← Finset.smul_sum, smul_comm _ a]
  abel

end Operators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S₄ : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S₄}
  {S U w S' U' w' : Set M} {A₃ : BifoldAtlas 3 I M S}

/-- The star is linear on 2-forms. -/
theorem starTwo_add_smul (g₃ : BifoldMetric A₃) {β β₁ β₂ : FrameTwoForm A₃} (a : ℝ) {i : A₃.Index}
    {x : Coord 3} (h : ∀ μ ν, β i x μ ν = β₁ i x μ ν + a • β₂ i x μ ν) (μ : Fin 3) :
    starTwo g₃ β i x μ = starTwo g₃ β₁ i x μ + a • starTwo g₃ β₂ i x μ := by
  simp only [starTwo, h, smul_add, Finset.sum_add_distrib, smul_comm _ a, ← Finset.smul_sum]

/-- The self-dual part is linear on 2-forms. -/
theorem selfDualPart_add_smul (g : BifoldMetric A) {β β₁ β₂ : FrameTwoForm A} (a : ℝ)
    {i : A.Index} {z : Coord 4} (h : ∀ μ ν, β i z μ ν = β₁ i z μ ν + a • β₂ i z μ ν)
    (μ ν : Fin 4) :
    selfDualPart g β i z μ ν = selfDualPart g β₁ i z μ ν + a • selfDualPart g β₂ i z μ ν := by
  simp only [selfDualPart, starFour, h, smul_add, Finset.sum_add_distrib, smul_comm _ a,
    ← Finset.smul_sum]
  abel

variable [IsManifold I ∞ M] [T2Space M]

/-- The derivative of the perturbation term of an end is linear at a connection. -/
theorem termDeriv_add_smul (η : EndPerturbation A₃ U w) (g₃ : BifoldMetric A₃)
    (π : Perturbation A₃ U w) {P : BifoldBundle A₃} (L : SpinLift P (U \ (S ∪ w))) (s : ℝ)
    {B b b' : FrameOneForm A₃} (hB : P.IsConnection B) (hb : P.IsOneForm b)
    (hb' : P.IsOneForm b') (a : ℝ) {i : A₃.Index} {x : Coord 3} (hx : x ∈ A₃.domain i)
    (μ : Fin 3) :
    η.termDeriv g₃ π L s B (b + a • b') i x μ =
      η.termDeriv g₃ π L s B b i x μ + a • η.termDeriv g₃ π L s B b' i x μ := by
  simp only [EndPerturbation.termDeriv, Pi.add_apply, Pi.smul_apply,
    GaugeAnalysis.gradientDeriv_linear g₃ π L hB hb hb' a hx μ,
    GaugeAnalysis.gradientDeriv_linear g₃ η.auxiliary L hB hb hb' a hx μ]
  module

variable {g : BifoldMetric A} {g₃ : BifoldMetric A₃} {T : Set ℝ} (e : ProductEnd g g₃ T)
  {U₄ w₄ : Set (ℝ × M)}

/-- The linearised equation of an end is linear in the variation, where the connection has the
frames of its limit. -/
theorem endLinearized_add_smul (hT : IsOpen T) (π : Perturbation A₃ U w)
    (η : EndPerturbation A₃ U w) (dist : ℝ → ℝ) (c : MarkedConnection A U₄ w₄)
    (α : MarkedConnection A₃ U w)
    (hfr : ∀ i j x y, A₃.IsRegularPoint i x → A₃.IsRegularPoint j y →
      A₃.chart i x = A₃.chart j y → ∀ t ∈ T,
        c.bundle.transition (e.index i) (e.index j) (timeCons t x) (timeCons t y) =
          α.bundle.transition i j x y)
    {u u' : FrameOneForm A} {v v' : FrameTwoForm A} (hu : c.bundle.IsOneForm u)
    (hu' : c.bundle.IsOneForm u') (a : ℝ) (h : e.SolvesLinearized π η dist c α u v)
    (h' : e.SolvesLinearized π η dist c α u' v') :
    e.SolvesLinearized π η dist c α (u + a • u') (v + a • v') := by
  intro i t ht x hx μ
  have hs := isOneForm_slice e c hfr hT hu ht
  have hs' := isOneForm_slice e c hfr hT hu' ht
  have d4 : ∀ {b : FrameOneForm A}, c.bundle.IsOneForm b → ∀ ν,
      DifferentiableAt ℝ (fun z => b (e.index i) z ν) (timeCons t x) := fun hb ν =>
    ((hb.1 (e.index i) ν).contDiffAt
      ((A.isOpen_domain _).mem_nhds (mem_domain_joinTime e ht hx))).differentiableAt (by simp)
  have d3 : ∀ {b : FrameOneForm A₃}, α.bundle.IsOneForm b → ∀ ν,
      DifferentiableAt ℝ (fun y => b i y ν) x := fun hb ν =>
    ((hb.1 i ν).contDiffAt ((A₃.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  have es : e.slice (u + a • u') t = e.slice u t + a • e.slice u' t := rfl
  rw [es, covCurl_add_smul c.form a (d4 hu) (d4 hu'),
    starTwo_add_smul g₃ a (fun k l => covCurl_add_smul _ a (d3 hs) (d3 hs') k l),
    termDeriv_add_smul η g₃ π α.spin _ (isConnection_slice e c hfr hT ht) hs hs' a hx]
  simp only [Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (2 : ℝ) a, ← h i t ht x hx μ,
    ← h' i t ht x hx μ]
  module

variable {A₃' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A₃} {π₀ : Perturbation A₃ U w}
  {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'}
  (X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄)

/-- The linearised equation is linear in the variation at a triple with limits. -/
theorem solvesLinearized_add_smul {T : X.Triple} (hT : X.HasLimits T)
    {u u' : FrameOneForm X.atlas} {v v' : FrameZeroForm X.atlas × FrameTwoForm X.atlas}
    (hu : T.1.bundle.IsOneForm u) (hu' : T.1.bundle.IsOneForm u') (a : ℝ)
    (h : X.SolvesLinearized T u v) (h' : X.SolvesLinearized T u' v') :
    X.SolvesLinearized T (u + a • u') (v + a • v') := by
  refine ⟨fun i z hz => ?_, fun i z hz ht μ ν => ?_,
    endLinearized_add_smul X.left isOpen_Iio _ _ _ _ _ hT.2.2.1.1 hu hu' a h.2.2.1 h'.2.2.1,
    endLinearized_add_smul X.right isOpen_Ioi _ _ _ _ _ hT.2.2.2.1 hu hu' a h.2.2.2 h'.2.2.2⟩
  · rw [covAdjoint_add_smul (P := T.1.bundle) X.metric T.1.form hu hu' a hz, h.1 i z hz,
      h'.1 i z hz]
    rfl
  · have d : ∀ {b : FrameOneForm X.atlas}, T.1.bundle.IsOneForm b → ∀ k,
        DifferentiableAt ℝ (fun y => b i y k) z := fun hb k =>
      ((hb.1 i k).contDiffAt ((X.atlas.isOpen_domain i).mem_nhds hz)).differentiableAt (by simp)
    rw [selfDualPart_add_smul X.metric a
      (fun k l => covCurl_add_smul T.1.form a (d hu) (d hu') k l), h.2.1 i z hz ht μ ν,
      h'.2.1 i z hz ht μ ν]
    rfl

end GaugeAnalysis.WebCobordismIndex

end
