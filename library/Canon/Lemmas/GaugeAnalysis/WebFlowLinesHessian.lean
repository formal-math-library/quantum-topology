/-
The extended Hessian for the perturbation with no terms on pairs of forms, and uniqueness of the
index for this perturbation.
-/
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance
import Canon.Lemmas.GaugeAnalysis.WebFlowLines

/-!
# The unperturbed extended Hessian on pairs of forms

On an oriented atlas the extended Hessian at a connection, without perturbation, sends a pair of a
section and a 1-form to a pair of the same kind on the charts, and it is linear on such pairs.
Hence the unperturbed linearised operator is linear on decaying sections and its index is unique.

## Main results

* `GaugeAnalysis.exists_pairForms_extendedHessian_nil`: the image of a pair is a pair on the charts.
* `GaugeAnalysis.extendedHessian_nil_add_smul`: linearity on pairs.
* `GaugeAnalysis.hasIndex_nil_unique`: the index without perturbation is unique.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) {P : BifoldBundle A}
  (L : SpinLift P (U \ (S ∪ w)))

/-- The linearised perturbation of the perturbation with no terms is zero. -/
theorem gradientDeriv_nil_eq (B b : FrameOneForm A) :
    Perturbation.gradientDeriv ([] : Perturbation A U w) g L B b = 0 := by
  funext i x μ
  simp [Perturbation.gradientDeriv, FlatModel.gradient_nil_eq]

/-- On an oriented atlas the unperturbed extended Hessian at a connection sends a pair of forms to
a pair of forms on the charts. -/
theorem exists_pairForms_extendedHessian_nil (hA : A.IsOriented) {B : FrameOneForm A}
    (hB : P.IsConnection B) {u : FramePair A} (hu : u ∈ pairForms P) :
    ∃ v ∈ pairForms P, ∀ i, ∀ x ∈ A.domain i,
      (extendedHessian g ([] : Perturbation A U w) L B u).1 i x = v.1 i x ∧
        (extendedHessian g ([] : Perturbation A U w) L B u).2 i x = v.2 i x := by
  classical
  set a : FrameZeroForm A := fun i => (A.domain i).indicator (covAdjoint g B u.2 i)
  set d : FrameOneForm A := fun i => (A.domain i).indicator (covDeriv B u.1 i)
  set β : FrameTwoForm A := fun i => (A.domain i).indicator (covCurl B u.2 i)
  set c : FrameOneForm A := fun i => (A.domain i).indicator (starTwo g β i)
  have ha : ((a, d) : FramePair A) ∈ pairForms P :=
    ⟨isZeroForm_covAdjoint g hA hB hu.2, isOneForm_covDeriv hB hu.1⟩
  have hc : ((0, c) : FramePair A) ∈ pairForms P :=
    ⟨(pairForms P).zero_mem.1, isOneForm_starTwo g hA (isTwoForm_covCurl hB hu.2)⟩
  refine ⟨(0, c) - (a, d), (pairForms P).sub_mem hc ha, fun i x hx => ⟨?_, funext fun μ => ?_⟩⟩
  · simp [extendedHessian, a, indicator_of_mem hx]
  · simp [extendedHessian, gradientDeriv_nil_eq, c, d, β, starTwo, indicator_of_mem hx]

/-- The partial derivative of a linear combination. -/
theorem pderiv_add_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Fin 3} {f f' : Coord 3 → F} {x : Coord 3} (hf : DifferentiableAt ℝ f x)
    (hf' : DifferentiableAt ℝ f' x) (c : ℝ) :
    pderiv μ (f + c • f') x = pderiv μ f x + c • pderiv μ f' x := by
  simp only [pderiv]
  rw [fderiv_add hf (hf'.const_smul c), fderiv_const_smul hf' c]
  rfl

/-- The unperturbed extended Hessian is linear on pairs of forms, on the charts. -/
theorem extendedHessian_nil_add_smul (B : FrameOneForm A) {u u' : FramePair A}
    (hu : u ∈ pairForms P) (hu' : u' ∈ pairForms P) (c : ℝ) (i : A.Index) {x : Coord 3}
    (hx : x ∈ A.domain i) :
    (extendedHessian g ([] : Perturbation A U w) L B (u + c • u')).1 i x =
        (extendedHessian g ([] : Perturbation A U w) L B u).1 i x +
          c • (extendedHessian g ([] : Perturbation A U w) L B u').1 i x ∧
      (extendedHessian g ([] : Perturbation A U w) L B (u + c • u')).2 i x =
        (extendedHessian g ([] : Perturbation A U w) L B u).2 i x +
          c • (extendedHessian g ([] : Perturbation A U w) L B u').2 i x := by
  have hn : A.domain i ∈ 𝓝 x := (A.isOpen_domain i).mem_nhds hx
  have d0 : ∀ {γ : FrameZeroForm A}, P.IsZeroForm γ → DifferentiableAt ℝ (γ i) x := fun h =>
    ((h.1 i).contDiffAt hn).differentiableAt (by simp)
  have d1 : ∀ {b : FrameOneForm A}, P.IsOneForm b → ∀ μ,
      DifferentiableAt ℝ (fun y => b i y μ) x := fun h μ =>
    ((h.1 i μ).contDiffAt hn).differentiableAt (by simp)
  have dr : ∀ {b : FrameOneForm A}, P.IsOneForm b → ∀ μ,
      DifferentiableAt ℝ (raised g b i μ) x := fun h μ =>
    ((contDiffOn_raised (g := g) h i μ).contDiffAt hn).differentiableAt (by simp)
  have er : ∀ μ, raised g (u + c • u').2 i μ =
      raised g u.2 i μ + c • raised g u'.2 i μ := fun μ => by
    funext y
    simp only [raised, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_add,
      Finset.sum_add_distrib, smul_comm _ c, ← Finset.smul_sum]
  refine ⟨?_, funext fun μ => ?_⟩
  · simp only [extendedHessian, covAdjoint, er, pderiv_add_const_smul (dr hu.2 _) (dr hu'.2 _) c,
      Pi.neg_apply, Pi.add_apply, Pi.smul_apply, mul_add, add_mul, mul_smul_end3, smul_mul_end3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub_end3,
      ← Finset.smul_sum, neg_neg, smul_comm _ c]
    abel
  · have ep : ∀ a ν, pderiv a (fun y => (u + c • u').2 i y ν) x =
        pderiv a (fun y => u.2 i y ν) x + c • pderiv a (fun y => u'.2 i y ν) x := fun a ν =>
      pderiv_add_const_smul (d1 hu.2 ν) (d1 hu'.2 ν) c
    have e0 : pderiv μ ((u + c • u').1 i) x = pderiv μ (u.1 i) x + c • pderiv μ (u'.1 i) x :=
      pderiv_add_const_smul (d0 hu.1) (d0 hu'.1) c
    simp only [extendedHessian, gradientDeriv_nil_eq, starTwo, covCurl, covDeriv, ep, e0, add_zero,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    simp only [Prod.snd_add, Prod.smul_snd, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, mul_add, add_mul, mul_smul_end3, smul_mul_end3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub_end3,
      ← Finset.smul_sum, smul_comm _ c]
    abel

/-- The unperturbed linearised operator is linear on decaying sections, on the charts. -/
theorem linearizedOperator_nil_add_smul (B : ℝ → FrameOneForm A) {v v' : ℝ → FramePair A}
    (hv : v ∈ cylinderSections P) (hv' : v' ∈ cylinderSections P) (c : ℝ) :
    AgreeOnCharts (linearizedOperator g ([] : Perturbation A U w) L B (v + c • v'))
      (linearizedOperator g ([] : Perturbation A U w) L B v +
        c • linearizedOperator g ([] : Perturbation A U w) L B v') := by
  intro t i x hx
  have dt : ∀ {f : ℝ × Coord 3 → End3}, ContDiffOn ℝ ∞ f (univ ×ˢ A.domain i) →
      DifferentiableAt ℝ (fun s => f (s, x)) t := fun hf =>
    (((hf.contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds ⟨mem_univ _, hx⟩)).comp t
      (contDiffAt_id.prodMk contDiffAt_const))).differentiableAt (by simp)
  obtain ⟨h1, h2⟩ := extendedHessian_nil_add_smul g L (B t) (hv.1 t) (hv'.1 t) c i hx
  refine ⟨?_, funext fun μ => ?_⟩
  · have e : deriv (fun s => ((v + c • v') s).1 i x) t =
        deriv (fun s => (v s).1 i x) t + c • deriv (fun s => (v' s).1 i x) t := by
      rw [← deriv_const_smul (c := c) (dt (hv'.2.1 i).1)]
      exact deriv_add (dt (hv.2.1 i).1) ((dt (hv'.2.1 i).1).const_smul c)
    simp only [linearizedOperator, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst] at e h1 ⊢
    rw [e, h1, smul_add]
    abel
  · have e : deriv (fun s => ((v + c • v') s).2 i x μ) t =
        deriv (fun s => (v s).2 i x μ) t + c • deriv (fun s => (v' s).2 i x μ) t := by
      rw [← deriv_const_smul (c := c) (dt ((hv'.2.1 i).2 μ))]
      exact deriv_add (dt ((hv.2.1 i).2 μ)) ((dt ((hv'.2.1 i).2 μ)).const_smul c)
    have h2μ := congrFun h2 μ
    simp only [linearizedOperator, Pi.add_apply, Pi.smul_apply, Prod.snd_add, Prod.smul_snd]
      at e h2μ ⊢
    rw [e, h2μ, smul_add]
    abel

/-- **Without perturbation the index is unique.** -/
theorem hasIndex_nil_unique {B : ℝ → FrameOneForm A} {d d' : ℤ}
    (h : HasIndex g ([] : Perturbation A U w) L B d)
    (h' : HasIndex g ([] : Perturbation A U w) L B d') : d = d' :=
  hasIndex_unique g [] L (fun _ hv _ hv' c => linearizedOperator_nil_add_smul g L B hv hv' c) h h'

end GaugeAnalysis

end
