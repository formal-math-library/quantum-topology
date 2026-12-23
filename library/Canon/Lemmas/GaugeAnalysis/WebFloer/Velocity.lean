/-
The velocity of a trajectory lies in the kernel of its linearised operator.
-/
import Canon.Lemmas.GaugeAnalysis.WebFloer.PathVelocity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.GaugeAnalysis.WebCovariance
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.GaugeAnalysis.WebFlowLines
import Canon.Lemmas.GaugeAnalysis.WebFlowLinesHessian
import Canon.Lemmas.GaugeAnalysis.WebFloer.HessianSymmetric

/-!
# The velocity of a trajectory

Without perturbation the derivative in time of a trajectory is a decaying section over the
cylinder, and it solves the linearised equation: in the second row by differentiating the
equation, in the first row, the gauge fixing, by the Bianchi identity `d_B^* (*F_B) = 0`.  So a
regular trajectory of index zero stands still.

## Main results

* `GaugeAnalysis.covAdjoint_starTwo_curvature`: the Bianchi identity.
* `GaugeAnalysis.velocity_mem_kernel`: the velocity is in the kernel.
* `GaugeAnalysis.eq_const_of_isRegular_index_zero`: regular trajectories of index zero are constant.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The raised and densitised star of a 2-form is the 2-form in cyclic order. -/
theorem raised_starTwo (g : BifoldMetric A) (β : FrameTwoForm A) {i : A.Index} {y : Coord 3}
    (hy : y ∈ A.domain i) (μ : Fin 3) :
    raised g (starTwo g β) i μ y = β i y (μ + 1) (μ + 2) := by
  have hp := g.posDef_gram i y hy
  have hu : IsUnit (g.gram i y).det := hp.det_pos.ne'.isUnit
  have hs : Real.sqrt (g.gram i y).det ≠ 0 := (Real.sqrt_pos.2 hp.det_pos).ne'
  show Real.sqrt (g.gram i y).det • ∑ ν, (g.gram i y)⁻¹ μ ν • ((Real.sqrt (g.gram i y).det)⁻¹ •
    ∑ d, g.gram i y ν d • β i y (d + 1) (d + 2)) = _
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ d, (∑ ν, Real.sqrt (g.gram i y).det * ((g.gram i y)⁻¹ μ ν *
      ((Real.sqrt (g.gram i y).det)⁻¹ * g.gram i y ν d))) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) μ d := fun d => by
    rw [← Matrix.nonsing_inv_mul _ hu, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    field_simp
  simp only [e, Matrix.one_apply, ite_smul]
  refine (Finset.sum_eq_single μ (fun d _ hd => ?_) (by simp)).trans ?_
  · rw [if_neg (Ne.symm hd)]
    exact FlatModel.zero_smul_end _
  · rw [if_pos rfl]
    exact one_smul ℝ (β i y (μ + 1) (μ + 2))

/-- The algebra of the Bianchi identity. -/
theorem bianchi_cancel {R : Type*} [Ring R] (b : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (T : Fin 3 → Fin 3 → Fin 3 → R) (hT : ∀ μ a c, T μ a c = T a μ c) :
    ∑ μ : Fin 3, (T μ (μ + 1) (μ + 2) - T μ (μ + 2) (μ + 1) +
      (D μ (μ + 1) * b (μ + 2) + b (μ + 1) * D μ (μ + 2) -
        (D μ (μ + 2) * b (μ + 1) + b (μ + 2) * D μ (μ + 1))) +
      (b μ * (D (μ + 1) (μ + 2) - D (μ + 2) (μ + 1) +
          (b (μ + 1) * b (μ + 2) - b (μ + 2) * b (μ + 1))) -
        (D (μ + 1) (μ + 2) - D (μ + 2) (μ + 1) +
          (b (μ + 1) * b (μ + 2) - b (μ + 2) * b (μ + 1))) * b μ)) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [show ((1 : Fin 3) + 1) = 2 from rfl, show ((1 : Fin 3) + 2) = 0 from rfl,
    show ((2 : Fin 3) + 1) = 0 from rfl, show ((2 : Fin 3) + 2) = 1 from rfl, zero_add,
    hT 1 0, hT 2 0, hT 2 1]
  noncomm_ring

/-- **The Bianchi identity:** the formal adjoint of the covariant derivative kills the star of the
curvature. -/
theorem covAdjoint_starTwo_curvature (g : BifoldMetric A) {B : FrameOneForm A} {i : A.Index}
    (hB : ∀ μ, ContDiffOn ℝ ∞ (fun y => B i y μ) (A.domain i)) {x : Coord 3}
    (hx : x ∈ A.domain i) : covAdjoint g B (starTwo g (curvature B)) i x = 0 := by
  have hr : ∀ μ, ∀ y ∈ A.domain i, raised g (starTwo g (curvature B)) i μ y =
      curvature B i y (μ + 1) (μ + 2) := fun μ y hy => raised_starTwo g _ hy μ
  have hb : ∀ μ, ContDiffAt ℝ ∞ (fun y => B i y μ) x := fun μ =>
    (hB μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)
  have db : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x := fun μ =>
    (hb μ).differentiableAt (by simp)
  have d1 : ∀ a c, DifferentiableAt ℝ (pderiv a fun y => B i y c) x := fun a c =>
    (((hb c).fderiv_right (m := (1 : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hd : ∀ μ a c, pderiv μ (fun y => curvature B i y a c) x =
      pderiv μ (pderiv a fun y => B i y c) x - pderiv μ (pderiv c fun y => B i y a) x +
        (pderiv μ (fun y => B i y a) x * B i x c + B i x a * pderiv μ (fun y => B i y c) x -
          (pderiv μ (fun y => B i y c) x * B i x a + B i x c * pderiv μ (fun y => B i y a) x)) := by
    intro μ a c
    have h1 : DifferentiableAt ℝ (fun y => B i y a * B i y c) x := (db a).clm_comp (db c)
    have h2 : DifferentiableAt ℝ (fun y => B i y c * B i y a) x := (db c).clm_comp (db a)
    rw [← pderiv_mul_end (db a) (db c), ← pderiv_mul_end (db c) (db a)]
    show fderiv ℝ ((pderiv a (fun y => B i y c) - pderiv c fun y => B i y a) +
      ((fun y => B i y a * B i y c) - fun y => B i y c * B i y a)) x _ = _
    rw [fderiv_add ((d1 a c).sub (d1 c a)) (h1.sub h2), fderiv_sub (d1 a c) (d1 c a),
      fderiv_sub h1 h2]
    rfl
  have hp : ∀ μ, pderiv μ (raised g (starTwo g (curvature B)) i μ) x =
      pderiv μ (fun y => curvature B i y (μ + 1) (μ + 2)) x := fun μ => by
    have e : raised g (starTwo g (curvature B)) i μ =ᶠ[𝓝 x]
        fun y => curvature B i y (μ + 1) (μ + 2) :=
      eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy => hr μ y hy
    simp [pderiv, e.fderiv_eq]
  show -((Real.sqrt (g.gram i x).det)⁻¹ • ∑ μ,
    (pderiv μ (raised g (starTwo g (curvature B)) i μ) x +
    (B i x μ * raised g (starTwo g (curvature B)) i μ x -
      raised g (starTwo g (curvature B)) i μ x * B i x μ))) = 0
  simp only [hp, hr _ x hx, hd]
  refine (congrArg (fun X : End3 => -((Real.sqrt (g.gram i x).det)⁻¹ • X))
    (bianchi_cancel (fun μ => B i x μ) (fun a c => pderiv a (fun y => B i y c) x)
      (fun μ a c => pderiv μ (pderiv a fun y => B i y c) x)
      fun μ a c => pderiv_comm (hb c) μ a)).trans ?_
  exact (congrArg Neg.neg (FlatModel.smul_zero_end _)).trans neg_zero

variable {P : BifoldBundle A}

/-- Derivatives in time and along a coordinate commute. -/
theorem hasDerivAt_pderiv {B : ℝ → FrameOneForm A} {i : A.Index} {μ : Fin 3}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) {t : ℝ}
    {x : Coord 3} (hx : x ∈ A.domain i) (ν : Fin 3) :
    HasDerivAt (fun s => pderiv ν (fun y => B s i y μ) x)
      (pderiv ν (fun y => (velocity B t).2 i y μ) x) t := by
  set f := fun p : ℝ × Coord 3 => B p.1 i p.2 μ
  set v : ℝ × Coord 3 := (0, EuclideanSpace.single ν 1)
  have hv : ∀ (φ : ℝ × Coord 3 → End3) (s : ℝ), DifferentiableAt ℝ φ (s, x) →
      pderiv ν (fun y => φ (s, y)) x = fderiv ℝ φ (s, x) v := fun φ s hφ => by
    have e := hφ.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun L : Coord 3 →L[ℝ] End3 => L (EuclideanSpace.single ν 1)) e.fderiv
  have hf := contDiffAt_path h (t := t) hx
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (t, x) :=
    (hf.fderiv_right (m := (1 : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero
  have e : ∀ u u', fderiv ℝ (fun p => fderiv ℝ f p u) (t, x) u' =
      fderiv ℝ (fderiv ℝ f) (t, x) u' u := fun u u' => by
    rw [fderiv_clm_apply hd (differentiableAt_const u)]
    simp
  have h1 := ((hd.clm_apply (differentiableAt_const v)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s =>
    hv f s ((contDiffAt_path h hx).differentiableAt (by simp)))
  have hV : (fun y => (velocity B t).2 i y μ) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (t, y) (1, 0) :=
    eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy => (hasDerivAt_path h hy).deriv
  rw [pderiv, hV.fderiv_eq]
  refine Eq.trans ?_ (hv (fun p => fderiv ℝ f p (1, 0)) t
    (hd.clm_apply (differentiableAt_const _))).symm
  rw [e, e]
  exact (hf.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq _ _

variable {g : BifoldMetric A} {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm A}
  {B : ℝ → FrameOneForm A}

/-- **Without perturbation the velocity of a trajectory solves the linearised equation.** -/
theorem velocity_mem_kernel (h : IsFlowLine g ([] : Perturbation A U w) L α β B) :
    AgreeOnCharts (linearizedOperator g ([] : Perturbation A U w) L B (velocity B)) 0 := by
  obtain ⟨hc, hs, heq, -, -⟩ := h
  have eqn : ∀ s j, ∀ y ∈ A.domain j, (velocity B s).2 j y = -starTwo g (curvature (B s)) j y :=
    fun s j y hy => funext fun μ => eq_neg_of_add_eq_zero_left (by
      simpa [vectorField, FlatModel.gradient_nil_eq, velocity] using heq s j μ y hy)
  intro t i x hx
  constructor
  · have hq : (velocity B t).2 i =ᶠ[𝓝 x] (-starTwo g (curvature (B t))) i :=
      eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy => eqn t i y hy
    show deriv (fun _ : ℝ => (0 : End3)) t + -covAdjoint g (B t) (velocity B t).2 i x = 0
    rw [deriv_const, zero_add, covAdjoint_eq_of_eventuallyEq hq]
    have hn : ∀ μ, raised g (-starTwo g (curvature (B t))) i μ =
        -raised g (starTwo g (curvature (B t))) i μ := fun μ => by
      funext y
      simp [raised]
    have := covAdjoint_starTwo_curvature g (fun μ => (hc t).1 i μ) hx
    simp only [covAdjoint, hn, pderiv, fderiv_neg, Pi.neg_apply] at this ⊢
    have e : ∀ a b : End3, a * -b - -b * a = -(a * b - b * a) := fun a b => by
      rw [mul_neg_end3, neg_mul_end3]
      abel
    simp only [neg_apply, e, ← neg_add, Finset.sum_neg_distrib, neg_neg]
    exact (smul_neg _ _).trans this
  funext μ
  have hF : ∀ a c, HasDerivAt (fun s => curvature (B s) i x a c)
      (covCurl (B t) (velocity B t).2 i x a c) t := fun a c => by
    have p1 := hasDerivAt_pderiv (hs i c) (t := t) hx a
    have p2 := hasDerivAt_pderiv (hs i a) (t := t) hx c
    have q1 : HasDerivAt (fun s => B s i x a) ((velocity B t).2 i x a) t :=
      (hasDerivAt_path (hs i a) hx).differentiableAt.hasDerivAt
    have q2 : HasDerivAt (fun s => B s i x c) ((velocity B t).2 i x c) t :=
      (hasDerivAt_path (hs i c) hx).differentiableAt.hasDerivAt
    refine ((p1.sub p2).add ((q1.mul q2).sub (q2.mul q1))).congr_deriv ?_
    simp only [covCurl]
    abel
  have hstar : HasDerivAt (fun s => starTwo g (curvature (B s)) i x μ)
      (starTwo g (covCurl (B t) (velocity B t).2) i x μ) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun d _ =>
      (hF (d + 1) (d + 2)).fun_const_smul (g.gram i x μ d)).fun_const_smul _
  have hv : (fun s => (velocity B s).2 i x μ) = fun s => -starTwo g (curvature (B s)) i x μ :=
    funext fun s => congrFun (eqn s i x hx) μ
  show deriv (fun s => (velocity B s).2 i x μ) t +
    (starTwo g (covCurl (B t) (velocity B t).2) i x μ +
      Perturbation.gradientDeriv ([] : Perturbation A U w) g L (B t) (velocity B t).2 i x μ -
        covDeriv (B t) 0 i x μ) = 0
  rw [hv, hstar.fun_neg.deriv, gradientDeriv_nil_eq]
  simp [covDeriv, pderiv]

set_option synthInstance.maxHeartbeats 400000 in
-- paths of pairs of families of endomorphisms: the module instances are found slowly
/-- **A regular trajectory of index zero stands still:** without perturbation it is constant. -/
theorem eq_const_of_isRegular_index_zero (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (h : IsFlowLine g ([] : Perturbation A U w) L α β B)
    (hreg : IsRegular g ([] : Perturbation A U w) L B)
    (h0 : HasIndex g ([] : Perturbation A U w) L B 0) :
    (B = fun _ => α) ∧ α = β := by
  have hv := velocity_mem_cylinderSections h hα hβ
  obtain ⟨k, m, v, z, hd, -, -, hspan, hz, hu⟩ := h0
  have hm : m = 0 := by
    by_contra hne
    let j : Fin m := ⟨0, Nat.pos_of_ne_zero hne⟩
    have h00 : linearizedOperator g ([] : Perturbation A U w) L B 0 ∈ chartKernel A := by
      have := agreeOnCharts_iff_sub.1 (linearizedOperator_nil_add_smul g L B
        (zero_mem_cylinderSections P) (zero_mem_cylinderSections P) (1 : ℝ))
      simpa using this
    obtain ⟨u, hu1, hu2⟩ := hreg _ ((decayingSections P).neg_mem (hz j))
    obtain ⟨c, -, huniq⟩ := hu 0 (zero_mem_cylinderSections P)
    have a0 := huniq 0 ⟨0, zero_mem_cylinderSections P, fun t i x hx => by
      rw [Finset.sum_eq_zero fun l _ => by rw [Pi.zero_apply, zero_smul ℝ (z l)], add_zero]
      exact h00 t i x hx⟩
    have a1 := huniq (Pi.single j 1) ⟨u, hu1, fun t i x hx => by
      obtain ⟨e1, e2⟩ := hu2 t i x hx
      rw [Finset.sum_eq_single j
        (fun l _ hl => by rw [Pi.single_eq_of_ne hl, zero_smul ℝ (z l)]) (by simp),
        Pi.single_eq_same, one_smul ℝ (z j)]
      simp [e1, e2]⟩
    have e := congrFun (a1.trans a0.symm) j
    simp at e
  obtain rfl : k = 0 := by omega
  have hzero : velocity B = 0 := by
    simpa [range_eq_empty] using hspan _ hv (velocity_mem_kernel h)
  have hB : ∀ t, B t = B 0 := fun t => by
    funext i x μ
    by_cases hx : x ∈ A.domain i
    · exact is_const_of_deriv_eq_zero
        (fun s => (hasDerivAt_path (h.2.1 i μ) hx).differentiableAt)
        (fun s => congrFun (congrFun (congrFun (congrArg Prod.snd (congrFun hzero s)) i) x) μ) t 0
    · rw [(h.1 t).2.1 i x hx, (h.1 0).2.1 i x hx]
  have hfun : B = fun _ => B 0 := funext hB
  rw [hfun] at h
  obtain ⟨-, e1, e2⟩ := (isFlowLine_const_iff hα hβ).1 h
  exact ⟨funext fun t => (hB t).trans e1.symm, e1.trans e2.symm⟩

end GaugeAnalysis

end
