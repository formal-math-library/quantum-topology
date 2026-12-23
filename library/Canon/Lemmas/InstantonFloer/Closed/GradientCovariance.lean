/-
The gradient of a perturbation is gauge covariant.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.InstantonFloer.ClosedConnection
import Canon.Lemmas.InstantonFloer.ClosedConnection.Basic
import Canon.Lemmas.InstantonFloer.Closed.DegreeAdditive
import Canon.Lemmas.InstantonFloer.Closed.HessianCovariance
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation

/-!
# Gauge covariance of the perturbed Hessian

The loops of a cylinder function share their base points, so its value is gauge invariant.  A
gradient is unique, so it is carried to that at `g · A` by conjugation, and so are the perturbation
term and its derivative.

* `InstantonFloer.Closed.CylinderData.eval_gaugeTransform`: the invariance.
* `InstantonFloer.Closed.PerturbationFamily.gradient_gaugeTransform`: the covariance.
* `InstantonFloer.Closed.hessian_gaugeTransform`: covariance of the Hessian.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {g : M → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The loops of cylinder data are smooth closed curves. -/
theorem CylinderData.contMDiff_loop (D : CylinderData M) (j : Fin D.l)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) 1 (fun τ => D.q j τ y) := by
  have h : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ fun τ : ℝ => (τ, y) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  exact ((D.contMDiff_q j).comp h).of_le (by simp)

/-- **A cylinder function is gauge invariant.** -/
theorem CylinderData.eval_gaugeTransform (D : CylinderData M) (hg : g ∈ gaugeGroup M) {A : Form M}
    (hA : IsConnection A) : D.eval e (gaugeTransform e g A) = D.eval e A := by
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show D.h _ * D.μ y = D.h _ * D.μ y
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · rcases isEmpty_or_nonempty (Fin D.l) with hl | ⟨⟨j₀⟩⟩
    · rw [show (fun j => holonomy e (gaugeTransform e g A) fun τ => D.q j τ y) =
        fun j => holonomy e A fun τ => D.q j τ y from funext fun j => isEmptyElim j]
    obtain ⟨η, hη, hbase⟩ := D.base_q
    set u := star (g (D.q j₀ 0 y)) with hu
    have h : (fun j => holonomy e (gaugeTransform e g A) fun τ => D.q j τ y) =
        fun j => u * holonomy e A (fun τ => D.q j τ y) * star u := funext fun j => by
      rw [holonomy_gaugeTransform e (fun a => (hA a).1.continuous) (D.contMDiff_loop j y)
          (by simpa using D.periodic_q j y 0) hg.1
          (fun x h0 => by simpa [h0] using hg.2 x),
        inv_eq_star_of_mem_gaugeGroup hg, hbase j j₀ 0 y (by simp [hη.le]) hy.le, hu, star_star]
    rw [h, D.invariant_h u _ (by rw [hu, norm_star, hg.2])]
  · obtain ⟨r, hr, hμ⟩ := D.support_μ
    rw [hμ y (hr.le.trans hy), mul_zero, mul_zero]

variable {e} [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (P : PerturbationFamily e)

/-- **The gradient of a cylinder function is gauge covariant.** -/
theorem PerturbationFamily.grad_gaugeTransform (hg : g ∈ gaugeGroup M) {A : Form M}
    (hA : IsConnection A) (i : ℕ) :
    P.grad i (gaugeTransform e g A) = fun a x => star (g x) * P.grad i A a x * g x := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgA := isConnection_gaugeTransform e hg hA
  have hconj : ∀ {h : M → ℍ[ℝ]} {b : Form M}, h ∈ gaugeGroup M → IsConnection b →
      IsConnection fun a x => star (h x) * b a x * h x := fun {h b} hh hb =>
    (IsSmoothPair.gaugeConj (g := h) (u := (0, b))
      ⟨contMDiff_const, fun _ => by simp, hb⟩ hh).2.2
  set ν' : Form M := fun a x => star (g x) * P.grad i A a x * g x
  have hν' : IsConnection ν' := hconj hg (P.isGradient i A hA).1
  -- `ν'` is a gradient at the transformed connection
  have hgrad : ∀ b : Form M, IsConnection b →
      HasDerivAt (fun s : ℝ => (P.data i).eval e (gaugeTransform e g A + s • b))
        (l2Inner e ν' b) 0 := by
    intro b hb
    set c : Form M := fun a x => g x * b a x * star (g x) with hc
    have hcc : IsConnection c := by simpa using hconj (star_mem_gaugeGroup hg) hb
    have hs : ∀ s : ℝ, gaugeTransform e g A + s • b = gaugeTransform e g (A + s • c) := fun s => by
      funext a x
      have h1 := star_mul_of_mem_gaugeGroup hg x
      simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, hc, Pi.add_apply, Pi.smul_apply,
        mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, h1, mul_one]
      rw [← mul_assoc (star (g x)) (g x), h1, one_mul]
      abel
    simp only [hs, fun s : ℝ => (P.data i).eval_gaugeTransform e hg (hA.add (hcc.smul s))]
    refine ((P.isGradient i A hA).2 c hcc fun _ => HasCompactSupport.of_compactSpace _).congr_deriv
      (integral_congr_ae (ae_of_all _ fun x => ?_))
    refine Finset.sum_congr rfl fun a _ => ?_
    show _ = ⟪ν' a x, b a x⟫
    rw [← inner_star_mul_mul (mul_star_of_mem_gaugeGroup hg x) (star_mul_of_mem_gaugeGroup hg x)
      (P.grad i A a x) (c a x)]
    congr 1
    simp only [hc, mul_assoc, star_mul_of_mem_gaugeGroup hg, mul_one]
    rw [← mul_assoc, star_mul_of_mem_gaugeGroup hg, one_mul]
  -- so it is the gradient
  set ν := P.grad i (gaugeTransform e g A)
  have hν : IsConnection ν := (P.isGradient i _ hgA).1
  set d : Form M := ν + (-1 : ℝ) • ν' with hd
  have hdc : IsConnection d := hν.add (hν'.smul _)
  have hcd : ∀ {p : Form M}, IsConnection p → Continuous fun x => ∑ a, ⟪p a x, d a x⟫ :=
    fun hp => continuous_finsetSum _ fun a _ => (hp a).1.continuous.inner (hdc a).1.continuous
  have h0 := ((P.isGradient i _ hgA).2 d hdc fun _ => HasCompactSupport.of_compactSpace _).unique
    (hgrad d hdc)
  rw [l2Inner, l2Inner, ← sub_eq_zero, ← integral_sub (hint (hcd hν)) (hint (hcd hν'))] at h0
  have hpt : ∀ x, ∑ a, ⟪ν a x, d a x⟫ - ∑ a, ⟪ν' a x, d a x⟫ = ∑ a, ‖d a x‖ ^ 2 := fun x => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← inner_sub_left, ← real_inner_self_eq_norm_sq]
    simp [hd, sub_eq_add_neg]
  simp only [hpt] at h0
  have hc2 : Continuous fun x => ∑ a, ‖d a x‖ ^ 2 :=
    continuous_finsetSum _ fun a _ => (hdc a).1.continuous.norm.pow 2
  have hz := eq_zero_of_integral_eq_zero (e := e) hc2
    (fun x => Finset.sum_nonneg fun a _ => sq_nonneg _) (hint hc2) h0
  funext a x
  have h := congrFun hz x
  simp only [Pi.zero_apply] at h
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _] at h
  have h' := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (h a (Finset.mem_univ a)))
  simpa [hd, ← sub_eq_add_neg, sub_eq_zero] using h'

variable (π : P.Element)

/-- **The gradient of a perturbation is gauge covariant.** -/
theorem PerturbationFamily.gradient_gaugeTransform (hg : g ∈ gaugeGroup M) {A : Form M}
    (hA : IsConnection A) :
    P.gradient π (gaugeTransform e g A) = fun a x => star (g x) * P.gradient π A a x * g x := by
  funext a x
  simp only [PerturbationFamily.gradient, P.grad_gaugeTransform hg hA, ← tsum_mul_left,
    ← tsum_mul_right, mul_smul_comm, smul_mul_assoc]

/-- The critical points are stable under gauge transformations. -/
theorem gaugeTransform_mem_criticalSet (hg : g ∈ gaugeGroup M) {A : Form M}
    (hA : A ∈ criticalSet P π) : gaugeTransform e g A ∈ criticalSet P π := by
  refine ⟨isConnection_gaugeTransform e hg hA.1, funext fun a => funext fun x => ?_⟩
  have h := congrFun (congrFun hA.2 a) x
  simp only [vectorField, Pi.add_apply, Pi.zero_apply] at h ⊢
  rw [starCurvature_gaugeTransform e hg hA.1, P.gradient_gaugeTransform π hg hA.1]
  simp only [← add_mul, ← mul_add, h, mul_zero, zero_mul]

/-- The derivative of the gradient is gauge covariant. -/
theorem gradientDeriv_gaugeTransform (hg : g ∈ gaugeGroup M) {A b : Form M}
    (hA : IsConnection A) (hb : IsConnection b) :
    P.gradientDeriv π (gaugeTransform e g A) (fun a x => star (g x) * b a x * g x) =
      fun a x => star (g x) * P.gradientDeriv π A b a x * g x := by
  funext a x
  have hs : ∀ s : ℝ, gaugeTransform e g A + s • (fun a x => star (g x) * b a x * g x : Form M) =
      gaugeTransform e g (A + s • b) := fun s => by
    funext a x
    simp only [gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg, Pi.add_apply, Pi.smul_apply,
      mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    abel
  refine HasDerivAt.deriv ?_
  simp only [hs, fun s : ℝ => P.gradient_gaugeTransform π hg (hA.add (hb.smul s))]
  exact ((hasDerivAt_gradient_zero P π hA hb a x).const_mul (star (g x))).mul_const (g x)

/-- **The Hessian is gauge covariant.** -/
theorem hessian_gaugeTransform (hg : g ∈ gaugeGroup M) {A : Form M} (hA : IsConnection A)
    {u : Pair M} (hu : IsSmoothPair u) :
    hessian P π (gaugeTransform e g A)
        (fun x => star (g x) * u.1 x * g x, fun a x => star (g x) * u.2 a x * g x) =
      (fun x => star (g x) * (hessian P π A u).1 x * g x,
        fun a x => star (g x) * (hessian P π A u).2 a x * g x) := by
  simp only [hessian, extendedHessian_gaugeTransform e hg A hu,
    gradientDeriv_gaugeTransform P π hg hA hu.2.2]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
    simp [mul_add, add_mul]

end InstantonFloer.Closed

end
