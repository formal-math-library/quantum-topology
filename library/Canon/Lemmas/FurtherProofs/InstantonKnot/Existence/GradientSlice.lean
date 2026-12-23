/-
Cylinder functions along the gauge orbits, and the gradients of perturbations.
-/
import Canon.Lemmas.GaugeAnalysis.WebFloer.HessianSymmetric
import Canon.Lemmas.GaugeAnalysis.WebGradientExists

/-!
# The gradient of a perturbation is orthogonal to the gauge orbits

Along an infinitesimal gauge transformation `d_B γ` the holonomy of a loop changes by the difference
of the values of `γ` at its ends, carried around the loop, so no cylinder function changes.  Hence
the formal adjoint of the covariant derivative kills the gradient of each perturbation.

## Main results

* `FurtherProofs.InstantonKnot.hasDerivAt_eval_covDeriv`: the derivative along `d_B γ` vanishes.
* `FurtherProofs.InstantonKnot.covAdjoint_gradient`: the gradient is coclosed.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

section Variation

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A} {B : FrameOneForm A} {γ : FrameZeroForm A}

omit [IsManifold I ∞ M] in
/-- The derivative of a section, carried back by transport, along a curve. -/
theorem hasDerivAt_star_mul_mul {u : ℝ → End3} {δ : ℝ → Coord n} {i : A.Index} {t : ℝ}
    (hγ : P.IsZeroForm γ) (hδ : DifferentiableAt ℝ δ t) (hδt : δ t ∈ A.domain i)
    (hB : P.IsConnection B)
    (hu : HasDerivAt u (-formPotential B i (δ t) (deriv δ t) * u t) t) :
    HasDerivAt (fun r => star (u r) * γ i (δ r) * u r)
      (star (u t) * formPotential (covDeriv B γ) i (δ t) (deriv δ t) * u t) t := by
  have hg : HasDerivAt (fun r => γ i (δ r)) (fderiv ℝ (γ i) (δ t) (deriv δ t)) t :=
    (((hγ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds hδt)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t hδ.hasDerivAt
  have hs : star (formPotential B i (δ t) (deriv δ t)) =
      -formPotential B i (δ t) (deriv δ t) := by
    simp only [formPotential_apply, star_sum_end3, star_smul_end3, hB.2.2.1, smul_neg,
      Finset.sum_neg_distrib]
  refine ((hu.star.mul hg).mul hu).congr_deriv ?_
  have hc : formPotential (covDeriv B γ) i (δ t) (deriv δ t) =
      fderiv ℝ (γ i) (δ t) (deriv δ t) + (formPotential B i (δ t) (deriv δ t) * γ i (δ t) -
        γ i (δ t) * formPotential B i (δ t) (deriv δ t)) := by
    have hv : deriv δ t = ∑ μ, deriv δ t μ • EuclideanSpace.single μ (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    have hd : fderiv ℝ (γ i) (δ t) (deriv δ t) = ∑ μ, deriv δ t μ • pderiv μ (γ i) (δ t) := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul, pderiv]
    simp only [formPotential_apply, hd, covDeriv, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [star_mul, star_neg, hs, hc, neg_neg]
  noncomm_ring

/-- **The variation along an infinitesimal gauge transformation** is the difference of the values
of the section at the ends, carried back to the start. -/
theorem integral_eq_star_mul_sub (hB : P.IsConnection B) (hγ : P.IsZeroForm γ) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ) I ∞ c) {a b : ℝ} (hab : a ≤ b)
    (hcov : ∀ t ∈ Icc a b, ∃ i, ∃ x ∈ (rotationFrames P).dom i, (rotationFrames P).chart i x = c t)
    {u : ℝ → A.Index → Coord n → End3}
    (hu : (rotationFrames P).IsTransport (formPotential B) c a b u) {D : ℝ → End3}
    (hD : ContinuousOn D (Icc a b))
    (hDu : ∀ t ∈ Icc a b, ∀ (i : A.Index) (δ : ℝ → Coord n), ContDiffAt ℝ 1 δ t →
      (∀ᶠ r in 𝓝 t, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = c r) →
        D t = star (u t i (δ t)) * formPotential (covDeriv B γ) i (δ t) (deriv δ t) *
          u t i (δ t))
    {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x) (hy : A.IsRegularPoint j y)
    (hxa : A.chart i x = c a) (hyb : A.chart j y = c b) :
    ∫ t in a..b, D t = star (u b j y) * γ j y * u b j y - star (u a i x) * γ i x * u a i x := by
  classical
  set f : ℝ → End3 := fun t => if h : ∃ i, ∃ x ∈ (rotationFrames P).dom i,
    (rotationFrames P).chart i x = c t then star (u t h.choose h.choose_spec.choose) *
      γ h.choose h.choose_spec.choose * u t h.choose h.choose_spec.choose else 0
  have hf : ∀ t ∈ Icc a b, ∀ i x, A.IsRegularPoint i x → A.chart i x = c t →
      f t = star (u t i x) * γ i x * u t i x := fun t ht i x hx hix => by
    have h : ∃ i, ∃ x ∈ (rotationFrames P).dom i, (rotationFrames P).chart i x = c t :=
      ⟨i, x, hx, hix⟩
    obtain ⟨hy, hjy⟩ := h.choose_spec.choose_spec
    simp only [f, dif_pos h]
    generalize h.choose_spec.choose = y at hy hjy
    generalize h.choose = j at hy hjy
    obtain ⟨V, ψ, hψ, hxV, rfl, -⟩ := exists_lift_regular hx hy.1 (hix.trans hjy.symm)
    have hT := (P.isRotation i j _ _ hx hy (hix.trans hjy.symm)).1
    have hg := hγ.2.2.2 i j V ψ hψ x hxV hx.2
    have e : u t j (ψ x) = P.transition i j x (ψ x) * u t i x := hu.1 t ht i j x hx _ hy hix hjy
    rw [e, star_mul, mul_assoc _ (γ j (ψ x)), ← mul_assoc (γ j (ψ x)), hg, mul_assoc _ (γ i x),
      mul_assoc (star (u t i x)), ← mul_assoc (star (P.transition i j x (ψ x))), hT, one_mul,
      mul_assoc]
  have key : f b - ∫ t in a..b, D t = f a - ∫ t in a..a, D t := by
    refine FrameSystem.eq_of_hasDerivAt_zero_on_lifts (F := rotationFrames P) hc hcov
      (f := fun s => f s - ∫ t in a..s, D t) (fun k δ a' b' ha hb hδ hl => ?_) ⟨hab, le_rfl⟩
        ⟨le_rfl, hab⟩
    obtain ⟨h1, h2⟩ := hu.2 a' b' k δ ha hb hδ hl
    have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
    have he : EqOn f (fun r => star (u r k (δ r)) * γ k (δ r) * u r k (δ r)) (Icc a' b') :=
      fun r hr => hf r (hsub hr) k _ (hl r hr).1 (hl r hr).2
    have hg : ContinuousOn (fun r => γ k (δ r)) (Icc a' b') :=
      (hγ.1 k).continuousOn.comp hδ.continuousOn fun r hr => (hl r hr).1.1
    have hi : IntegrableOn D (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact hD.integrableOn_compact isCompact_Icc
    refine ⟨(((h1.star.mul hg).mul h1).congr he).sub
      ((intervalIntegral.continuousOn_primitive_interval hi).mono (by rwa [uIcc_of_le hab])),
      fun r hr => ?_⟩
    have hr' : r ∈ Ioo a b := ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩
    have hev : ∀ᶠ s in 𝓝 r, s ∈ Icc a' b' := Icc_mem_nhds hr.1 hr.2
    have hδr : ContDiffAt ℝ 1 δ r := hδ.contDiffAt hev
    have d1 := (hasDerivAt_star_mul_mul hγ (hδr.differentiableAt (by simp))
      (hl r (Ioo_subset_Icc_self hr)).1.1 hB (h2 r hr)).congr_of_eventuallyEq
        (hev.mono fun s hs => he hs)
    have d2 := intervalIntegral.integral_hasDerivAt_right
      ((hD.mono (Icc_subset_Icc le_rfl hr'.2.le)).intervalIntegrable_of_Icc hr'.1.le)
      ((hD.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr')
      (hD.continuousAt (Icc_mem_nhds hr'.1 hr'.2))
    rw [hDu r (Ioo_subset_Icc_self hr') k δ hδr (hev.mono fun s hs => hl s hs)] at d2
    exact (d1.sub d2).congr_deriv (sub_self _)
  rw [intervalIntegral.integral_same, sub_zero, hf b ⟨hab, le_rfl⟩ j y hy hyb,
    hf a ⟨le_rfl, hab⟩ i x hx hxa] at key
  rw [← key]
  abel

omit [IsManifold I ∞ M] in
/-- The value of a cylinder datum without loops does not depend on the connection. -/
theorem value_eq_of_isEmpty (D : CylinderDatum A U w) [IsEmpty (Fin D.l)]
    (L : SpinLift P (U \ (S ∪ w))) (B B' : FrameOneForm A) (y : EuclideanSpace ℝ (Fin 2)) :
    D.value L B y = D.value L B' y := by
  have h : D.IsValue L B y = D.IsValue L B' y := by
    funext v
    simp only [CylinderDatum.IsValue, IsEmpty.forall_iff]
  classical
  exact congrArg (fun q : ℝ → Prop => if h : ∃! v, q v then h.choose else 0) h

/-- **No value of a cylinder function changes along an infinitesimal gauge transformation.** -/
theorem hasDerivAt_value_covDeriv (D : CylinderDatum A U w) (L : SpinLift P (U \ (S ∪ w)))
    (hB : P.IsConnection B) (hγ : P.IsZeroForm γ) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hbγ : ∀ i, ∀ x ∈ A.domain i, b i x = covDeriv B γ i x) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : ‖y‖ ≤ 1) : HasDerivAt (fun s : ℝ => D.value L (B + s • b) y) 0 0 := by
  rcases isEmpty_or_nonempty (Fin D.l) with hl | ⟨⟨k₀⟩⟩
  · exact (hasDerivAt_const (0 : ℝ) (D.value L B y)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => value_eq_of_isEmpty D L _ _ y)
  obtain ⟨p, x₀, hx₀, hp, hc⟩ := exists_baseFrame D L hy k₀
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hcov : ∀ k, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∃ i, ∃ x ∈ (rotationFrames P).dom i,
      (rotationFrames P).chart i x = D.q k t y := fun k t _ =>
    exists_isRegularPoint A (D.regular_q k t y hy)
  choose us hus hus1 using fun (k : Fin D.l) (s : ℝ) =>
    FrameSystem.exists_transport (F := rotationFrames P)
      (isPotential_formPotential (isConnection_line hB hb s)) (contMDiff_loop D k y) h2π (hcov k)
      hx₀ (hc k)
  have hu : ∀ k, (rotationFrames P).IsTransport (formPotential B) (fun t => D.q k t y) 0
      (2 * Real.pi) (us k 0) := fun k => by simpa using hus k 0
  have hpot : ∀ s : ℝ, (rotationFrames P).IsPotential
      fun i x => formPotential B i x + s • formPotential b i x := fun s => by
    simpa only [← formPotential_add_smul] using
      isPotential_formPotential (isConnection_line hB hb s)
  choose Dr hDrc hDr hdR using fun k => FrameSystem.exists_variation (F := rotationFrames P)
    (u := us k) hpot (contMDiff_loop D k y) (hcov k) h2π
    (fun s => by simpa only [← formPotential_add_smul] using hus k s) hx₀ (hc k) (hus1 k)
  have hcl : ∀ k, A.chart p.1 x₀ = D.q k (2 * Real.pi) y := fun k =>
    (hc k).trans (loop_closed D k y).symm
  have hg : ∀ k, ∃ g : ℍ[ℝ], ((D.marked k = true →
      IsSpinHolonomy L B (fun t => D.q k t y) p x₀ g) ∧ (D.marked k = false → g = 1)) ∧
        (D.marked k = true → LiftsRotation g (us k 0 (2 * Real.pi) p.1 x₀)) := fun k => by
    cases hk : D.marked k
    · exact ⟨1, ⟨fun h => absurd h (by simp), fun _ => rfl⟩, fun h => absurd h (by simp)⟩
    obtain ⟨hpL, hxp⟩ := hp ⟨k, hk⟩
    obtain ⟨v, hv, hv1⟩ := FrameSystem.exists_transport (F := spinFrames L) (i := ⟨p, hpL⟩)
      (isPotential_spinPotential L hB) (contMDiff_loop D k y) h2π (fun t _ => by
        obtain ⟨o, ho, z, hz, hoz⟩ := L.exists_piece _ (marked_mem D hk hy t)
        exact ⟨⟨o, ho⟩, z, hz, hoz⟩) hxp (hc k)
    exact ⟨_, ⟨fun _ => (isSpinHolonomy_iff hpL).2 ⟨v, hv, hv1, rfl⟩, fun h => absurd h (by simp)⟩,
      fun _ => liftsRotation_transport L hB (contMDiff_loop D k y)
        (fun r _ => marked_mem D hk hy r) (hu k) hv (p := ⟨p, hpL⟩) hxp (hc k) (hus1 k 0) hv1
          ⟨h2π, le_rfl⟩ (q := ⟨p, hpL⟩) hxp (hcl k)⟩
  choose g hg hgl using hg
  refine (hasDerivAt_value D L hB hb hy hx₀ hp hc hu (fun k => hus1 k 0) hg).congr_deriv ?_
  set P₀ : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3) := (g, fun k => us k 0 (2 * Real.pi) p.1 x₀)
  have key : ∀ k, ∫ t in (0 : ℝ)..2 * Real.pi, loopPairing (fun t => D.q k t y)
      (carriedWeight (us k 0 t) (loopWeight D k P₀)) b t =
        loopFunctional D k P₀ (∫ t in (0 : ℝ)..2 * Real.pi, Dr k t) := fun k => by
    rw [← (loopFunctional D k P₀).intervalIntegral_comp_comm
      ((hDrc k).intervalIntegrable_of_Icc h2π)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h2π] at ht
    obtain ⟨i, x, hx, hix⟩ := hcov k t ht
    obtain ⟨δ, hδ, hev⟩ := (rotationFrames P).exists_curveLift (contMDiff_loop D k y) hx hix
    rw [loopPairing_eq hb (fun i' j z z' hz hz' hiz hjz => by
        rw [carriedWeight, carriedWeight, (hu k).1 t ht i' j z hz z' hz' hiz hjz, star_mul]
        simp only [mul_assoc]
        rfl) hδ hev, carriedWeight, innerEnd_conj_swap, innerEnd_loopWeight D k P₀ (by
        simp only [star_mul, star_star, star_formPotential hb, neg_mul, mul_neg, mul_assoc]),
      hDr k t ht i δ hδ hev]
  have hint : ∀ k, ∫ t in (0 : ℝ)..2 * Real.pi, Dr k t =
      star (P₀.2 k) * γ p.1 x₀ * P₀.2 k - γ p.1 x₀ := fun k => by
    rw [integral_eq_star_mul_sub hB hγ (contMDiff_loop D k y) h2π (hcov k) (hu k) (hDrc k)
      (fun t ht i δ hδ hev => ?_) hx₀ hx₀ (hc k) (hcl k), hus1, star_one, one_mul, mul_one]
    rw [hDr k t ht i δ hδ hev, formPotential, formPotential,
      hbγ i _ hev.self_of_nhds.1.1]
  simp only [key, hint, map_sub, Finset.sum_sub_distrib]
  rw [sum_loopFunctional_conj D (p := P₀) ?_ hgl (fun k => (hg k).2) (hγ.2.2.1 _ _), sub_self]
  have : IsArtinianRing End3 := IsArtinianRing.of_finite ℝ End3
  refine fun k => mul_eq_one_comm.1 ?_
  rw [(hu k).star_mul_eq (hu k) (isPotential_formPotential hB) (contMDiff_loop D k y) (hcov k)
    ⟨h2π, le_rfl⟩ ⟨le_rfl, h2π⟩ hx₀ hx₀ (hcl k) (hc k), hus1, star_one, one_mul]

/-- **No cylinder function changes along an infinitesimal gauge transformation.** -/
theorem hasDerivAt_eval_covDeriv (D : CylinderDatum A U w) (L : SpinLift P (U \ (S ∪ w)))
    (hB : P.IsConnection B) (hγ : P.IsZeroForm γ) {b : FrameOneForm A} (hb : P.IsOneForm b)
    (hbγ : ∀ i, ∀ x ∈ A.domain i, b i x = covDeriv B γ i x) :
    HasDerivAt (fun s : ℝ => D.eval L (B + s • b)) 0 0 := by
  refine (hasDerivAt_eval hB hb).congr_deriv (integral_eq_zero_of_ae (Eventually.of_forall
    fun y => ?_))
  obtain ⟨r, hr, h0⟩ := D.support_μ
  rcases le_total ‖y‖ 1 with hy | hy
  · simp [(hasDerivAt_value_covDeriv D L hB hγ hb hbγ hy).deriv]
  · simp [h0 y (hr.le.trans hy)]

omit [IsManifold I ∞ M] in
/-- The product of a section with a smooth function that vanishes near the singular set is a
section. -/
theorem isZeroForm_smul_comp_chart (hγ : P.IsZeroForm γ) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h0 : ∀ p ∈ S, f =ᶠ[𝓝 p] 0) : P.IsZeroForm fun i x => f (A.chart i x) • γ i x := by
  refine ⟨fun i x hx => ?_, fun i x hx => ?_, fun i x => ?_, fun i j V ψ hψ r hr hfr => ?_⟩
  · have hfc : ContDiffAt ℝ ∞ (fun x => f (A.chart i x)) x := by
      by_cases hxr : IsFree (A.axes i) x
      · exact contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp x (A.contMDiffAt_chart i x hx hxr))
      · exact contDiffAt_const.congr_of_eventuallyEq
          (((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)).eventually
            (h0 _ ((A.chart_mem_iff i x hx).2 hxr)))
    exact (hfc.smul ((hγ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds hx))).contDiffWithinAt
  · simp only [hγ.2.1 i x hx, smul_zero]
  · rw [star_smul_end3, hγ.2.2.1, smul_neg]
  · beta_reduce
    rw [hψ.2.2.2.2 r hr, smul_mul_assoc, mul_smul_comm, hγ.2.2.2 i j V ψ hψ r hr hfr]

end Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}
  {B : FrameOneForm A}

/-- **No perturbation changes along an infinitesimal gauge transformation.** -/
theorem hasDerivAt_perturbation_covDeriv (π : Perturbation A U w) (L : SpinLift P (U \ (S ∪ w)))
    (hB : P.IsConnection B) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) {b : FrameOneForm A}
    (hb : P.IsOneForm b) (hbγ : ∀ i, ∀ x ∈ A.domain i, b i x = covDeriv B γ i x) :
    HasDerivAt (fun s : ℝ => π.eval L (B + s • b)) 0 0 := by
  induction π with
  | nil => exact hasDerivAt_const _ _
  | cons t π ih =>
    refine ((((hasDerivAt_eval_covDeriv t.2 L hB hγ hb hbγ).const_mul t.1).add ih).congr_deriv
      (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [Perturbation.eval]

/-- A non-negative continuous function on a ball with integral zero vanishes at the centre. -/
theorem eq_zero_of_setIntegral_closedBall {f : Coord 3 → ℝ} {x : Coord 3} {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (Metric.closedBall x r)) (h0 : ∀ y ∈ Metric.closedBall x r, 0 ≤ f y)
    (h : ∫ y in Metric.closedBall x r, f y = 0) : f x = 0 := by
  rw [setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_closedBall).2 (Eventually.of_forall h0))
    (hf.integrableOn_compact (isCompact_closedBall x r))] at h
  exact Measure.eqOn_open_of_ae_eq
    (ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall h) Metric.isOpen_ball
    (hf.mono Metric.ball_subset_closedBall) continuousOn_const (Metric.mem_ball_self hr)

/-- A bump function about a regular point, supported over a small ball of its chart. -/
theorem exists_bump_chart [T2Space M] {i : A.Index} {x : Coord 3} (hx : A.IsRegularPoint i x) :
    ∃ (V : Set (Coord 3)) (r : ℝ) (f : M → ℝ), IsOpen V ∧ 0 < r ∧ Metric.closedBall x r ⊆ V ∧
      (∀ y ∈ V, A.IsRegularPoint i y) ∧ InjOn (A.chart i) V ∧ ContMDiff I 𝓘(ℝ) ∞ f ∧
      (∀ p, 0 ≤ f p) ∧ f (A.chart i x) = 1 ∧
      ∀ p ∉ A.chart i '' Metric.closedBall x r, f p = 0 := by
  obtain ⟨V, τ, hVo, hxV, hVreg, himo, hτ, hτs⟩ := exists_chartInverse A hx
  obtain ⟨r, hr, hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hxV)
  have himc : IsClosed (A.chart i '' Metric.closedBall x r) :=
    ((isCompact_closedBall x r).image_of_continuousOn ((A.continuousOn_chart i).mono
      fun y hy => (hVreg (hrV hy)).1)).isClosed
  let φ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set f : M → ℝ := (A.chart i '' V).indicator fun p => φ (τ p)
  have hfV : ∀ y ∈ V, f (A.chart i y) = φ y := fun y hy =>
    (indicator_of_mem (mem_image_of_mem _ hy) _).trans (by rw [hτ y hy])
  have hf0 : ∀ p ∉ A.chart i '' Metric.closedBall x r, f p = 0 := fun p hp => by
    by_cases hpV : p ∈ A.chart i '' V
    · obtain ⟨y, hy, rfl⟩ := hpV
      rw [hfV y hy]
      exact φ.zero_of_le_dist (not_le.1 fun h => hp (mem_image_of_mem _ h)).le
    · exact indicator_of_notMem hpV _
  refine ⟨V, r, f, hVo, hr, hrV, hVreg, fun y hy z hz e => by rw [← hτ y hy, ← hτ z hz, e],
    fun p => ?_, fun p => indicator_nonneg (fun _ _ => φ.nonneg) p, ?_, hf0⟩
  · by_cases hp : p ∈ A.chart i '' V
    · exact (φ.contDiff.contMDiff.contMDiffAt.comp p
        (hτs.contMDiffAt (himo.mem_nhds hp))).congr_of_eventuallyEq
          (eventually_of_mem (himo.mem_nhds hp) fun q hq => indicator_of_mem hq _)
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_of_mem
        (himc.isOpen_compl.mem_nhds fun h => hp (image_mono hrV h)) hf0)
  · rw [hfV x hxV]
    exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr).le)

/-- **The gradient of a perturbation is orthogonal to the gauge orbits.** -/
theorem covAdjoint_gradient [T2Space M] (g : BifoldMetric A) (hA : A.IsOriented)
    (π : Perturbation A U w) (L : SpinLift P (U \ (S ∪ w))) (hB : P.IsConnection B) {i : A.Index}
    {x : Coord 3} (hx : A.IsRegularPoint i x) :
    covAdjoint g B (π.gradient g L B) i x = 0 := by
  have hν := isOneForm_gradient π g L hB
  have hgrad := (isGradient_gradient π g L hB).2
  set ν := π.gradient g L B
  have hζ := isZeroForm_covAdjoint g hA hB hν
  set ζ : FrameZeroForm A := fun i => (A.domain i).indicator (covAdjoint g B ν i)
  obtain ⟨V, r, f, hVo, hr, hKV, hreg, hinj, hf, hf0, hfx, hfK⟩ := exists_bump_chart hx
  set K := Metric.closedBall x r
  have hKc : IsCompact K := isCompact_closedBall x r
  have hVd : V ⊆ A.domain i := fun y hy => (hreg y hy).1
  have himc : IsClosed (A.chart i '' K) :=
    (hKc.image_of_continuousOn ((A.continuousOn_chart i).mono (hKV.trans hVd))).isClosed
  set γ : FrameZeroForm A := fun j y => f (A.chart j y) • ζ j y
  have hγ : P.IsZeroForm γ := isZeroForm_smul_comp_chart hζ hf fun p hp =>
    eventually_of_mem (himc.isOpen_compl.mem_nhds (by
      rintro ⟨y, hy, rfl⟩
      exact (A.chart_mem_iff i y (hVd (hKV hy))).1 hp (hreg y (hKV hy)).2)) hfK
  have hb := isOneForm_covDeriv hB hγ
  set b : FrameOneForm A := fun j => (A.domain j).indicator (covDeriv B γ j)
  have hb0 : ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0 := by
    intro j y hy hyK
    have h0 : γ j =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [((A.continuousOn_chart j).continuousAt
        ((A.isOpen_domain j).mem_nhds hy)).eventually (himc.isOpen_compl.mem_nhds hyK)] with z hz
      exact (congrArg (· • ζ j z) (hfK _ hz)).trans (zero_smul ℝ _)
    refine (indicator_of_mem hy _).trans (funext fun μ => ?_)
    rw [covDeriv, pderiv, h0.fderiv_eq, h0.self_of_nhds]
    simp
  have h0 : ∫ y in K, Perturbation.innerDensity g i ν b y = 0 :=
    (hgrad i K hKc (fun y hy => hreg y (hKV hy)) (hinj.mono hKV) b hb hb0).unique
      (hasDerivAt_perturbation_covDeriv π L hB hγ hb fun j y hy => indicator_of_mem hy _)
  have hu : ((0, ν) : FramePair A) ∈ pairForms P := ⟨(pairForms P).zero_mem.1, hν⟩
  have hv : ((γ, 0) : FramePair A) ∈ pairForms P := ⟨hγ, (pairForms P).zero_mem.2⟩
  have hgreen := integral_pairDensity_freePart_symm g hA hB hu hv hVo hVd hKc hKV fun y hy =>
    ⟨(congrArg (· • ζ i y) (hfK _ fun ⟨z, hz, hzy⟩ => hy.2
      (hinj (hKV hz) hy.1 hzy ▸ hz))).trans (zero_smul ℝ _), rfl⟩
  set h : Coord 3 → ℝ := fun y =>
    Real.sqrt (g.gram i y).det * (f (A.chart i y) * innerEnd (ζ i y) (ζ i y))
  have e1 : ∀ y ∈ K, pairDensity g i (freePart g B (0, ν)) (γ, 0) y = -h y := fun y hy => by
    have hn : (freePart g B (0, ν)).1 i y = (-1 : ℝ) • ζ i y := by
      rw [neg_one_smul]
      exact (indicator_of_mem (hVd (hKV hy)) _).trans
        (congrArg Neg.neg (indicator_of_mem (hVd (hKV hy)) _)).symm
    rw [pairDensity, innerDensity_eq_zero_right g (b := (γ, (0 : FrameOneForm A)).2) rfl, hn]
    simp only [γ, innerEnd_smul_left, innerEnd_smul_right, h]
    ring
  have e2 : ∀ y ∈ K, pairDensity g i (0, ν) (freePart g B (γ, 0)) y =
      -Perturbation.innerDensity g i ν b y := fun y hy => by
    have hn : (freePart g B (γ, 0)).2 i y = (-1 : ℝ) • b i y := by
      rw [neg_one_smul, freePart_section,
        show b i y = covDeriv B γ i y from indicator_of_mem (hVd (hKV hy)) _]
      exact indicator_of_mem (hVd (hKV hy)) fun y μ => -covDeriv B γ i y μ
    rw [pairDensity, innerDensity_smul_right_of_eq g hn]
    simp [innerEnd]
  rw [setIntegral_congr_fun hKc.measurableSet e1, setIntegral_congr_fun hKc.measurableSet e2,
    integral_neg, integral_neg, h0, neg_zero, neg_eq_zero] at hgreen
  have hh : ContinuousOn h K := ((contDiffOn_sqrt_det g i).continuousOn.mul
    ((hf.continuous.comp_continuousOn (A.continuousOn_chart i)).mul
      (contDiffOn_innerEnd (hζ.1 i) (hζ.1 i)).continuousOn)).mono (hKV.trans hVd)
  have hx0 := eq_zero_of_setIntegral_closedBall hr hh (fun y hy => mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (hf0 _) (innerEnd_self_nonneg _))) hgreen
  simp only [h, hfx, one_mul, mul_eq_zero, (sqrt_det_pos g hx.1).ne', false_or] at hx0
  exact (indicator_of_mem hx.1 _).symm.trans (innerEnd_self_eq_zero hx0)

end FurtherProofs.InstantonKnot

end
