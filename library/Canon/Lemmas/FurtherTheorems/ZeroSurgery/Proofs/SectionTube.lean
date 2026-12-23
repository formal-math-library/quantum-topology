/-
A fibred three-manifold is the surgery on the binding of an open book.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.DefiningFunction
import Canon.Lemmas.CircleFibration.AngularSpeed
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Knot.TubeSqueeze
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold3.SolidTorusOrientation
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.SectionSurgery
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.LoopTube.Embedded
import Canon.Lemmas.FurtherProofs.ContactClass.BindingSurgery.ForwardField
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Topology.CircleDegree

/-!
# A section of a fibration over the circle, with a tube in the fibres

A submersion of a closed oriented three-manifold to the circle with connected fibres has a knot that
crosses every fibre once: a loop of degree one is smoothed and moved along a flow that turns the
fibres.  A tube of this knot is changed so that its discs lie in the fibres.  Surgery along it makes
the fibration the page-framed surgery on the binding of an open book.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_turningFlow`: the flow.
* `FurtherTheorems.ZeroSurgery.exists_crossCurve`: the knot.
* `FurtherTheorems.ZeroSurgery.exists_sectionTube`: the tube.
* `FurtherTheorems.ZeroSurgery.exists_bindingSurgery_of_fibration`: the open book.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Filter Topology FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherTheorems.ZeroSurgery

section Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]

/-- A submersion of a closed manifold to the circle has a flow that turns it at unit speed. -/
theorem exists_turningFlow {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ q) (h1 : ∀ x, ‖q x‖ = 1)
    (h0 : ∀ x, mfderiv I 𝓘(ℝ, ℂ) q x ≠ 0) :
    ∃ Θ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      ∀ t x, q (Θ t x) = Complex.exp (t * Complex.I) * q x := by
  obtain ⟨Y, hY, hpos⟩ := FurtherProofs.ContactClass.exists_forwardField hq h1 h0
  let g : M → Circle := fun x => ⟨q x, mem_sphere_zero_iff_norm.2 (h1 x)⟩
  have hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (g x : ℂ) := hq
  have hd : ∀ (L : ℂ →L[ℝ] ℝ) (x : M) (v : TangentSpace I x),
      mfderiv I 𝓘(ℝ, ℝ) (fun y => L (q y)) x v = L (show ℂ from mfderiv I 𝓘(ℝ, ℂ) q x v) :=
    fun L x v => by
      have h := mfderiv_comp_apply x L.differentiableAt.mdifferentiableAt
        ((hq x).mdifferentiableAt (by simp)) v
      rw [mfderiv_eq_fderiv, L.fderiv] at h
      exact h
  have hpos' : ∀ x, 0 < Circle.angularSpeed I g x (Y x) := fun x => by
    have h := hpos x
    have h4 : Circle.angularSpeed I g x (Y x) =
        (q x).re * (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => Complex.imCLM (q y)) x (Y x)) -
        (q x).im * (show ℝ from mfderiv I 𝓘(ℝ, ℝ) (fun y => Complex.reCLM (q y)) x (Y x)) := rfl
    rw [h4, hd, hd]
    generalize (show ℂ from mfderiv I 𝓘(ℝ, ℂ) q x (Y x)) = w at h ⊢
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h
    exact lt_of_lt_of_eq h (by rw [neg_mul, ← sub_eq_add_neg]; rfl)
  have hw : ContMDiff I I.tangent ∞ fun x =>
      (⟨x, (Circle.angularSpeed I g x (Y x))⁻¹ • Y x⟩ : TangentBundle I M) :=
    ((Circle.contMDiff_angularSpeed hg hY).inv₀ fun x => (hpos' x).ne').smul_section hY
  obtain ⟨Θ, hΘ, hΘ0, hΘi, hΘa, -⟩ := Manifold.exists_contMDiff_flow hw isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  refine ⟨Θ, hΘ, hΘ0, hΘa, fun t x => ?_⟩
  have h := Circle.apply_eq_exp_mul_of_angularSpeed_eq_one (hg.of_le (by simp)) (fun x => by
    exact (Circle.angularSpeed_smul g x _ (show E from Y x)).trans
      (inv_mul_cancel₀ (hpos' x).ne')) (hΘi x) t
  rw [hΘ0] at h
  have h' := congrArg Subtype.val h
  exact h'.trans (congrArg (· * q x) (Circle.coe_exp t))

end Flow

section Curve

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A submersion of a closed three-manifold to the circle with connected fibres has a closed curve
that crosses every fibre once, at unit speed backwards. -/
theorem exists_crossCurve {q : M → ℂ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ q) (h1 : ∀ x, ‖q x‖ = 1)
    (h0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) q x ≠ 0) (hF : ∀ x y, q x = q y → JoinedIn {z | q z = q x} x y) :
    ∃ k : ℝ → M, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ k ∧ (∀ t, k (t + 2 * Real.pi) = k t) ∧
      ∀ t, q (k t) = Complex.exp (-(t : ℂ) * Complex.I) := by
  obtain ⟨Θ, hΘ, hΘ0, -, hΘq⟩ := exists_turningFlow hq h1 h0
  have x₀ := Classical.arbitrary M
  let g : C(M, Circle) :=
    ⟨fun x => ⟨q x, mem_sphere_zero_iff_norm.2 (h1 x)⟩, hq.continuous.subtype_mk _⟩
  have hgΘ : ∀ t x, g (Θ t x) = Circle.exp t * g x := fun t x => Subtype.ext <| by
    rw [Circle.coe_mul, Circle.coe_exp]
    exact hΘq t x
  -- a loop that turns backwards once
  have hq1 : q x₀ = q (Θ (-(2 * Real.pi)) x₀) := by
    rw [hΘq]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
  have hj := (hF _ _ hq1).symm
  let P₁ : Path x₀ (Θ (-(2 * Real.pi)) x₀) :=
    { toFun := fun t => Θ (-(2 * Real.pi) * t) x₀
      continuous_toFun := hΘ.continuous.comp
        (g := fun p : ℝ × M => Θ p.1 p.2)
        (f := fun t : unitInterval => ((-(2 * Real.pi) * t : ℝ), x₀)) (by fun_prop)
      source' := by simp [hΘ0]
      target' := by simp }
  obtain ⟨ℓ, hℓ⟩ := FundamentalGroup.exists_circleMap (P₁.trans hj.somePath)
  obtain ⟨δ, hδ, hδℓ⟩ := FloerAnalysis.LoopSurgery.exists_contMDiff_homotopic (n := 3) ℓ
  have hdeg : Circle.degree (g.comp δ) = -1 := by
    rw [← Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl g).comp hδℓ)]
    obtain ⟨F, hFl⟩ := Circle.exists_lift (g.comp ℓ)
    obtain ⟨a, ha⟩ := Circle.exp_surjective (g x₀)
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := unitInterval)
      (F := fun t => F (2 * Real.pi * t))
      (G := fun t => a - 2 * Real.pi * min (1 : ℝ) (2 * (t : ℝ)))
      (by fun_prop) (by fun_prop) fun t => by
        rw [hFl, ContinuousMap.comp_apply, hℓ, Path.trans_apply]
        split_ifs with ht
        · refine (hgΘ (-(2 * Real.pi) * (2 * t)) x₀).trans ?_
          rw [← ha, ← Circle.exp_add, min_eq_right (by linarith)]
          congr 1
          ring
        · have h2 := hj.somePath_mem ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 ht).le, t.2.2⟩⟩
          have h3 : g (hj.somePath ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.2
            ⟨(not_le.1 ht).le, t.2.2⟩⟩) = g x₀ := Subtype.ext h2
          rw [h3, ← ha, min_eq_left (by linarith), mul_one, Circle.exp_sub, Circle.exp_two_pi,
            div_one]
    have e0 := hm 0
    have e1 := hm 1
    refine Circle.degree_eq_of_lift F.continuous hFl (t := 0) ?_
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, mul_one, zero_add] at e0 e1 ⊢
    norm_num at e0 e1 ⊢
    linarith
  obtain ⟨u, hu, huδ⟩ := Circle.exists_contDiff_lift (c := fun t => g (δ (Circle.exp t)))
    (contMDiff_iff_contDiff.1 (hq.comp (hδ.comp (contMDiff_circleExp.of_le le_top))))
  have hup : ∀ t, u (t + 2 * Real.pi) = u t - 2 * Real.pi := fun t => by
    have h := Circle.lift_add_two_pi (f := g.comp δ) hu.continuous huδ t
    rw [hdeg] at h
    rw [h]
    push_cast
    ring
  refine ⟨fun t => Θ (-t - u t) (δ (Circle.exp t)), ?_, fun t => ?_, fun t => ?_⟩
  · exact hΘ.comp ((contMDiff_iff_contDiff.2 (contDiff_neg.sub hu)).prodMk
      (hδ.comp (contMDiff_circleExp.of_le le_top)))
  · show Θ (-(t + 2 * Real.pi) - u (t + 2 * Real.pi)) (δ (Circle.exp (t + 2 * Real.pi))) = _
    rw [hup, Circle.exp_add, Circle.exp_two_pi, mul_one]
    congr 1
    ring
  · have h2 : q (δ (Circle.exp t)) = Complex.exp (u t * Complex.I) :=
      (congrArg Subtype.val (huδ t)).symm.trans (Circle.coe_exp _)
    rw [hΘq, h2, ← Complex.exp_add]
    congr 1
    push_cast
    ring

end Curve

section Tube

/-- The radial thinning of the plane has the identity as derivative at the centre. -/
theorem hasFDerivAt_radialShrink_zero {s : ℝ} :
    HasFDerivAt (Knot.radialShrink s) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hc : ContinuousAt (fun w : ℂ => (√(1 + s * Complex.normSq w))⁻¹ - 1) 0 := by
    refine ContinuousAt.sub (ContinuousAt.inv₀ ?_ (by simp)) continuousAt_const
    exact (Real.continuous_sqrt.comp (by
      have := Complex.continuous_normSq
      fun_prop)).continuousAt
  have h0 : Tendsto (fun w : ℂ => (√(1 + s * Complex.normSq w))⁻¹ - 1) (𝓝 0) (𝓝 0) := by
    have h := hc.tendsto
    simpa using h
  refine HasFDerivAt.of_isLittleO ?_
  have h1 := ((Asymptotics.isLittleO_one_iff ℝ).2 h0).smul_isBigO
    (Asymptotics.isBigO_refl (fun w : ℂ => w) (𝓝 0))
  refine (h1.congr (fun w => ?_) fun w => ?_)
  · simp [Knot.radialShrink, sub_smul]
  · simp

/-- **Turning the discs of a solid torus into graphs of a function.** -/
theorem exists_levelMap {B : ℝ × ℂ → ℝ} (hB : ContDiff ℝ ∞ B) (h0 : ∀ t, B (t, 0) = t)
    (hp : ∀ t w, B (t + 2 * Real.pi, w) = B (t, w) + 2 * Real.pi) :
    ∃ (S : ℝ) (_ : 0 ≤ S) (Ψ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ)),
      (∀ p, (Ψ p).2 = p.2) ∧ (∀ t, Ψ (t, 0) = (t, 0)) ∧
      (∀ t w, Ψ (t + 2 * Real.pi, w) = ((Ψ (t, w)).1 + 2 * Real.pi, w)) ∧
      ∀ p, B ((Ψ p).1, Knot.radialShrink S p.2) = p.1 := by
  have hpi := Real.two_pi_pos
  let D : ℝ × ℂ → ℝ := fun p => fderiv ℝ B p (1, 0)
  have hDc : Continuous D := (hB.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDt : ∀ t w, HasDerivAt (fun t => B (t, w)) (D (t, w)) t := fun t w =>
    ((hB.differentiable (by simp) (t, w)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t w))
  have hDp : ∀ w, Function.Periodic (fun t => D (t, w)) (2 * Real.pi) := fun w t => by
    have h2 := (hDt (t + 2 * Real.pi) w).comp_add_const t (2 * Real.pi)
    have h3 := (hDt t w).add_const (2 * Real.pi)
    exact h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => hp s w))
  have hD0 : ∀ t, D (t, 0) = 1 := fun t =>
    (hDt t 0).unique ((hasDerivAt_id t).congr_of_eventuallyEq (Eventually.of_forall h0))
  obtain ⟨ε, hε, hεD⟩ := (isCompact_Icc.prod isCompact_singleton :
    IsCompact (Icc 0 (2 * Real.pi) ×ˢ {(0 : ℂ)})).exists_thickening_subset_open
    (isOpen_lt continuous_const hDc) (by
      rintro ⟨t, w⟩ ⟨-, rfl⟩
      show 0 < D (t, 0)
      rw [hD0]
      exact one_pos)
  have hpos : ∀ t w, ‖w‖ < ε → 0 < D (t, w) := fun t w hw => by
    obtain ⟨s, hs, he⟩ := (hDp w).exists_mem_Ico₀ hpi t
    rw [show D (t, w) = D (s, w) from he]
    exact hεD (Metric.mem_thickening_iff.2 ⟨(s, 0), ⟨Ico_subset_Icc_self hs, rfl⟩, by
      rw [Prod.dist_eq, dist_self, dist_zero_right]
      simpa using hw⟩)
  have hS : 0 ≤ (ε ^ 2)⁻¹ := by positivity
  have hshr : ∀ w, ‖Knot.radialShrink (ε ^ 2)⁻¹ w‖ < ε := fun w => by
    have h := Knot.mul_normSq_radialShrink_lt hS w
    rw [inv_mul_lt_iff₀ (by positivity), mul_one, Complex.normSq_eq_norm_sq] at h
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  let C : ℝ × ℂ → ℝ := fun p => B (p.1, Knot.radialShrink (ε ^ 2)⁻¹ p.2)
  have hC : ContDiff ℝ ∞ C := hB.comp (contDiff_fst.prodMk (Knot.contDiff_radialShrink
    (g := fun _ : ℝ × ℂ => (ε ^ 2)⁻¹) contDiff_const contDiff_snd fun _ => hS))
  have hCt : ∀ t w, HasDerivAt (fun t => C (t, w)) (D (t, Knot.radialShrink (ε ^ 2)⁻¹ w)) t :=
    fun t w => hDt t (Knot.radialShrink (ε ^ 2)⁻¹ w)
  have hCp : ∀ w t, C (t + 2 * Real.pi, w) = C (t, w) + 2 * Real.pi := fun w t => hp _ _
  let Φ : ℝ × ℂ → ℝ × ℂ := fun p => (C p, p.2)
  have hΦ : ContDiff ℝ ∞ Φ := hC.prodMk contDiff_snd
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ Φ := fun p => by
    have hd : HasFDerivAt Φ ((fderiv ℝ C p).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
      (hC.differentiable (by simp) p).hasFDerivAt.prodMk hasFDerivAt_snd
    refine Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
      (Eventually.of_forall fun y => hΦ.contDiffAt) hd ?_
    have h1 : fderiv ℝ C p (1, 0) = D (p.1, Knot.radialShrink (ε ^ 2)⁻¹ p.2) := by
      have h : HasDerivAt (fun t => C (t, p.2)) (fderiv ℝ C p (1, 0)) p.1 :=
        HasFDerivAt.comp_hasDerivAt (l := C) (f := fun t => (t, p.2)) p.1
          (hC.differentiable (by simp) p).hasFDerivAt
          ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
      exact h.unique (hCt p.1 p.2)
    have h2 := (hpos p.1 _ (hshr p.2)).ne'
    rw [← h1] at h2
    have h3 : ∀ (a : ℝ) (b : ℂ), fderiv ℝ C p (a, b) =
        a * fderiv ℝ C p (1, 0) + fderiv ℝ C p (0, b) := fun a b => by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      simp
    refine ⟨fun v w h => ?_, fun w => ⟨((w.1 - fderiv ℝ C p (0, w.2)) / fderiv ℝ C p (1, 0), w.2),
      Prod.ext ?_ rfl⟩⟩
    · have h4 : v.2 = w.2 := (Prod.mk.inj h).2
      have h5 : fderiv ℝ C p (v.1, v.2) = fderiv ℝ C p (w.1, w.2) := (Prod.mk.inj h).1
      rw [h3, h3 w.1, h4] at h5
      exact Prod.ext (mul_right_cancel₀ h2 (add_right_cancel h5)) h4
    · show fderiv ℝ C p (_, w.2) = w.1
      rw [h3, div_mul_cancel₀ _ h2]
      ring
  have hmono : ∀ w, StrictMono fun t => C (t, w) := fun w =>
    strictMono_of_deriv_pos fun t => by
      rw [(hCt t w).deriv]
      exact hpos _ _ (hshr w)
  have hbij : Function.Bijective Φ := by
    refine ⟨fun p p' h => ?_, fun p => ?_⟩
    · have h2 : p.2 = p'.2 := (Prod.mk.inj h).2
      have h1 : C (p.1, p.2) = C (p'.1, p'.2) := (Prod.mk.inj h).1
      rw [h2] at h1
      exact Prod.ext ((hmono _).injective h1) h2
    · obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hpi p.1 (C (0, p.2))
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc hpi.le
        ((hC.continuous.comp (Continuous.prodMk_left p.2)).continuousOn)
        (show p.1 + n • (2 * Real.pi) ∈ Icc (C (0, p.2)) (C (2 * Real.pi, p.2)) by
          have h := hCp p.2 0
          rw [zero_add] at h
          rw [h]
          exact Ico_subset_Icc_self hn)
      refine ⟨(t + (-n : ℤ) * (2 * Real.pi), p.2), Prod.ext ?_ rfl⟩
      have h := Knot.Link.add_int_mul_two_pi_of_add_two_pi (φ := fun t => C (t, p.2)) (hCp p.2) t
        (-n)
      refine h.trans ?_
      have h' : C (t, p.2) = p.1 + n • (2 * Real.pi) := ht
      rw [h', zsmul_eq_mul]
      push_cast
      ring
  let E := hloc.diffeomorphOfBijective hbij
  have hE : ∀ p, E p = Φ p := fun _ => rfl
  have hE2 : ∀ p, (E.symm p).2 = p.2 := fun p => by
    conv_rhs => rw [← E.apply_symm_apply p]
    rfl
  have hE1 : ∀ p, C (E.symm p) = p.1 := fun p => by
    conv_rhs => rw [← E.apply_symm_apply p]
    rfl
  refine ⟨_, hS, E.symm, hE2, fun t => ?_, fun t w => ?_, fun p => ?_⟩
  · refine E.symm_apply_eq.2 (Prod.ext ?_ rfl)
    show t = B (t, Knot.radialShrink _ 0)
    rw [Knot.radialShrink_zero, h0]
  · refine E.symm_apply_eq.2 (Prod.ext ?_ rfl)
    have h := hCp w (E.symm (t, w)).1
    have h2 := hE1 (t, w)
    rw [show E.symm (t, w) = ((E.symm (t, w)).1, w) from Prod.ext rfl (hE2 (t, w))] at h2
    exact (h.trans (congrArg (· + 2 * Real.pi) h2)).symm
  · have h := hE1 p
    show B _ = p.1
    rw [← h, ← hE2 p]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **A section with a tube.**  A submersion of a closed oriented three-manifold to the circle with
connected fibres has a knot across the fibres, with a tube whose discs lie in the fibres. -/
theorem exists_sectionTube (o : Manifold.Orientation (𝓡 3) M) {q : M → ℂ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ q) (h1 : ∀ x, ‖q x‖ = 1)
    (h0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) q x ≠ 0)
    (hF : ∀ x y, q x = q y → JoinedIn {z | q z = q x} x y) :
    ∃ (L : Knot.Link (𝓡 3) M 1) (T : Knot.Tube L), T.PreservesOrientation o ∧
      ∀ t w, q (T 0 (t, w)) = Complex.exp (-(t : ℂ) * Complex.I) := by
  obtain ⟨k, hk, hkp, hkq⟩ := exists_crossCurve hq h1 h0 hF
  let L : Knot.Link (𝓡 3) M 1 :=
    { toFun := fun _ => k
      contMDiff' := fun _ => hk
      periodic' := fun _ => hkp
      mfderiv_ne_zero' := fun _ t h => by
        have h2 := mfderiv_comp_apply t ((hq _).mdifferentiableAt (by simp))
          ((hk t).mdifferentiableAt (by simp)) (1 : ℝ)
        have he : q ∘ k = fun s : ℝ => Complex.exp (-(s : ℂ) * Complex.I) := funext hkq
        have hd : HasDerivAt (fun s : ℝ => Complex.exp (-(s : ℂ) * Complex.I))
            (Complex.exp (-(t : ℂ) * Complex.I) * (-1 * Complex.I)) t :=
          ((Complex.ofRealCLM.hasDerivAt.neg).mul_const Complex.I).cexp
        rw [he, mfderiv_eq_fderiv, h] at h2
        exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
          (hd.deriv.symm.trans (h2.trans (map_zero _)))
      injective' := fun i j s t h => ⟨Subsingleton.elim i j, by
        have h2 := congrArg q h
        rw [hkq, hkq, Complex.exp_eq_exp_iff_exists_int] at h2
        obtain ⟨n, hn⟩ := h2
        refine ⟨-n, Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)⟩
        push_cast
        linear_combination -hn⟩ }
  obtain ⟨T₀, hT₀⟩ := L.exists_tube_of_compactSpace o
  let g : M → Circle := fun x => ⟨q x, mem_sphere_zero_iff_norm.2 (h1 x)⟩
  obtain ⟨φ, hφ, hφq⟩ := Circle.exists_contDiff_lift (c := fun p : ℝ × ℂ => g (T₀ 0 p))
    (contMDiff_iff_contDiff.1 (hq.comp (T₀.contMDiff_self 0)))
  have hφc := hφ.continuous
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (F := fun t : ℝ => φ (t, 0)) (G := fun t => -t)
    (by fun_prop) (by fun_prop) fun t => by
      refine (hφq _).trans (Subtype.ext ?_)
      rw [Circle.coe_exp]
      show q (T₀ 0 (t, 0)) = _
      rw [T₀.core]
      refine (hkq t).trans ?_
      push_cast
      rfl
  obtain ⟨n, hn⟩ := Circle.exists_int_of_exp_eq (A := ℝ × ℂ)
    (F := fun p => φ (p.1 + 2 * Real.pi, p.2)) (G := φ) (by fun_prop) hφc fun p => by
      rw [hφq, hφq, T₀.periodic]
  have hn1 : (n : ℝ) * (2 * Real.pi) = -(2 * Real.pi) := by
    have e1 := hn (0, 0)
    have e2 := hm (0 + 2 * Real.pi)
    have e3 := hm 0
    simp only at e1 e2 e3
    linarith
  have hB : ContDiff ℝ ∞ fun p => -φ p + m * (2 * Real.pi) := hφ.neg.add contDiff_const
  have hBp : ∀ t w, -φ (t + 2 * Real.pi, w) + m * (2 * Real.pi) =
      -φ (t, w) + m * (2 * Real.pi) + 2 * Real.pi := fun t w => by
    have e1 := hn (t, w)
    linarith
  obtain ⟨S, hS, Ψ, hΨ2, hΨ0, hΨp, hΨB⟩ := exists_levelMap hB (fun t => by
    have e := hm t
    linarith) hBp
  let T₁ := T₀.squeeze (fun _ => S) fun _ => hS
  have hΨ : ∀ p, Ψ p = ((Ψ p).1, p.2) := fun p => Prod.ext rfl (hΨ2 p)
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => T₁ 0 (Ψ p) :=
    (T₁.contMDiff_self 0).comp Ψ.contMDiff
  have hi : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => T₁ 0 (Ψ p)) p) :=
    fun p => by
      show Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T₁ 0 ∘ Ψ) p)
      rw [mfderiv_comp p ((T₁.contMDiff_self 0 _).mdifferentiableAt (by simp))
        (Ψ.contMDiff.mdifferentiableAt (by simp))]
      exact (T₁.mfderiv_self_injective 0 _).comp
        (Ψ.mfderivToContinuousLinearEquiv (by simp) p).injective
  have hBk : ∀ (t : ℝ) (w : ℂ) (c : ℤ), -φ (t + c * (2 * Real.pi), w) + m * (2 * Real.pi) =
      -φ (t, w) + m * (2 * Real.pi) + c * (2 * Real.pi) := fun t w c =>
    Knot.Link.add_int_mul_two_pi_of_add_two_pi
      (φ := fun t => -φ (t, w) + m * (2 * Real.pi)) (fun t => hBp t w) t c
  let T : Knot.Tube L :=
    { toFun := fun _ p => T₁ 0 (Ψ p)
      contMDiff' := fun _ => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hs
      periodic' := fun _ t w => by
        rw [hΨp, T₁.periodic]
        exact congrArg (T₁ 0) (hΨ (t, w)).symm
      mfderiv_injective' := fun _ p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hi p
      injective' := fun i j s t w w' h => ⟨Subsingleton.elim i j, by
        rw [hΨ, hΨ (t, w')] at h
        obtain ⟨-, hw, c, hc⟩ := T₁.injective h
        obtain rfl : w = w' := hw
        refine ⟨rfl, c, ?_⟩
        have e1 := hΨB (s, w)
        have e2 := hΨB (t, w)
        rw [sub_eq_iff_eq_add'.1 hc, hBk] at e1
        simp only at e1 e2
        linarith⟩
      core' := fun i t => by
        rw [hΨ0, Subsingleton.elim i 0]
        exact T₁.core 0 t }
  refine ⟨L, T, ?_, fun t w => ?_⟩
  · let F : ℝ × ℂ → ℝ × ℂ := fun p => ((Ψ p).1, Knot.radialShrink S p.2)
    have hΨd : DifferentiableAt ℝ (fun p => (Ψ p).1) ((0 : ℝ), (0 : ℂ)) :=
      ((contMDiff_iff_contDiff.1 Ψ.contMDiff).fst.differentiable (by simp)) _
    have hF' : HasFDerivAt F ((fderiv ℝ (fun p => (Ψ p).1) ((0 : ℝ), (0 : ℂ))).prod
        ((ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) (0, 0) :=
      hΨd.hasFDerivAt.prodMk (HasFDerivAt.comp (g := Knot.radialShrink S) ((0 : ℝ), (0 : ℂ))
        hasFDerivAt_radialShrink_zero hasFDerivAt_snd)
    have hd1 : fderiv ℝ (fun p => (Ψ p).1) ((0 : ℝ), (0 : ℂ)) (1, 0) = 1 := by
      have h : HasDerivAt (fun t => (Ψ (t, (0 : ℂ))).1)
          (fderiv ℝ (fun p => (Ψ p).1) ((0 : ℝ), (0 : ℂ)) (1, 0)) 0 :=
        HasFDerivAt.comp_hasDerivAt (l := fun p => (Ψ p).1) (f := fun t : ℝ => (t, (0 : ℂ))) 0
          hΨd.hasFDerivAt ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))
      exact h.unique ((hasDerivAt_id _).congr_of_eventuallyEq
        (Eventually.of_forall fun t => congrArg Prod.fst (hΨ0 t)))
    refine fun i => T.preserves_of_preservesAt i (x₀ := ((0 : ℝ), (0 : ℂ))) ?_
    have hTF : T i = T₀ 0 ∘ F := funext fun p => by
      show T₀ 0 ((Ψ p).1, Knot.radialShrink S (Ψ p).2) = _
      rw [hΨ2]
      rfl
    rw [hTF]
    refine (hT₀ 0 (F (0, 0))).comp ?_ ((T₀.contMDiff_self 0 _).mdifferentiableAt (by simp))
      hF'.differentiableAt.mdifferentiableAt
    refine (Manifold.exists_linearEquiv_mfderiv_map_eq_iff _ _ _ _).2 (Or.inl ⟨?_, rfl⟩)
    rw [hF'.fderiv, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
    simp [Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, hd1]
  · have h2 : q (T₀ 0 ((Ψ (t, w)).1, Knot.radialShrink S (Ψ (t, w)).2)) =
        Complex.exp (φ ((Ψ (t, w)).1, Knot.radialShrink S (Ψ (t, w)).2) * Complex.I) :=
      (congrArg Subtype.val (hφq _)).symm.trans (Circle.coe_exp _)
    refine h2.trans ?_
    have e := hΨB (t, w)
    rw [hΨ2]
    simp only at e
    rw [show φ ((Ψ (t, w)).1, Knot.radialShrink S w) = -t + m * (2 * Real.pi) by linarith,
      Complex.exp_eq_exp_iff_exists_int]
    exact ⟨m, by push_cast; ring⟩

omit [Nonempty M] in
/-- **A fibred manifold is the surgery on the binding of an open book.** -/
theorem exists_bindingSurgery_of_fibration [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M)
    {q : C(M, Circle)} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (q x : ℂ))
    (h0 : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => (q x : ℂ)) x ≠ 0) {g : ℕ}
    (hF : ∀ z, Surface.IsOfType ↥(q ⁻¹' {z}) g 0 0) :
    ∃ (w : M) (X : BasedThreeManifold) (K : Knot.Link (𝓡 3) X.carrier 1) (ρ : X.carrier → ℂ)
      (S : BindingSurgery X K ρ), Manifold3.IsSupportingOpenBook.IsOpenBook X.orientation K ρ ∧
        (⟨S.result, S.fibration⟩ : Σ Y : BasedThreeManifold, Y.carrier → ℂ) =
          ⟨{ carrier := M, orientation := o, basepoint := w }, fun x => (q x : ℂ)⟩ := by
  have h1 : ∀ x, ‖(q x : ℂ)‖ = 1 := fun x => Circle.norm_coe _
  obtain ⟨L, T, hT, hqT⟩ := exists_sectionTube o hq h1 h0 fun x y hxy => by
    have := (hF (q x)).pathConnectedSpace
    have h := (isPathConnected_iff_pathConnectedSpace.2 this).joinedIn x rfl y
      (Subtype.ext hxy.symm)
    exact h.mono fun z hz => congrArg Subtype.val hz
  let N : BasedThreeManifold := { carrier := M, orientation := o, basepoint := T 0 (0, 2) }
  have hb : N.basepoint ∉ Knot.Tube.closedTube (M := N.carrier) T :=
    notMem_closedTube_of_one_lt (X := N) (T := T) (p := (0, 2)) (by norm_num)
  exact ⟨T 0 (0, 2), exists_bindingSurgery (N := N) hT hb hq h1 h0 hqT⟩

end Tube

end FurtherTheorems.ZeroSurgery
