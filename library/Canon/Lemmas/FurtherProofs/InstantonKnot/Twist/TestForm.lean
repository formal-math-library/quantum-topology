/-
Test forms for critical connections whose parallel sections in a solid torus do not commute.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.NewtonStep
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.DualForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Pairing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Parallel

/-!
# A test form for an untwisted critical connection

Let the perturbation of a regular Chern-Simons function vanish near a knot.  If the parallel
sections of a critical connection near the knot do not commute, then there is a one-form `u` such
that the gradient at nearby connections with this property is orthogonal to `u` up to the second
order.  It is a solution of the linearised equation whose right hand side is dual to a disc, so it
is not exact on a shell about the knot.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.IsRegular.exists_testForm`: the form.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The product of a section and a real form. -/
private def times {N : Type*} (γ : N → ℍ[ℝ]) (j : N → PiLp 2 fun _ : Fin 3 => ℝ) (y : N) :
    PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  mapForm 3 ((LinearMap.lsmul ℝ ℍ[ℝ]).flip (γ y)) (j y)

private theorem times_apply {N : Type*} (γ : N → ℍ[ℝ]) (j : N → PiLp 2 fun _ : Fin 3 => ℝ) (y : N)
    (i : Fin 3) : times γ j y i = j y i • γ y := rfl

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {τ : Circle × ℂ → N} {r r' : ℝ}

variable [IsManifold (𝓡 3) ∞ N] {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T}
  {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {γ : N → ℍ[ℝ]} {j : N → PiLp 2 fun _ : Fin 3 => ℝ}

private theorem isConnection_times (hγ : F.IsSmooth γ) (hγ0 : ∀ y, (γ y).re = 0)
    (hj : (MetricBundle.trivial T ℝ).forms.IsSmooth j) : F.IsConnection (times γ j) :=
  ⟨F.isParallelPairing_smul.flip.forms.isSmooth hγ hj, fun y i => by
    rw [times_apply, Quaternion.re_smul, hγ0, smul_zero]⟩

private theorem covDivergence_times (hX : F.IsConnection X) (hγ : F.IsSmooth γ)
    (hj : (MetricBundle.trivial T ℝ).forms.IsSmooth j) (x : N) :
    F.covDivergence X (times γ j) x = ∑ i, j x i • F.covForm X γ x i +
      (MetricBundle.trivial T ℝ).divergence j x • γ x := by
  refine (QuaternionBundle.divergence_recentre hX.1 _ x).symm.trans ?_
  refine ((F.recentre hX.1).isParallelPairing_smul.flip.divergence
    (hγ.isDiffAt x) (hj.isDiffAt x)).trans ?_
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [QuaternionBundle.deriv_recentre]
  rfl

private theorem covExtDeriv_times (hX : F.IsConnection X) (hγ : F.IsSmooth γ)
    (hj : (MetricBundle.trivial T ℝ).forms.IsSmooth j) (i l : Fin 3) (x : N) :
    F.covExtDeriv X (times γ j) i l x = j x l • F.covForm X γ x i - j x i • F.covForm X γ x l +
      (MetricBundle.trivial T ℝ).extDeriv j i l x • γ x := by
  refine (QuaternionBundle.extDeriv_recentre hX.1 _ i l x).symm.trans ?_
  refine ((F.recentre hX.1).isParallelPairing_smul.flip.extDeriv
    (hγ.isDiffAt x) (hj.isDiffAt x)).trans ?_
  rw [QuaternionBundle.deriv_recentre, QuaternionBundle.deriv_recentre]
  rfl

variable [T2Space N] [CompactSpace N]

/-- A parallel section of imaginary units over a solid torus, cut off. -/
private theorem exists_unit (hτ : IsTube τ) (hr : 0 < r) (hr' : r < r') (hX : F.IsConnection X)
    (hX' : ¬ F.HasTwist (τ '' {p | ‖p.2‖ < r'}) X) : ∃ γ : N → ℍ[ℝ], F.IsSmooth γ ∧
      (∀ y, (γ y).re = 0) ∧ ∀ p, ‖p.2‖ ≤ r → F.covForm X γ (τ p) = 0 ∧ ‖γ (τ p)‖ = 1 := by
  have hO := hτ.isOpen_image r'
  have hOc := hτ.isPreconnected_image (hr.trans hr')
  have h0 : τ (1, 0) ∈ τ '' {p | ‖p.2‖ < r'} :=
    ⟨_, by simpa using hr.trans hr', rfl⟩
  obtain ⟨f, hf, hf0⟩ := QuaternionBundle.exists_parallel_of_not_hasTwist hO hOc hX hX' h0
    ⟨0, 1, 0, 0⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl (hτ.isCompact_image r).isClosed (disjoint_left.2 fun y hy hy' =>
      hy (image_mono (fun p hp => lt_of_le_of_lt hp hr') hy'))
  set G := F.recentre hX.1
  have hg (x : N) (hx : x ∈ τ '' {p | ‖p.2‖ < r'}) : G.IsSmoothAt (fun y => (f y).im) x ∧
      ∀ i, G.deriv i (fun y => (f y).im) x = 0 := by
    refine ⟨G.isParallel_im.isSmoothAt (hf x hx).1, fun i => ?_⟩
    refine (G.isParallel_im.deriv (hf x hx).1.isDiffAt i).trans ?_
    have h1 : G.deriv i f x = 0 := by
      rw [QuaternionBundle.deriv_recentre]
      exact congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (hf x hx).2
    rw [h1, map_zero]
  refine ⟨fun y => χ y • (f y).im, MetricBundle.isSmooth_iff.2 fun x => ?_, fun y => by simp,
    fun p hp => ?_⟩
  · by_cases hx : x ∈ τ '' {p | ‖p.2‖ < r'}
    · exact (hg x hx).1.smul (χ.contMDiff x)
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      rw [hy, zero_smul]
      rfl
  · have hp' : τ p ∈ τ '' {p | ‖p.2‖ < r'} := ⟨p, lt_of_le_of_lt hp hr', rfl⟩
    have h1 : (fun y => χ y • (f y).im) =ᶠ[𝓝 (τ p)] fun y => (f y).im := by
      filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem τ hp))] with y hy
      rw [hy, one_smul]
    constructor
    · rw [← QuaternionBundle.gradient_recentre hX.1]
      exact PiLp.ext fun i =>
        (MetricBundle.deriv_congr_of_eventuallyEq h1 i).trans ((hg _ hp').2 i)
    · rw [h1.self_of_nhds, MetricBundle.norm_eq_of_deriv_eq_zero (F := G.toMetricBundle) hO hOc
        (fun x hx => (hg x hx).1.isDiffAt) (fun x hx => (hg x hx).2) hp' h0, hf0,
        ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
        Quaternion.inner_self, Quaternion.normSq_def']
      show (0 : ℝ) ^ 2 + 1 ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 ^ 2
      norm_num

variable [MeasurableSpace N] [BorelSpace N]

namespace SliceTerm

variable {S : SliceTerm F} {a J u : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

omit [T2Space N] [CompactSpace N] in
/-- The derivative of a perturbation which vanishes near a core. -/
private theorem deriv_eq_zero
    (hSτ : ∀ A, F.IsConnection A → ∀ p, ‖p.2‖ < r → S.toFun A (τ p) = 0) (hX : F.IsConnection X)
    (ha : F.IsConnection a) {p : Circle × ℂ} (hp : ‖p.2‖ < r) : S.deriv X a (τ p) = 0 := by
  have h1 := S.hasDerivAt 0 (τ p) (hX.line ha)
  have h2 : (fun y => _root_.deriv (fun s : ℝ => (X + s • a) y) 0) = a := funext fun y => by
    have h2 : HasDerivAt (fun s : ℝ => (X + s • a) y) (a y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a y)).const_add (X y)
    exact h2.deriv
  rw [h2, zero_smul, add_zero] at h1
  refine h1.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq (.of_forall fun s => ?_))
  exact hSτ _ ((hX.line ha).isConnection s) p hp

/-- Forms without covariant divergence are in the range of the Hessian on one-forms. -/
private theorem exists_hessian_eq (hS : S.IsRegular) (hX : S.IsCritical X) (hJ : F.IsConnection J)
    (hJ' : ∀ x, F.covDivergence X J x = 0) :
    ∃ u, ∃ hu : F.IsConnection u, S.hessian hX.1 (formPair hu) = formPair hJ := by
  obtain ⟨w, hw⟩ := ((solvableOperator_hessian (S := S) hX.1).exists_gap (hS X hX)).1 (formPair hJ)
  have hu := isConnection_snd w
  set L := fun y => (S.hessian hX.1 (formPair hu) y).1.snd
  have hL : F.IsConnection L := isConnection_snd _
  set e := formPair hJ - S.hessian hX.1 (formPair hu)
  have he : e = S.hessian hX.1 (w - formPair hu) := by rw [map_sub, hw]
  have h1 (x : N) : (S.hessian hX.1 e x).1.fst = 0 := by
    refine (add_zero _).trans ((QuaternionBundle.hessian_fst hX.1.1 e x).trans ?_)
    refine (QuaternionBundle.covDivergence_sub (hJ.1.isDiffAt x) (hL.1.isDiffAt x)).trans ?_
    rw [hJ', zero_sub, neg_eq_zero]
    refine (S.divergence_hessian_formPair hX.1 hu x).trans ?_
    rw [(S.isCritical_iff.1 hX).2]
    simp [Ring.lie_def]
  refine ⟨_, hu, (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 ?_))).symm⟩
  rw [← real_inner_self_eq_norm_sq]
  refine (congrArg (⟪·, e⟫) he).trans ((isSymmetric_hessian hX.1 _ _).trans ?_)
  rw [SmoothSection.inner_def]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  refine (WithLp.prod_inner_apply _ _).trans ((congrArg₂ (· + ·) ((congrArg (⟪_, ·⟫) (h1 x)).trans
    (inner_zero_right _)) ((congrArg (⟪·, _⟫) ?_).trans (inner_zero_left _))).trans (add_zero _))
  exact sub_self (w x).1.snd

private theorem inner_formPair (v : SmoothSection F.imaginaryPairs) (hu : F.IsConnection u) :
    ⟪v, formPair hu⟫ = ∫ y, ⟪(v y).1.snd, u y⟫ ∂T.volume := by
  rw [SmoothSection.inner_def]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact (WithLp.prod_inner_apply _ _).trans ((congrArg (· + _) (inner_zero_right _)).trans
    (zero_add _))

/-- The gradient near a critical connection, in the direction of a solution of the linearised
equation. -/
private theorem exists_abs_integral_gradient_le (hX : S.IsCritical X) (hu : F.IsConnection u)
    (hJ : F.IsConnection J) (h : S.hessian hX.1 (formPair hu) = formPair hJ) :
    ∃ C, ∀ A m, F.IsConnection A → (∀ y, ‖A y - X y‖ ≤ m) →
      |∫ y, ⟪S.gradient A y, u y⟫ ∂T.volume| ≤
        C * m ^ 2 + |∫ y, ⟪A y - X y, J y⟫ ∂T.volume| := by
  obtain ⟨C, hC, hq⟩ := S.exists_norm_gradient_add_le
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hu.1.continuous_norm.continuousOn (s := univ))
  refine ⟨C * K * T.volume.real univ, fun A m hA hm => ?_⟩
  have ha : F.IsConnection (A - X) := hA.sub hX.1
  set L := fun y => (S.hessian hX.1 (formPair ha) y).1.snd
  have hL : F.IsConnection L := isConnection_snd _
  have h1 : ∫ y, ⟪L y, u y⟫ ∂T.volume = ∫ y, ⟪A y - X y, J y⟫ ∂T.volume := by
    rw [← inner_formPair _ hu, isSymmetric_hessian hX.1, h, inner_formPair _ hJ]
    rfl
  have h2 (y : N) : ‖⟪S.gradient A y - L y, u y⟫‖ ≤ C * m ^ 2 * K := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
    · have h3 := hq X _ hX.1 ha m hm y
      rwa [add_sub_cancel, (S.isCritical_iff.1 hX).2, sub_zero] at h3
    · simpa using hK y (mem_univ y)
  have hi {v : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hv : F.IsConnection v) :
      Integrable (fun y => ⟪v y, u y⟫) T.volume :=
    (hv.1.contMDiff_inner hu.1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h3 : ∫ y, ⟪S.gradient A y, u y⟫ ∂T.volume =
      ∫ y, ⟪S.gradient A y - L y, u y⟫ ∂T.volume + ∫ y, ⟪L y, u y⟫ ∂T.volume := by
    refine Eq.trans ?_ (integral_add (hi ((S.isConnection_gradient hA).sub hL)) (hi hL))
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [← inner_add_left, sub_add_cancel]
  rw [h3, h1]
  refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  refine (norm_integral_le_of_norm_le_const (ae_of_all _ h2)).trans_eq ?_
  ring

/-- The linearised gradient in a direction which is exact where the curl of `a` lives. -/
private theorem integral_inner_eq_zero (hX : S.IsCritical X)
    (hSτ : ∀ A, F.IsConnection A → ∀ p, ‖p.2‖ < r → S.toFun A (τ p) = 0) (hu : F.IsConnection u)
    (ha : F.IsConnection a) (ha0 : ∀ y ∉ τ '' {p | ‖p.2‖ < r}, a y = 0) {ζ : N → ℍ[ℝ]}
    (hζ : F.IsSmooth ζ) (h : ∀ y, F.covForm X ζ y = u y ∨
      ∀ i, F.covExtDeriv X a (i + 1) (i + 2) y = 0) :
    ∫ y, ⟪(S.hessian hX.1 (formPair hu) y).1.snd, a y⟫ ∂T.volume = 0 := by
  have h1 : S.hessianTerm hX.1 (formPair ha) = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq,
      isSymmetric_hessianTerm hX.1, real_inner_comm, inner_formPair _ ha]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ τ '' {p | ‖p.2‖ < r}
    · obtain ⟨p, hp, rfl⟩ := hy
      refine (congrArg (⟪·, a (τ p)⟫) ?_).trans (inner_zero_left _)
      exact deriv_eq_zero hSτ hX.1 (isConnection_snd _) hp
    · exact (congrArg (⟪_, ·⟫) (ha0 y hy)).trans (inner_zero_right _)
  set b := fun y => (S.hessian hX.1 (formPair ha) y).1.snd
  have hb : F.IsConnection b := isConnection_snd _
  have h2 (y : N) (i : Fin 3) : b y i = F.covExtDeriv X a (i + 1) (i + 2) y := by
    refine (S.hessian_formPair_snd hX.1 ha y i).trans (add_eq_left.2 ?_)
    exact congrArg (fun w : SmoothSection F.imaginaryPairs => (w y).1.snd i) h1
  have h3 (y : N) : F.covDivergence X b y = 0 := by
    refine (S.divergence_hessian_formPair hX.1 ha y).trans ?_
    rw [(S.isCritical_iff.1 hX).2]
    simp [Ring.lie_def]
  have h4 := MetricBundle.integral_inner_divergence (F.recentre hX.1.1).toMetricBundle hζ hb.1
    (.inl (.of_compactSpace _))
  rw [← inner_formPair _ ha, isSymmetric_hessian hX.1, real_inner_comm, inner_formPair _ hu]
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    ((neg_eq_iff_eq_neg.2 h4).symm.trans (neg_eq_zero.2 ?_))
  · show ⟪b y, u y⟫ = ⟪(F.recentre hX.1.1).gradient ζ y, b y⟫
    rw [QuaternionBundle.gradient_recentre, real_inner_comm]
    obtain h5 | h5 := h y
    · rw [h5]
    · rw [show b y = 0 from PiLp.ext fun i => (h2 y i).trans (h5 i), inner_zero_right,
        inner_zero_right]
  · refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
    exact (congrArg (⟪ζ y, ·⟫) ((QuaternionBundle.divergence_recentre hX.1.1 b y).trans
      (h3 y))).trans (inner_zero_right _)

/-- **A test form for an untwisted critical connection.** -/
theorem IsRegular.exists_testForm (hS : S.IsRegular) (hτ : IsTube τ) (hr : 0 < r)
    (hSτ : ∀ A, F.IsConnection A → ∀ p, ‖p.2‖ < 4 * r → S.toFun A (τ p) = 0) (hX : S.IsCritical X)
    (hX' : ¬ F.HasTwist (τ '' {p | ‖p.2‖ < 4 * r}) X) : ∃ u, F.IsConnection u ∧
      (∃ C, ∀ A, ∀ m ≤ 1, F.IsConnection A → (∀ y, ‖A y - X y‖ ≤ m) →
        ¬ F.HasTwist (τ '' {p | ‖p.2‖ < r}) A →
          |∫ y, ⟪S.gradient A y, u y⟫ ∂T.volume| ≤ C * m ^ 2) ∧
      ∀ ζ, F.IsSmooth ζ → ∃ p : Circle × ℂ, 2 * r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3 * r ∧
        F.covForm X ζ (τ p) ≠ u (τ p) := by
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := exists_unit hτ (r := 3 * r) (r' := 4 * r) (by positivity)
    (by linarith) hX.1 hX'
  obtain ⟨j, k, hj, hk, hj0, hk0, hjd, hkc, hjk⟩ := hτ.exists_dualForms T (r := r / 2) (r' := 2 * r)
    (r'' := 3 * r) (by positivity) (by linarith) (by linarith)
  have hJ := isConnection_times hγ hγ0 hj
  have hκ := isConnection_times hγ hγ0 hk
  obtain ⟨u, hu, h⟩ := exists_hessian_eq hS hX hJ fun x => by
    rw [covDivergence_times hX.1 hγ hj, hjd, Pi.zero_apply, zero_smul, add_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hx : x ∈ τ '' {p | ‖p.2‖ ≤ r / 2}
    · obtain ⟨p, hp, rfl⟩ := hx
      rw [(hγ1 p (by linarith [show ‖p.2‖ ≤ r / 2 from hp])).1, PiLp.zero_apply, smul_zero]
    · rw [hj0 x hx, PiLp.zero_apply, zero_smul]
  refine ⟨u, hu, ?_, fun ζ hζ => ?_⟩
  · obtain ⟨C, hC⟩ := exists_abs_integral_gradient_le hX hu hJ h
    have hX'' : ¬ F.HasTwist (τ '' {p | ‖p.2‖ < r}) X := fun H => by
      have hO := hτ.isOpen_image (4 * r)
      have hOc := hτ.isPreconnected_image (b := 4 * r) (by positivity)
      have h0 {b : ℝ} (hb : 0 < b) : τ (1, 0) ∈ τ '' {p | ‖p.2‖ < b} := ⟨_, by simpa using hb, rfl⟩
      have hs (q : ℍ[ℝ]) := QuaternionBundle.exists_parallel_of_not_hasTwist hO hOc hX.1 hX'
        (h0 (by positivity)) q
      let p : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
      let q : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
      obtain ⟨f, hf, hf0⟩ := hs p
      obtain ⟨g, hg, hg0⟩ := hs q
      have hp {f : N → ℍ[ℝ]} (hf : ∀ x ∈ τ '' {p | ‖p.2‖ < 4 * r}, F.IsSmoothAt f x ∧
          F.covForm X f x = 0) (x) (hx : x ∈ τ '' {p | ‖p.2‖ < r}) : F.IsSmoothAt f x ∧
            ∀ i, F.deriv i f x + X x i * f x - f x * X x i = 0 := by
        obtain ⟨h1, h2⟩ := hf x (let ⟨p, hp, e⟩ := hx
          ⟨p, show ‖p.2‖ < 4 * r from lt_of_lt_of_le hp (by linarith), e⟩)
        refine ⟨h1, fun i => (add_sub_assoc _ _ _).trans ?_⟩
        exact congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h2
      have h1 := H f g (hp hf) (hp hg) _ (h0 hr)
      rw [hf0, hg0] at h1
      have h2 : (p * q).imK = (q * p).imK := congrArg _ h1
      rw [Quaternion.imK_mul, Quaternion.imK_mul] at h2
      norm_num [p, q] at h2
    obtain ⟨C', hC'⟩ := QuaternionBundle.exists_abs_integral_le_of_not_hasTwist hτ (r := r / 2)
      (r' := r) (by positivity) (by linarith) hX.1 hX'' hγ hγ0
      (fun p hp => (hγ1 p (by linarith)).1) hj hj0 hjd
    refine ⟨C + C', fun A m _ hA hm hA' => (hC A m hA hm).trans ?_⟩
    rw [add_mul]
    refine add_le_add le_rfl ((congrArg abs (integral_congr_ae (ae_of_all _ fun y => ?_))).trans_le
      (hC' A m hA hm hA'))
    refine (PiLp.inner_apply _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [times_apply, inner_smul_right, PiLp.sub_apply]
  · by_contra! H
    have h0 := integral_inner_eq_zero (ζ := ζ) hX hSτ hu hκ (fun y hy => ?_) hζ fun y => ?_
    · rw [h] at h0
      refine hjk.ne' (Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_)) h0)
      show ⟪j y, k y⟫ = ⟪times γ j y, times γ k y⟫
      by_cases hy : y ∈ τ '' {p | ‖p.2‖ ≤ r / 2}
      · obtain ⟨p, hp, rfl⟩ := hy
        have h1 := (hγ1 p (by linarith [show ‖p.2‖ ≤ r / 2 from hp])).2
        rw [PiLp.inner_apply, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [times_apply, times_apply, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
          h1]
        simp [mul_comm]
      · have h1 : times γ j y = 0 := PiLp.ext fun i => by
          rw [times_apply, hj0 y hy, PiLp.zero_apply, zero_smul, PiLp.zero_apply]
        rw [h1, hj0 y hy, inner_zero_left, inner_zero_left]
    · refine PiLp.ext fun i => ?_
      rw [times_apply, hk0 y fun ⟨p, hp, e⟩ => hy ⟨p, show ‖p.2‖ < 4 * r from
        lt_of_le_of_lt hp (by linarith), e⟩, PiLp.zero_apply, zero_smul, PiLp.zero_apply]
    · by_cases hy : y ∈ τ '' {p | ‖p.2‖ ≤ 3 * r}
      · obtain ⟨p, hp, rfl⟩ := hy
        obtain h1 | h1 := le_total (2 * r) ‖p.2‖
        · exact .inl (H p h1 hp)
        · refine .inr fun i => ?_
          have h2 : (MetricBundle.trivial T ℝ).extDeriv k (i + 1) (i + 2) (τ p) = 0 :=
            congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℝ => a i) (hkc p h1)
          rw [covExtDeriv_times hX.1 hγ hk, h2, (hγ1 p hp).1]
          simp
      · refine .inr fun i => ?_
        have h1 : y ∉ tsupport k := notMem_tsupport_iff_eventuallyEq.2 <| by
          filter_upwards [(hτ.isCompact_image (3 * r)).isClosed.isOpen_compl.mem_nhds hy]
            with z hz
          exact hk0 z hz
        have h2 : (MetricBundle.trivial T ℝ).curl k y = 0 := by
          rw [MetricBundle.curl_eq, MetricBundle.gradient_eq_zero_of_notMem_tsupport h1, map_zero]
        have h2 : (MetricBundle.trivial T ℝ).extDeriv k (i + 1) (i + 2) y = 0 :=
          congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℝ => a i) h2
        rw [covExtDeriv_times hX.1 hγ hk, hk0 y hy, h2]
        simp

end SliceTerm

end FurtherProofs.InstantonKnot
