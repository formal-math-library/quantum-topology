/-
Perturbations on the Sobolev completions of the connections of a closed 3-manifold.
-/
import Canon.Lemmas.Analysis.EllipticFredholm.DenseEstimate
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.GradientMap
import Canon.Lemmas.MonopoleFloer.Completion.SmoothMaps

/-!
# Perturbations on Sobolev completions

The bounds in a family of perturbations are stated for smooth connections.  They give every
perturbation on the `L²_m` completions, `m ≥ 2`: its function extends to a smooth bounded function
and its `L²` gradient to a smooth vector field.

## Main definitions

* `InstantonFloer.Closed.SobolevConnections e m`: the `L²_m` completion of the connections.

## Main results

* `InstantonFloer.Closed.PerturbationFamily.exists_contDiff_completion`: the function and its
  gradient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set MeasureTheory Filter UniformSpace FarTopology.InstantonClosed
open EllipticFredholm (SeminormSpace toCompletion norm_toCompletion denseRange_toCompletion)

noncomputable section

namespace InstantonFloer.Closed

/-- A function with a smooth derivative, given on a dense set of vectors, extends to a smooth
function. -/
theorem exists_contDiff_of_derivative {V X Z : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [CompleteSpace Z] {ι : V →ₗ[ℝ] X} (hι : DenseRange ι) {f : V → Z}
    {Φ : X → X →L[ℝ] Z} (hΦ : ContDiff ℝ ∞ Φ)
    (hf : ∀ a b, HasDerivAt (fun s : ℝ => f (a + s • b)) (Φ (ι a) (ι b)) 0) :
    ∃ F : X → Z, ContDiff ℝ ∞ F ∧ (∀ a, F (ι a) = f a) ∧ fderiv ℝ F = Φ := by
  have hcauchy : ∀ a : ℕ → V, CauchySeq (fun k => ι (a k)) → CauchySeq fun k => f (a k) := by
    intro a ha
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ha
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.1 (hΦ.continuous.continuousAt (x := x)) 1 one_pos
    have hK : ∀ y ∈ Metric.ball x δ, ‖Φ y‖ ≤ ‖Φ x‖ + 1 := fun y hy =>
      norm_le_norm_add_const_of_dist_le (hb hy).le
    refine cauchySeq_iff_tendsto_dist_atTop_0.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (g := fun p : ℕ × ℕ => (‖Φ x‖ + 1) * dist (ι (a p.1)) (ι (a p.2))) ?_
      (by simpa using (cauchySeq_iff_tendsto_dist_atTop_0.1 ha).const_mul (‖Φ x‖ + 1)))
    have h1 := hx.eventually (Metric.ball_mem_nhds x hδ)
    filter_upwards [prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ h1.prod_mk h1] with p hp
    set b := a p.1 - a p.2
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun s : ℝ => f (a p.2 + s • b))
      (fun s _ => (FurtherProofs.MonopoleKnot.hasDerivAt_add_smul (φ := f)
        (φ' := fun c => Φ (ι c) (ι b)) (fun c => hf c b) s).hasDerivWithinAt) fun s hs =>
          (Φ _).le_of_opNorm_le (hK _ (by
            have h3 := (convex_ball x δ).add_smul_sub_mem hp.2 hp.1 (Ico_subset_Icc_self hs)
            simpa [b] using h3)) (ι b)
    simpa [b, dist_eq_norm] using h2
  obtain ⟨F, hF, hFf⟩ := (MonopoleFloer.exists_contDiff_one_extension_iff hι (f := f)
    (f' := fun a => (Φ (ι a)).toLinearMap ∘ₗ ι) hf).1 ⟨hcauchy,
      fun a => ⟨‖Φ (ι a)‖, fun b => (Φ (ι a)).le_opNorm (ι b)⟩, fun a ha ε hε => by
        obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ha
        have h1 := cauchySeq_iff_tendsto_dist_atTop_0.1
          ((hΦ.continuous.tendsto x).comp hx).cauchySeq
        filter_upwards [h1.eventually_lt_const hε] with p hp b
        exact (Φ (ι (a p.1)) - Φ (ι (a p.2))).le_of_opNorm_le
          ((dist_eq_norm _ _).symm.trans_le hp.le) (ι b)⟩
  have h1 : fderiv ℝ F = Φ := by
    refine hι.equalizer (hF.continuous_fderiv (by simp)) hΦ.continuous (funext fun a => ?_)
    refine ContinuousLinearMap.coeFn_injective (hι.equalizer (map_continuous _)
      (map_continuous _) (funext fun b => ?_))
    have h2 : HasDerivAt (fun s : ℝ => ι (a + s • b)) (ι b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ι b)).const_add (ι a)
    have h3 := (hF.differentiable (by simp) (ι a)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2
      (by simp)
    simp only [Function.comp_def, hFf] at h3
    exact h3.unique (hf a b)
  exact ⟨F, contDiff_infty_iff_fderiv.2 ⟨hF.differentiable (by simp), h1 ▸ hΦ⟩, hFf, h1⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The derivatives along words of fields of the frame of a sum. -/
theorem OrientedFrame.iteratedDeriv_add (e : OrientedFrame o) (w : List (Fin 3)) {f g : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    e.iteratedDeriv w (f + g) = e.iteratedDeriv w f + e.iteratedDeriv w g := by
  induction w with
  | nil => rfl
  | cons a v ih =>
    change e.deriv a (e.iteratedDeriv v (f + g)) = _
    rw [ih]
    exact funext fun x => e.deriv_fun_add a
      ((e.contMDiff_iteratedDeriv v hf x).mdifferentiableAt (by simp))
      ((e.contMDiff_iteratedDeriv v hg x).mdifferentiableAt (by simp))

variable (M) in
/-- The connections, as a vector space. -/
def connections : Submodule ℝ (Form M) where
  carrier := {A | IsConnection A}
  add_mem' hA hB := hA.add hB
  zero_mem' := fun _ => ⟨contMDiff_const, fun _ => rfl⟩
  smul_mem' c _ hA := hA.smul c

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] (e : OrientedFrame o)

/-- The triangle inequality for the `L²_m` norms. -/
theorem sobolevNorm_two_add_le (m : ℕ) {b c : Form M} (hb : IsConnection b) (hc : IsConnection c) :
    sobolevNorm e m 2 (b + c) ≤ sobolevNorm e m 2 b + sobolevNorm e m 2 c := by
  let N : Form M → EuclideanSpace ℝ ((Σ j : Fin (m + 1), Fin j → Fin 3) × Fin 3) := fun b =>
    WithLp.toLp 2 fun w => meanNorm e.toFun (e.iteratedDeriv (List.ofFn w.1.2) (b w.2))
  have hN : ∀ {b : Form M}, IsConnection b → sobolevNorm e m 2 b = ‖N b‖ := fun {b} hb => by
    rw [← Real.sqrt_sq (sobolevNorm_two_nonneg m b), sobolevNorm_two_sq hb, EuclideanSpace.norm_eq,
      Fintype.sum_prod_type, Fintype.sum_sigma, Finset.sum_range]
    simp [N]
  rw [hN hb, hN hc, hN (hb.add hc)]
  refine le_trans ?_ (norm_add_le _ _)
  simp only [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  have h := meanNorm_add_le e.isFrame
    (e.contMDiff_iteratedDeriv (List.ofFn w.1.2) (hb w.2).1).continuous
    (e.contMDiff_iteratedDeriv (List.ofFn w.1.2) (hc w.2).1).continuous
  rw [← e.iteratedDeriv_add _ (hb w.2).1 (hc w.2).1] at h
  exact (Real.norm_of_nonneg ENNReal.toReal_nonneg).trans_le (h.trans (le_abs_self _))

/-- The `L²_m` norm, as a seminorm on the connections. -/
def sobolevSeminorm (m : ℕ) : Seminorm ℝ (connections M) :=
  .of (fun b => sobolevNorm e m 2 b.1) (fun b c => sobolevNorm_two_add_le e m b.2 c.2)
    fun r b => sobolevNorm_const_smul m two_pos r b.2

/-- The `L²_m` completion of the connections. -/
abbrev SobolevConnections (m : ℕ) : Type _ := Completion (SeminormSpace (sobolevSeminorm e m))

variable {e}

/-- **Perturbations on Sobolev completions.**  On the `L²_m` completion of the connections, `m ≥ 2`,
the function of a perturbation is smooth and bounded, and its formal `L²` gradient is a smooth
vector field. -/
theorem PerturbationFamily.exists_contDiff_completion [T2Space M] (P : PerturbationFamily e)
    (π : P.Element) {m : ℕ} (hm : 2 ≤ m) :
    ∃ (F : SobolevConnections e m → ℝ) (G : SobolevConnections e m → SobolevConnections e m),
      ContDiff ℝ ∞ F ∧ (∃ C, ∀ x, |F x| ≤ C) ∧ ContDiff ℝ ∞ G ∧
      (∀ A : connections M, F (toCompletion _ A) = P.eval π A.1) ∧
      (∀ A : connections M, G (toCompletion _ A) =
        toCompletion _ ⟨P.gradient π A.1, P.isConnection_gradient π A.2⟩) ∧
      ∀ A b : connections M, fderiv ℝ F (toCompletion _ A) (toCompletion _ b) =
        l2Inner e (P.gradient π A.1) b.1 := by
  set p := sobolevSeminorm e m
  have h0 : IsConnection (0 : Form M) := (connections M).zero_mem
  set hT := solvableOperator_extendedHessianEnd (e := e) h0
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) h0
  obtain ⟨α, hα, hle⟩ := exists_jetNorm_le_norm_shiftEquiv_pow inner_imaginarySymbol
    imaginarySymbol_clifford hY hD hT m
  obtain ⟨β, hβ, hge⟩ := exists_norm_shiftEquiv_pow_le_jetNorm hY hD hT m
  obtain ⟨C₁, hC₁, hform⟩ := exists_jetNorm_formField_le (e := e) m
  obtain ⟨C₂, hC₂, hsob⟩ := exists_sobolevNorm_le_jetNorm (e := e) m
  let φ : connections M →ₗ[ℝ] PairFields e :=
    { toFun := fun b => formField e b.1 b.2
      map_add' := fun b c => formField_add b.2 c.2 _
      map_smul' := fun r b => formField_smul b.2 r _ }
  let ψ : PairFields e →ₗ[ℝ] connections M :=
    { toFun := fun u => ⟨(toPair u).2, isConnection_snd_toPair u⟩
      map_add' := fun u v => Subtype.ext (congrArg Prod.snd (map_add toPair u v))
      map_smul' := fun r u => Subtype.ext (congrArg Prod.snd (map_smul toPair r u)) }
  obtain ⟨G₀, hG₀, -, hG₀f, -⟩ := exists_contDiff_gradientMap P h0 hm
  obtain ⟨C₃, hC₃, hzero⟩ := hT.exists_norm_pow_le m.zero_le
  have hι := denseRange_toCompletion p
  have hform₂ : ∀ {b : Form M} (hb : IsConnection b), (toPair (formField e b hb)).2 = b :=
    fun hb => congrArg Prod.snd (toPair_ofPair _ _)
  -- the maps between the two completions
  have hφ : ∀ b, ‖(hT.embed m ∘ₗ φ) b‖ ≤ β * C₁ * ‖toCompletion p b‖ := fun b => by
    rw [norm_toCompletion, mul_assoc]
    exact (hT.norm_embed m _).trans_le ((hge _).trans
      (mul_le_mul_of_nonneg_left (hform b.1 b.2) hβ))
  have hφ₀ : ∀ b, ‖(hT.embed 0 ∘ₗ φ) b‖ ≤ C₃ * (β * C₁) * ‖toCompletion p b‖ := fun b => by
    rw [mul_assoc]
    refine (hT.norm_embed 0 _).trans_le ((hzero _).trans (mul_le_mul_of_nonneg_left ?_ hC₃))
    exact (hT.norm_embed m _).symm.trans_le (hφ b)
  have hψ : ∀ u, ‖(toCompletion p ∘ₗ ψ) u‖ ≤ C₂ * α * ‖hT.embed m u‖ := fun u => by
    rw [hT.norm_embed, mul_assoc]
    exact (norm_toCompletion p _).trans_le ((hsob u).trans (mul_le_mul_of_nonneg_left (hle u) hC₂))
  set J := (hT.embed m ∘ₗ φ).extendOfNorm (toCompletion p)
  set J₀ := (hT.embed 0 ∘ₗ φ).extendOfNorm (toCompletion p)
  set R := (toCompletion p ∘ₗ ψ).extendOfNorm (hT.embed m)
  have hJ : ∀ b, J (toCompletion p b) = hT.embed m (φ b) := LinearMap.extendOfNorm_eq hι ⟨_, hφ⟩
  have hJ₀ : ∀ b, J₀ (toCompletion p b) = hT.embed 0 (φ b) :=
    LinearMap.extendOfNorm_eq hι ⟨_, hφ₀⟩
  have hR : ∀ u, R (hT.embed m u) = toCompletion p (ψ u) :=
    LinearMap.extendOfNorm_eq (hT.denseRange_embed m) ⟨_, hψ⟩
  -- the vector field
  let G := fun x => R (G₀ (π, J x))
  have hG : ContDiff ℝ ∞ G := R.contDiff.comp (hG₀.comp (contDiff_const.prodMk J.contDiff))
  have hGf : ∀ A : connections M, G (toCompletion p A) =
      toCompletion p ⟨P.gradient π A.1, P.isConnection_gradient π A.2⟩ := fun A => by
    simp only [G]
    rw [hJ, hG₀f, hR]
    refine congrArg (toCompletion p) (Subtype.ext ((hform₂ (P.isConnection_gradient π
      (isConnection_add_snd_toPair h0 (φ A)))).trans ?_))
    rw [show (toPair (φ A)).2 = A.1 from hform₂ A.2, zero_add]
  -- the function
  let B := (innerSL ℝ).bilinearComp J₀ J₀
  have hB : ∀ a b, B (toCompletion p a) (toCompletion p b) = l2Inner e a.1 b.1 := fun a b => by
    show ⟪J₀ (toCompletion p a), J₀ (toCompletion p b)⟫ = _
    rw [hJ₀, hJ₀, hT.embed_zero, hT.embed_zero, Completion.inner_coe]
    exact (inner_formField a.2 _).trans (congrArg (l2Inner e a.1) (hform₂ b.2))
  obtain ⟨F, hF, hFf, hF'⟩ := exists_contDiff_of_derivative hι (f := fun A => P.eval π A.1)
    (Φ := fun x => B (G x)) (B.contDiff.comp hG) fun A b => by
      rw [hGf, hB]
      exact (P.isGradient_gradient π A.2).2 b.1 b.2 fun _ => .of_compactSpace _
  obtain ⟨K, hK⟩ := P.exists_abs_eval_le
  refine ⟨F, G, hF, ⟨K * P.norm π, fun x => ?_⟩, hG, hFf, hGf, fun A b => ?_⟩
  · refine hι.induction_on x (isClosed_le (by fun_prop) continuous_const) fun A => ?_
    rw [hFf]
    exact hK π A.1 A.2
  · rw [hF']
    exact (congrArg (fun z => B z (toCompletion p b)) (hGf A)).trans (hB _ b)

end InstantonFloer.Closed
