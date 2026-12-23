/-
The stable orbits of the gradient field of a fold for a Kähler metric.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Gradient
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.StableFamily

/-!
# The stable orbits of the gradient field of a fold

The orbits of the gradient field that converge to a critical point of a fold form a family with
three real parameters.

## Main results

* `FurtherProofs.SeidelSmith.exists_kahler_eigenvectors`
* `FurtherProofs.SeidelSmith.IsFoldGradient.exists_stableOrbits`
-/

open Filter Function Metric Module Set SeidelSmith SeidelSmith.Transport
open scoped BoundedContinuousFunction ContDiff InnerProductSpace Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- The real parts of three complex numbers. -/
def realPart : (Fin 3 → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((EuclideanSpace.equiv (Fin 3) ℝ).symm : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
    (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i))

theorem realPart_apply (c : Fin 3 → ℂ) (i : Fin 3) : realPart c i = (c i).re := rfl

/-- A Hermitian product on a vector space is that of the coordinates for a basis. -/
theorem exists_isometry {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : InnerProductSpace.Core ℂ V) :
    ∃ A : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)), ∀ v w, ⟪A v, A w⟫_ℂ = c.inner v w := by
  let _ : NormedAddCommGroup V := c.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore c.toCore
  exact ⟨(stdOrthonormalBasis ℂ V).repr.toLinearEquiv, (stdOrthonormalBasis ℂ V).repr.inner_map_map⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
/-- The Hermitian product with a given Kähler form. -/
theorem exists_core {Ω : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ v w, Ω w v = -Ω v w)
    (hi : ∀ v w, Ω (Complex.I • v) (Complex.I • w) = Ω v w)
    (hp : ∀ v ≠ 0, 0 < Ω v (Complex.I • v)) :
    ∃ c : InnerProductSpace.Core ℂ E, ∀ v w, c.inner v w = ⟨Ω v (Complex.I • w), Ω v w⟩ := by
  have h1 : ∀ v w, Ω (Complex.I • v) w = -Ω v (Complex.I • w) := fun v w => by
    rw [← hi v (Complex.I • w), smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_neg]
  have h2 : ∀ (r : ℂ) (v : E), r • v = r.re • v + r.im • Complex.I • v := fun r v => by
    rw [← Complex.coe_smul, ← Complex.coe_smul r.im, smul_smul, ← add_smul, Complex.re_add_im]
  refine ⟨{ inner := fun v w => ⟨Ω v (Complex.I • w), Ω v w⟩
            conj_inner_symm := fun v w => ?_
            re_inner_nonneg := fun v => ?_
            add_left := fun u v w => ?_
            smul_left := fun v w r => ?_
            definite := fun v hv => ?_ }, fun v w => rfl⟩
  · refine Complex.ext ?_ ?_
    · simp [hs (Complex.I • v) w, h1]
    · simp [hs v w]
  · rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hp v hv).le
  · exact Complex.ext (by simp) (by simp)
  · refine Complex.ext ?_ ?_
    · rw [h2 r v]
      simp [h1, smul_smul]
    · rw [h2 r v]
      simp [h1]
  · by_contra h0
    exact (hp v h0).ne' (congrArg Complex.re hv)

/-- Let `T` be the operator of the form `B` on the subspace `H` for a Kähler form `Ω`, where `B` is
minus the sum of the squares of three coordinates `N`.  It has real eigenvectors in `H` that span
its values, and the real part `R` of the coordinates is one to one from the span of the eigenvectors
for negative eigenvalues onto the space of its values. -/
theorem exists_kahler_eigenvectors {Ω : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ v w, Ω w v = -Ω v w)
    (hi : ∀ v w, Ω (Complex.I • v) (Complex.I • w) = Ω v w)
    (hp : ∀ v ≠ 0, 0 < Ω v (Complex.I • v)) (H : Submodule ℂ E) {T : E →ₗ[ℝ] E}
    {B : E →L[ℂ] E →L[ℂ] ℂ} {N : E →L[ℂ] Fin 3 → ℂ} (hT : ∀ v, T v ∈ H)
    (hTB : ∀ v, ∀ b ∈ H, Ω (T v) b = (B v b).im) (hB : ∀ v w, B v w = B w v)
    (hN : ∀ v ∈ H, B v v = -∑ i, N v i ^ 2) (hsurj : ∀ c, ∃ v ∈ H, N v = c)
    (hker : ∀ v ∈ H, N v = 0 → B v = 0) {F : Type} [AddCommGroup F] [Module ℝ F]
    (hF : finrank ℝ F = 3) {R : E →ₗ[ℝ] F} (hR : ∀ v, R v = 0 → ∀ j, (N v j).re = 0) :
    ∃ (S : Type) (_ : Fintype S) (u : S → E) (μ : S → ℝ), LinearIndependent ℝ u ∧ (∀ i, μ i ≠ 0) ∧
      (∀ i, T (u i) = μ i • u i) ∧ (∀ v, T v ∈ Submodule.span ℝ (range u)) ∧
      ∃ I : F →ₗ[ℝ] E, (∀ c, R (I c) = c) ∧ (∀ i, μ i < 0 → I (R (u i)) = u i) ∧
        (∀ c, ∃ a : S → ℝ, I c = ∑ i, a i • u i ∧ ∀ i, 0 < μ i → a i = 0) ∧
          ∀ c ≠ 0, I c ∈ H ∧ (B (I c) (I c)).re < 0 := by
  obtain ⟨c, hc⟩ := exists_core hs hi hp
  obtain ⟨A, hA⟩ := exists_isometry c
  let L : EuclideanSpace ℂ (Fin (finrank ℂ E)) →L[ℂ] E :=
    LinearMap.toContinuousLinearMap (A.symm : _ →ₗ[ℂ] E)
  have hL : ∀ v, L v = A.symm v := fun v => rfl
  have hmem : ∀ v, A v ∈ H.map (A : E →ₗ[ℂ] _) ↔ v ∈ H := fun v => by
    simp
  have hmem' : ∀ v, v ∈ H.map (A : E →ₗ[ℂ] _) ↔ L v ∈ H := fun v => by
    rw [← hmem, hL, A.apply_symm_apply]
  let Aℝ : E ≃ₗ[ℝ] EuclideanSpace ℂ (Fin (finrank ℂ E)) := A.restrictScalars ℝ
  have hAℝ : ∀ v, Aℝ v = A v := fun v => rfl
  have hAℝ' : ∀ v, Aℝ.symm v = L v := fun v => rfl
  obtain ⟨S, hS, u, μ, hli, hμ, hu, hr, I, hI₁, hI₂, hI₃, hI₄⟩ := exists_fold_eigenvectors
    (H.map (A : E →ₗ[ℂ] _)) (T := Aℝ.toLinearMap ∘ₗ T ∘ₗ Aℝ.symm.toLinearMap)
    (B := B.bilinearComp L L) (N := N.comp L)
    (fun v => (hmem _).2 (hT _)) (fun v b hb => by
      have h1 : b = A (L b) := by rw [hL, A.apply_symm_apply]
      rw [hmem'] at hb
      conv_lhs => rw [h1]
      refine (hA _ _).trans ?_
      rw [hc]
      refine Complex.ext ((hTB (L v) _ (H.smul_mem _ hb)).trans ?_) (hTB (L v) _ hb)
      simp) (fun v w => hB _ _) (fun v hv => hN _ ((hmem' v).1 hv))
    (fun c => by
      obtain ⟨v, hv, hvc⟩ := hsurj c
      exact ⟨A v, (hmem v).2 hv, by simp [hL, hvc]⟩)
    (fun v hv hNv => by
      ext w
      simp [hker _ ((hmem' v).1 hv) hNv]) hF (R := R ∘ₗ Aℝ.symm.toLinearMap)
    (fun v hv j => hR _ hv j)
  have hLA : ∀ v, L (A v) = v := A.symm_apply_apply
  refine ⟨S, hS, fun i => L (u i), μ, ?_, hμ, fun i => ?_, fun v => ?_, ?_⟩
  · exact hli.map' Aℝ.symm.toLinearMap (LinearEquiv.ker _)
  · have h1 := congrArg Aℝ.symm (hu i)
    simpa [hAℝ', hAℝ, hLA] using h1
  · have h1 := Submodule.mem_map_of_mem (f := Aℝ.symm.toLinearMap) (hr (A v))
    rw [Submodule.map_span, ← range_comp] at h1
    simpa [Function.comp_def, hAℝ', hAℝ, hLA] using h1
  · refine ⟨Aℝ.symm.toLinearMap ∘ₗ I, hI₁, fun i hi => ?_, fun c => ?_, fun c hc => ?_⟩
    · exact congrArg Aℝ.symm (hI₂ i hi)
    · obtain ⟨a, ha, ha'⟩ := hI₃ c
      refine ⟨a, ?_, ha'⟩
      simp [ha, hAℝ']
    · exact ⟨(hmem' _).1 (hI₄ c hc).1, (hI₄ c hc).2⟩

/-- The derivative of the value of a complex linear map at a vector that vanishes. -/
theorem hasFDerivAt_apply_complex {X V V' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] {x : X}
    {L : X → V →L[ℂ] V'} {a : X → V} {a' : X →L[ℝ] V} (hL : DifferentiableAt ℝ L x)
    (ha : HasFDerivAt a a' x) (h0 : a x = 0) :
    HasFDerivAt (fun x => L x (a x)) (((L x).restrictScalars ℝ).comp a') x := by
  have h1 := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V')).hasFDerivAt
    (L x, a x)).restrictScalars ℝ
  refine (h1.comp x (hL.hasFDerivAt.prodMk ha)).congr_fderiv ?_
  ext v
  simp [h0]

/-- The derivative of the value of a real linear map at a vector that vanishes. -/
theorem hasFDerivAt_apply_of_eq_zero {X V V' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {x : X}
    {L : X → V →L[ℝ] V'} {a : X → V} {a' : X →L[ℝ] V} (hL : DifferentiableAt ℝ L x)
    (ha : HasFDerivAt a a' x) (h0 : a x = 0) :
    HasFDerivAt (fun x => L x (a x)) ((L x).comp a') x := by
  refine (hL.hasFDerivAt.clm_apply ha).congr_fderiv ?_
  ext v
  simp [h0]

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [FiniteDimensional ℂ W] {η : P × E → E →L[ℝ] ℝ} {g : P × E → W}
  {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E} {ρ : P → ℝ} {κ : P × E → E}
  {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K U : Set (P × E)} {Y : P × E → E} {z : P × E}

namespace IsFoldGradient

variable (hY : IsFoldGradient g B o η Y U) (h : IsFold g B o ρ κ N K)
include hY h

/-- The derivative of the field at a critical point is tangent to the submanifold, and its products
with tangent vectors are the imaginary parts of the values of the quadratic form. -/
theorem fderiv_apply (hz : z ∈ K) (hzU : z ∈ U) (v : E) :
    slope g z (fderiv ℝ Y z (0, v)) = 0 ∧ ∀ b, slope g z b = 0 →
      kahlerForm η z (fderiv ℝ Y z (0, v)) b = (B z.1 v b).im := by
  have hU := hY.isOpen.mem_nhds hzU
  have h0 : B z.1 (z.2 - o z.1) = 0 := h.retract_eq z hz ▸ h.form_retract z
  have hY0 := hY.eq_zero hzU h0
  have hYd := ((hY.contDiffOn.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
  have hs := contDiff_slope h.contDiff h.differentiable
  constructor
  · have h1 := hasFDerivAt_apply_complex (hs.differentiable (by simp) z) hYd hY0
    have h2 := h1.unique ((hasFDerivAt_const (0 : W) z).congr_of_eventuallyEq
      (mem_of_superset hU fun z hz => hY.slope_eq z hz))
    exact DFunLike.congr_fun h2 (0, v)
  · intro b hb
    obtain ⟨Ω, hΩ, hΩη⟩ := exists_kahlerForm_eq hY.contDiff
    obtain ⟨π, hπ, hπs, hπb, -⟩ := exists_kerProjection hs
    have hV : {y | Surjective (slope g y)} ∈ 𝓝 z := mem_of_superset hU hY.surjective
    have hπd : HasFDerivAt (fun y => π y b) (fderiv ℝ (fun y => π y b) z) z :=
      (((hπ.contDiffAt hV).clm_apply contDiffAt_const).differentiableAt (by simp)).hasFDerivAt
    -- both sides of the equation for the field
    have h1 := hasFDerivAt_apply_of_eq_zero (L := fun y => -Ω y (π y b))
      ((hΩ.differentiable (by simp) z).clm_apply hπd.differentiableAt).neg hYd hY0
    have h2 := (h.contDiff_slopeForm.differentiable (by simp) z).hasFDerivAt
    have h3 := Complex.imCLM.hasFDerivAt.comp z (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E)
      (F := ℂ)).hasFDerivAt (B z.1 (z.2 - o z.1), π z b)).restrictScalars ℝ |>.comp z
        (h2.prodMk hπd))
    have h4 := h1.unique (h3.congr_of_eventuallyEq (mem_of_superset hU fun y hy => by
      have h5 := hY.form_eq y hy _ (hπs y b)
      rw [← neg_neg (kahlerForm η y (Y y) (π y b)), ← kahlerForm_swap, ← hΩη] at h5
      exact h5))
    have h5 := DFunLike.congr_fun h4 (0, v)
    have h6 : fderiv ℝ (fun z : P × E => B z.1 (z.2 - o z.1)) z (0, v) = B z.1 v := by
      have h7 := h2.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
      have h8 : HasFDerivAt (fun y => B z.1 (y - o z.1)) ((B z.1).restrictScalars ℝ) z.2 :=
        ((B z.1).restrictScalars ℝ).hasFDerivAt.comp z.2 ((hasFDerivAt_id z.2).sub_const _)
      exact DFunLike.congr_fun (h7.unique h8) v
    rw [kahlerForm_swap, ← hΩη, ← h6]
    simpa [h0, hπb z b hb] using h5

/-- **The stable orbits of a fold.**  Near a critical point the orbits of the gradient field that
converge exponentially to critical points form a smooth family, in which the real parts of the
coordinates are free. -/
theorem exists_stableOrbits [FiniteDimensional ℝ P] {z₀ : P × E} (hz : z₀ ∈ K) (hzU : z₀ ∈ U)
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ a, 0 < a ∧ a ≤ a₀ ∧ ∃ (I : EuclideanSpace ℝ (Fin 3) →L[ℝ] E)
        (w : (P × E) × EuclideanSpace ℝ (Fin 3) → ℝ →ᵇ E),
      (∀ c ≠ 0, (B z₀.1 (I c) (I c)).re < 0) ∧ w (z₀, 0) = 0 ∧
      (∀ ζ, fderiv ℝ w (z₀, 0) ζ 0 = I ζ.2) ∧
      (∀ᶠ q in 𝓝 (z₀, 0), ContDiffAt ℝ ∞ w q ∧ realPart (N q.1 (w q 0)) = q.2 ∧ ∀ t, 0 < t →
        HasDerivAt (fun t => κ q.1 + Real.exp (-a * t) • w q t)
          (Y (q.1.1, κ q.1 + Real.exp (-a * t) • w q t)) t) ∧
      ∃ δ > 0, ∀ z ∈ ball z₀ δ, ∀ x : ℝ → E,
        (∀ t, 0 < t → HasDerivAt x (Y (z.1, x t)) t) → ContinuousOn x (Ici 0) →
          (∀ t, 0 ≤ t → ‖x t - κ z‖ ≤ δ * Real.exp (-a * t)) →
            ∀ t, 0 ≤ t → x t = κ z + Real.exp (-a * t) • w (z, realPart (N z (x 0 - κ z))) t := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hU := hY.isOpen.mem_nhds hzU
  obtain ⟨Ω, hΩ, hΩη⟩ := exists_kahlerForm_eq hY.contDiff
  let T : E →ₗ[ℝ] E := (fderiv ℝ Y z₀ : P × E →ₗ[ℝ] E) ∘ₗ LinearMap.inr ℝ P E
  have hT : ∀ v, T v = fderiv ℝ Y z₀ (0, v) := fun v => rfl
  obtain ⟨S, _, u, μ, hli, hμ, hu, hr, I, hI₁, hI₂, hI₃, hI₄⟩ := exists_kahler_eigenvectors
    (Ω := Ω z₀) (fun v w => by simp only [hΩη, kahlerForm_swap η z₀ v w])
    (fun v w => by simp only [hΩη, hY.invariant]) (fun v hv => by rw [hΩη]; exact hY.pos _ hzU v hv)
    (slope g z₀).ker (T := T) (B := B z₀.1) (N := N z₀)
    (fun v => LinearMap.mem_ker.2 (hY.fderiv_apply h hz hzU v).1)
    (fun v b hb => (hΩη _ _ _).trans ((hY.fderiv_apply h hz hzU v).2 b (LinearMap.mem_ker.1 hb)))
    (h.symm _) (fun v hv => h.form_eq z₀ hz v hv) (fun c => h.exists_coord z₀ hz c)
    (fun v hv => h.form_eq_zero z₀ hz v hv) (F := EuclideanSpace ℝ (Fin 3)) (by simp)
    (R := (realPart : (Fin 3 → ℂ) →ₗ[ℝ] _) ∘ₗ ((N z₀).restrictScalars ℝ : E →ₗ[ℝ] Fin 3 → ℂ))
    (fun v hv j => by rw [← realPart_apply]; exact congrFun (congrArg _ hv) j)
  obtain ⟨a, ha, ha0⟩ : ∃ a, (∀ i, μ i < -a ∨ 0 < μ i) ∧ a ∈ Ioc 0 a₀ := by
    refine ((eventually_all.2 fun i => ?_).and (Ioc_mem_nhdsGT ha₀)).exists
    rcases lt_or_gt_of_ne (hμ i) with hi | hi
    · filter_upwards [Ioo_mem_nhdsGT (neg_pos.2 hi)] with a ha
      exact Or.inl (lt_neg.2 ha.2)
    · exact Eventually.of_forall fun _ => Or.inr hi
  let ν : P × E → E →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun z =>
    realPart.comp ((N z).restrictScalars ℝ)
  have hν : ContDiff ℝ ∞ ν := contDiff_const.clm_comp
    ((ContinuousLinearMap.restrictScalarsL ℂ E (Fin 3 → ℂ) ℝ ℝ).contDiff.comp h.contDiff_coord)
  have hr' : ∀ v, fderiv ℝ Y z₀ v ∈ Submodule.span ℝ (range u) := fun v => by
    have h1 : HasFDerivAt (fun p => κ (p, z₀.2)) ((fderiv ℝ κ z₀).comp (.inl ℝ P E)) z₀.1 :=
      (h.contDiff_retract.differentiable (by simp) z₀).hasFDerivAt.comp z₀.1
        (hasFDerivAt_prodMk_left z₀.1 z₀.2)
    have h2 : HasFDerivAt Y (fderiv ℝ Y z₀) (z₀.1, κ z₀) := by
      rw [h.retract_eq z₀ hz]
      exact ((hY.contDiffOn.contDiffAt hU).differentiableAt (by simp)).hasFDerivAt
    have h3 := HasFDerivAt.comp (f := fun p => (p, κ (p, z₀.2))) z₀.1 h2
      ((hasFDerivAt_id z₀.1).prodMk h1)
    have h4 : Y ∘ (fun p => (p, κ (p, z₀.2))) =ᶠ[𝓝 z₀.1] fun _ => 0 :=
      (Continuous.prodMk_left z₀.2).continuousAt.eventually
        (hY.eventually_retract_eq_zero h hz hzU)
    have h5 := DFunLike.congr_fun (h3.unique ((hasFDerivAt_const 0 z₀.1).congr_of_eventuallyEq
      h4)) v.1
    have h6 : v = (v.1, fderiv ℝ κ z₀ (v.1, 0)) + (0, v.2 - fderiv ℝ κ z₀ (v.1, 0)) := by
      simp
    rw [h6, map_add]
    refine Submodule.add_mem _ ?_ (hr _)
    have h7 : fderiv ℝ Y z₀ (v.1, fderiv ℝ κ z₀ (v.1, 0)) = 0 := h5
    rw [h7]
    exact Submodule.zero_mem _
  obtain ⟨w, hw⟩ := exists_stableFamily (Y := Y) (κ := κ) (ν := ν)
    (I := I.toContinuousLinearMap) (z₀ := z₀) ha0.1 (h.retract_eq z₀ hz)
    (mem_of_superset hU fun y hy => hY.contDiffOn.contDiffAt (hY.isOpen.mem_nhds hy))
    (Eventually.of_forall fun _ => h.contDiff_retract.contDiffAt)
    (Eventually.of_forall fun _ => hν.contDiffAt)
    (hY.eventually_retract_eq_zero h hz hzU) ha hli hu hr' hI₁ hI₂ hI₃
  exact ⟨a, ha0.1, ha0.2, I.toContinuousLinearMap, w, fun c hc => (hI₄ c hc).2, hw⟩

end IsFoldGradient

end FurtherProofs.SeidelSmith

end
