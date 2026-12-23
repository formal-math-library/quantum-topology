/-
Approximate solutions of equations of Dirac type with bounds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FormalAdjoint

/-!
# Approximate solutions with bounds

If the formal adjoint of an operator of Dirac type bounds the pairing with a function `F`, then `F`
is near values of the operator on smooth functions with compact support, and these functions satisfy
the same bound. If a multiple of the norm is added to the bound, this multiple is the distance to
the values. The operator may have further unknowns and equations that are given by functions.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace Matrix
open Set Manifold MeasureTheory Module
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Let the formal adjoint have unknowns for the vectors `η` and equations for the vectors `β`. If
it bounds the pairing with `f` and `c` up to a multiple of the norm, then these are near values of
the operator with unknowns for `β` and equations for `η`. -/
theorem IsAdjointPair.exists_mem_of_forall_le {X Y F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {j : X →L[ℝ] F} {T : X →L[ℝ] G} {j' : Y →L[ℝ] G}
    {T' : Y →L[ℝ] F} (hT : IsAdjointPair j T j' T') {S : Set X} (hS : Dense S) {S' : Set Y}
    (hS' : Dense S') {m n : ℕ} (β : Fin m → F) (η : Fin n → G) (M : Matrix (Fin n) (Fin m) ℝ)
    {f : F} {c : Fin n → ℝ} {K L ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hε : 0 < ε)
    (h : ∀ x ∈ S, ∀ r, |⟪f, j x⟫ + c ⬝ᵥ r| ≤
      K * ‖(T x + ∑ k, r k • η k, (fun i => ⟪β i, j x⟫) + r ᵥ* M)‖ + L * ‖j x‖) :
    ∃ y ∈ S', ∃ s, ‖j' y‖ < K + ε ∧ ‖s‖ ≤ K ∧ ‖T' y + ∑ i, s i • β i - f‖ < L + ε ∧
      ‖(fun k => ⟪η k, j' y⟫) + M *ᵥ s - c‖ < ε := by
  set A : X × (Fin n → ℝ) →L[ℝ] G × (Fin m → ℝ) :=
    (T.coprod (Fintype.linearCombination ℝ η).toContinuousLinearMap).prod
      ((ContinuousLinearMap.pi fun i => innerSL ℝ (β i) ∘L j).coprod
        M.vecMulLinear.toContinuousLinearMap)
  set J : X × (Fin n → ℝ) →L[ℝ] F × (Fin n → ℝ) := j.prodMap (.id ℝ _)
  set g : F × (Fin n → ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ f).coprod (dotProductBilin ℝ ℝ c).toContinuousLinearMap
  replace h (x : X × (Fin n → ℝ)) : |g (J x)| ≤ K * ‖A x‖ + L * ‖j x.1‖ :=
    (hS.prod dense_univ).induction (P := fun x => |g (J x)| ≤ K * ‖A x‖ + L * ‖j x.1‖)
      (fun x hx => h x.1 hx.1 x.2) (isClosed_le (by fun_prop) (by fun_prop)) x
  obtain ⟨ψ, hψ, hψN⟩ := exists_extension_of_le_sublinear (E := (G × (Fin m → ℝ)) × F × (Fin n → ℝ))
    ⟨(A.prod J).range, (g.toLinearMap ∘ₗ .snd ℝ _ _).domRestrict _⟩
    (fun x => K * ‖x.1‖ + L * ‖x.2.1‖) (fun a ha x => by
      simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg ha.le]
      ring) (fun x y => by
      have h1 := mul_le_mul_of_nonneg_left (norm_add_le x.1 y.1) hK
      have h2 := mul_le_mul_of_nonneg_left (norm_add_le x.2.1 y.2.1) hL
      simp only [Prod.fst_add, Prod.snd_add]
      linarith) (by
      rintro ⟨_, x, rfl⟩
      exact (le_abs_self _).trans (h x))
  replace hψ (x : X × (Fin n → ℝ)) : ψ (A x, J x) = g (J x) := hψ ⟨(A x, J x), x, rfl⟩
  replace hψN (x : (G × (Fin m → ℝ)) × F × (Fin n → ℝ)) : |ψ x| ≤ K * ‖x.1‖ + L * ‖x.2.1‖ := by
    have h1 := hψN (-x)
    rw [map_neg, Prod.fst_neg, Prod.snd_neg, Prod.fst_neg, norm_neg, norm_neg] at h1
    exact abs_le.2 ⟨by linarith, hψN x⟩
  set t : Fin m → ℝ := fun i => ψ ((0, fun j => if i = j then 1 else 0), 0)
  set ρ : G := (InnerProductSpace.toDual ℝ G).symm
    ((ψ ∘ₗ .inl ℝ _ _ ∘ₗ .inl ℝ G _).mkContinuous K fun v => by simpa using hψN ((v, 0), 0))
  set q : F := (InnerProductSpace.toDual ℝ F).symm
    ((ψ ∘ₗ .inr ℝ _ _ ∘ₗ .inl ℝ F _).mkContinuous L fun v => by simpa using hψN (0, v, 0))
  have hr (v : G) (w : Fin m → ℝ) (a : F) (r : Fin n → ℝ) :
      ψ ((v, w), a, r) = ⟪ρ, v⟫ + w ⬝ᵥ t + ⟪q, a⟫ := by
    have h1 : ψ ((0, w), 0) = w ⬝ᵥ t :=
      (ψ ∘ₗ .inl ℝ _ _ ∘ₗ .inr ℝ G _).pi_apply_eq_sum_univ w
    have h2 : ψ (0, 0, r) = 0 := by simpa using hψN (0, 0, r)
    have h3 : ((v, w), a, r) =
        ((v, 0), 0) + ((0, w), 0) + ((0, a, 0) + (0, 0, r) : (G × _) × F × _) := by simp
    rw [h3, map_add, map_add, map_add, h1, h2, add_zero, InnerProductSpace.toDual_symm_apply,
      InnerProductSpace.toDual_symm_apply]
    rfl
  obtain ⟨y, hy, hy'⟩ := hT.exists_eq ρ (f - q - ∑ i, t i • β i) fun x => by
    have h1 := hψ (x, 0)
    have h2 : A (x, 0) = (T x, fun i => ⟪β i, j x⟫) := by simp [A]
    have h3 : J (x, 0) = (j x, 0) := rfl
    have h4 : g (j x, 0) = ⟪f, j x⟫ := by simp [g]
    rw [h2, h3, hr, h4] at h1
    rw [inner_sub_left, inner_sub_left, sum_inner, ← h1]
    simp [dotProduct, real_inner_smul_left, mul_comm]
  have h1 : (fun k => ⟪η k, j' y⟫) + M *ᵥ t = c := funext fun k => by
    have h2 := hψ (0, Pi.single k 1)
    have h3 : A (0, Pi.single k 1) = (η k, M k) := by
      simp only [A, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coprod_apply, map_zero,
        zero_add]
      exact Prod.ext (by simp) (Matrix.single_one_vecMul k M)
    have h4 : J (0, Pi.single k 1) = (0, Pi.single k 1) := by simp [J]
    have h5 : g (0, Pi.single k 1) = c k := by simp [g]
    rw [h3, h4, hr, h5, inner_zero_right, add_zero, real_inner_comm, ← hy] at h2
    exact h2
  have h2 : ‖j' y‖ ≤ K := by
    rw [hy, LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ hK _
  have h3 : ‖t‖ ≤ K := by
    refine (pi_norm_le_iff_of_nonneg hK).2 fun i => (hψN _).trans ?_
    rw [Prod.fst_zero, norm_zero, mul_zero, add_zero, Prod.norm_mk, norm_zero,
      max_eq_right (norm_nonneg _)]
    refine mul_le_of_le_one_right hK ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => ?_)
    split_ifs <;> simp
  have h4 : ‖T' y + ∑ i, t i • β i - f‖ ≤ L := by
    rw [hy', sub_add_cancel, sub_sub_cancel_left, norm_neg, LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ hL _
  have h5 : IsOpen {y | ‖j' y‖ < K + ε ∧ ‖T' y + ∑ i, t i • β i - f‖ < L + ε ∧
      ‖(fun k => ⟪η k, j' y⟫) + M *ᵥ t - c‖ < ε} :=
    (isOpen_lt (f := fun y => ‖j' y‖) (by fun_prop) continuous_const).inter
      ((isOpen_lt (f := fun y => ‖T' y + ∑ i, t i • β i - f‖) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun y => ‖(fun k => ⟪η k, j' y⟫) + M *ᵥ t - c‖) (by fun_prop)
          continuous_const))
  obtain ⟨z, hz, hz'⟩ := hS'.inter_open_nonempty _ h5
    ⟨y, by linarith, by linarith, by simpa [h1]⟩
  exact ⟨z, hz', t, hz.1, h3, hz.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : ι → V →L[ℝ] W} {B : M → V →L[ℝ] W} {τ : M → ℝ} {N : ℝ} {D : (M → W) → M → V}

/-- The norm in `L²`. -/
private theorem sqrt_integral {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : Lp F 2 μ} {f' : X → F} (h : f =ᵐ[μ] f') :
    √(∫ x, ‖f' x‖ ^ 2 ∂μ) = ‖f‖ := by
  rw [← norm_sq_eq_integral h, Real.sqrt_sq (norm_nonneg _)]

/-- The product in `L²`. -/
private theorem integral_inner {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f g : Lp F 2 μ} {f' g' : X → F}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') : ∫ x, ⟪f' x, g' x⟫ ∂μ = ⟪f, g⟫ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x h1 h2
  rw [h1, h2]

/-- Sums with multiples of functions in `L²`. -/
private theorem add_sum_ae_eq {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : Lp F 2 μ} {f' : X → F} (hf : f =ᵐ[μ] f')
    {n : ℕ} {g : Fin n → Lp F 2 μ} {g' : Fin n → X → F} (hg : ∀ k, g k =ᵐ[μ] g' k) (r : Fin n → ℝ) :
    (f + ∑ k, r k • g k : Lp F 2 μ) =ᵐ[μ] fun x => f' x + ∑ k, r k • g' k x := by
  filter_upwards [hf, ae_all_iff.2 hg, Lp.coeFn_add f (∑ k, r k • g k),
    Lp.coeFn_fun_finsetSum Finset.univ fun k => r k • g k,
    ae_all_iff.2 fun k => Lp.coeFn_smul (r k) (g k)] with x h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h1]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [h5, Pi.smul_apply, h2])

/-- The jet of a smooth function with compact support. -/
private def IsJetOf (J : ↥(frameSobolevJets V he)) (w : M → V) : Prop :=
  (ContMDiff I 𝓘(ℝ, V) ∞ w ∧ HasCompactSupport w) ∧
    ∀ᵐ x ∂frameVolume e, J.1 x = (w x, fun i => frameDeriv e i w x)

omit [DecidableEq ι] in
variable (he) in
private theorem exists_isJetOf {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w ∧ HasCompactSupport w) :
    ∃ J : ↥(frameSobolevJets V he), IsJetOf J w :=
  (exists_jet_of_hasCompactSupport he hw.1 hw.2).imp fun _ hJ => ⟨hw, hJ⟩

omit [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] in
/-- Its value. -/
private theorem IsJetOf.jetValue_ae_eq {J : ↥(frameSobolevJets V he)} {w : M → V}
    (h : IsJetOf J w) : jetValue he V J =ᵐ[frameVolume e] w := by
  filter_upwards [h.2, coeFn_jetValue he J] with p h1 h2
  rw [h2, h1]

omit [T2Space M] [SigmaCompactSpace M] [DecidableEq ι] [FiniteDimensional ℝ W] in
/-- The operator on the jet. -/
private theorem IsJetOf.diracOperator_ae_eq (hB : MemLp B ∞ (frameVolume e))
    {J : ↥(frameSobolevJets V he)} {w : M → V} (h : IsJetOf J w) :
    diracOperator he γ (fieldMulL _ B hB) J =ᵐ[frameVolume e]
      fun x => ∑ i, γ i (frameDeriv e i w x) + B x (w x) := by
  rw [diracOperator_eq_add]
  filter_upwards [h.2, h.jetValue_ae_eq, Lp.coeFn_add (diracOperator he γ 0 J) _,
    coeFn_diracOperator_zero (γ := γ) J, coeFn_fieldMulL hB (jetValue he V J)] with x h1 h2 h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5, h2, h1]

omit [DecidableEq ι] in
/-- Smooth functions with compact support are dense. -/
private theorem dense_isJetOf (hτ : IsExhaustion e τ) :
    Dense {J : ↥(frameSobolevJets V he) | ∃ w, IsJetOf J w} := fun J =>
  hτ.induction_on_smooth
    (P := fun J => J ∈ closure {J : ↥(frameSobolevJets V he) | ∃ w, IsJetOf J w}) isClosed_closure
    (fun _ w hw hwc hJ => subset_closure ⟨w, ⟨hw, hwc⟩, hJ⟩) J

/-- **Approximate solutions with bounds**, with unknowns for the functions `β` and equations for the
functions `η`. -/
theorem exists_contMDiff_of_forall_le (hτ : IsExhaustion e τ) (hγ : IsDiracSymbol γ)
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hB : MemLp B ∞ (frameVolume e))
    (hD : ∀ w, ContMDiff I 𝓘(ℝ, W) ∞ w → HasCompactSupport w →
      ContMDiff I 𝓘(ℝ, V) ∞ (D w) ∧ HasCompactSupport (D w))
    (hadj : ∀ v w, ContMDiff I 𝓘(ℝ, V) ∞ v → HasCompactSupport v → ContMDiff I 𝓘(ℝ, W) ∞ w →
      HasCompactSupport w → ∫ x, ⟪∑ i, γ i (frameDeriv e i v x) + B x (v x), w x⟫ ∂frameVolume e =
        ∫ x, ⟪v x, D w x⟫ ∂frameVolume e)
    {m n : ℕ} {β : Fin m → M → V} (hβ : ∀ i, ContMDiff I 𝓘(ℝ, V) ∞ (β i) ∧ HasCompactSupport (β i))
    {η : Fin n → M → W} (hη : ∀ k, ContMDiff I 𝓘(ℝ, W) ∞ (η k) ∧ HasCompactSupport (η k))
    (X : Matrix (Fin n) (Fin m) ℝ) {F : M → V} (hF : ContMDiff I 𝓘(ℝ, V) ∞ F)
    (hFc : HasCompactSupport F) {c : Fin n → ℝ} {K L ε : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hε : 0 < ε)
    (h : ∀ v, ContMDiff I 𝓘(ℝ, V) ∞ v → HasCompactSupport v → ∀ r,
      |∫ x, ⟪F x, v x⟫ ∂frameVolume e + c ⬝ᵥ r| ≤ K * max
        (√(∫ x, ‖∑ i, γ i (frameDeriv e i v x) + B x (v x) + ∑ k, r k • η k x‖ ^ 2 ∂frameVolume e))
        ‖(fun i => ∫ x, ⟪β i x, v x⟫ ∂frameVolume e) + r ᵥ* X‖ +
          L * √(∫ x, ‖v x‖ ^ 2 ∂frameVolume e)) :
    ∃ w s, (ContMDiff I 𝓘(ℝ, W) ∞ w ∧ HasCompactSupport w) ∧
      √(∫ x, ‖w x‖ ^ 2 ∂frameVolume e) ≤ K + ε ∧ ‖s‖ ≤ K ∧
        √(∫ x, ‖D w x + ∑ i, s i • β i x - F x‖ ^ 2 ∂frameVolume e) ≤ L + ε ∧
          ‖(fun k => ∫ x, ⟪η k x, w x⟫ ∂frameVolume e) + X *ᵥ s - c‖ ≤ ε := by
  have hT := isAdjointPair_diracOperator hτ hγ hN (fieldMulL _ B hB)
  obtain ⟨JF, hJF⟩ := exists_isJetOf he ⟨hF, hFc⟩
  choose Jβ hJβ using fun i => exists_isJetOf he (hβ i)
  choose Jη hJη using fun k => exists_isJetOf he (hη k)
  obtain ⟨J, ⟨w, hJ⟩, s, h1, h2, h3, h4⟩ := hT.exists_mem_of_forall_le (dense_isJetOf hτ)
    (dense_isJetOf hτ) (fun i => jetValue he V (Jβ i)) (fun k => jetValue he W (Jη k)) X
    (f := jetValue he V JF) (c := c) hK hL hε <| by
    rintro J ⟨v, hJ⟩ r
    have h1 := h v hJ.1.1 hJ.1.2 r
    rw [integral_inner hJF.jetValue_ae_eq hJ.jetValue_ae_eq, sqrt_integral hJ.jetValue_ae_eq,
      sqrt_integral (add_sum_ae_eq (hJ.diracOperator_ae_eq hB) (fun k => (hJη k).jetValue_ae_eq) r)]
      at h1
    simp only [fun i => integral_inner (hJβ i).jetValue_ae_eq hJ.jetValue_ae_eq] at h1
    exact h1
  have hDw := hD w hJ.1.1 hJ.1.2
  obtain ⟨JD, hJD⟩ := exists_isJetOf he hDw
  have h5 : formalAdjoint hN γ (fieldMulL _ B hB) J = jetValue he V JD := by
    refine sub_eq_zero.1 (eq_zero_of_forall_inner_jetValue he fun K =>
      (real_inner_comm _ _).trans ((inner_sub_right _ _ _).trans (sub_eq_zero.2 ?_)))
    refine (dense_isJetOf hτ).induction (P := fun K => ⟪jetValue he V K, formalAdjoint hN γ
      (fieldMulL _ B hB) J⟫ = ⟪jetValue he V K, jetValue he V JD⟫) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) K
    rintro K ⟨v, hK⟩
    rw [← hT.inner_eq, ← integral_inner (hK.diracOperator_ae_eq hB) hJ.jetValue_ae_eq,
      ← integral_inner hK.jetValue_ae_eq hJD.jetValue_ae_eq]
    exact hadj v w hK.1.1 hK.1.2 hJ.1.1 hJ.1.2
  refine ⟨w, s, hJ.1, (sqrt_integral hJ.jetValue_ae_eq).trans_le h1.le, h2,
    (sqrt_integral ?_).trans_le h3.le, ?_⟩
  · rw [h5]
    filter_upwards [add_sum_ae_eq hJD.jetValue_ae_eq (fun i => (hJβ i).jetValue_ae_eq) s,
      hJF.jetValue_ae_eq, Lp.coeFn_sub (jetValue he V JD + ∑ i, s i • jetValue he V (Jβ i))
        (jetValue he V JF)] with p h3 h4 h5
    rw [h5, Pi.sub_apply, h3, h4]
  · simp only [fun k => integral_inner (hJη k).jetValue_ae_eq hJ.jetValue_ae_eq]
    exact h4.le

end FurtherProofs.PropertyP
