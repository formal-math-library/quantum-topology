/-
The common points of a Lagrangian submanifold and its push backwards.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Degree
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Lines
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneBox
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.FlowGradings
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PlaneFlow
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SmallPush

/-!
# A Lagrangian submanifold and its push backwards

A Lagrangian submanifold `V` is pushed backwards by the flow of a Hamiltonian function `H` whose
restriction to `V` is a Morse function. For small times the push meets `V` in the critical points
of `H` on `V`, transversely, and the degree of a common point is the index of the critical point.

## Main results

* `EmbeddedKahler.HasMaslovDegree.swap`: the degree in the other order.
* `SymplecticKhovanov.IsMorseOn.eventually_push_back`: the common points and their degrees.
* `SeidelSmith.IsLevelFlow.symplecticForm_velocity`: the velocity of the flow on a manifold.
* `SymplecticKhovanov.eventually_push_planes`: the common points over the planes.
-/

open Set Filter Function Module EmbeddedKahler HigherBord SeidelSmith
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace Topology

noncomputable section

/-- Degrees in the other order. -/
theorem EmbeddedKahler.HasMaslovDegree.swap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Y : Set E} {y : E} {Λ₀ Λ₁ : Submodule ℝ E} {a₀ a₁ : ℝ} {k : ℤ}
    (h : HasMaslovDegree Y y Λ₀ a₀ Λ₁ a₁ k) :
    HasMaslovDegree Y y Λ₁ a₁ Λ₀ a₀ (finrank ℝ Λ₀ - k) := by
  obtain ⟨d, e, α, he, hs, hα, rfl, rfl, hk⟩ := h
  have h1 : finrank ℝ (Submodule.span ℝ (range e)) = d := by
    rw [finrank_span_eq_card (he.linearIndependent.restrict_scalars' ℝ), Fintype.card_fin]
  refine ⟨d, fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j, fun j => 1 - α j,
    ⟨fun j => ?_, fun j l hjl => ?_⟩, ?_, fun j => ⟨by linarith [(hα j).2], by linarith [(hα j).1]⟩,
    rfl, ?_, ?_⟩
  · rw [norm_smul, Circle.norm_coe, one_mul, he.1]
  · change ⟪(Circle.exp (Real.pi * α j) : ℂ) • e j, (Circle.exp (Real.pi * α l) : ℂ) • e l⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, he.2 hjl, mul_zero, mul_zero]
  · rw [← hs]
    congr 1
    refine le_antisymm (Submodule.span_le.2 (range_subset_iff.2 fun j => Submodule.smul_mem _ _
      (Submodule.subset_span (mem_range_self j)))) (Submodule.span_le.2 (range_subset_iff.2
        fun j => ?_))
    have h2 := Submodule.smul_mem _ (Circle.exp (Real.pi * α j) : ℂ)⁻¹
      (Submodule.subset_span (R := ℂ)
        (mem_range_self (f := fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) j))
    rwa [inv_smul_smul₀ (Circle.coe_ne_zero _)] at h2
  · have h2 (j) : (Circle.exp (Real.pi * (1 - α j)) : ℂ) • (Circle.exp (Real.pi * α j) : ℂ) • e j =
        -e j := by
      rw [smul_smul, ← Circle.coe_mul, ← Circle.exp_add, ← mul_add, sub_add_cancel, mul_one,
        Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_smul]
    simp only [h2]
    rw [← neg_range, Submodule.span_neg]
  · rw [h1, Int.cast_sub, hk, Finset.sum_sub_distrib]
    simp
    ring

namespace SymplecticKhovanov

/-- The index of the negative of a quadratic form. -/
theorem HasIndex.neg {E : Type*} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E] {B : E → ℝ}
    {T : Submodule ℝ E} {k : ℕ} (h : HasIndex B T k) :
    k ≤ finrank ℝ T ∧ HasIndex (fun v => -B v) T (finrank ℝ T - k) := by
  obtain ⟨A, N, rfl, rfl, hA, hN⟩ := h
  have h1 : A ⊓ N = ⊥ := (Submodule.eq_bot_iff _).2 fun v hv => by
    by_contra h0
    exact (hA v hv.1 h0).not_gt (hN v hv.2 h0)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A N
  rw [h1, finrank_bot, add_zero] at h2
  exact ⟨by omega, N, A, sup_comm N A, by omega, fun v hv h0 => neg_pos.2 (hN v hv h0),
    fun v hv h0 => neg_neg_iff_pos.2 (hA v hv h0)⟩

/-- The negative of a Morse function. -/
theorem IsMorseOn.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
    {V P : Set E} {f : E → ℝ} {i : E → ℕ} (hf : IsMorseOn V f P i) :
    IsMorseOn V (fun y => -f y) P fun p =>
      finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ V p)) - i p := by
  have h1 : fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y := funext fun y => fderiv_fun_neg
  refine ⟨hf.contDiff.neg, hf.finite, hf.subset, fun y hy h => hf.mem_of_forall y hy fun v hv => ?_,
    fun p hp => ?_, fun p hp => ?_⟩
  · simpa [h1] using h v hv
  · rw [fderiv_fun_neg, hf.fderiv_eq_zero p hp, neg_zero]
  · rw [h1, fderiv_fun_neg]
    exact (hf.hasIndex p hp).neg.2

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W}
  {Y V P : Set E} {H : E → ℝ} {i : E → ℕ} {Φ : ℝ × E → E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {θ : E → ℝ}

/-- **A graded Lagrangian submanifold and its push backwards** by a Morse function meet in the
critical points, transversely, and the degrees are the indices. -/
theorem IsMorseOn.eventually_push_back (hf : IsMorseOn V H P i) (hΦ : IsLevelFlow G Y H Φ)
    (h : IsRegularFibre G Y) (hd : finrank ℂ E = d + finrank ℂ W) (hη : IsVolumeFormOn Y η)
    (hV : IsGradedLagrangian Y η V θ) (hVc : IsClosed V) {K : Set E} (hK : IsCompact K)
    (hVK : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ V, Φ (-t, y) ∈ V → y ∈ K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ θ', IsGradedLagrangian Y η ((fun y => Φ (-t, y)) '' V) θ' ∧
      (fun y => Φ (-t, y)) '' V ∩ V = P ∧ ∀ p ∈ P,
        tangent ((fun y => Φ (-t, y)) '' V) p ⊓ tangent V p = ⊥ ∧
        HasMaslovDegree Y p (tangent ((fun y => Φ (-t, y)) '' V) p) (θ' p) (tangent V p) (θ p)
          (i p) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have hΨ := hΦ.reverse
  obtain ⟨Θ, hΘ, hΘ0, hΘV⟩ := hΨ.exists_isGradedLagrangian_image h hd hf.contDiff.neg hη hV hVc
  have hfix (p) (hp : p ∈ P) (t : ℝ) : Φ (t, p) = p :=
    hΦ.eq_of_hasDerivAt (c := fun _ => p) (fun _ => hV.1 (hf.subset hp)) (fun t => by
      rw [hf.fderiv_eq_zero p hp, map_zero]
      exact hasDerivAt_const t p) t
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p ∈ P, |Θ p t - θ p| < 1 / 2 := by
    refine hf.finite.eventually_all.2 fun p hp => ?_
    have h1 : ContinuousWithinAt (fun t => |Θ p t - θ p|) (Icc 0 1) 0 :=
      ((hΘ.comp (f := fun t => (p, t)) (by fun_prop) fun t ht => ⟨hf.subset hp, ht⟩) 0 h0).sub
        continuousWithinAt_const |>.abs
    refine (h1.eventually (gt_mem_nhds ?_)).filter_mono
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT one_pos))
    simp [hΘ0 p (hf.subset hp)]
  filter_upwards [hf.neg.eventually_push h hV.1 hV.2.1 hVc hV.2.2.1 hΨ.contDiff hΨ.zero hΨ.add
    hΨ.fderiv_apply hK hVK, hnear, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t ⟨h1, h2, h3⟩ h4 ht ht1
  have hVt := hΘV t ⟨(mem_Ioi.1 ht).le, ht1.le⟩
  refine ⟨_, hVt, (inter_comm _ _).trans h1, fun p hp => ⟨inf_comm (tangent V p) _ ▸ h2 p hp, ?_⟩⟩
  have hpV := hf.subset hp
  have hpt : p ∈ (fun y => Φ (-t, y)) '' V := ⟨p, hpV, hfix p hp _⟩
  have hker : (fderiv ℂ G p).ker.restrictScalars ℝ = tangent Y p :=
    Submodule.ext fun v => (h.mem_tangent_iff (hV.1 hpV)).symm
  obtain ⟨k, hk⟩ := exists_hasMaslovDegree (h.finrank_ker hd (hV.1 hpV)) hker
    (Submodule.span_mono (tangentConeAt_mono hV.1)) (Submodule.span_mono (tangentConeAt_mono hVt.1))
    (hV.2.2.1 p hpV) (hVt.2.2.1 p hpt) (h2 p hp) (hV.2.2.2.2.2 p hpV) (hVt.2.2.2.2.2 p hpt)
  have h5 := h3 p hp _ _ k (by simpa [hfix p hp] using h4 p hp) hk
  have h6 : (finrank ℝ (tangent V p) - k : ℤ) = i p := by
    rw [h5, Nat.cast_sub (hf.hasIndex p hp).neg.1]
    exact sub_sub_cancel _ _
  exact h6 ▸ hk.swap

section

open HeegaardFloer
open scoped Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} (hι : IsKahlerEmbedding (d := d) ι)
include hι

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- **The velocity of the flow on a manifold** is the Hamiltonian vector field. -/
theorem _root_.SeidelSmith.IsLevelFlow.symplecticForm_velocity (hΦ : IsLevelFlow G (range ι) H Φ)
    (hY : IsRegularFibre G (range ι)) (hH : ContDiff ℝ ∞ H) {F : ℝ → M → M}
    (hFΦ : ∀ t x, ι (F t x) = Φ (t, ι x)) {X : M → Fin d → ℂ}
    (hX : ∀ t x, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => F t x) t
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (X (F t x)))) (x : M)
    (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    symplecticForm (derivAt ι x (X x)) (derivAt ι x a) = derivAt (H ∘ ι) x a := by
  have h0 : F 0 x = x := hι.1.isEmbedding.injective (by rw [hFΦ, hΦ.zero])
  have h1 : derivAt ι x (X x) = hamiltonianField G (ι x) (fderiv ℝ H (ι x)) := by
    have h2 := mfderiv_comp (0 : ℝ) ((hι.1.contMDiff (F 0 x)).mdifferentiableAt (by simp))
      (hX 0 x).mdifferentiableAt
    have h3 := (hΦ.hasDerivAt 0 (ι x)).hasFDerivAt.hasMFDerivAt.mfderiv
    rw [(hX 0 x).mfderiv, show (ι ∘ fun t => F t x) = fun t => Φ (t, ι x) from
      funext fun t => hFΦ t x, h3, hΦ.zero] at h2
    have h4 : derivAt ι (F 0 x) (X (F 0 x)) = fderiv ℝ Φ (0, ι x) (1, 0) :=
      (congrArg (derivAt ι (F 0 x)) (one_smul ℝ (X (F 0 x))).symm).trans
        ((DFunLike.congr_fun h2 (1 : ℝ)).symm.trans (one_smul ℝ _))
    rwa [h0, hΦ.fderiv_apply _ (mem_range_self x)] at h4
  have h2 : HasMFDerivAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) (H ∘ ι) x
      ((fderiv ℝ H (ι x)).comp (differentialAt (d := d) ι x)) :=
    ((hH.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt).comp x
      ((hι.1.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h1, derivAt, derivAt, h2.mfderiv]
  exact im_inner_hamiltonianField ((hY.mem_tangent_iff (mem_range_self x)).1
    (differentialAt_mem_tangent_range hι x a))

end

section Planes

open HeegaardFloer
open scoped Manifold

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {V P : Set (PlaneSpace E N)}
  {θ H : PlaneSpace E N → ℝ} {i : PlaneSpace E N → ℕ} {Φ : ℝ × PlaneSpace E N → PlaneSpace E N}
  {F : ℝ → M × (Fin N → ℂ) → M × (Fin N → ℂ)} {s R : ℝ}

/-- Small rotations carry points off the lines with real squares. -/
theorem im_exp_mul_sq_ne_zero {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) {e a : ℂ} (h0 : e * a ^ 2 ≠ 0)
    (h : (e * a ^ 2).im = 0) : (e * (Complex.exp (t * Complex.I) * a) ^ 2).im ≠ 0 := by
  have h1 : e * (Complex.exp (t * Complex.I) * a) ^ 2 =
      Complex.exp ((2 * t : ℝ) * Complex.I) * (e * a ^ 2) := by
    rw [mul_pow, ← Complex.exp_nat_mul, mul_left_comm]
    push_cast
    ring_nf
  rw [h1, Complex.mul_im, h, mul_zero, zero_add, Complex.exp_ofReal_mul_I_im]
  exact mul_ne_zero (Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
    (by linarith [ht.2, Real.pi_gt_three])).ne' fun h2 => h0 (Complex.ext h2 h)

/-- **A submanifold over the planes and its push backwards.** -/
theorem eventually_push_planes (hY : IsRegularFibre G (range ι))
    (hι : IsKahlerEmbedding (d := d) ι) (hd : finrank ℂ E = d + finrank ℂ W) (hs : 0 < s)
    (hη : IsVolumeFormOn (range ι) η)
    (hV : IsGradedLagrangian (overPlanes (range ι) N) (planeVolume N η) V θ) (hVc : IsClosed V)
    (hVb : Bornology.IsBounded (WithLp.fst '' V))
    {e : ℂ} (he : e ≠ 0) (hVa : ∀ p ∈ V, ∀ k, s * R ≤ ‖p.snd k‖ → (e * (p.snd k) ^ 2).im = 0)
    (hf : IsMorseOn V H P i)
    (hΦ : IsLevelFlow (fun p : PlaneSpace E N => G p.fst) (overPlanes (range ι) N) H Φ)
    (hFΦ : ∀ t p, planesEmbedding s N ι (F t p) = Φ (t, planesEmbedding s N ι p))
    {C : Set M} {S : Set ℂ} (hF : IsPlaneFlow (d := d) (planesEmbedding s N ι) C S R 1 F) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∃ g : M × (Fin N → ℂ) → ℝ,
      IsStraightPair (d := d + N) (F (-σ) '' (planesEmbedding s N ι ⁻¹' V))
        (planesEmbedding s N ι ⁻¹' V) ∧
      F (-σ) '' (planesEmbedding s N ι ⁻¹' V) ∩ planesEmbedding s N ι ⁻¹' V =
        planesEmbedding s N ι ⁻¹' P ∧
      StripIndex.IsPhasedPair (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι)
        (planeVolume N η)) (F (-σ) '' (planesEmbedding s N ι ⁻¹' V)) (planesEmbedding s N ι ⁻¹' V) g
          (θ ∘ planesEmbedding s N ι) ∧
      HasDegrees (d := d + N) (F (-σ) '' (planesEmbedding s N ι ⁻¹' V))
        (planesEmbedding s N ι ⁻¹' V) g (θ ∘ planesEmbedding s N ι)
          fun p => i (planesEmbedding s N ι p) := by
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have hη' := isVolumeFormOn_planeVolume (N := N) hη
  have hr := range_planesEmbedding (N := N) (ι := ι) hs.ne'
  set κ : M × (Fin N → ℂ) → PlaneSpace E N := planesEmbedding s N ι with hκ_def
  have hκ : IsKahlerEmbedding (d := d + N) κ := isKahlerEmbedding_planesEmbedding hs hι
  have hVκ : V ⊆ range κ := hV.1.trans hr.ge
  have hd' : finrank ℂ (PlaneSpace E N) = d + N + finrank ℂ W := by
    rw [(WithLp.linearEquiv 2 ℂ _).finrank_eq, finrank_prod, finrank_euclideanSpace_fin, hd]
    omega
  obtain ⟨ρ, hρ⟩ := hVb.exists_norm_le
  have hsnd (p : M × (Fin N → ℂ)) (k : Fin N) : (κ p).snd k = (s : ℂ) * p.2 k := rfl
  have hK : IsCompact (κ '' planeBox N ι ρ (max R 0)) :=
    (isCompact_planeBox hιc).image hκ.1.contMDiff.continuous
  have hVK : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ y ∈ V, Φ (-t, y) ∈ V → y ∈ κ '' planeBox N ι ρ (max R 0) := by
    intro t ht y hy hty
    obtain ⟨⟨x, ζ⟩, rfl⟩ := hVκ hy
    refine mem_image_of_mem κ ⟨hρ _ (mem_image_of_mem WithLp.fst hy), fun k => ?_⟩
    by_contra! hk
    have h0 : (s : ℂ) * ζ k ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hs.ne')
      (norm_pos_iff.1 ((le_max_right R 0).trans_lt hk))
    have hk' : s * R ≤ ‖(s : ℂ) * ζ k‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
      exact mul_le_mul_of_nonneg_left ((le_max_left R 0).trans hk.le) hs.le
    have h1 : (e * (s * ζ k) ^ 2).im = 0 := hVa _ hy k hk'
    have h2 : (Φ (-t, κ (x, ζ))).snd k = Complex.exp (t * Complex.I) * (s * ζ k) := by
      rw [← hFΦ, hsnd, hF.snd_eq_exp (-t) (x, ζ) k ((le_max_left R 0).trans_lt hk).le,
        mul_left_comm]
      simp
    have h3 := hVa _ hty k (by
      rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hk')
    rw [h2] at h3
    exact im_exp_mul_sq_ne_zero ht (mul_ne_zero he (pow_ne_zero 2 h0)) h1 h3
  filter_upwards [hf.eventually_push_back hΦ (hY.overPlanes N) hd' hη' hV hVc hK hVK] with σ
    ⟨θ', h1, h2, h3⟩
  have hpush : F (-σ) '' (κ ⁻¹' V) = κ ⁻¹' ((fun y => Φ (-σ, y)) '' V) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨κ p, hp, (hFΦ _ _).symm⟩
    · rintro ⟨y, hy, hyq⟩
      obtain ⟨p, rfl⟩ := hVκ hy
      exact ⟨p, hy, hκ.1.isEmbedding.injective ((hFΦ _ _).trans hyq)⟩
  rw [hpush]
  rw [← hr] at hη' h1 hV h3
  have : FiniteDimensional ℝ (PlaneSpace E N) := FiniteDimensional.complexToReal _
  exact ⟨θ' ∘ κ, isStraightPair_preimage hκ h1.2.1 hV.2.1 h1.1 hV.1 fun p hp => (h3 p (h2 ▸ hp)).1,
    by rw [← preimage_inter, h2],
    isPhasedPair_pullbackVolume hκ hη' h1.2.2.2.2 hV.2.2.2.2, fun x hx =>
      exists_isEndBasis_of_hasMaslovDegree hκ h1.2.1 hV.2.1 h1.1 hV.1 hx (h3 _ (h2 ▸ hx)).2⟩

end Planes

end SymplecticKhovanov
