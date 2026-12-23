/-
The gap of connections with small curvature on a closed manifold with circles.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleBound
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Hessian
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.ClosedPoincare

/-!
# The gap on closed manifolds with circles

Let a motion of a closed connected framed manifold preserve the frame and lead after the time one to
an element `g` of the group of a twist, which anticommutes with another element in the twist.  Then
all connections of small curvature bound twisted functions by their covariant derivatives, with the
same constant.  For the holonomies round the circles are nearly parallel, so they are nearly
imaginary by the inequality of Poincaré.  The component of a function along them changes its sign,
and the rest does not commute with them.

## Main definition

* `FurtherProofs.PropertyP.IsFrameCircle`: the motions.

## Main result

* `FurtherProofs.PropertyP.IsFrameCircle.exists_lintegral_le`: the bound.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The parts of an imaginary quaternion along a unit quaternion and across it. -/
theorem norm_sq_eq_of_norm_eq_one {f n : ℍ[ℝ]} (hf : f.re = 0) (hn : ‖n‖ = 1) :
    ‖f‖ ^ 2 = 4⁻¹ * ‖f - n * f * n⁻¹‖ ^ 2 + ⟪f, n⟫ ^ 2 + n.re ^ 2 * ‖f‖ ^ 2 := by
  have h0 : n ≠ 0 := norm_ne_zero_iff.1 (by simp [hn])
  have h1 : ‖f - n * f * n⁻¹‖ = ‖f * n - n * f‖ := by
    have h1 : f - n * f * n⁻¹ = (f * n - n * f) * n⁻¹ := by
      rw [sub_mul, mul_assoc f, mul_inv_cancel₀ h0, mul_one]
    rw [h1, norm_mul, norm_inv, hn, inv_one, mul_one]
  have h2 : n.re ^ 2 + n.imI ^ 2 + n.imJ ^ 2 + n.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hn, mul_one]
  have h3 : ∀ a : ℍ[ℝ], ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := fun a => by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, sq]
  have h4 : ⟪f, n⟫ = f.imI * n.imI + f.imJ * n.imJ + f.imK * n.imK := by
    rw [Quaternion.inner_def]
    simp [hf]
  rw [h1, h3, h3, h4]
  simp [hf]
  linear_combination (-(f.imI ^ 2 + f.imJ ^ 2 + f.imK ^ 2)) * h2

theorem ofReal_sum_norm_sq {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] (v : ι → V) :
    ENNReal.ofReal (∑ i, ‖v i‖ ^ 2) = ∑ i, ‖v i‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- The motion `Θ` of the manifold preserves the frame `e` and commutes with the group.  Its
velocity has the components `c`, and it leads after the time one to the element `g`. -/
structure IsFrameCircle [Fintype ι] (e : ι → (x : M) → TangentSpace I x) (c : ι → M → ℝ) (g : G)
    (Θ : ℝ → M → M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun z : ℝ × M => Θ z.1 z.2
  continuous_velocity (k : ι) : Continuous (c k)
  zero (x : M) : Θ 0 x = x
  one (x : M) : Θ 1 x = g • x
  neg (s : ℝ) (x : M) : Θ (-s) (Θ s x) = x
  smul (k : G) (s : ℝ) (x : M) : Θ s (k • x) = k • Θ s x
  mfderiv_time (s : ℝ) (x : M) :
    mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) s (1 : ℝ) = ∑ k, c k (Θ s x) • e k (Θ s x)
  mfderiv_frame (i : ι) (s : ℝ) (x : M) : mfderiv I I (Θ s) x (e i x) = e i (Θ s x)

namespace IsFrameCircle

variable [Fintype ι] {c : ι → M → ℝ} {g : G} {Θ : ℝ → M → M} (hΘ : IsFrameCircle e c g Θ)
include hΘ

theorem contMDiff_apply (s : ℝ) : ContMDiff I I ∞ (Θ s) :=
  hΘ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M]

/-- The motion preserves the volume. -/
theorem measurePreserving (s : ℝ) : MeasurePreserving (Θ s) (frameVolume e) (frameVolume e) := by
  let Ψ : M ≃ₜ M :=
    { toFun := Θ s
      invFun := Θ (-s)
      left_inv := hΘ.neg s
      right_inv := fun x => by
        have h := hΘ.neg (-s) x
        rwa [neg_neg] at h
      continuous_toFun := (hΘ.contMDiff_apply s).continuous
      continuous_invFun := (hΘ.contMDiff_apply (-s)).continuous }
  have h1 : IsFrameIdentification e e Ψ.toOpenPartialHomeomorph :=
    ⟨(hΘ.contMDiff_apply s).contMDiffOn, (hΘ.contMDiff_apply (-s)).contMDiffOn,
      fun x _ i => hΘ.mfderiv_frame i s x⟩
  have h2 := h1.map_restrict
  simp only [Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_target,
    Measure.restrict_univ] at h2
  exact ⟨(hΘ.contMDiff_apply s).continuous.measurable, h2⟩

/-- Means along the circles. -/
theorem integral_sq_le_of_mean (he : IsLocalFrameOn I E ∞ e univ) {F f : M → ℝ} (hF : Continuous F)
    (hf : Continuous f) (hfF : ∀ x, |f x| ≤ ∫ s in (0 : ℝ)..1, F (Θ s x)) :
    ∫ x, f x ^ 2 ∂frameVolume e ≤ ∫ x, F x ^ 2 ∂frameVolume e := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  have h1 : ∀ {u : M → ℝ}, Continuous u →
      ENNReal.ofReal (∫ x, u x ^ 2 ∂frameVolume e) = ∫⁻ x, ‖u x‖ₑ ^ 2 ∂frameVolume e :=
    fun {u} hu => by
    have h : Continuous fun x => u x ^ 2 := hu.pow 2
    rw [ofReal_integral_eq_lintegral_ofReal (h.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun x => sq_nonneg _)]
    refine lintegral_congr fun x => ?_
    rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]
  have h2 := lintegral_sq_mean_le (μ := frameVolume e) isOpen_univ
    hΘ.contMDiff.continuous.continuousOn (fun s => by simpa using hΘ.measurePreserving s) hF
  simp only [Measure.restrict_univ] at h2
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => sq_nonneg _), h1 hf, h1 hF]
  refine (lintegral_mono fun x => pow_le_pow_left₀ zero_le ?_ 2).trans h2
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((hfF x).trans (le_abs_self _))

/-- **The holonomies round the circles.**  Their covariant derivatives are bounded by the curvature,
and functions commute with them up to their covariant derivatives. -/
theorem exists_holonomy (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ B, IsConnection I q B → ∃ n : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ n ∧
      (∀ x, ‖n x‖ = 1) ∧
      (∀ k, q k * q g = -(q g * q k) → ∀ x, n (k • x) = -(q k * n x * (q k)⁻¹)) ∧
      ∫ x, ∑ i, ‖covDeriv e B n i x‖ ^ 2 ∂frameVolume e ≤
        K * ∫ x, ∑ i, ∑ k, ‖curvature he B k i x‖ ^ 2 ∂frameVolume e ∧
      ∀ f, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → IsTwisted q f →
        ∫ x, ‖f x - n x * f x * (n x)⁻¹‖ ^ 2 ∂frameVolume e ≤
          K * ∫ x, ∑ k, ‖covDeriv e B f k x‖ ^ 2 ∂frameVolume e := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  obtain ⟨K, hK⟩ := (HasCompactSupport.of_compactSpace fun x => ∑ k, c k x ^ 2
    ).exists_bound_of_continuous (continuous_finsetSum _ fun k _ =>
      (hΘ.continuous_velocity k).pow 2)
  have hint : ∀ {u : M → ℝ}, Continuous u → Integrable u (frameVolume e) := fun hu =>
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : ∀ {u : M → ℍ[ℝ]}, Continuous u → Continuous fun x => ‖u x‖ ^ 2 := fun hu =>
    hu.norm.pow 2
  have hcs : ∀ (a : ι → ℍ[ℝ]) (x : M),
      ‖∑ k, c k x • a k‖ ^ 2 ≤ |K| * ∑ k, ‖a k‖ ^ 2 := fun a x => by
    have h1 : ‖∑ k, c k x • a k‖ ≤ ∑ k, |c k x| * ‖a k‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ => by
        rw [norm_smul, Real.norm_eq_abs])
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun k _ => sq_nonneg _)))
    simp only [sq_abs]
    exact (le_abs_self _).trans ((hK x).trans (le_abs_self K))
  refine ⟨|K|, abs_nonneg K, fun B hB => ?_⟩
  obtain ⟨n, hn, hn1, hcov, hnk, hf⟩ := exists_holonomy_of_velocity he ht isOpen_univ
    hΘ.contMDiff.contMDiffOn (fun x _ => hΘ.zero x) (fun x _ => hΘ.one x)
    (fun k s x _ => hΘ.smul k s x) (fun s x _ => hΘ.mfderiv_time s x) hB
  rw [contMDiffOn_univ] at hn
  have hBs := fun i => (hB i).1
  refine ⟨n, hn, fun x => hn1 x trivial, fun k hk x => ?_, ?_, fun f hfs hfq => ?_⟩
  · rw [hnk k (-1) (by rw [hk, neg_one_smul]) x trivial, neg_one_smul]
  · have h1 : ∀ i x s, orbitCurvature he Θ c B i x s =
        ∑ k, c k (Θ s x) • curvature he B k i (Θ s x) := fun i x s => by
      classical
      simp only [orbitCurvature, hΘ.mfderiv_frame, he.coeff_self (mem_univ _), mul_ite, mul_one,
        mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 : ∀ i k, Continuous (curvature he B k i) := fun i k =>
      (contMDiff_curvature he hBs k i).continuous
    have h3 : ∀ i, Continuous (covDeriv e B n i) := fun i =>
      (contMDiff_covDeriv he hBs hn i).continuous
    rw [integral_finsetSum _ fun i _ => hint (hsq (h3 i)),
      integral_finsetSum _ fun i _ => hint (continuous_finsetSum _ fun k _ => hsq (h2 i k)),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← integral_const_mul]
    have h4 : Continuous fun y => ∑ k, c k y • curvature he B k i y :=
      continuous_finsetSum _ fun k _ => (hΘ.continuous_velocity k).smul (h2 i k)
    refine (hΘ.integral_sq_le_of_mean he h4.norm (h3 i).norm fun x => ?_).trans
      (integral_mono (hint (hsq h4)) (hint ((continuous_finsetSum _ fun k _ =>
        hsq (h2 i k)).const_mul _)) fun x => hcs _ x)
    rw [abs_norm]
    simpa only [h1] using hcov x trivial i
  · have h2 : ∀ k, Continuous (covDeriv e B f k) := fun k =>
      (contMDiff_covDeriv he hBs hfs k).continuous
    have h4 : Continuous fun y => ∑ k, c k y • covDeriv e B f k y :=
      continuous_finsetSum _ fun k _ => (hΘ.continuous_velocity k).smul (h2 k)
    have h5 : Continuous fun x => ‖f x - n x * f x * (n x)⁻¹‖ :=
      (hfs.continuous.sub ((hn.continuous.mul hfs.continuous).mul (hn.continuous.inv₀ fun x =>
        norm_ne_zero_iff.1 (by simp [hn1 x trivial])))).norm
    rw [← integral_const_mul]
    refine (hΘ.integral_sq_le_of_mean he h4.norm h5 fun x => ?_).trans
      (integral_mono (hint (hsq h4)) (hint ((continuous_finsetSum _ fun k _ =>
        hsq (h2 k)).const_mul _)) fun x => hcs _ x)
    rw [abs_norm]
    exact hf f hfs (hfq g) x trivial

end IsFrameCircle

section Estimate

variable {B : ι → M → ℍ[ℝ]} {f n : M → ℍ[ℝ]}

/-- The length of a function, smoothed where it vanishes, and the function divided by it. -/
private theorem exists_length (hB : IsConnection I q B) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) :
    ∃ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u ∧ (∀ x, 1 ≤ u x ∧ u x ^ 2 = 1 + ‖f x‖ ^ 2) ∧
      (∀ i x, |frameDeriv e i u x| ≤ ‖covDeriv e B f i x‖) ∧
      ∀ i x, ‖covDeriv e B (fun x => (u x)⁻¹ • f x) i x‖ ≤ 2 * ‖covDeriv e B f i x‖ := by
  set u : M → ℝ := fun x => √(1 + ‖f x‖ ^ 2) with hu
  have hus : ContMDiff I 𝓘(ℝ) ∞ u :=
    (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun v => by positivity :
      ContDiff ℝ ∞ fun v : ℍ[ℝ] => √(1 + ‖v‖ ^ 2)).contMDiff).comp hf
  have hu2 : ∀ x, u x ^ 2 = 1 + ‖f x‖ ^ 2 := fun x => Real.sq_sqrt (by positivity)
  have hu1 : ∀ x, 1 ≤ u x := fun x => Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have hfu : ∀ x, ‖f x‖ ≤ u x := fun x => Real.le_sqrt_of_sq_le (by linarith)
  have hud : ∀ x, MDifferentiableAt I 𝓘(ℝ) u x := fun x => hus.mdifferentiableAt (by simp)
  have hfd : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x := fun x => hf.mdifferentiableAt (by simp)
  have h1 : ∀ i x, u x * frameDeriv e i u x = ⟪f x, covDeriv e B f i x⟫ := fun i x => by
    have h1 := frameDeriv_fun_mul e i (hud x) (hud x)
    have h2 : (fun y => u y * u y) = fun y => (1 : ℝ) + ⟪f y, f y⟫ := funext fun y => by
      rw [← sq, hu2, real_inner_self_eq_norm_sq]
    have h3 : MDifferentiableAt I 𝓘(ℝ) (fun y => ⟪f y, f y⟫) x :=
      (contMDiff_bilin (innerSL ℝ) hf hf).mdifferentiableAt (by simp)
    rw [h2, frameDeriv_fun_add e i mdifferentiableAt_const h3, frameDeriv_fun_const,
      frameDeriv_fun_inner ((hB i).2.1 x) (hfd x) (hfd x), real_inner_comm] at h1
    linarith
  have h2 : ∀ i x, |frameDeriv e i u x| ≤ ‖covDeriv e B f i x‖ := fun i x => by
    have h0 : 0 < u x := one_pos.trans_le (hu1 x)
    have h2 := abs_real_inner_le_norm (f x) (covDeriv e B f i x)
    rw [← h1, abs_mul, abs_of_pos h0] at h2
    refine le_of_mul_le_mul_left (h2.trans ?_) h0
    exact mul_le_mul_of_nonneg_right (hfu x) (norm_nonneg _)
  refine ⟨u, hus, fun x => ⟨hu1 x, hu2 x⟩, h2, fun i x => ?_⟩
  have h0 : ∀ y, u y ≠ 0 := fun y => (one_pos.trans_le (hu1 y)).ne'
  set w : M → ℍ[ℝ] := fun x => (u x)⁻¹ • f x
  have hw : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) w x :=
    ((hus.inv₀ h0).smul hf).mdifferentiableAt (by simp)
  have h3 : f = fun y => u y • w y := funext fun y => (smul_inv_smul₀ (h0 y) _).symm
  have h4 := covDeriv_fun_smul (e := e) B (hud x) hw i
  rw [← h3] at h4
  have h5 : ‖w x‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (zero_le_one.trans (hu1 x)),
      inv_mul_le_iff₀ (one_pos.trans_le (hu1 x)), mul_one]
    exact hfu x
  calc ‖covDeriv e B w i x‖ ≤ u x * ‖covDeriv e B w i x‖ :=
        le_mul_of_one_le_left (norm_nonneg _) (hu1 x)
    _ = ‖covDeriv e B f i x - frameDeriv e i u x • w x‖ := by
        rw [h4, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hu1 x))]
    _ ≤ ‖covDeriv e B f i x‖ + ‖covDeriv e B f i x‖ * 1 := by
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (h2 i x) h5 (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [Fintype ι]

/-- A function with small covariant derivatives which nearly commutes with a nearly parallel unit
quaternion is bounded, if the latter changes its sign. -/
private theorem integral_norm_sq_le_of_small [Nonempty M] (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ u : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ u → ∫ x, u x ^ 2 ∂frameVolume e ≤
      P * (∫ x, ∑ i, frameDeriv e i u x ^ 2 ∂frameVolume e + (∫ x, u x ∂frameVolume e) ^ 2))
    (hB : IsConnection I q B) (hn : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ n) (hn1 : ∀ x, ‖n x‖ = 1) {h : G}
    (hnh : ∀ x, n (h • x) = -(q h * n x * (q h)⁻¹)) (hf : IsTwistedTest I q f)
    (hs : 4⁻¹ * ∫ x, ‖f x - n x * f x * (n x)⁻¹‖ ^ 2 ∂frameVolume e +
      P * (8 * ∫ x, ∑ i, ‖covDeriv e B f i x‖ ^ 2 ∂frameVolume e +
        3 * ∫ x, ∑ i, ‖covDeriv e B n i x‖ ^ 2 ∂frameVolume e) ≤ (frameVolume e).real univ / 2) :
    ∫ x, ‖f x‖ ^ 2 ∂frameVolume e ≤
      10 * P * ∫ x, ∑ i, ‖covDeriv e B f i x‖ ^ 2 ∂frameVolume e +
        8 * (frameVolume e).real univ := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  set μ := frameVolume e
  set V := μ.real univ
  have hV : 0 < V := measureReal_univ_pos
  have hint : ∀ {u : M → ℝ}, Continuous u → Integrable u μ := fun hu =>
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsq : ∀ {u : M → ℝ}, Continuous u → Integrable (fun x => u x ^ 2) μ := fun hu =>
    hint (hu.pow 2)
  have hodd : ∀ φ : M → ℝ, (∀ x, φ (h • x) = -φ x) → ∫ x, φ x ∂μ = 0 := fun φ hφ => by
    have h1 := (ht.measurePreserving h).integral_comp (ht.homeomorph h).measurableEmbedding φ
    simp only [hφ, integral_neg] at h1
    linarith
  obtain ⟨u, hus, hu, hud, hwd⟩ := exists_length (e := e) hB hf.contMDiff
  have hu0 : ∀ x, u x ≠ 0 := fun x => (one_pos.trans_le (hu x).1).ne'
  set N := fun x => ∑ i, ‖covDeriv e B f i x‖ ^ 2
  set L := fun x => ∑ i, ‖covDeriv e B n i x‖ ^ 2
  have hN : Continuous N := continuous_finsetSum _ fun i _ =>
    (contMDiff_covDeriv he (fun i => (hB i).1) hf.contMDiff i).continuous.norm.pow 2
  have hL : Continuous L := continuous_finsetSum _ fun i _ =>
    (contMDiff_covDeriv he (fun i => (hB i).1) hn i).continuous.norm.pow 2
  have hd : ∀ {u : M → ℝ}, ContMDiff I 𝓘(ℝ) ∞ u →
      Integrable (fun x => ∑ i, frameDeriv e i u x ^ 2) μ := fun hu =>
    hint (continuous_finsetSum _ fun i _ => (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hu (by simp)).pow 2)
  -- the real part of the quaternion
  set r : M → ℝ := fun x => realPart (n x)
  have hrs : ContMDiff I 𝓘(ℝ) ∞ r := realPart.contDiff.comp_contMDiff hn
  have hr : ∫ x, r x ^ 2 ∂μ ≤ P * ∫ x, L x ∂μ := by
    have h1 := hP r hrs
    rw [hodd r fun x => by
      have h2 : (q h * n x * (q h)⁻¹).re = (n x).re := by
        rw [re_mul_comm, inv_mul_cancel_left₀ (ht.ne_zero h)]
      simp only [r, hnh, realPart_apply, Quaternion.re_neg, h2], zero_pow two_ne_zero,
      add_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (integral_mono (hd hrs) (hint hL) fun x =>
      Finset.sum_le_sum fun i _ => ?_) hP0)
    have h2 : frameDeriv e i r x = (covDeriv e B n i x).re := by
      refine (frameDeriv_clm_apply e i realPart (hn.mdifferentiableAt (by simp))).trans ?_
      rw [covDeriv, Ring.lie_def, Quaternion.re_add, Quaternion.re_sub, re_mul_comm, sub_self,
        add_zero, realPart_apply]
    rw [h2, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_le_norm _) 2
  -- the component of the function
  set w : M → ℍ[ℝ] := fun x => (u x)⁻¹ • f x
  have hw : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w := (hus.inv₀ hu0).smul hf.contMDiff
  have hw1 : ∀ x, ‖w x‖ ^ 2 = 1 - (u x)⁻¹ ^ 2 := fun x => by
    have h1 := (hu x).2
    rw [norm_smul, norm_inv, Real.norm_eq_abs, mul_pow, inv_pow, sq_abs, inv_pow,
      eq_sub_of_add_eq' h1.symm, mul_sub, inv_mul_cancel₀ (pow_ne_zero 2 (hu0 x)), mul_one]
  set ψ : M → ℝ := fun x => ⟪w x, n x⟫
  have hψs : ContMDiff I 𝓘(ℝ) ∞ ψ := contMDiff_bilin (innerSL ℝ) hw hn
  have hψ : ∫ x, ψ x ^ 2 ∂μ ≤ P * (8 * ∫ x, N x ∂μ + 2 * ∫ x, L x ∂μ) := by
    have h1 := hP ψ hψs
    rw [hodd ψ fun x => by
      have h2 : u (h • x) = u x := by
        rw [← sq_eq_sq₀ (zero_le_one.trans (hu _).1) (zero_le_one.trans (hu _).1), (hu _).2,
          (hu _).2, hf.isTwisted h x, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one,
          one_mul, mul_one]
      have h3 := inner_conj (u := (q h)⁻¹) (by rw [norm_inv, ht.norm_eq_one, inv_one]) (f x) (n x)
      rw [inv_inv] at h3
      simp only [ψ, w, h2, hf.isTwisted h x, hnh, inner_neg_right, real_inner_smul_left, h3,
        mul_neg], zero_pow two_ne_zero, add_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hP0)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((hint hN).const_mul _)
      ((hint hL).const_mul _)]
    refine integral_mono (hd hψs) (((hint hN).const_mul _).add ((hint hL).const_mul _)) fun x => ?_
    simp only [N, L, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h2 : |frameDeriv e i ψ x| ≤ 2 * ‖covDeriv e B f i x‖ + ‖covDeriv e B n i x‖ := by
      rw [frameDeriv_fun_inner ((hB i).2.1 x) (hw.mdifferentiableAt (by simp))
        (hn.mdifferentiableAt (by simp))]
      refine (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans ?_)
        ((abs_real_inner_le_norm _ _).trans ?_))
      · rw [hn1, mul_one]
        exact hwd i x
      · refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [← sq_le_one_iff₀ (norm_nonneg _), hw1]
        exact sub_le_self _ (sq_nonneg _)
    rw [← sq_abs]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) h2 2,
      sq_nonneg (2 * ‖covDeriv e B f i x‖ - ‖covDeriv e B n i x‖)]
  have hui : Continuous fun x => (u x)⁻¹ := hus.continuous.inv₀ hu0
  have hv : V / 2 ≤ ∫ x, (u x)⁻¹ ^ 2 ∂μ := by
    have h0 : Continuous fun x => ‖f x - n x * f x * (n x)⁻¹‖ ^ 2 :=
      ((hf.contMDiff.continuous.sub ((hn.continuous.mul hf.contMDiff.continuous).mul
        (hn.continuous.inv₀ fun x => norm_ne_zero_iff.1 (by simp [hn1 x])))).norm).pow 2
    have h2 : Integrable (fun x => ψ x ^ 2 + r x ^ 2) μ :=
      (hsq hψs.continuous).add (hsq hrs.continuous)
    have h1 : ∫ x, (1 - (u x)⁻¹ ^ 2) ∂μ ≤
        ∫ x, (4⁻¹ * ‖f x - n x * f x * (n x)⁻¹‖ ^ 2 + (ψ x ^ 2 + r x ^ 2)) ∂μ :=
      integral_mono ((integrable_const _).sub (hsq hui)) (((hint h0).const_mul _).add h2)
        fun x => by
      have h3 := norm_sq_eq_of_norm_eq_one (f := w x) (n := n x)
        (by simp [w, hf.re_eq_zero x]) (hn1 x)
      have h4 : w x - n x * w x * (n x)⁻¹ = (u x)⁻¹ • (f x - n x * f x * (n x)⁻¹) := by
        simp only [w, mul_smul_comm, smul_mul_assoc, smul_sub]
      have h5 : (u x)⁻¹ ^ 2 ≤ 1 :=
        pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans (hu x).1)) (inv_le_one_of_one_le₀ (hu x).1)
      rw [h4, hw1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h3
      change 1 - (u x)⁻¹ ^ 2 ≤ _
      rw [h3, add_assoc]
      refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) h5)
        (by norm_num)) (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg _)
        (sub_le_self _ (sq_nonneg _))))
    rw [integral_sub (integrable_const _) (hsq hui), integral_const, smul_eq_mul, mul_one,
      integral_add ((hint h0).const_mul _) h2, integral_add (hsq hψs.continuous)
      (hsq hrs.continuous), integral_const_mul] at h1
    linarith
  -- the length is nearly constant
  set m := (∫ x, u x ∂μ) / V
  have hum : ContMDiff I 𝓘(ℝ) ∞ fun x => u x - m := hus.sub contMDiff_const
  have hg : ∫ x, (u x - m) ^ 2 ∂μ ≤ P * ∫ x, N x ∂μ := by
    have h1 := hP _ hum
    rw [integral_sub (hint hus.continuous) (integrable_const _), integral_const, smul_eq_mul,
      mul_div_cancel₀ _ hV.ne', sub_self, zero_pow two_ne_zero, add_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (integral_mono (hd hum) (hint hN) fun x =>
      Finset.sum_le_sum fun i _ => ?_) hP0)
    have h2 := frameDeriv_fun_add e i (hum.mdifferentiableAt (x := x) (by simp))
      (mdifferentiableAt_const (c := m))
    simp only [sub_add_cancel, frameDeriv_fun_const, add_zero] at h2
    rw [← h2, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hud i x) 2
  have hm : m ^ 2 * V ≤ 4 * V + 4 * (P * ∫ x, N x ∂μ) := by
    have h1 : ∫ x, m ^ 2 * (u x)⁻¹ ^ 2 ∂μ ≤ ∫ x, (2 + 2 * (u x - m) ^ 2) ∂μ :=
      integral_mono ((hsq hui).const_mul _)
        ((integrable_const _).add ((hsq hum.continuous).const_mul _)) fun x => by
      have h2 : m * (u x)⁻¹ = 1 - (u x - m) * (u x)⁻¹ := by
        rw [sub_mul, mul_inv_cancel₀ (hu0 x), sub_sub_cancel]
      have h3 : (u x)⁻¹ ^ 2 ≤ 1 :=
        pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans (hu x).1)) (inv_le_one_of_one_le₀ (hu x).1)
      change m ^ 2 * (u x)⁻¹ ^ 2 ≤ 2 + 2 * (u x - m) ^ 2
      rw [← mul_pow, h2]
      nlinarith [sq_nonneg (1 + (u x - m) * (u x)⁻¹), mul_le_of_le_one_right
        (sq_nonneg (u x - m)) h3]
    rw [integral_const_mul, integral_add (integrable_const _) ((hsq hum.continuous).const_mul _),
      integral_const, integral_const_mul, smul_eq_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg m)]
  have h1 : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ ∫ x, (2 * (u x - m) ^ 2 + 2 * m ^ 2) ∂μ :=
    integral_mono (hint (hf.contMDiff.continuous.norm.pow 2))
      (((hsq hum.continuous).const_mul _).add (integrable_const _)) fun x => by
    nlinarith [(hu x).2, sq_nonneg (u x - 2 * m)]
  rw [integral_add ((hsq hum.continuous).const_mul _) (integrable_const _), integral_const,
    integral_const_mul, smul_eq_mul] at h1
  linarith

/-- **The gap of connections with small curvature.**  The constants are the same for all connections
on a closed connected manifold with circles. -/
theorem IsFrameCircle.exists_lintegral_le [ConnectedSpace M] [T2Space M] {c : ι → M → ℝ} {g h : G}
    {Θ : ℝ → M → M} (hΘ : IsFrameCircle e c g Θ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hg : q h * q g = -(q g * q h)) :
    ∃ ε C : ℝ≥0, 0 < ε ∧ ∀ B, IsConnection I q B →
      ∫⁻ x, ∑ i, ∑ k, ‖curvature he B k i x‖ₑ ^ 2 ∂frameVolume e ≤ ε → ∀ f, IsTwistedTest I q f →
        ∫⁻ x, ‖f x‖ₑ ^ 2 ∂frameVolume e ≤
          C * ∫⁻ x, ∑ i, ‖covDeriv e B f i x‖ₑ ^ 2 ∂frameVolume e := by
  have := SeibergWitten.isFiniteMeasure_frameVolume he
  have := SeibergWitten.secondCountableTopology_of_compact he
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨K, hK0, hK⟩ := hΘ.exists_holonomy he ht
  obtain ⟨P, hP0, hP⟩ := exists_integral_sq_le_of_connected he
  set μ := frameVolume e
  set V := μ.real univ
  have hV : 0 < V := measureReal_univ_pos
  have hofReal : ∀ {u : M → ℝ}, Continuous u → (∀ x, 0 ≤ u x) →
      ENNReal.ofReal (∫ x, u x ∂μ) = ∫⁻ x, ENNReal.ofReal (u x) ∂μ := fun hu h0 =>
    ofReal_integral_eq_lintegral_ofReal (hu.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (ae_of_all _ h0)
  obtain ⟨a, ha⟩ : ∃ a, a = K / 4 + 8 * P + 1 := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ by positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ≥0, (ε : ℝ) = V / (12 * (P * K + 1)) := ⟨⟨_, by positivity⟩, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, (C : ℝ) = 10 * P + 32 * a := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨ε, C, NNReal.coe_pos.1 (hε ▸ by positivity), fun B hB hF f hf => ?_⟩
  have hBs := fun i => (hB i).1
  have hN : Continuous fun x => ∑ i, ‖covDeriv e B f i x‖ ^ 2 := continuous_finsetSum _ fun i _ =>
    (contMDiff_covDeriv he hBs hf.contMDiff i).continuous.norm.pow 2
  have hF1 : ∫ x, ∑ i, ∑ k, ‖curvature he B k i x‖ ^ 2 ∂μ ≤ ε := by
    have h1 : Continuous fun x => ∑ i, ∑ k, ‖curvature he B k i x‖ ^ 2 :=
      continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
        (contMDiff_curvature he hBs k i).continuous.norm.pow 2
    rw [← ENNReal.ofReal_le_ofReal_iff ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      hofReal h1 fun x => by positivity]
    refine (lintegral_mono fun x => ?_).trans hF
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
    exact (Finset.sum_congr rfl fun i _ => ofReal_sum_norm_sq _).le
  obtain ⟨D, hD⟩ : ∃ D, D = ∫ x, ∑ i, ‖covDeriv e B f i x‖ ^ 2 ∂μ := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ integral_nonneg fun x => by positivity
  have h2 : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C * D := by
    obtain ⟨n, hn, hn1, hnk, hnL, hnf⟩ := hK B hB
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have h0 : 0 < 32 * a * D + δ := by positivity
    obtain ⟨l, hl0, hl⟩ : ∃ l : ℝ, 0 < l ∧ l ^ 2 * (32 * a * D + δ) = 8 * V :=
      ⟨√(8 * V / (32 * a * D + δ)), by positivity, by
        rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ h0.ne']⟩
    have h3 : ∀ i x, ‖covDeriv e B (l • f) i x‖ ^ 2 = l ^ 2 * ‖covDeriv e B f i x‖ ^ 2 :=
      fun i x => by
      have h3 := covDeriv_fun_smul (e := e) B (c := fun _ => l) mdifferentiableAt_const
        (hf.contMDiff.mdifferentiableAt (x := x) (by simp)) i
      rw [frameDeriv_fun_const, zero_smul, add_zero] at h3
      refine (congrArg (‖·‖ ^ 2) h3).trans ?_
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h4 : ∀ v : ℍ[ℝ], ‖l • v‖ ^ 2 = l ^ 2 * ‖v‖ ^ 2 := fun v => by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have h5 := integral_norm_sq_le_of_small he ht hP0 hP hB hn hn1 (hnk h hg) (hf.smul l)
    simp only [h3, h4, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← Finset.mul_sum,
      integral_const_mul] at h5
    have h6 := hnf f hf.contMDiff hf.isTwisted
    have h7 : P * K * ε ≤ V / 12 := by
      rw [hε, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hP0 hK0]
    have h8 : l ^ 2 * (a * D) ≤ V / 4 := by nlinarith [mul_pos (pow_pos hl0 2) hδ]
    have h9 := mul_le_mul_of_nonneg_left (hnL.trans (mul_le_mul_of_nonneg_left hF1 hK0)) hP0
    have h10 := mul_le_mul_of_nonneg_left h6 (sq_nonneg l)
    rw [← hD] at h10
    refine le_of_mul_le_mul_left ((h5 ?_).trans_eq ?_) (pow_pos hl0 2)
    · rw [← hD]
      rw [ha] at h8
      linarith [mul_nonneg (sq_nonneg l) hD0]
    · rw [hC, ← hD]
      linear_combination -hl
  have h3 := ENNReal.ofReal_le_ofReal h2
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, hD, hofReal hN fun x => by
    positivity, hofReal (u := fun x => ‖f x‖ ^ 2) (hf.contMDiff.continuous.norm.pow 2) fun x =>
      sq_nonneg _] at h3
  simpa only [ofReal_sum_norm_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h3

end Estimate

end FurtherProofs.PropertyP
