/-
The eigenvalues of the Hessian of the perturbed Chern-Simons functional do not accumulate.
-/
import Canon.InstantonFloer.Closed.Trajectory
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric
import Canon.Lemmas.InstantonFloer.Closed.HessianSymbol
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.Manifold.BilinearSquareBound

/-!
# The spectrum of the Hessian

The derivative of the perturbation gradient is symmetric and bounded from the supremum to the
supremum, so by the test of Schur it is bounded in square mean.  So the extended Hessian bounds
its part of order one, and with Gårding's inequality and the compactness of the embedding of the
forms with one derivative there are only finitely many eigenvalues in each bounded interval.

* `InstantonFloer.Closed.exists_integral_sq_gradientDeriv_le`: the bound in square mean.
* `InstantonFloer.Closed.integral_pairInner_hessian_comm`: the Hessian is symmetric.
* `InstantonFloer.Closed.finite_eigenvalues_hessian`: finitely many eigenvalues in an interval.
* `InstantonFloer.Closed.exists_pos_lt_abs_eigenvalue`: a gap about zero.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

/-- The imaginary part of a quaternion, as a continuous linear map. -/
theorem exists_clm_imaginary : ∃ L : ℍ[ℝ] →L[ℝ] ℍ[ℝ],
    (∀ q, (L q).re = 0) ∧ (∀ q, ‖L q‖ ≤ ‖q‖) ∧ ∀ q, q.re = 0 → L q = q := by
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  refine ⟨(2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ ℍ[ℝ] - S), fun q => ?_, fun q => ?_,
    fun q hq => ?_⟩
  · simp [hS]
  · simp only [_root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.id_apply, hS, norm_smul]
    have h := norm_sub_le q (star q)
    rw [norm_star] at h
    rw [show ‖(2⁻¹ : ℝ)‖ = 2⁻¹ by norm_num]
    linarith
  · ext <;> simp [hS, hq] <;> ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

/-- **The derivative of the gradient is bounded in square mean**, on forms with smooth images. -/
theorem exists_integral_sq_gradientDeriv_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ A b, IsConnection A →
    IsConnection b → IsConnection (P.gradientDeriv π A b) →
      ∫ x, ∑ a, ‖P.gradientDeriv π A b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤
        C * ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  set ν := Manifold.frameVolume e.toFun
  obtain ⟨K, hK0, hK⟩ := abs_l2Inner_gradientDeriv_le P π
  obtain ⟨J, hJre, hJle, hJ⟩ := exists_clm_imaginary
  set V := PiLp 2 (fun _ : Fin 3 => ℍ[ℝ])
  set form : (M → V) → Form M := fun f a x => J (f x a) with hform
  have hfc : ∀ {f : M → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → IsConnection (form f) := fun hf a =>
    ⟨((J.comp (PiLp.proj 2 (fun _ : Fin 3 => ℍ[ℝ]) a)).contMDiff.comp hf), fun x => hJre _⟩
  have hfle : ∀ (f : M → V) a x, ‖form f a x‖ ≤ ‖f x‖ := fun f a x =>
    (hJle _).trans (PiLp.norm_apply_le (f x) a)
  set n : ℝ := (Module.finrank ℝ V : ℝ) * (3 * K)
  refine ⟨n ^ 2, sq_nonneg _, fun A b hA hb hT => ?_⟩
  set B : (M → V) → (M → V) → ℝ := fun f g => l2Inner e (P.gradientDeriv π A (form f)) (form g)
    with hB
  have hadd : ∀ f f', form (f + f') = form f + form f' := fun f f' => by
    funext a x; exact map_add J _ _
  have hsmul : ∀ (r : ℝ) f, form (r • f) = r • form f := fun r f => by
    funext a x; exact map_smul J r _
  have hsymm : ∀ {f g : M → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      B f g = B g f := fun hf hg => l2Inner_gradientDeriv_comm P π hA (hfc hf) (hfc hg)
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h ν := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hadd₂ : ∀ f g g', ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g' → B f (g + g') = B f g + B f g' := by
    intro f g g' hf hg hg'
    have hc : ∀ {h : M → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ h → Continuous fun x =>
        ∑ a, ⟪P.gradientDeriv π A (form f) a x, form h a x⟫ := fun hh =>
      continuous_finsetSum _ fun a _ =>
        (continuous_gradientDeriv P π hA (hfc hf) a).inner (hfc hh a).1.continuous
    simp only [hB, l2Inner, hadd, Pi.add_apply, inner_add_right, Finset.sum_add_distrib]
    exact integral_add (hint (hc hg)) (hint (hc hg'))
  have hsmul₂ : ∀ (r : ℝ) f g, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      B f (r • g) = r * B f g := fun r f g hf hg => by
    simp only [hB, l2Inner, hsmul, Pi.smul_apply, real_inner_smul_right, ← Finset.mul_sum,
      integral_const_mul]
  have hleft : ∀ f g (R : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      (∀ x, ‖f x‖ ≤ R) → |B f g| ≤ 3 * K * R * ∫ x, ‖g x‖ ∂ν := by
    intro f g R hf hg hR
    rcases isEmpty_or_nonempty M with hM | hM
    · simp [hB, l2Inner, Measure.eq_zero_of_isEmpty]
    obtain ⟨x₀⟩ := hM
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x₀)
    refine (hK A _ _ R hA (hfc hf) (hfc hg) hR0 fun a x => (hfle f a x).trans (hR x)).trans ?_
    calc K * R * ∫ x, ∑ a, ‖form g a x‖ ∂ν ≤ K * R * ∫ x, 3 * ‖g x‖ ∂ν := by
          refine mul_le_mul_of_nonneg_left (integral_mono (hint (continuous_finsetSum _ fun a _ =>
            (hfc hg a).1.continuous.norm)) (hint (continuous_const.fun_mul hg.continuous.norm))
            fun x => ?_) (mul_nonneg hK0 hR0)
          simp only [Fin.sum_univ_three]
          linarith [hfle g 0 x, hfle g 1 x, hfle g 2 x]
      _ = 3 * K * R * ∫ x, ‖g x‖ ∂ν := by rw [integral_const_mul]; ring
  have hmain : ∀ {f g : M → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
      |B f g| ≤ n * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂ν) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂ν) :=
    fun hf hg => Manifold.abs_bilinear_le_sqrt_integral_sq ν
      (fun f f' g hf hf' hg => by
        rw [hsymm (hf.add hf') hg, hadd₂ _ _ _ hg hf hf', hsymm hg hf, hsymm hg hf'])
      (fun r f g hf hg => by
        have hrf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (r • f) :=
          (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := r)).smul hf
        rw [hsymm hrf hg, hsmul₂ r _ _ hg hf, hsymm hg hf])
      hadd₂ hsmul₂ (by positivity) hleft
      (fun f g R hf hg hR => by rw [hsymm hf hg]; exact hleft g f R hg hf hR) hf hg
  -- the forms as vectors
  set vec : Form M → M → V := fun c x => WithLp.toLp 2 fun a => c a x with hvec
  have hvc : ∀ {c : Form M}, IsConnection c → ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ (vec c) := fun hc =>
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℍ[ℝ]).symm :
      (Fin 3 → ℍ[ℝ]) →L[ℝ] V).contMDiff.comp (contMDiff_pi_space.2 fun a => (hc a).1)
  have hvf : ∀ {c : Form M}, IsConnection c → form (vec c) = c := fun hc => by
    funext a x; simp [hform, hvec, hJ _ ((hc a).2 x)]
  have hv2 : ∀ (c : Form M) x, ‖vec c x‖ ^ 2 = ∑ a, ‖c a x‖ ^ 2 := fun c x => by
    exact PiLp.norm_sq_eq_of_L2 _ (vec c x)
  have h := hmain (hvc hb) (hvc hT)
  simp only [hB, hvf hb, hvf hT, hv2] at h
  simp only [l2Inner, real_inner_self_eq_norm_sq] at h
  set X := ∫ x, ∑ a, ‖P.gradientDeriv π A b a x‖ ^ 2 ∂ν
  set Y := ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂ν
  have hX : 0 ≤ X := integral_nonneg fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hY : 0 ≤ Y := integral_nonneg fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  rw [abs_of_nonneg hX] at h
  have h2 : Real.sqrt X ≤ n * Real.sqrt Y := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg X) with h0 | h0
    · rw [← h0]; positivity
    · refine le_of_mul_le_mul_right ?_ h0
      rwa [Real.mul_self_sqrt hX]
  calc X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX).symm
    _ ≤ (n * Real.sqrt Y) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = n ^ 2 * Y := by rw [mul_pow, Real.sq_sqrt hY]

/-- **The Hessian is symmetric** on smooth pairs. -/
theorem integral_pairInner_hessian_comm {A : Form M} (hA : IsConnection A) {u v : Pair M}
    (hu : IsSmoothPair u) (hv : IsSmoothPair v) :
    ∫ x, pairInner (hessian P π A u) v x ∂Manifold.frameVolume e.toFun =
      ∫ x, pairInner u (hessian P π A v) x ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h (Manifold.frameVolume e.toFun) :=
    fun hh => hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : ∀ {u v : Pair M}, IsSmoothPair u → IsSmoothPair v →
      ∫ x, pairInner (hessian P π A u) v x ∂Manifold.frameVolume e.toFun =
        ∫ x, pairInner (extendedHessian e A u) v x ∂Manifold.frameVolume e.toFun +
          l2Inner e (P.gradientDeriv π A u.2) v.2 := fun {u v} hu hv => by
    have hL := isSmoothPair_extendedHessian e hA hu
    simp only [pairInner]
    rw [l2Inner, ← integral_add (hint ((hL.1.continuous.inner hv.1.continuous).fun_add
        (continuous_finsetSum _ fun a _ => (hL.2.2 a).1.continuous.inner (hv.2.2 a).1.continuous)))
      (hint (continuous_finsetSum _ fun a _ =>
        (continuous_gradientDeriv P π hA hu.2.2 a).inner (hv.2.2 a).1.continuous))]
    simp [hessian, inner_add_left, Finset.sum_add_distrib, add_assoc]
  have hflip : ∀ u v : Pair M, pairInner u v = pairInner v u := fun u v => by
    funext x; simp [pairInner, real_inner_comm]
  rw [hs hu hv, hflip u, hs hv hu, l2Inner_gradientDeriv_comm P π hA hu.2.2 hv.2.2,
    integral_inner_extendedHessian e A hA u v hu.1 (fun a => (hu.2.2 a).1) hv.1
      (fun a => (hv.2.2 a).1), hflip u]

omit [T2Space M] [CompactSpace M] in
/-- The perturbation term of an eigenvector is smooth. -/
theorem isConnection_gradientDeriv_of_eigen {A : Form M} (hA : IsConnection A) {u : Pair M}
    (hu : IsSmoothPair u) {μ : ℝ} (h : hessian P π A u = μ • u) :
    IsConnection (P.gradientDeriv π A u.2) := by
  have h2 : P.gradientDeriv π A u.2 = μ • u.2 + (-1 : ℝ) • (extendedHessian e A u).2 := by
    have := congrArg Prod.snd h
    simp only [hessian, Prod.snd_add, Prod.smul_snd] at this
    rw [← this]
    module
  rw [h2]
  exact (hu.2.2.smul μ).add ((isSmoothPair_extendedHessian e hA hu).2.2.smul _)

/-- **The eigenvalues of the Hessian in a bounded interval are finitely many.** -/
theorem finite_eigenvalues_hessian {A : Form M} (hA : IsConnection A) (R : ℝ) :
    {μ : ℝ | |μ| ≤ R ∧ ∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u}.Finite := by
  by_contra hinf
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have hint : ∀ {h : M → ℝ}, Continuous h → Integrable h ν := fun hh =>
    hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  set emb := Set.Infinite.natEmbedding _ hinf
  have hμR : ∀ n, |(emb n : ℝ)| ≤ R := fun n => (emb n).2.1
  choose u hu hu0 hμu using fun n => (emb n).2.2
  set w : ℕ → M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) := fun n => pairVec (u n) with hw
  have hws : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, PiLp 2 (fun _ : Fin 4 => ℍ[ℝ])) ∞ (w n) := fun n =>
    contMDiff_pairVec (hu n).1 fun a => ((hu n).2.2 a).1
  -- the square mean of an eigenvector is positive
  have hN : ∀ n, 0 < ∫ x, ‖w n x‖ ^ 2 ∂ν := fun n => by
    refine lt_of_le_of_ne (integral_nonneg fun x => sq_nonneg _) fun h0 => hu0 n ?_
    have hz := eq_zero_of_integral_eq_zero (e := e) ((hws n).continuous.norm.pow 2)
      (fun x => sq_nonneg ‖w n x‖) (hint ((hws n).continuous.norm.pow 2)) h0.symm
    have hz' : ∀ x k, w n x k = 0 := fun x k => by
      have h := congrFun hz x
      simp only [Pi.pow_apply, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        pow_eq_zero_iff, norm_eq_zero] at h
      simp [h]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
    · simpa [hw, pairVec] using hz' x 0
    · fin_cases a
      · simpa [hw, pairVec] using hz' x 1
      · simpa [hw, pairVec] using hz' x 2
      · simpa [hw, pairVec] using hz' x 3
  -- eigenvectors of different eigenvalues are orthogonal
  have horth : ∀ m n, m ≠ n → ∫ x, ⟪w m x, w n x⟫ ∂ν = 0 := fun m n hmn => by
    have h := integral_pairInner_hessian_comm P π hA (hu m) (hu n)
    rw [hμu m, hμu n] at h
    have e1 : ∀ (c : ℝ) (p q : Pair M) x, pairInner (c • p) q x = c * pairInner p q x ∧
        pairInner p (c • q) x = c * pairInner p q x := fun c p q x => by
      simp [pairInner, real_inner_smul_left, real_inner_smul_right, ← Finset.mul_sum, mul_add]
    simp only [(e1 _ _ _ _).1, (e1 _ _ _ _).2, integral_const_mul] at h
    simp only [hw, inner_pairVec]
    refine (mul_eq_zero.1 (by rw [sub_mul, h, sub_self] : ((emb m : ℝ) - (emb n : ℝ)) *
      ∫ x, pairInner (u m) (u n) x ∂ν = 0)).resolve_left ?_
    exact sub_ne_zero.2 fun h' => hmn (emb.injective (Subtype.ext h'))
  -- the part of order one is bounded
  obtain ⟨C, hC0, hC⟩ := exists_norm_pairVec_extendedHessian_le e hA
  obtain ⟨C', hC0', hC'⟩ := exists_integral_sq_gradientDeriv_le P π
  set S : ℕ → M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) := fun n x =>
    ∑ i, hessianSymbol i (Manifold.frameDeriv e.toFun i (w n) x) with hS
  set D : ℝ := 4 * R ^ 2 + 4 * C' + 2 * C ^ 2 with hD
  have hSle : ∀ n, ∫ x, ‖S n x‖ ^ 2 ∂ν ≤ D * ∫ x, ‖w n x‖ ^ 2 ∂ν := by
    intro n
    set T : M → ℝ := fun x => ∑ a, ‖P.gradientDeriv π A (u n).2 a x‖ ^ 2 with hT
    have hTc : Continuous T := continuous_finsetSum _ fun a _ =>
      (continuous_gradientDeriv P π hA (hu n).2.2 a).norm.pow 2
    have hb2 : ∀ x, ∑ a, ‖(u n).2 a x‖ ^ 2 ≤ ‖w n x‖ ^ 2 := fun x => by
      simp [hw, pairVec, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_three]
    have hpt : ∀ x, ‖S n x‖ ^ 2 ≤ (4 * R ^ 2 + 2 * C ^ 2) * ‖w n x‖ ^ 2 + 4 * T x := by
      intro x
      have h1 := hC (u n) (hu n).1 (fun a => ((hu n).2.2 a).1) x
      set p := pairVec (extendedHessian e A (u n)) x
      set z := pairVec ((0, P.gradientDeriv π A (u n).2) : Pair M) x
      have hp : p + z = (emb n : ℝ) • w n x := by
        have h2 := hμu n
        simp only [p, z, hw]
        have h3 := congrFun (congrArg Prod.fst h2) x
        have h4 := fun a => congrFun (congrFun (congrArg Prod.snd h2) a) x
        ext k : 1
        fin_cases k
        · simpa [pairVec, hessian] using h3
        · simpa [pairVec, hessian] using h4 0
        · simpa [pairVec, hessian] using h4 1
        · simpa [pairVec, hessian] using h4 2
      have hz : ‖z‖ ^ 2 = T x := by
        simp [z, hT, pairVec, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four, Fin.sum_univ_three]
      have h5 : ‖p‖ ≤ R * ‖w n x‖ + ‖z‖ := by
        rw [eq_sub_of_add_eq hp]
        refine (norm_sub_le _ _).trans (add_le_add_left ?_ _)
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hμR n) (norm_nonneg _)
      have h6 : ‖S n x‖ ≤ R * ‖w n x‖ + ‖z‖ + C * ‖w n x‖ := h1.trans (by linarith)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h6 2, sq_nonneg (R * ‖w n x‖ - ‖z‖),
        sq_nonneg (R * ‖w n x‖ + ‖z‖ - C * ‖w n x‖)]
    have hwc : Continuous fun x => ‖w n x‖ ^ 2 := (hws n).continuous.norm.pow 2
    have hSc : Continuous fun x => ‖S n x‖ ^ 2 := (continuous_finsetSum _ fun i _ =>
      (hessianSymbol i).continuous.comp
        (Manifold.contMDiff_frameDeriv (contMDiff_frame e i) (hws n)).continuous).norm.pow 2
    calc ∫ x, ‖S n x‖ ^ 2 ∂ν
        ≤ ∫ x, (4 * R ^ 2 + 2 * C ^ 2) * ‖w n x‖ ^ 2 + 4 * T x ∂ν :=
          integral_mono (hint hSc) (hint ((continuous_const.fun_mul hwc).fun_add
            (continuous_const.fun_mul hTc))) hpt
      _ ≤ D * ∫ x, ‖w n x‖ ^ 2 ∂ν := by
          rw [integral_add (hint (continuous_const.fun_mul hwc))
            (hint (continuous_const.fun_mul hTc)), integral_const_mul, integral_const_mul]
          have h1 : ∫ x, T x ∂ν ≤ C' * ∫ x, ‖w n x‖ ^ 2 ∂ν :=
            (hC' A _ hA (hu n).2.2 (isConnection_gradientDeriv_of_eigen P π hA (hu n) (hμu n))).trans
              (mul_le_mul_of_nonneg_left (integral_mono
                (hint (continuous_finsetSum _ fun a _ => ((hu n).2.2 a).1.continuous.norm.pow 2))
                (hint hwc) hb2) hC0')
          rw [hD]
          linarith
  -- normalise
  set N : ℕ → ℝ := fun n => Real.sqrt (∫ x, ‖w n x‖ ^ 2 ∂ν) with hNdef
  have hNpos : ∀ n, 0 < N n := fun n => Real.sqrt_pos.2 (hN n)
  set v : ℕ → M → PiLp 2 (fun _ : Fin 4 => ℍ[ℝ]) := fun n x => (N n)⁻¹ • w n x with hv
  refine Manifold.FrameDiracType.not_orthonormal_of_bounded e.isFrame inner_hessianSymbol
    hessianSymbol_clifford (u := v)
    (fun n => (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := (N n)⁻¹)).smul (hws n)) D (fun n => ?_)
    fun m n => ?_
  · have hd : ∀ i x, Manifold.frameDeriv e.toFun i (v n) x =
        (N n)⁻¹ • Manifold.frameDeriv e.toFun i (w n) x := fun i x =>
      Manifold.frameDeriv_clm_apply e.toFun i ((N n)⁻¹ • ContinuousLinearMap.id ℝ _)
        ((hws n).mdifferentiableAt (by simp))
    simp only [hd, map_smul, ← Finset.smul_sum, norm_smul, mul_pow, integral_const_mul]
    calc ‖(N n)⁻¹‖ ^ 2 * ∫ x, ‖S n x‖ ^ 2 ∂ν
        ≤ ‖(N n)⁻¹‖ ^ 2 * (D * ∫ x, ‖w n x‖ ^ 2 ∂ν) :=
          mul_le_mul_of_nonneg_left (hSle n) (sq_nonneg _)
      _ = D := by
          have h := Real.sq_sqrt (hN n).le
          rw [norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
          change (N n ^ 2)⁻¹ * (D * _) = D
          rw [hNdef, h]
          field_simp [(hN n).ne']
  · simp only [hv, real_inner_smul_left, real_inner_smul_right, integral_const_mul]
    rcases eq_or_ne m n with rfl | hmn
    · rw [if_pos rfl]
      simp only [real_inner_self_eq_norm_sq]
      have h := Real.mul_self_sqrt (hN m).le
      field_simp [(hNpos m).ne']
      rw [hNdef]
      linarith
    · rw [if_neg hmn, horth m n hmn, mul_zero, mul_zero]

/-- **A gap about zero**: some positive number is below the absolute value of every non-zero
eigenvalue of the Hessian at a connection. -/
theorem exists_pos_lt_abs_eigenvalue {A : Form M} (hA : IsConnection A) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℝ, μ ≠ 0 →
      (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) → δ < |μ| := by
  set S := {μ : ℝ | |μ| ≤ 1 ∧ ∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u}
  have hf : (S \ {0}).Finite := (finite_eigenvalues_hessian P π hA 1).sdiff
  have hnear : (S \ {0})ᶜ ∈ 𝓝 (0 : ℝ) := hf.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnear
  refine ⟨min (ε / 2) (1 / 2), by positivity, fun μ hμ h => ?_⟩
  by_contra hle
  rw [not_lt] at hle
  refine hball (show μ ∈ Metric.ball (0 : ℝ) ε from ?_) ⟨⟨?_, h⟩, hμ⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith [hle.trans (min_le_left _ _)]
  · linarith [hle.trans (min_le_right _ _)]

end InstantonFloer.Closed

end
