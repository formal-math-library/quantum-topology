/-
A bound for the derivative of type (0, 1) of a section in a Hamiltonian frame.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Frames.DbarSystem
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.CircleBundle
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Gap
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrisation

/-!
# The size of `∂̄s` in a Hamiltonian frame

The equations of holomorphic sections in a Hamiltonian frame control the pointwise norm of `∂̄s` in
the Kähler metric.

## Main results

* `FurtherTheory.Faithful.PositiveLine.IsLineOf.re_dbarInner_le`
-/

open Manifold Module Set Filter Matrix QuantumRep.SUn Disproofs
open scoped Manifold ContDiff ComplexConjugate ComplexOrder Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {m n l : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {r : ℝ → P → P} {π : P → M}
  {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {J : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {L : PositiveLine m l M P}
  {k : ℕ} {s : P → ℂ}

/-- The part of type `(0, 1)` of the covariant derivative of a section, in a holomorphic frame. -/
theorem PositiveLine.IsLineOf.covDeriv_add (hL : L.IsLineOf r π θ J)
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hs : s ∈ L.smoothSections k)
    {x : M} {p : P} (hp : π p = x) {v v' : EuclideanSpace ℝ (Fin n)}
    (hv : rawDeriv (𝓡 n) (𝓡 m) π p v' = J x (rawDeriv (𝓡 n) (𝓡 m) π p v)) :
    covDeriv (𝓡 n) θ k s p v + Complex.I * covDeriv (𝓡 n) θ k s p v' =
      2 * L.frame x p ^ k * dBar (rawDeriv (𝓡 m) 𝓘(ℝ, Fin l → ℂ) (L.chart x) x
        (rawDeriv (𝓡 n) (𝓡 m) π p v)) (L.coeff k s x) (L.chart x x) := by
  obtain ⟨hss, hsr⟩ := (hL.mem_smoothSections_iff hc).1 hs
  have hx := L.mem_source x
  have hpx : π p ∈ (L.chart x).source := by rwa [hp]
  have hf := hL.frame x
  have hu : ∀ᶠ q in 𝓝 p, L.coeff k s x (L.chart x (π q)) = s q / L.frame x q ^ k := by
    filter_upwards [hc.contMDiff_proj.continuous.continuousAt.eventually
      ((L.chart x).open_source.mem_nhds hpx)] with q hq using hL.coeff_eq hc hsr hq
  have h1 := (hc.contMDiffAt_of_comp (u := fun y => L.coeff k s x (L.chart x y))
    (hf.contMDiffAt_div hpx hss.contMDiffAt k) hu).2
  have h2 := fun v => rawDeriv_div_pow (k := k) θ (hss.mdifferentiableAt (by simp) (x := p))
    ((hf.contMDiffAt p hpx).mdifferentiableAt (by simp)) (hf.ne_zero p hpx) v
  have h3 := hf.linear p hpx v v' (by rw [hp]; exact hv)
  have h4 : ∀ X, rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun y => L.coeff k s x (L.chart x y)) x X =
      fderiv ℝ (L.coeff k s x) (L.chart x x)
        (rawDeriv (𝓡 m) 𝓘(ℝ, Fin l → ℂ) (L.chart x) x X) := fun X => by
    have h5 : HasMFDerivAt 𝓘(ℝ, Fin l → ℂ) 𝓘(ℝ, ℂ) (L.coeff k s x) (L.chart x x)
        (fderiv ℝ (L.coeff k s x) (L.chart x x)) :=
      (((hs.2 x).contDiffAt ((L.chart x).open_target.mem_nhds
        ((L.chart x).map_source hx))).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    exact congrArg (fun T : EuclideanSpace ℝ (Fin m) →L[ℝ] ℂ => T X) (h5.comp x
      (((L.contMDiffOn_chart x).contMDiffAt ((L.chart x).open_source.mem_nhds
        hx)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [hp] at h1
  have h5 := fun v => (h4 (rawDeriv (𝓡 n) (𝓡 m) π p v)).symm.trans ((h1 v).trans (h2 v))
  have h6 := h5 v'
  rw [hv, (hL.chart x).rawDeriv_J hx] at h6
  rw [dBar, wirtinger, h5, h6, h3]
  have h0 := hf.ne_zero p hpx
  simp only [smul_eq_mul]
  field_simp
  linear_combination
    L.frame x p ^ k * k * s p * covDeriv (𝓡 n) θ 1 (L.frame x) p v * Complex.I_mul_I

omit [IsManifold (𝓡 m) ∞ M] in
/-- The square norm of `∂̄u` is the derivative of `u` along its gradient, and the square norm of the
gradient. -/
theorem dbarPairing_self_eq {φ : (Fin l → ℂ) → ℝ} {z : Fin l → ℂ} (hφ : (levi φ z).PosDef)
    {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    {τ : (Fin l → ℂ) → M} (hlevi : levi φ z = kahlerMatrix (𝓡 m) (fun y v w => Ω y v w) τ z)
    {x : M} (hx : τ z = x) {D : (Fin l → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    (hD : D = rawDeriv 𝓘(ℝ, Fin l → ℂ) (𝓡 m) τ z) (hI : ∀ w, D (Complex.I • w) = J x (D w))
    (hJ : ∀ v w, Ω x (J x v) (J x w) = Ω x v w) (u : (Fin l → ℂ) → ℂ) :
    dBar (dbarGrad φ u z) u z = ((Real.pi * Ω x (D (dbarGrad φ u z))
      (J x (D (dbarGrad φ u z))) : ℝ) : ℂ) ∧
    dbarPairing φ u u z = dBar (dbarGrad φ u z) u z := by
  set w := dbarGrad φ u z with hw
  have hβ : ((levi φ z).transpose *ᵥ w) = fun c => dBar (Pi.single c 1) u z := by
    rw [hw, dbarGrad, mulVec_mulVec, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).1 hφ.transpose.isUnit), one_mulVec]
  have h1 : dBar w u z = ∑ c, (∑ a, w a * levi φ z a c) * conj (w c) := by
    rw [dBar_eq_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← congrFun hβ c, smul_eq_mul, mul_comm, mulVec, dotProduct]
    simp only [transpose_apply, mul_comm (w _)]
  have h2 : (dBar w u z).im = 0 := by
    have h3 := (Complex.nonneg_iff.1 (hφ.posSemidef.dotProduct_mulVec_nonneg (star w))).2
    rw [h3, h1]
    congr 1
    simp only [dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum, Pi.star_apply,
      Complex.star_def, Complex.conj_conj, mul_assoc]
    exact Finset.sum_comm
  have h3 : dbarPairing φ u u z = conj (dBar w u z) := by
    rw [dBar_eq_sum, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [smul_eq_mul, map_mul, Complex.conj_conj]
  let B : (Fin l → ℂ) →L[ℝ] (Fin l → ℂ) →L[ℝ] ℝ := (Ω x).bilinearComp D D
  have hB : ∀ a b, B (Complex.I • a) (Complex.I • b) = B a b := fun a b =>
    (congrArg₂ (fun a b => Ω x a b) (hI a) (hI b)).trans (hJ _ _)
  have key := bilin_smul_I_sub_eq_sum hB w w
  have h4 : dBar w u z = Real.pi * (B w (Complex.I • w) - Complex.I * B w w : ℂ) := by
    rw [key, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine congrArg (· * _) (Finset.sum_congr rfl fun a _ => ?_)
    rw [hlevi]
    simp only [kahlerMatrix, Matrix.of_apply, hx]
    subst hD
    simp only [B, ContinuousLinearMap.bilinearComp_apply]
    rw [mul_left_comm]
    rfl
  have h5 : dBar w u z = ((Real.pi * Ω x (D w) (J x (D w)) : ℝ) : ℂ) := by
    refine Complex.ext ?_ (h2.trans (Complex.ofReal_im _).symm)
    rw [h4, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, sub_zero, Complex.ofReal_re]
    exact congrArg (fun a => Real.pi * Ω x (D w) a) (hI w)
  exact ⟨h5, by rw [h3, h5, Complex.conj_ofReal]⟩

/-- **The size of `∂̄s`** in the Kähler metric, in terms of the equations of holomorphic
sections. -/
theorem PositiveLine.IsLineOf.re_dbarInner_le (hL : L.IsLineOf r π θ J)
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) {ι : Type*} [Fintype ι]
    {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
    {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
    (hF : IsHamiltonianFrame π θ Ω H X Y W) (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0)
    (hJl : ∀ x, IsLinearMap ℝ (J x)) (hJ : ∀ x v w, Ω x (J x v) (J x w) = Ω x v w) {x : M}
    (hlevi : levi (L.weight x) (L.chart x x) =
      kahlerMatrix (𝓡 m) (fun y v w => Ω y v w) (L.chart x).symm (L.chart x x))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ v, ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v ^ 2 ≤ C * Ω x v (J x v))
    (hs : s ∈ L.smoothSections k) {p : P} (hp : π p = x) :
    (L.dbarInner k s s x).re ≤
      C * ∑ i, ‖∑ j, dbarCoeff Ω Y J i j x * fieldDeriv (W j) s p‖ ^ 2 := by
  have hxs := L.mem_source x
  have hz := (L.chart x).map_source hxs
  set w := dbarGrad (L.weight x) (L.coeff k s x) (L.chart x x) with hw
  set D := rawDeriv 𝓘(ℝ, Fin l → ℂ) (𝓡 m) (L.chart x).symm (L.chart x x) with hD
  obtain ⟨h1, h2⟩ := dbarPairing_self_eq (L.posDef_levi x _ hz) hlevi ((L.chart x).left_inv hxs) hD
    (fun w => by rw [hD, (hL.chart x).rawDeriv_symm_I_smul hz, (L.chart x).left_inv hxs]) (hJ x)
    (L.coeff k s x)
  rw [← hw] at h1 h2
  set q := Ω x (D w) (J x (D w)) with hq
  have hq0 : 0 ≤ Real.pi * q := by
    have h3 := dbarPairing_self_nonneg (L.posDef_levi x _ hz) (v := L.coeff k s x)
    rw [h2, h1] at h3
    exact Complex.zero_le_real.1 h3
  obtain ⟨T, hT, -, hT'⟩ := hF.exists_lift_covDeriv hnd hJl k s p
  simp only [hp] at hT'
  have h3 := hL.covDeriv_add hc hs hp (v := T (D w)) (v' := T (J x (D w)))
    (by rw [(hT _).1, (hT _).1])
  have hDw : rawDeriv (𝓡 m) 𝓘(ℝ, Fin l → ℂ) (L.chart x) x (D w) = w := by
    have h4 := (hL.chart x).mdifferentiable.comp_symm_deriv hz
    rw [(L.chart x).left_inv hxs] at h4
    exact congrArg (fun T : (Fin l → ℂ) →L[ℝ] Fin l → ℂ => T w) h4
  rw [(hT _).1, hDw, h1, hT'] at h3
  set S := ∑ i, ‖∑ j, dbarCoeff Ω Y J i j x * fieldDeriv (W j) s p‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hE : (‖L.frame x p‖ ^ k) ^ 2 = Real.exp (-(k * L.weight x (L.chart x x))) := by
    have h4 := L.norm_frame x p (by rwa [hL.proj_eq, hp])
    rw [hL.proj_eq, hp] at h4
    rw [pow_right_comm, h4, ← Real.exp_nat_mul, mul_neg]
  have h4 : 4 * Real.exp (-(k * L.weight x (L.chart x x))) * (Real.pi * q) ^ 2 ≤ C * q * S := by
    have h5 := congrArg (fun c => ‖c‖ ^ 2) h3
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hE,
      Complex.norm_ofNat] at h5
    calc 4 * Real.exp (-(k * L.weight x (L.chart x x))) * (Real.pi * q) ^ 2 = _ := by
          rw [mul_pow]
          norm_num
      _ = _ := h5.symm
      _ ≤ (∑ i, |rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x (D w)| *
            ‖∑ j, dbarCoeff Ω Y J i j x * fieldDeriv (W j) s p‖) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq ?_) 2
          exact Finset.sum_congr rfl fun i _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (∑ i, |rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x (D w)| ^ 2) * S :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ C * q * S := by
          simp only [sq_abs]
          exact mul_le_mul_of_nonneg_right (hC _) hS0
  have h5 : (L.dbarInner k s s x).re =
      Real.exp (-(k * L.weight x (L.chart x x))) * (Real.pi * q) := by
    rw [PositiveLine.dbarInner, h2, h1, Complex.re_ofReal_mul, Complex.ofReal_re]
  rw [h5]
  have hE0 := Real.exp_pos (-(k * L.weight x (L.chart x x)))
  have hpi := Real.pi_gt_three
  rcases hq0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact mul_nonneg hC0 hS0
  · have hq' : 0 < q := pos_of_mul_pos_right h0 Real.pi_pos.le
    refine le_of_mul_le_mul_right (h4.trans' ?_ |>.trans_eq (by ring)) hq'
    nlinarith [mul_pos hE0 (mul_pos h0 hq')]

/-- For a continuous family of compatible complex structures on a closed manifold the Kähler metrics
are bounded from below, uniformly near every value of the parameter. -/
theorem IsHamiltonianFrame.exists_sum_sq_le [CompactSpace M] {ι : Type*} [Fintype ι]
    {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
    {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
    (hF : IsHamiltonianFrame π θ Ω H X Y W) (hΩ : ∀ i j, Continuous fun x => Ω x (Y i x) (Y j x))
    {T : Type*} [TopologicalSpace T]
    {J : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hJl : ∀ t x, IsLinearMap ℝ (J t x))
    (hJ : ∀ i j, Continuous fun q : T × M => rawDeriv (𝓡 m) 𝓘(ℝ) (H j) q.2 (J q.1 q.2 (Y i q.2)))
    {t₀ : T} (hpos : ∀ x v, v ≠ 0 → 0 < Ω x v (J t₀ x v)) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ t in 𝓝 t₀, ∀ x v,
      ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v ^ 2 ≤ C * Ω x v (J t x v) := by
  let G : T × (M × (ι → ℝ)) → ℝ := fun q => ∑ i, ∑ j, q.2.2 i * (q.2.2 j *
    ∑ b, rawDeriv (𝓡 m) 𝓘(ℝ) (H b) q.2.1 (J q.1 q.2.1 (Y j q.2.1)) *
      Ω q.2.1 (Y i q.2.1) (Y b q.2.1))
  have hG : Continuous G := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).mul
        (((continuous_apply j).comp (continuous_snd.comp continuous_snd)).mul
          (continuous_finsetSum _ fun b _ => ?_))
    exact ((hJ j b).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      ((hΩ i b).comp (continuous_fst.comp continuous_snd))
  have hGv : ∀ t x v, Ω x v (J t x v) =
      G (t, x, fun i => rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v) := fun t x v => by
    have h1 : ∀ j, Ω x v (J t x (Y j x)) = ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v *
        ∑ b, rawDeriv (𝓡 m) 𝓘(ℝ) (H b) x (J t x (Y j x)) * Ω x (Y i x) (Y b x) := fun j => by
      conv_lhs => rw [← hF.sum_smul_dual x v, ← hF.sum_smul_dual x (J t x (Y j x))]
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring
    let A : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℝ := (Ω x v).toLinearMap ∘ₗ (hJl t x).mk'
    have h2 : Ω x v (J t x v) = ∑ j, rawDeriv (𝓡 m) 𝓘(ℝ) (H j) x v * Ω x v (J t x (Y j x)) := by
      show A v = _
      conv_lhs => rw [← hF.sum_smul_dual x v, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul A _ _
    rw [h2]
    simp only [h1, G, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun b _ => by ring
  let K : Set (M × (ι → ℝ)) := {y | ∑ i, y.2 i ^ 2 = 1 ∧
    ∀ i, ∑ j, y.2 j * rawDeriv (𝓡 m) 𝓘(ℝ) (H i) y.1 (Y j y.1) = y.2 i}
  have hKc : IsCompact K := by
    have hK : K = {y | ∑ i, y.2 i ^ 2 = 1} ∩ ⋂ i, {y | ∑ j, y.2 j *
        rawDeriv (𝓡 m) 𝓘(ℝ) (H i) y.1 (Y j y.1) = y.2 i} := by
      ext y
      simp [K]
    have hYc : ∀ i j, Continuous fun x => rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x (Y j x) := fun i j =>
      (contMDiff_mfderiv_apply (hF.contMDiff_function i) (hF.contMDiff_dual j)).continuous
    refine (isCompact_univ.prod (isCompact_closedBall (0 : ι → ℝ) 1)).of_isClosed_subset
      (hK ▸ (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_iInter fun i =>
        isClosed_eq (continuous_finsetSum _ fun j _ =>
          (by fun_prop : Continuous fun y : M × (ι → ℝ) => y.2 j).mul
            ((hYc i j).comp continuous_fst)) (by fun_prop))) fun y hy => ⟨mem_univ _, ?_⟩
    · refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hy.1]
      exact Finset.single_le_sum (f := fun i => y.2 i ^ 2) (fun i _ => sq_nonneg _)
        (Finset.mem_univ i)
  have hKpos : ∀ y ∈ K, 0 < G (t₀, y) := fun y hy => by
    have h1 : ∀ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) y.1 (∑ j, y.2 j • Y j y.1) = y.2 i := fun i => by
      rw [map_sum]
      simpa using hy.2 i
    have h2 := hGv t₀ y.1 (∑ j, y.2 j • Y j y.1)
    simp only [h1] at h2
    refine (hpos _ _ fun h0 => ?_).trans_eq h2
    have h3 := hy.1
    simp only [h0, map_zero] at h1
    simp [← h1] at h3
  obtain ⟨c, hc0, hc⟩ := hKc.exists_forall_le' (hG.comp (continuous_const.prodMk
    continuous_id)).continuousOn hKpos
  have hev : ∀ᶠ t in 𝓝 t₀, ∀ y ∈ K, c / 2 < G (t, y) :=
    hKc.eventually_forall_of_forall_eventually fun y hy =>
      hG.continuousAt.eventually (lt_mem_nhds ((half_lt_self hc0).trans_le (hc y hy)))
  refine ⟨2 / c, by positivity, hev.mono fun t ht x v => ?_⟩
  set N := ∑ i, rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x v ^ 2 with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0, hF.eq_zero x v fun i => pow_eq_zero_iff two_ne_zero |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0.symm i (Finset.mem_univ i))]
    simp
  · have h1 := ht (x, fun i => rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x ((√N)⁻¹ • v)) ⟨?_, fun i => ?_⟩
    · rw [← hGv, (hJl t x).map_smul, map_smul, map_smul, _root_.smul_apply, smul_eq_mul,
        smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h0.le, lt_inv_mul_iff₀ h0] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
      linarith
    · simp only [map_smul, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, Real.sq_sqrt h0.le]
      exact inv_mul_cancel₀ h0.ne'
    · have h2 := congrArg (rawDeriv (𝓡 m) 𝓘(ℝ) (H i) x) (hF.sum_smul_dual x ((√N)⁻¹ • v))
      rw [map_sum] at h2
      exact (Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]).trans h2

end FurtherTheory.Faithful

end
