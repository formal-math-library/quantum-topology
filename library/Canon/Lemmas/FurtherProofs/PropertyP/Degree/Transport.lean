/-
Sums of transports of connections which are moved by translations and rotations.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Motion
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Paths
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# Transports of moved connections

The transport of a connection along a path which is moved changes by the curvature on the strip
between the paths and by the values of the connection on the velocities of the ends.

## Main definitions

* `FurtherProofs.PropertyP.moveValue v A c`: the one-form `A` on the velocity of the motions.
* `FurtherProofs.PropertyP.moveForm he v A c`: the contraction of the curvature with it.

## Main results

* `FurtherProofs.PropertyP.hasDerivAt_transport_strip`: the transports along the lines of a strip.
* `FurtherProofs.PropertyP.IsPlaneMotion.hasDerivAt_transportSum`: the sums of the transports of a
  moved connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The first variation of the transport** in the direction of a covariant derivative. -/
theorem IsImaginaryPath.transportDeriv_covDeriv {b f f' : ℝ → ℍ[ℝ]} (hb : IsImaginaryPath b)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s) (hf' : ContinuousOn f' (Icc 0 1)) :
    transportDeriv b (fun s => f' s + ⁅b s, f s⁆) =
      transport b 1 * f 0 - f 1 * transport b 1 := by
  have hT := hasDerivAt_transport hb.continuous
  have hstar : ∀ s, star (transport b s) * transport b s = 1 := fun s => by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hb.norm_transport]
    simp
  have hstar' : ∀ s, transport b s * star (transport b s) = 1 := fun s => by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hb.norm_transport]
    simp
  have hbs : ∀ s, star (b s) = -b s := fun s => Quaternion.star_eq_neg.2 (hb.re s)
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s => star (transport b s) * f s * transport b s)
      (dressed b (fun s => f' s + ⁅b s, f s⁆) s) s := fun s hs => by
    rw [uIcc_of_le zero_le_one] at hs
    have h2 : HasDerivAt (fun s => star (transport b s)) (star (-(b s * transport b s))) s :=
      conjugation.hasFDerivAt.comp_hasDerivAt s (hT s)
    refine ((h2.fun_mul (hf s hs)).fun_mul (hT s)).congr_deriv ?_
    simp only [dressed, star_neg, star_mul, hbs, Ring.lie_def]
    noncomm_ring
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hc := continuous_transport hb.continuous
    have hfc : ContinuousOn f (Icc 0 1) := fun s hs =>
      (hf s hs).continuousAt.continuousWithinAt
    have hbc := hb.continuous
    unfold dressed
    simp only [Ring.lie_def]
    fun_prop)
  rw [transportDeriv, h2, transport_zero hb.continuous, star_one, one_mul, mul_one, mul_sub,
    ← mul_assoc, ← mul_assoc, hstar', one_mul]
  abel

/-- **The transports along the lines of a strip**: their derivative is given by the curvature and by
the ends. -/
theorem hasDerivAt_transport_strip {B : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℍ[ℝ]} (hB : ContDiff ℝ ∞ B)
    (hB0 : ∀ x v, (B x v).re = 0) (r : ℝ) :
    HasDerivAt (fun r => transport (fun s => B (r, s) (0, 1)) 1)
      (transportDeriv (fun s => B (r, s) (0, 1)) (fun s => formCurvature B (r, s) (1, 0) (0, 1)) +
        (transport (fun s => B (r, s) (0, 1)) 1 * B (r, 0) (1, 0) -
          B (r, 1) (1, 0) * transport (fun s => B (r, s) (0, 1)) 1)) r := by
  have hBv : ∀ v, ContDiff ℝ ∞ fun x => B x v := fun v => hB.clm_apply contDiff_const
  have hb : ∀ r, IsImaginaryPath fun s => B (r, s) (0, 1) := fun r =>
    ⟨(hBv _).continuous.comp (by fun_prop), fun s => hB0 _ _⟩
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ => B (p.1, p.2) (0, 1)) (r, s) := fun s _ =>
    ((hBv _).of_le (by simp)).contDiffAt
  have h2 := ((contDiffAt_transport 1 (Eventually.of_forall hb)
    (by simpa using h1)).differentiableAt (by simp)).hasDerivAt
  have hBd := hB.differentiable (by simp)
  have hBw : ∀ (v : ℝ × ℝ) (c : ℝ → ℝ × ℝ) (c' : ℝ × ℝ) (t : ℝ), HasDerivAt c c' t →
      HasDerivAt (fun t => B (c t) v) (fderiv ℝ B (c t) c' v) t := fun v c c' t hc => by
    simpa using ((hBd (c t)).hasFDerivAt.comp_hasDerivAt t hc).clm_apply (hasDerivAt_const t v)
  have hcont : ∀ v v', Continuous fun s : ℝ => fderiv ℝ B (r, s) v v' := fun v v' => by
    have h4 : ∀ s, fderiv ℝ B (r, s) v v' = fderiv ℝ (fun x => B x v') (r, s) v := fun s => by
      have h5 := ((hBd (r, s)).hasFDerivAt.clm_apply (hasFDerivAt_const v' (r, s))).fderiv
      rw [h5]
      simp
    simp only [h4]
    exact (((hBv v').continuous_fderiv (by simp)).comp
      (by fun_prop : Continuous fun s : ℝ => (r, s))).clm_apply continuous_const
  have h3 := (hb r).transportDeriv_covDeriv (f := fun s => B (r, s) (1, 0))
    (f' := fun s => fderiv ℝ B (r, s) (0, 1) (1, 0)) (fun s _ => hBw _ _ _ s
      ((hasDerivAt_const s r).prodMk (hasDerivAt_id s))) (hcont _ _).continuousOn
  refine h2.congr_deriv ?_
  have hc1 := continuous_transport (hb r).continuous
  have hc2 : ∀ v, Continuous fun s : ℝ => B (r, s) v := fun v =>
    (hBv v).continuous.comp (by fun_prop)
  rw [← h3, ← fderiv_apply_one_eq_deriv, fderiv_transport (Eventually.of_forall hb) h1]
  simp only [transportDeriv]
  rw [← neg_add, ← mul_add, ← intervalIntegral.integral_add]
  · refine congrArg (fun x => -(_ * x)) (intervalIntegral.integral_congr fun s _ => ?_)
    have h4 := hBw (0, 1) (fun r => (r, s)) (1, 0) r ((hasDerivAt_id r).prodMk
      (hasDerivAt_const r s))
    simp only [dressed, fderiv_apply_one_eq_deriv, h4.deriv, formCurvature, ← mul_add, ← add_mul,
      Ring.lie_def]
    congr 2
    abel
  all_goals
    refine Continuous.intervalIntegrable ?_ _ _
    have h5 := hcont (1, 0) (0, 1)
    have h6 := hcont (0, 1) (1, 0)
    have h7 := hc2 (1, 0)
    have h8 := hc2 (0, 1)
    unfold dressed
    simp only [formCurvature, Ring.lie_def]
    fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The velocity of a path in a map. -/
theorem HasVelocityAt.coeff_mfderiv {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → M} {φ : ℝ → P} {u : P} {t : ℝ} {v : ι → ℝ}
    (h : HasVelocityAt e (fun r => F (φ r)) v t) (hF : MDifferentiableAt 𝓘(ℝ, P) I F (φ t))
    (hφ : HasDerivAt φ u t) (i : ι) :
    he.coeff i (F (φ t)) (mfderiv 𝓘(ℝ, P) I F (φ t) u) = v i := by
  have h1 : mfderiv 𝓘(ℝ, P) I F (φ t) u = ∑ i, v i • e i (F (φ t)) := by
    have h2 := (hF.hasMFDerivAt.comp t hφ.hasFDerivAt.hasMFDerivAt).mfderiv.symm.trans h.mfderiv
    have h3 := DFunLike.congr_fun h2 (1 : ℝ)
    refine Eq.trans ?_ (h3.trans (one_smul ℝ _))
    exact congrArg (mfderiv 𝓘(ℝ, P) I F (φ t)) (one_smul ℝ u).symm
  rw [h1, he.coeff_sum_smul (mem_univ _)]

variable {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {c : ℂ}
  {y : M}

/-- The one-form `A` on the velocity of the motions in the direction `c`. -/
def moveValue {M : Type*} (v : Fin 4 → M → ℂ) (A : Fin 4 → M → ℍ[ℝ]) (c : ℂ) (x : M) : ℍ[ℝ] :=
  ∑ i, inner ℝ c (v i x) • A i x

/-- The contraction of the curvature of `A` with the velocity of the motions in the direction
`c`. -/
def moveForm (he : IsLocalFrameOn I E ∞ e univ) (v : Fin 4 → M → ℂ) (A : Fin 4 → M → ℍ[ℝ]) (c : ℂ)
    (i : Fin 4) (x : M) : ℍ[ℝ] := ∑ j, inner ℝ c (v j x) • curvature he A j i x

variable (he : IsLocalFrameOn I E ∞ e univ) (h : IsPlaneMotion G e v ρ μ) {x₀ : M}

namespace IsPlaneMotion

include h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The velocity of a moved path. -/
theorem hasVelocityAt_comp {p : ℝ → M} {r : Fin 4 → ℝ} {s : ℝ} (hp : HasVelocityAt e p r s)
    (z : ℂ) : HasVelocityAt e (fun s => μ z (p s)) r s := by
  have h1 := ((h.contMDiff_move z).mdifferentiable (by simp) (p s)).hasMFDerivAt.comp s hp
  refine h1.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  refine (congrArg (mfderiv I I (μ z) (p s)) (one_smul ℝ _)).trans ?_
  refine Eq.trans ?_ (one_smul ℝ _).symm
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans
    (congrArg (r i • ·) (h.mfderiv_eq z (p s) i))

omit [FiniteDimensional ℝ E] in
include he in
private theorem velocity_eq_of_hasVelocityAt {x : M} {i : Fin 4} {w : Fin 4 → ℂ}
    (hp : ∀ c : ℂ, HasVelocityAt e (fun r : ℝ => μ (r * c) x) (fun i => inner ℝ c (w i)) 0) :
    v i x = w i := by
  refine ext_inner_left ℝ fun c => ?_
  have hd := (h.hasVelocityAt c x).mdifferentiableAt
  have h1 := (h.hasVelocityAt c x).coeff_mfderiv he (F := fun r : ℝ => μ (r * c) x) (φ := id) hd
    (hasDerivAt_id 0) i
  exact h1.symm.trans ((hp c).coeff_mfderiv he (F := fun r : ℝ => μ (r * c) x) (φ := id) hd
    (hasDerivAt_id 0) i)

omit [FiniteDimensional ℝ E] in
include he in
/-- The group preserves the velocities of the motions. -/
theorem velocity_smul (ht : IsTwist e q) (g : G) (i : Fin 4) (x : M) : v i (g • x) = v i x :=
  h.velocity_eq_of_hasVelocityAt he fun c => ((h.hasVelocityAt c x).smul ht g).congr
    (Eventually.of_forall fun r => h.smul g (r * c) x)

omit [FiniteDimensional ℝ E] in
include he in
/-- The motions preserve their velocities. -/
theorem velocity_move (z : ℂ) (i : Fin 4) (x : M) : v i (μ z x) = v i x :=
  h.velocity_eq_of_hasVelocityAt he fun c => (h.hasVelocityAt_comp (h.hasVelocityAt c x) z).congr
    (Eventually.of_forall fun r => by
      beta_reduce
      rw [← h.add, ← h.add, add_comm])

variable [BoundarylessManifold I M]

/-- **The transports of a moved connection**. -/
theorem hasDerivAt_holonomy {γ : PathSystem e G x₀} (ht : IsTwist e q) (hA : IsConnection I q A)
    (c : ℂ) (hy : y ∈ γ.source) :
    HasDerivAt (fun r : ℝ => γ.holonomy q (fun i x => A i (μ (r * c) x)) y)
      (γ.holonomyDeriv q A (moveForm he v A c) y + (γ.holonomy q A y * moveValue v A c x₀ -
        moveValue v A c y * γ.holonomy q A y)) 0 := by
  set F : ℝ × ℝ → M := fun p => μ (p.1 * c) (γ.point (p.2, y)) with hF
  have hFs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ F := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => γ.point (p.2, y) := fun p =>
      (γ.contMDiffOn_point.contMDiffAt ((isOpen_univ.prod γ.isOpen_source).mem_nhds
        ⟨mem_univ _, hy⟩)).comp p (f := fun p : ℝ × ℝ => (p.2, y))
          (contDiff_snd.contMDiff.contMDiffAt.prodMk contMDiffAt_const)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 * c : ℂ) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const
    exact h.contMDiff.comp (h2.contMDiff.prodMk h1)
  have hFd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I F := hFs.mdifferentiable (by simp)
  have hB : ContDiff ℝ ∞ (formPullback he F A) := contDiffOn_univ.1
    (contDiffOn_formPullback isOpen_univ hFs.contMDiffOn fun i => (hA i).1)
  have key := hasDerivAt_transport_strip hB (fun x v => re_formPullback (fun i => (hA i).2.1) v) 0
  have hz : ∀ s, F (0, s) = γ.point (s, y) := fun s => by simp [hF, h.zero]
  -- the lines
  have h1 : ∀ r s i, he.coeff i (F (r, s)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (r, s) (0, 1)) =
      γ.velocity i (s, y) := fun r s i =>
    (h.hasVelocityAt_comp (γ.hasVelocityAt hy s) (r * c)).coeff_mfderiv he (F := F)
      (φ := fun s => (r, s)) (hFd _) ((hasDerivAt_const s r).prodMk (hasDerivAt_id s)) i
  -- the motion
  have h2 : ∀ s i, he.coeff i (F (0, s)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (0, s) (1, 0)) =
      inner ℝ c (v i (γ.point (s, y))) := fun s i =>
    (h.hasVelocityAt c (γ.point (s, y))).coeff_mfderiv he (F := F)
      (φ := fun r => (r, s)) (hFd _) ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 s)) i
  have h3 : ∀ r s, formPullback he F A (r, s) (0, 1) =
      γ.along (fun i x => A i (μ (r * c) x)) y s := fun r s => by
    simp only [formPullback_apply, h1]
    rfl
  have h4 : ∀ s, formPullback he F A (0, s) (1, 0) = moveValue v A c (γ.point (s, y)) :=
      fun s => by
    simp only [formPullback_apply, h2]
    simp only [hz]
    rfl
  have h5 : ∀ s, formCurvature (formPullback he F A) (0, s) (1, 0) (0, 1) =
      γ.along (moveForm he v A c) y s := fun s => by
    simp only [curvature_formPullback (he := he) isOpen_univ hFs.contMDiffOn (fun i => (hA i).1)
      (mem_univ _), h1, h2]
    simp only [hz, PathSystem.along, moveForm, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_smul, smul_comm]
  have h6 : ∀ x, μ ((0 : ℝ) * c) x = x := fun x => by simp [h.zero]
  simp only [h3, h4, h5, h6, γ.point_zero hy, γ.point_one hy] at key
  have h7 : moveValue v A c (γ.element • y) =
      q γ.element * moveValue v A c y * (q γ.element)⁻¹ := by
    have h8 : ∀ i, A i (γ.element • y) = q γ.element * A i y * (q γ.element)⁻¹ := fun i =>
      (hA i).2.2 γ.element y
    simp only [moveValue, h.velocity_smul he ht, h8, Finset.mul_sum, Finset.sum_mul,
      mul_smul_comm, smul_mul_assoc]
  have h8 := key.const_mul (q γ.element)⁻¹
  refine h8.congr_deriv ?_
  rw [h7, PathSystem.holonomyDeriv, PathSystem.holonomy, mul_add, mul_sub]
  simp only [mul_assoc, inv_mul_cancel_left₀ (ht.ne_zero γ.element)]

variable {κ : Type*} [Fintype κ] {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ}

/-- **The sums of transports of a moved connection**: their derivative is given by the curvature and
by the values at the ends. -/
theorem hasDerivAt_transportSum (hw : IsTransportWeight γ w) (ht : IsTwist e q)
    (hA : IsConnection I q A) (c : ℂ) (y : M) :
    HasDerivAt (fun r : ℝ => transportSum q γ w (fun i x => A i (μ (r * c) x)) y)
      (transportSumDeriv q γ w A (moveForm he v A c) y +
        (transportSum q γ w A y * moveValue v A c x₀ -
          moveValue v A c y * transportSum q γ w A y)) 0 := by
  have h1 : ∀ k, HasDerivAt (fun r : ℝ => w k y • (γ k).holonomy q (fun i x => A i (μ (r * c) x)) y)
      (w k y • ((γ k).holonomyDeriv q A (moveForm he v A c) y +
        ((γ k).holonomy q A y * moveValue v A c x₀ -
          moveValue v A c y * (γ k).holonomy q A y))) 0 := fun k => by
    by_cases hy : y ∈ (γ k).source
    · exact (h.hasDerivAt_holonomy he ht hA c hy).const_smul (w k y)
    · simpa [hw.eq_zero hy] using hasDerivAt_const (0 : ℝ) (0 : ℍ[ℝ])
  refine (HasDerivAt.fun_sum fun k _ => h1 k).congr_deriv ?_
  simp only [transportSum, transportSumDeriv, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

end IsPlaneMotion

end FurtherProofs.PropertyP
