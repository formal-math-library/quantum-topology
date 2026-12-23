/-
Flat ends and translations and rotations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Contraction
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CoverVolume
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Path

/-!
# Flat ends and translations and rotations

Let a connection be flat far out.  The transport along the motions from a point to its translate is
a gauge transformation, which carries the moved connection back where the connection is flat.  So a
moved solution near the connection has a transform which is near it again.

## Main definition

* `FurtherProofs.PropertyP.moveTransport`: the transport along the motions.

## Main results

* `FurtherProofs.PropertyP.IsPlaneMotion.gaugeTransform_moveTransport`: moved connections are
  carried back.
* `FurtherProofs.PropertyP.IsPlaneMotion.exists_mem_solutionsNear`: moved solutions.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open Set Filter Manifold MeasureTheory FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A : Fin 4 → M → ℍ[ℝ]} {q : G → ℍ[ℝ]}

/-- The transport of the form `A` along the motions by `s c` for `0 ≤ s ≤ 1`. -/
def moveTransport {M : Type*} (v : Fin 4 → M → ℂ) (μ : ℂ → M → M) (A : Fin 4 → M → ℍ[ℝ]) (c : ℂ)
    (x : M) : ℍ[ℝ] :=
  transport (fun s => moveValue v A c (μ (s * c) x)) 1

namespace IsPlaneMotion

variable [IsManifold I ∞ M] [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ)
  (h : IsPlaneMotion G e v ρ μ) (hA : IsConnection I q A) (c : ℂ)
include h hA

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
theorem isImaginaryPath_moveValue (x : M) :
    IsImaginaryPath fun s : ℝ => moveValue v A c (μ (s * c) x) := by
  refine ⟨(h.contMDiff_moveValue (fun i => (hA i).1) c).continuous.comp
    (h.contMDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ => ((s * c : ℂ), x))),
    fun s => ?_⟩
  simp [moveValue, Fin.sum_univ_four, (hA _).2.1]

theorem contMDiff_moveTransport : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (moveTransport v μ A c) := fun x =>
  contMDiffAt_transport (.of_forall (h.isImaginaryPath_moveValue hA c)) fun s _ => by
    have h1 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun p : M × ℝ => (p.2 * c : ℂ) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).comp_contMDiff contMDiff_snd
    exact ((h.contMDiff_moveValue (fun i => (hA i).1) c).comp
      (h.contMDiff.comp (h1.prodMk contMDiff_fst))).contMDiffAt

include he

omit [BoundarylessManifold I M] in
theorem moveValue_smul (ht : IsTwist e q) (g : G) (x : M) :
    moveValue v A c (g • x) = q g * moveValue v A c x * (q g)⁻¹ := by
  have h1 : ∀ i, A i (g • x) = q g * A i x * (q g)⁻¹ := fun i => (hA i).2.2 g x
  simp only [moveValue, h.velocity_smul he ht, h1, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]

/-- The transport along the motions is a gauge transformation. -/
theorem moveTransport_mem (ht : IsTwist e q) : moveTransport v μ A c ∈ gaugeGroup I q := by
  have hi := h.isImaginaryPath_moveValue hA c
  refine ⟨h.contMDiff_moveTransport hA c, fun x => (hi x).norm_transport 1, fun g x => ?_⟩
  have h1 : (fun s : ℝ => moveValue v A c (μ (s * c) (g • x))) =
      fun s : ℝ => q g * moveValue v A c (μ (s * c) x) * (q g)⁻¹ := funext fun s => by
    rw [h.smul, h.moveValue_smul he hA c ht]
  rw [moveTransport, h1, (hi x).transport_conj (ht.ne_zero g) 1, mul_assoc,
    inv_mul_cancel₀ (ht.ne_zero g), mul_one]
  rfl

variable [FiniteDimensional ℝ E]

/-- The derivative of the transport along motions through a part where the connection is flat. -/
theorem frameDeriv_moveTransport {x : M}
    (hflat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, curvature he A i j (μ (s * c) x) = 0) (i : Fin 4) :
    frameDeriv e i (moveTransport v μ A c) x =
      moveTransport v μ A c x * A i x - A i (μ c x) * moveTransport v μ A c x := by
  obtain ⟨p, hp, hp0, hpv⟩ := exists_hasVelocityAt_single e x i
  set F : ℝ × ℝ → M := fun z => μ (z.2 * c) (p z.1)
  have hFa : ∀ r s, F (r, s) = μ (s * c) (p r) := fun _ _ => rfl
  have hFs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ F := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.2 * c : ℂ) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const
    exact h.contMDiff.comp (h1.contMDiff.prodMk (hp.comp contDiff_fst.contMDiff))
  have hFd : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I F := hFs.mdifferentiable (by simp)
  have hB : ContDiff ℝ ∞ (formPullback he F A) := contDiffOn_univ.1
    (contDiffOn_formPullback isOpen_univ hFs.contMDiffOn fun i => (hA i).1)
  have key := hasDerivAt_transport_strip hB (fun x v => re_formPullback (fun i => (hA i).2.1) v) 0
  have h1 : ∀ r s k, he.coeff k (F (r, s)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (r, s) (0, 1)) =
      inner ℝ c (v k (F (r, s))) := fun r s k => by
    have h0 : ∀ t, F (r, s + t) = μ (t * c) (F (r, s)) := fun t => by
      simp only [hFa]
      rw [← h.add, ← add_mul, add_comm, Complex.ofReal_add]
    have h1 := ((h.hasVelocityAt c (F (r, s))).congr (.of_forall h0)).coeff_mfderiv he (F := F)
      (φ := fun t => (r, s + t)) (hFd _) ((hasDerivAt_const 0 r).prodMk
        ((hasDerivAt_id (0 : ℝ)).const_add s)) k
    beta_reduce at h1
    rwa [add_zero] at h1
  have h2 : ∀ s k, he.coeff k (F (0, s)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I F (0, s) (1, 0)) =
      (Pi.single i 1 : Fin 4 → ℝ) k := fun s k =>
    (h.hasVelocityAt_comp hpv (s * c)).coeff_mfderiv he (F := F) (φ := fun r => (r, s))
      (hFd _) ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 s)) k
  have h3 : ∀ r s, formPullback he F A (r, s) (0, 1) = moveValue v A c (F (r, s)) :=
    fun r s => by
      simp only [formPullback_apply, h1]
      rfl
  have h4 : ∀ s, formPullback he F A (0, s) (1, 0) = A i (μ (s * c) x) := fun s => by
    simp only [formPullback_apply, h2]
    simp [Pi.single_apply, hFa, hp0]
  have h5 : ∀ s ∈ Icc (0 : ℝ) 1, formCurvature (formPullback he F A) (0, s) (1, 0) (0, 1) = 0 :=
      fun s hs => by
    rw [curvature_formPullback (he := he) isOpen_univ hFs.contMDiffOn (fun i => (hA i).1)
      (mem_univ _)]
    exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
      rw [hFa, hp0, hflat s hs, smul_zero]
  have h6 : transportDeriv (fun s => formPullback he F A (0, s) (0, 1))
      (fun s => formCurvature (formPullback he F A) (0, s) (1, 0) (0, 1)) = 0 := by
    rw [transportDeriv, intervalIntegral.integral_congr (g := fun _ => (0 : ℍ[ℝ])) fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      simp [dressed, h5 s hs]]
    simp
  have h7 := hpv.hasDerivAt_comp ((h.contMDiff_moveTransport hA c).mdifferentiable (by simp) _)
  rw [h6, zero_add] at key
  simp only [h3, h4] at key
  have h8 := h7.unique key
  simp only [hFa, hp0, Complex.ofReal_zero, zero_mul, h.zero, Complex.ofReal_one, one_mul] at h8
  refine Eq.trans ?_ h8
  simp [Pi.single_apply]

/-- **Moved connections** are transformed back where the connection is flat along the motions. -/
theorem gaugeTransform_moveTransport {x : M}
    (hflat : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i j, curvature he A i j (μ (s * c) x) = 0) (i : Fin 4) :
    gaugeTransform e (moveTransport v μ A c) (fun i x => A i (μ c x)) i x = A i x := by
  have h1 : moveTransport v μ A c x ≠ 0 := norm_ne_zero_iff.1 (by
    rw [show ‖moveTransport v μ A c x‖ = 1 from
      (h.isImaginaryPath_moveValue hA c x).norm_transport 1]
    exact one_ne_zero)
  rw [gaugeTransform, h.frameDeriv_moveTransport he hA c hflat, mul_sub, ← mul_assoc, ← mul_assoc,
    inv_mul_cancel₀ h1, one_mul]
  abel

omit [BoundarylessManifold I M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] he hA in
/-- What holds far out holds along the motions from points far out. -/
theorem eventually_forall_move {p : M → Prop} (hp : ∀ᶠ x in cocompact M, p x) :
    ∀ᶠ x in cocompact M, ∀ s ∈ Icc (0 : ℝ) 1, p (μ (s * c) x) := by
  obtain ⟨K, hK, hKp⟩ := mem_cocompact.1 hp
  refine mem_cocompact.2 ⟨(fun y : ℝ × M => μ (-(y.1 * c)) y.2) '' (Icc 0 1 ×ˢ K),
    (isCompact_Icc.prod hK).image (h.contMDiff.continuous.comp
      (by fun_prop : Continuous fun y : ℝ × M => (-(y.1 * c : ℂ), y.2))), fun x hx s hs => ?_⟩
  by_contra hps
  have h1 : μ (s * c) x ∈ K := by
    by_contra h1
    exact hps (hKp h1)
  exact hx ⟨(s, μ (s * c) x), ⟨hs, h1⟩, h.neg_move _ x⟩

section Volume

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

omit he hA in
/-- The motions preserve the volume. -/
theorem measurePreserving : MeasurePreserving (μ c) (frameVolume e) (frameVolume e) := by
  refine ⟨(h.contMDiff_move c).continuous.measurable, ?_⟩
  have h1 := map_frameVolume_eq_nsmul (h.isLocalDiffeomorph c) (h.mfderiv_eq c) one_pos fun y => by
    have h2 : μ c ⁻¹' {y} = {μ (-c) y} := Set.ext fun x =>
      ⟨fun hx => by rw [mem_singleton_iff, ← mem_singleton_iff.1 hx, h.neg_move], fun hx => by
        rw [mem_singleton_iff.1 hx]
        exact h.move_neg c y⟩
    rw [h2, ncard_singleton]
  rwa [Nat.cast_one, one_smul] at h1

omit he hA in
theorem isNear_comp {B C : Fin 4 → M → ℍ[ℝ]} (hBC : IsNear e B C) :
    IsNear e (fun i x => B i (μ c x)) (fun i x => C i (μ c x)) where
  memLp_two := hBC.memLp_two.comp_measurePreserving (h.measurePreserving c)
  exists_norm_le := hBC.exists_norm_le.imp fun _ hK x => hK (μ c x)

variable [T2Space M]

/-- **Moved connections near a connection with flat ends** have transforms near it. -/
theorem exists_isNear (ht : IsTwist e q)
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0) :
    ∃ u ∈ gaugeGroup I q, ∀ B, IsNear e B A →
      IsNear e (gaugeTransform e u fun i x => B i (μ c x)) A := by
  have hu := h.moveTransport_mem he hA c ht
  refine ⟨_, hu, fun B hB => ((h.isNear_comp c hB).gaugeTransform hu).trans ?_⟩
  set u := moveTransport v μ A c
  set D := gaugeTransform e u (fun i x => A i (μ c x)) - A
  obtain ⟨K, hK, hKD⟩ := mem_cocompact.1 (h.eventually_forall_move c hflat)
  have h1 : HasCompactSupport (toForm D) := .intro hK fun x hx => PiLp.ext fun i =>
    sub_eq_zero.2 (h.gaugeTransform_moveTransport he hA c (hKD hx) i)
  have h2 : Continuous (toForm D) := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (((h.isConnection_comp hA c).gaugeTransform ht he hu i).1.continuous.sub (hA i).1.continuous))
  have := isLocallyFiniteMeasure_frameVolume he
  exact ⟨h2.memLp_of_hasCompactSupport h1, h1.exists_bound_of_continuous h2⟩

/-- **Moved solutions** have transforms near a connection with flat ends. -/
theorem exists_mem_solutionsNear (ht : IsTwist e q)
    (hflat : ∀ᶠ x in cocompact M, ∀ i j, curvature he A i j x = 0) {B : Fin 4 → M → ℍ[ℝ]}
    (hB : B ∈ solutionsNear he (0 : Perturbation (I := I) e q) A) :
    ∃ u ∈ gaugeGroup I q, gaugeTransform e u (fun i x => B i (μ c x)) ∈
      solutionsNear he (0 : Perturbation (I := I) e q) A := by
  obtain ⟨u, hu, huA⟩ := h.exists_isNear he hA c ht hflat
  have h1 := h.curvature_comp he hB.1.1 c
  refine ⟨u, hu, IsSolution.gaugeTransform hu ht ⟨h.isConnection_comp hB.1.1 c, fun i x => ?_, ?_⟩,
    huA B hB.2⟩
  · have h2 := hB.1.2 i (μ c x)
    simp only [selfDualCurvature, selfDual, h1] at h2 ⊢
    exact h2
  · have h2 : energyDensity he (fun i x => B i (μ c x)) = energyDensity he B ∘ μ c :=
      funext fun x => by simp only [energyDensity, h1, Function.comp_apply]
    rw [h2]
    exact ((h.measurePreserving c).integrable_comp hB.1.3.aestronglyMeasurable).2 hB.1.3

end Volume

end IsPlaneMotion

end FurtherProofs.PropertyP
