/-
Flat connections over quotients of simply connected manifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SlowLine
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SimplyConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.ParallelSections

/-!
# Flat connections over quotients by four moves

Let an orbifold be the quotient of a simply connected manifold by four moves, and let each of them
but the identity act on the fibre of a bundle of quaternion algebras at a point which it keeps.  The
sections which are parallel between two flat connections are a space of dimension four on the
manifold, where the moves have the traces four and zero.  So the invariant sections are the
multiples of one of them.  All flat connections are gauge equivalent, irreducible and
non-degenerate.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsFourfold F s e`: the hypotheses on the four moves.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsFourfold.isGaugeEquivalent`: flat connections are
  gauge equivalent.
* `FurtherProofs.Orbifold.QuaternionBundle.IsFourfold.exists_eq_const`: the parallel sections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsFourfold.exists_covForm_eq`: closed one-forms.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open MetricBundle (alongMap exists_eval isSmooth_parallel)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- The orbifold is the quotient of the manifold over it by the four moves `s`.  One of them is the
identity, and each other one acts on the fibre of the bundle `F` at a point which it keeps. -/
structure QuaternionBundle.IsFourfold (F : QuaternionBundle T) (s : Finset (Move I X))
    (e : Move I X) : Prop where
  isUniformized : IsUniformized (univ : Set (Cover I X)) s
  card_eq : s.card = 4
  mem : e ∈ s
  move_eq (y : Cover I X) : move e y = y
  exists_isTwistedFrame {m : Move I X} : m ∈ s → m ≠ e →
    ∃ x P C, F.IsTwistedFrame x m P C ∧ ∀ q, C (C q) = q

/-- Involutions of the quaternions have trace zero. -/
private theorem trace_eq_zero_of_involution {C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hC : ∀ p q, C (p * q) = C p * C q) (hCC : ∀ q, C (C q) = q) (h : ∃ q, C q ≠ q) :
    LinearMap.trace ℝ ℍ[ℝ] C.toLinearEquiv = 0 := by
  obtain ⟨q, hq⟩ := h
  set u := q - C q with hu
  have hu0 : u ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  have hCu : C u = -u := by rw [hu, map_sub, hCC, neg_sub]
  have h1 : (C.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) =
      (C.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) * LinearMap.mulLeft ℝ u * LinearMap.mulLeft ℝ u⁻¹ :=
    LinearMap.ext fun p => by simp [hu0]
  have h2 : LinearMap.mulLeft ℝ u⁻¹ * ((C.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) *
      LinearMap.mulLeft ℝ u) = -(C.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) :=
    LinearMap.ext fun p => by simp [hC, hCu, hu0]
  have h3 := congrArg (LinearMap.trace ℝ ℍ[ℝ]) h1
  rw [LinearMap.trace_mul_comm, h2, map_neg] at h3
  linarith

variable [I.Boundaryless]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section Parallel

variable [FiniteDimensional ℝ V] {K : MetricBundle T V}

variable {s : Finset (Move I X)} (hs : IsUniformized (univ : Set (Cover I X)) s)

/-- The mean over the moves. -/
private def meanMap : K.parallelSections →ₗ[ℝ] K.parallelSections :=
  (s.card : ℝ)⁻¹ • ∑ m : s, alongMap (hs.subset_source m.2)

/-- The mean at the regular points. -/
private theorem meanMap_apply (σ : K.parallelSections) {u : Cover I X} (hu : u ∈ regular) :
    (meanMap hs σ).1 u = (s.card : ℝ)⁻¹ • ∑ m ∈ s, σ.1 (move m u) := by
  have h1 : (meanMap hs σ).1 u = (s.card : ℝ)⁻¹ • ∑ m : s, K.along m σ.1 u := by
    simp [meanMap, alongMap]
  rw [h1, Finset.sum_coe_sort s fun m => K.along m σ.1 u]
  exact congrArg _ (Finset.sum_congr rfl fun m hm =>
    K.along_eq ⟨hs.subset_source hm (mem_univ u), .inl hu⟩)

variable (K) in
/-- The parallel sections over the orbifold. -/
private def belowSections : Submodule ℝ K.parallelSections where
  carrier := {σ | ∃ f, f ∘ proj = σ.1}
  add_mem' := by
    rintro σ τ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f + g, congrArg₂ (· + ·) hf hg⟩
  zero_mem' := ⟨0, rfl⟩
  smul_mem' := by
    rintro c σ ⟨f, hf⟩
    exact ⟨c • f, congrArg (c • ·) hf⟩

private theorem isProj_meanMap (h0 : s.Nonempty) :
    LinearMap.IsProj (belowSections K) (meanMap (K := K) hs) where
  map_mem σ := ⟨K.mean s σ.1, InstantonKnot.MetricBundle.IsSmooth.eq_of_dense
    (MetricBundle.isSmooth_mean hs (isSmooth_parallel σ)) (isSmooth_parallel _) dense_regular
      fun u hu => (MetricBundle.mean_proj hs (isSmooth_parallel σ) hu).trans
        (meanMap_apply hs σ hu).symm⟩
  map_id σ := by
    rintro ⟨f, hf⟩
    refine Subtype.ext (InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (isSmooth_parallel _)
      (isSmooth_parallel σ) dense_regular fun u hu => (meanMap_apply hs σ hu).trans ?_)
    have h1 (m : Move I X) (hm : m ∈ s) : σ.1 (move m u) = σ.1 u := by
      rw [← hf]
      exact congrArg f (proj_move m (hs.subset_source hm (mem_univ u)))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ (by simpa using h0.ne_empty)]

end Parallel

variable [SimplyConnectedSpace (Cover I X)] {s : Finset (Move I X)}
  (hs : IsUniformized (univ : Set (Cover I X)) s)

/-- The trace of a move which acts on the fibre at a point which it keeps. -/
private theorem trace_alongMap {F : QuaternionBundle T} {K : MetricBundle T ℍ[ℝ]}
    (hK : ∀ i j x, K.curvatureMap i j x = 0)
    (hKF : ∀ φ y, K.cover.IsSmoothAt φ y → F.cover.IsSmoothAt φ y) {x : X} {m : s}
    {P : Cover I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsTwistedFrame x m P C)
    (hC : ∀ q, C (C q) = q) :
    LinearMap.trace ℝ K.parallelSections (alongMap (hs.subset_source m.2)) = 0 := by
  obtain ⟨L, hL⟩ := exists_eval hK (lift x)
  let Q : K.parallelSections ≃ₗ[ℝ] ℍ[ℝ] := L.trans (P (lift x)).toLinearEquiv
  have h1 (σ : K.parallelSections) {u : Cover I X}
      (hu : ∀ f, F.cover.IsSmoothAt f u ↔ ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w => P w (f w)) u) :
      ContinuousAt (fun w => P w (σ.1 w)) u :=
    ContMDiffAt.continuousAt ((hu _).1 (hKF _ _ (σ.2 u).1))
  have h2 (σ : K.parallelSections) : C (Q (alongMap (hs.subset_source m.2) σ)) = Q σ := by
    have h3 := h.isSmoothAt_iff.self_of_nhds
    have h4 : ContinuousAt (fun w => P (move m w) (σ.1 (move m w))) (lift x) :=
      ContinuousAt.comp (f := move m) (g := fun w => P w (σ.1 w)) (by
        rw [h.move_lift]
        exact h1 σ h3) ((move m.1).continuousAt h.lift_mem_source)
    have h5 := eq_of_eventually_regular (C.continuous.continuousAt.comp
      (h1 (alongMap (hs.subset_source m.2) σ) h3)) h4 (by
        filter_upwards [h.apply_move] with w hw hwr
        rw [hw hwr]
        exact congrArg (fun q => C (P w q))
          (K.along_eq ⟨hs.subset_source m.2 (mem_univ w), .inl hwr⟩))
    simp only [h.move_lift] at h5
    simpa [Q, hL] using h5
  have h6 : (alongMap (hs.subset_source m.2) : K.parallelSections →ₗ[ℝ] K.parallelSections) =
      Q.symm.conj (C.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) := LinearMap.ext fun σ => by
    refine Q.injective (C.injective ((h2 σ).trans ?_))
    simp [LinearEquiv.conj_apply, hC]
  rw [h6, LinearMap.trace_conj']
  exact trace_eq_zero_of_involution h.map_mul_const hC h.exists_ne

namespace QuaternionBundle.IsFourfold

variable {F : QuaternionBundle T} {e : Move I X} (h : F.IsFourfold s e) {K : MetricBundle T ℍ[ℝ]}
  (hK : ∀ i j x, K.curvatureMap i j x = 0)
  (hKF : ∀ φ y, K.cover.IsSmoothAt φ y → F.cover.IsSmoothAt φ y)
include h hK hKF

set_option maxSynthPendingDepth 2 in
private theorem exists_belowSection : ∃ σ ∈ belowSections K, σ ≠ 0 ∧
    ∀ τ ∈ belowSections K, ∃ r : ℝ, τ = r • σ := by
  obtain ⟨y⟩ : Nonempty (Cover I X) := inferInstance
  obtain ⟨L, -⟩ := exists_eval hK y
  have : Module.Finite ℝ K.parallelSections := .equiv L.symm
  have h1 := (isProj_meanMap (K := K) h.isUniformized ⟨e, h.mem⟩).trace
  have h2 : alongMap (K := K) (h.isUniformized.subset_source h.mem) = LinearMap.id :=
    LinearMap.ext fun σ => Subtype.ext <|
      InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (isSmooth_parallel _) (isSmooth_parallel σ)
        dense_regular fun u hu => (K.along_eq ⟨h.isUniformized.subset_source h.mem (mem_univ u),
          .inl hu⟩).trans (congrArg σ.1 (h.move_eq u))
  rw [meanMap, map_smul, map_sum, Finset.sum_eq_single ⟨e, h.mem⟩ (fun m _ hm => ?_) (by simp), h2,
    LinearMap.trace_id, L.finrank_eq, Quaternion.finrank_eq_four, h.card_eq] at h1
  · norm_num at h1
    obtain ⟨σ, hσ, h3⟩ := finrank_eq_one_iff'.1 (by exact_mod_cast h1.symm :
      finrank ℝ (belowSections K) = 1)
    exact ⟨σ, σ.2, fun h => hσ (Subtype.ext h), fun τ hτ =>
      (h3 ⟨τ, hτ⟩).imp fun r hr => congrArg Subtype.val hr.symm⟩
  · obtain ⟨x, P, C, hP, hC⟩ := h.exists_isTwistedFrame m.2 fun h => hm (Subtype.ext h)
    exact trace_alongMap h.isUniformized hK hKF hP hC

/-- **The parallel sections** are the multiples of one of them. -/
private theorem exists_parallel : ∃ f, K.IsSmooth f ∧ K.gradient f = 0 ∧ (∀ x, ‖f x‖ = 1) ∧
    ∀ g, K.IsSmooth g → K.gradient g = 0 → ∃ r : ℝ, g = r • f := by
  obtain ⟨σ, ⟨f, hf⟩, h0, h1⟩ := h.exists_belowSection hK hKF
  obtain ⟨y⟩ : Nonempty (Cover I X) := inferInstance
  have hp : Function.Surjective (proj : Cover I X → X) :=
    (isOpenQuotientMap_proj I X).surjective
  have hn (z : Cover I X) : ‖σ.1 z‖ = ‖σ.1 y‖ :=
    InstantonKnot.MetricBundle.norm_eq_of_deriv_eq_zero isOpen_univ isPreconnected_univ
      (fun z _ => (σ.2 z).1.isDiffAt) (fun z _ i =>
        congrArg (fun p : PiLp 2 fun _ : Fin n => ℍ[ℝ] => p i) (σ.2 z).2) (mem_univ z) (mem_univ y)
  have hc : ‖σ.1 y‖ ≠ 0 := fun hc => h0 (Subtype.ext (funext fun z =>
    norm_eq_zero.1 ((hn z).trans hc)))
  have hs : K.IsSmooth f := (congrArg K.cover.IsSmooth hf).mpr (isSmooth_parallel σ)
  have hg : K.gradient f = 0 := hp.injective_comp_right (hs.gradient_comp_proj.trans
    ((congrArg K.cover.gradient hf).trans (funext fun z => (σ.2 z).2)))
  refine ⟨‖σ.1 y‖⁻¹ • f, hs.const_smul _, ?_, fun x => ?_, fun g hgs hg0 => ?_⟩
  · exact funext fun x => (MetricBundle.gradient_const_smul (hs.isDiffAt x) _).trans (by simp [hg])
  · obtain ⟨z, rfl⟩ := hp x
    rw [Pi.smul_apply, norm_smul, norm_inv, norm_norm, ← hn z, ← hf]
    exact inv_mul_cancel₀ (by rwa [← hn z, ← hf] at hc)
  · obtain ⟨r, hr⟩ := h1 ⟨g ∘ proj, fun z => ⟨InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hgs z,
      (congrFun hgs.gradient_comp_proj z).symm.trans (congrFun hg0 _)⟩⟩ ⟨g, rfl⟩
    refine ⟨r * ‖σ.1 y‖, hp.injective_comp_right ((congrArg Subtype.val hr).trans ?_)⟩
    show r • σ.1 = (r * ‖σ.1 y‖) • ‖σ.1 y‖⁻¹ • (f ∘ proj)
    rw [hf, smul_smul, mul_inv_cancel_right₀ hc]

omit hK hKF

variable {A B : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
  (hA0 : ∀ i j x, F.curvature A i j x = 0)
include hA hA0

/-- **All flat connections are gauge equivalent.** -/
theorem isGaugeEquivalent (hB : F.IsConnection B) (hB0 : ∀ i j x, F.curvature B i j x = 0) :
    F.IsGaugeEquivalent A B := by
  obtain ⟨f, hf, hf0, hf1, -⟩ := h.exists_parallel (K := F.between hA hB)
    (fun i j x => ContinuousLinearMap.ext fun p => by simp [curvatureMap_between, hA0, hB0])
      fun _ _ h => h
  refine ⟨f, ⟨hf, hf1⟩, funext fun x => PiLp.ext fun i => sub_eq_zero.1 ?_⟩
  rw [gaugeTransform_sub_apply (norm_ne_zero_iff.1 (by simp [hf1])), ← gradient_between hA hB, hf0]
  simp

/-- **The parallel sections** are constant. -/
theorem exists_eq_const {f : X → ℍ[ℝ]} (hf : F.IsSmooth f) (hf0 : F.covForm A f = 0) :
    ∃ r : ℝ, ∀ x, f x = r := by
  obtain ⟨g, -, -, -, hg⟩ := h.exists_parallel (K := (F.recentre hA.1).toMetricBundle)
    (fun i j x => ContinuousLinearMap.ext fun p => by
      simp [curvatureMap_recentre, hA0, Ring.lie_def]) fun _ _ h => h
  obtain ⟨r, hr⟩ := hg f hf ((gradient_recentre hA.1 f).trans hf0)
  obtain ⟨c, hc⟩ := hg 1 isSmooth_one (funext fun x => PiLp.ext fun i => deriv_one)
  refine ⟨r / c, fun x => ?_⟩
  have h1 : (1 : ℍ[ℝ]) = c • g x := congrFun hc x
  have hc0 : c ≠ 0 := fun hc0 => by simp [hc0] at h1
  rw [hr, Pi.smul_apply, ← (inv_smul_eq_iff₀ hc0).2 h1, smul_smul, ← div_eq_mul_inv,
    ← Quaternion.coe_mul_eq_smul, mul_one]

/-- **Closed one-forms are exact.** -/
theorem exists_covForm_eq {a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.IsConnection a)
    (hd : ∀ i j x, F.covExtDeriv A a i j x = 0) :
    ∃ f, F.IsSmooth f ∧ (∀ x, (f x).re = 0) ∧ F.covForm A f = a := by
  obtain ⟨f, hf, hfa⟩ := MetricBundle.exists_gradient_eq_of_simplyConnected
    (F := (F.recentre hA.1).toMetricBundle) (a := a) h.isUniformized
      (fun i j x => ContinuousLinearMap.ext fun p => by
        simp [curvatureMap_recentre, hA0, Ring.lie_def]) ha.1 fun i j x =>
          (extDeriv_recentre hA.1 a i j x).trans (hd i j x)
  have h1 := hf.isDiffAt
  refine ⟨fun x => (2 : ℝ)⁻¹ • (f x - star (f x)), (hf.sub (isSmooth_star hf)).const_smul _,
    fun x => by simp, ?_⟩
  rw [← gradient_recentre hA.1]
  funext x
  ext i : 1
  have h2 : (F.recentre hA.1).deriv i f x = a x i :=
    congrArg (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => a i) (congrFun hfa x)
  have h3 : star (a x i) = -a x i := by
    rw [Quaternion.star_eq_neg]
    exact ha.2 x i
  refine (MetricBundle.deriv_const_smul ((h1 x).sub (isDiffAt_star (h1 x))) _).trans ?_
  rw [MetricBundle.deriv_sub (h1 x) (isDiffAt_star (h1 x)), deriv_star (h1 x), h2, h3,
    sub_neg_eq_add, ← two_smul ℝ, inv_smul_smul₀ two_ne_zero]

end QuaternionBundle.IsFourfold

end FurtherProofs.Orbifold
