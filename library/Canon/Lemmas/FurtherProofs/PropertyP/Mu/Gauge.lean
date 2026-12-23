/-
Gauge transformations of solutions with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PointChart
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Gauge transformations and insertions

A gauge transformation `u` multiplies a sum of transports to the point `x` by `u⁻¹` at `x` on the
left and by `u` at the base point on the right.  Such a change of the values of the conditions
preserves the orientation.

## Main definitions

* `FurtherProofs.PropertyP.conditionTurn a b`: the multiplication of the values by `a` and `b`.
* `FurtherProofs.PropertyP.Insertions.IsAdmissible C P`: smooth insertions where the perturbation
  vanishes.

## Main results

* `FurtherProofs.PropertyP.det_conditionTurn_pos`: it preserves the orientation.
* `FurtherProofs.PropertyP.transportSumDeriv_gaugeTransform`: the first variation of the sums of
  transports.
* `FurtherProofs.PropertyP.Insertions.derivForm_gaugeTransform`,
  `FurtherProofs.PropertyP.Insertions.derivPoints_gaugeTransform`: the derivatives of the
  conditions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Turn

variable {ι : Type*} (Φ : Type*) [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

/-- The multiplication of the values of conditions by quaternions from both sides. -/
def conditionTurn (a b : ι → ℍ[ℝ]) : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ :=
  .pi fun i => (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (a i) (b i)).prodMap (.id ℝ Φ) ∘L .proj i

variable {Φ} {a b : ι → ℍ[ℝ]}

@[simp]
theorem conditionTurn_apply (v : ι → ℍ[ℝ] × Φ) (i : ι) :
    conditionTurn Φ a b v i = (a i * (v i).1 * b i, (v i).2) := rfl

theorem isInvertible_conditionTurn (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0) :
    (conditionTurn Φ a b).IsInvertible := by
  refine .of_inverse (g := conditionTurn Φ (fun i => (a i)⁻¹) fun i => (b i)⁻¹) ?_ ?_
  · refine ContinuousLinearMap.ext fun v => funext fun i => Prod.ext ?_ rfl
    show a i * ((a i)⁻¹ * (v i).1 * (b i)⁻¹) * b i = (v i).1
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (ha i), one_mul, mul_assoc,
      inv_mul_cancel₀ (hb i), mul_one]
  · refine ContinuousLinearMap.ext fun v => funext fun i => Prod.ext ?_ rfl
    show (a i)⁻¹ * (a i * (v i).1 * b i) * (b i)⁻¹ = (v i).1
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (ha i), one_mul, mul_assoc,
      mul_inv_cancel₀ (hb i), mul_one]

variable (ι) in
/-- Families of unit quaternions are connected. -/
theorem isPreconnected_unitQuaternions :
    IsPreconnected {p : (ι → ℍ[ℝ]) × (ι → ℍ[ℝ]) | (∀ i, ‖p.1 i‖ = 1) ∧ ∀ i, ‖p.2 i‖ = 1} := by
  have h1 : IsPreconnected (Metric.sphere (0 : ℍ[ℝ]) 1) :=
    isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, Quaternion.finrank_eq_four]
      norm_num) 0 1
  have h2 := isPreconnected_univ_pi fun _ : ι => h1
  convert h2.prod h2 using 1
  ext p
  simp

theorem continuous_conditionTurn [Fintype ι] [FiniteDimensional ℝ Φ] :
    Continuous fun p : (ι → ℍ[ℝ]) × (ι → ℍ[ℝ]) => conditionTurn Φ p.1 p.2 := by
  refine continuous_clm_apply.2 fun v => continuous_pi fun i => ?_
  simp only [conditionTurn_apply]
  fun_prop

/-- **The multiplication by unit quaternions** preserves the orientation of the values. -/
theorem det_conditionTurn_pos [Fintype ι] [FiniteDimensional ℝ Φ] (ha : ∀ i, ‖a i‖ = 1)
    (hb : ∀ i, ‖b i‖ = 1) : 0 < LinearMap.det (conditionTurn Φ a b).toLinearMap := by
  have hdet : Continuous fun p : (ι → ℍ[ℝ]) × (ι → ℍ[ℝ]) => (conditionTurn Φ p.1 p.2).det :=
    ContinuousLinearMap.continuous_det.comp continuous_conditionTurn
  by_contra h
  have h1 : conditionTurn Φ (1 : ι → ℍ[ℝ]) 1 = .id ℝ _ :=
    ContinuousLinearMap.ext fun v => funext fun i => by simp
  have h2 := (isPreconnected_unitQuaternions ι).intermediate_value (a := (a, b)) (b := (1, 1))
    ⟨ha, hb⟩ (by simp) hdet.continuousOn
  obtain ⟨p, hp, hp0⟩ := h2 (show (0 : ℝ) ∈ _ from ⟨not_lt.1 h, by
    simp [h1, ContinuousLinearMap.det]⟩)
  obtain ⟨L, hL⟩ := isInvertible_conditionTurn (Φ := Φ) (a := p.1) (b := p.2)
    (fun i => norm_ne_zero_iff.1 (by simp [hp.1 i])) fun i => norm_ne_zero_iff.1 (by simp [hp.2 i])
  exact L.toLinearEquiv.isUnit_det'.ne_zero ((congrArg ContinuousLinearMap.det hL).trans hp0)

end Turn

section Variation

/-- A function which intertwines two paths intertwines the transports at all times. -/
theorem IsImaginaryPath.mul_transport_eq {a b f f' : ℝ → ℍ[ℝ]} (ha : IsImaginaryPath a)
    (hb : IsImaginaryPath b) (hf : ∀ s, HasDerivAt f (f' s) s)
    (h : ∀ s, f' s + a s * f s = f s * b s) (s : ℝ) :
    f s * transport b s = transport a s * f 0 := by
  have h1 := ha.eq_transport_mul (u := fun s => f s * transport b s) (fun s => by
    refine ((hf s).mul (hasDerivAt_transport hb.continuous s)).congr_deriv ?_
    rw [eq_sub_of_add_eq (h s)]
    noncomm_ring) s
  rwa [transport_zero hb.continuous, mul_one] at h1

/-- The conjugation by a quaternion. -/
private def conjEquiv {u : ℍ[ℝ]} (hu : u ≠ 0) : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ] :=
  .equivOfInverse (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] u⁻¹ u)
    (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] u u⁻¹)
    (fun v => by simp [mul_assoc, hu])
    fun v => by simp [mul_assoc, hu]

/-- **The first variation of the transport** is equivariant. -/
theorem IsImaginaryPath.mul_transportDeriv_eq {a b f f' c : ℝ → ℍ[ℝ]} (ha : IsImaginaryPath a)
    (hb : IsImaginaryPath b) (hf : ∀ s, HasDerivAt f (f' s) s)
    (h : ∀ s, f' s + a s * f s = f s * b s) (hf1 : ∀ s, ‖f s‖ = 1) :
    f 1 * transportDeriv b (fun s => (f s)⁻¹ * c s * f s) = transportDeriv a c * f 0 := by
  have h1 := ha.mul_transport_eq hb hf h
  have h0 : ∀ s, f s ≠ 0 := fun s => norm_ne_zero_iff.1 (by simp [hf1 s])
  have hstar : ∀ s, star (f s) = (f s)⁻¹ := fun s => by
    rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hf1 s]
    simp
  have h2 : ∀ s, dressed b (fun s => (f s)⁻¹ * c s * f s) s = (f 0)⁻¹ * dressed a c s * f 0 :=
    fun s => by
      have h3 : transport b s = (f s)⁻¹ * (transport a s * f 0) := by
        rw [← h1, inv_mul_cancel_left₀ (h0 s)]
      rw [dressed, dressed, h3, ← hstar, ← hstar, star_mul, star_mul, star_star]
      simp only [mul_assoc, hstar, mul_inv_cancel_left₀ (h0 s)]
  have h3 : ∫ s in (0 : ℝ)..1, dressed b (fun s => (f s)⁻¹ * c s * f s) s =
      (f 0)⁻¹ * (∫ s in (0 : ℝ)..1, dressed a c s) * f 0 := by
    simp only [h2, intervalIntegral.integral_of_le zero_le_one]
    exact (conjEquiv (h0 0)).integral_comp_comm (dressed a c)
  rw [transportDeriv, transportDeriv, mul_neg, neg_mul, ← mul_assoc, h1, h3]
  simp only [mul_assoc, mul_inv_cancel_left₀ (h0 0)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ x : M} {A : ι → M → ℍ[ℝ]}
  {u : M → ℍ[ℝ]} (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A)
  (hu : u ∈ gaugeGroup I q) (a : ι → M → ℍ[ℝ])

include ht he hA hu

/-- Gauge transformations act on the first variation of the transports. -/
theorem PathSystem.holonomyDeriv_gaugeTransform {γ : PathSystem e G x₀} (hx : x ∈ γ.source) :
    γ.holonomyDeriv q (gaugeTransform e u A) (fun i y => (u y)⁻¹ * a i y * u y) x =
      (u x)⁻¹ * γ.holonomyDeriv q A a x * u x₀ := by
  have hu0 := ne_zero_of_mem_gaugeGroup hu
  have hB := hA.gaugeTransform ht he hu
  have h1 := (isImaginaryPath_along (fun i => (hA i).1.continuous) (fun i => (hA i).2.1)
    hx).mul_transportDeriv_eq (isImaginaryPath_along (fun i => (hB i).1.continuous)
      (fun i => (hB i).2.1) hx) (f := fun s => u (γ.point (s, x))) (c := γ.along a x)
    (fun s => (γ.hasVelocityAt hx s).hasDerivAt_comp (hu.1.mdifferentiable (by simp) _))
    (fun s => ?_) fun s => hu.2.1 _
  · have h2 : (fun s => (u (γ.point (s, x)))⁻¹ * γ.along a x s * u (γ.point (s, x))) =
        γ.along (fun i y => (u y)⁻¹ * a i y * u y) x := funext fun s => by
      simp only [along, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [h2, γ.point_one hx, γ.point_zero hx, isTwisted_of_mem_gaugeGroup ht hu γ.element x] at h1
    rw [holonomyDeriv, holonomyDeriv, mul_assoc _ _ (u x₀), mul_assoc _ _ (u x₀), ← h1]
    simp only [mul_assoc, inv_mul_cancel_left₀ (ht.ne_zero γ.element), inv_mul_cancel_left₀ (hu0 x)]
  · have h2 : ∀ i y, frameDeriv e i u y + A i y * u y = u y * gaugeTransform e u A i y :=
      fun i y => by
        simp only [gaugeTransform, mul_add, mul_assoc, mul_inv_cancel_left₀ (hu0 y)]
        rw [add_comm]
    simp only [along, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc, ← h2,
      smul_add, Finset.sum_add_distrib]

/-- **Gauge transformations act on the first variation of the sums of transports**, if the weights
vanish off the sources of the path systems. -/
theorem transportSumDeriv_gaugeTransform {κ : Type*} [Fintype κ] {γ : κ → PathSystem e G x₀}
    {w : κ → M → ℝ} (hw : ∀ k, x ∉ (γ k).source → w k x = 0) :
    transportSumDeriv q γ w (gaugeTransform e u A) (fun i y => (u y)⁻¹ * a i y * u y) x =
      (u x)⁻¹ * transportSumDeriv q γ w A a x * u x₀ := by
  rw [transportSumDeriv, transportSumDeriv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hx : x ∈ (γ k).source
  · rw [PathSystem.holonomyDeriv_gaugeTransform ht he hA hu a hx, mul_smul_comm, smul_mul_assoc]
  · simp [hw k hx]

omit [FiniteDimensional ℝ E] ht he hu in
/-- **The sum of the transports of a connection** is smooth. -/
theorem IsTransportWeight.contMDiff_transportSum {κ : Type*} [Fintype κ]
    {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ} (hw : IsTransportWeight γ w) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (transportSum q γ w A) := by
  refine contMDiff_infty.2 fun n x => ?_
  have h1 := hw.contMDiffAt_transportSum (q := q) (Z := ℝ) (A := fun _ => A) (z := 0) (x := x) n
    (Filter.Eventually.of_forall fun _ i => (hA i).1.continuous)
    (Filter.Eventually.of_forall fun _ i => (hA i).2.1) fun k _ s _ i =>
      (((hA i).1.of_le (mod_cast le_top)).contMDiffAt.comp _ contMDiffAt_snd)
  exact h1.comp x (contMDiffAt_const.prodMk contMDiffAt_id)

end Variation

namespace Insertions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι κ Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]

theorem derivPoints_apply [Fintype κ] (C : Insertions e G ι κ Φ) (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M)
    (ξ : ι → ℍ[ℝ]) (i : ι) : C.derivPoints q A x ξ i =
      (frameDifferential e (transportSum q (C.path i) (C.weight i) A) (x i) (ξ i),
        frameDifferential e (C.place i) (x i) (ξ i)) := rfl

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {C : Insertions e G ι κ Φ}
  {A : Fin 4 → M → ℍ[ℝ]} {u : M → ℍ[ℝ]}

section Weights

variable [BoundarylessManifold I M] [Fintype κ] {x : ι → M} (ht : IsTwist e q)
  (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A) (hu : u ∈ gaugeGroup I q)
  (hw : ∀ i k y, y ∉ (C.path i k).source → C.weight i k y = 0)

include ht he hA hu hw

/-- Gauge transformations act on the values. -/
theorem value_gaugeTransform : C.value q (gaugeTransform e u A) x =
    conditionTurn Φ (fun i => (u (x i))⁻¹) (fun i => u (C.base i)) (C.value q A x) :=
  funext fun i => Prod.ext (transportSum_gaugeTransform ht he hA hu fun k => hw i k _) rfl

/-- **Gauge transformations act on the derivative in the connection.** -/
theorem derivForm_gaugeTransform (a : Fin 4 → M → ℍ[ℝ]) :
    C.derivForm q (gaugeTransform e u A) (fun i y => (u y)⁻¹ * a i y * u y) x =
      conditionTurn Φ (fun i => (u (x i))⁻¹) (fun i => u (C.base i)) (C.derivForm q A a x) :=
  funext fun i => Prod.ext (transportSumDeriv_gaugeTransform ht he hA hu a fun k => hw i k _) rfl

/-- **Gauge transformations act on the derivative in the points** where the conditions hold. -/
theorem derivPoints_gaugeTransform
    (hd : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (transportSum q (C.path i) (C.weight i) A) (x i))
    (hx : C.value q A x = 0) : C.derivPoints q (gaugeTransform e u A) x =
      conditionTurn Φ (fun i => (u (x i))⁻¹) (fun i => u (C.base i)) ∘L C.derivPoints q A x := by
  refine ContinuousLinearMap.ext fun ξ => funext fun i => Prod.ext ?_ rfl
  have h1 : transportSum q (C.path i) (C.weight i) (gaugeTransform e u A) = fun y =>
      (u y)⁻¹ * transportSum q (C.path i) (C.weight i) A y * u (C.base i) :=
    funext fun y => transportSum_gaugeTransform ht he hA hu fun k => hw i k y
  have h2 := (inv_mem_gaugeGroup hu).1.mdifferentiable (by simp) (x i)
  have h3 : transportSum q (C.path i) (C.weight i) A (x i) = 0 :=
    congrArg Prod.fst (congrFun hx i)
  have h4 : ∀ j, frameDeriv e j (transportSum q (C.path i) (C.weight i) (gaugeTransform e u A))
      (x i) = (u (x i))⁻¹ * frameDeriv e j (transportSum q (C.path i) (C.weight i) A) (x i) *
        u (C.base i) := fun j => by
    rw [h1]
    refine (frameDeriv_fun_mul e j (h2.mul (hd i))
      (mdifferentiableAt_const (c := u (C.base i)))).trans ?_
    rw [frameDeriv_fun_const, mul_zero, zero_add]
    refine congrArg (· * u (C.base i)) ((frameDeriv_fun_mul e j h2 (hd i)).trans ?_)
    rw [h3, mul_zero, add_zero]
  rw [ContinuousLinearMap.comp_apply, conditionTurn_apply, derivPoints_apply, derivPoints_apply]
  simp only [frameDifferential_apply, h4, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]

end Weights

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {P : Perturbation (I := I) e q}

/-- The regions are open sets on which the perturbation vanishes and which contain the paths to
their points, the domains are open subsets, and the weights and the functions of the points are
smooth. -/
structure IsAdmissible (C : Insertions e G ι κ Φ) (P : Perturbation (I := I) e q) : Prop where
  isOpen_region (i : ι) : IsOpen (C.region i)
  isOpen_domain (i : ι) : IsOpen (C.domain i)
  domain_subset (i : ι) : C.domain i ⊆ C.region i
  disjoint_support (i : ι) : Disjoint (C.region i) P.support
  isTransportWeight (i : ι) : IsTransportWeight (C.path i) (C.weight i)
  point_mem (i : ι) (k : κ) {x : M} : x ∈ C.region i → x ∈ tsupport (C.weight i k) →
    ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, x) ∈ C.region i
  contMDiff_place (i : ι) : ContMDiff I 𝓘(ℝ, Φ) ∞ (C.place i)

namespace IsAdmissible

variable [BoundarylessManifold I M] [Fintype κ] (hC : C.IsAdmissible P) (ht : IsTwist e q)
  (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A) (hu : u ∈ gaugeGroup I q)
  (x : ι → M)

include hC ht he hA hu

/-- Gauge transformations act on the values. -/
theorem value_gaugeTransform : C.value q (gaugeTransform e u A) x =
    conditionTurn Φ (fun i => (u (x i))⁻¹) (fun i => u (C.base i)) (C.value q A x) :=
  Insertions.value_gaugeTransform ht he hA hu fun i _ _ => (hC.isTransportWeight i).eq_zero

/-- Gauge transformations act on the derivative in the connection. -/
theorem derivForm_gaugeTransform (a : Fin 4 → M → ℍ[ℝ]) :
    C.derivForm q (gaugeTransform e u A) (fun i y => (u y)⁻¹ * a i y * u y) x =
      conditionTurn Φ (fun i => (u (x i))⁻¹) (fun i => u (C.base i)) (C.derivForm q A a x) :=
  Insertions.derivForm_gaugeTransform ht he hA hu (fun i _ _ => (hC.isTransportWeight i).eq_zero) a

/-- Gauge transformations act on the derivative in the points where the conditions hold. -/
theorem derivPoints_gaugeTransform (hx : C.value q A x = 0) :
    C.derivPoints q (gaugeTransform e u A) x =
      conditionTurn Φ (fun i => (u (x i))⁻¹) (fun i => u (C.base i)) ∘L C.derivPoints q A x :=
  Insertions.derivPoints_gaugeTransform ht he hA hu (fun i _ _ => (hC.isTransportWeight i).eq_zero)
    (fun i => ((hC.isTransportWeight i).contMDiff_transportSum (q := q) hA).mdifferentiable
      (by simp) (x i)) hx

end IsAdmissible

end Insertions

end FurtherProofs.PropertyP
