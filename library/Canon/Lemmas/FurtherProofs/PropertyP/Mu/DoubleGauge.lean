/-
Gauge transformations which are defined up to sign, and insertions.
-/
import Canon.Lemmas.FurtherProofs.Manifold.FrameDerivLocal
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Number

/-!
# Double-valued gauge transformations

A double-valued gauge transformation is a function `w` with values in the unit quaternions which is
smooth and twisted up to sign.  Conjugation by `w` does not depend on the signs, so `w` carries
connections to connections, and the linearised equation for a perturbation `P` to that for another
one `P'` if this is so for their derivatives.  If `w` is a gauge transformation on the regions of
the insertions, then a connection and its transform have the same sign.

## Main definitions

* `FurtherProofs.PropertyP.IsLocalGauge I q O u`: gauge transformations on the open set `O`.
* `FurtherProofs.PropertyP.IsDoubleGauge e q w A B`: the function `w` carries `A` to `B`.

## Main results

* `FurtherProofs.PropertyP.Insertions.IsAdmissible.conditionTurn_eq`: gauge transformations on the
  regions act on the conditions.
* `FurtherProofs.PropertyP.insertionSign_eq_of_isDoubleGauge`: the sign is invariant.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Path

variable {a b c f f' : ℝ → ℍ[ℝ]}

/-- A function which intertwines two paths on the unit interval is there a solution on the line. -/
theorem IsImaginaryPath.exists_eqOn (ha : IsImaginaryPath a) (hb : IsImaginaryPath b)
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, f' s + a s * f s = f s * b s) (h0 : ‖f 0‖ = 1) :
    ∃ F F' : ℝ → ℍ[ℝ], (∀ s, HasDerivAt F (F' s) s) ∧ (∀ s, F' s + a s * F s = F s * b s) ∧
      (∀ s, ‖F s‖ = 1) ∧ EqOn f F (Icc 0 1) := by
  refine ⟨fun s => transport a s * f 0 * star (transport b s), _, fun s =>
    ((hasDerivAt_transport ha.continuous s).mul_const (f 0)).mul (hb.hasDerivAt_star_transport s),
    fun s => by noncomm_ring, fun s => by
      rw [norm_mul, norm_mul, Quaternion.norm_star, ha.norm_transport, hb.norm_transport, h0,
        one_mul, mul_one], fun s hs => ?_⟩
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r => star (transport a r) * f r * transport b r) 0 s := fun s hs => by
    refine (((ha.hasDerivAt_star_transport s).mul (hf s hs)).mul
      (hasDerivAt_transport hb.continuous s)).congr_deriv ?_
    rw [eq_sub_of_add_eq (h s hs)]
    simp only [Pi.mul_apply]
    noncomm_ring
  have h2 := constant_of_has_deriv_right_zero (f := fun r => star (transport a r) * f r *
    transport b r) (fun s hs => (h1 s hs).continuousAt.continuousWithinAt)
    (fun s hs => (h1 s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) s hs
  simp only [transport_zero ha.continuous, transport_zero hb.continuous, star_one, one_mul,
    mul_one] at h2
  rw [← h2]
  simp only [← mul_assoc, ha.transport_mul_star, one_mul]
  rw [mul_assoc, hb.transport_mul_star, mul_one]

end Path

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ x : M} {A B : ι → M → ℍ[ℝ]}
  {O : Set M} {u : M → ℍ[ℝ]}

variable (I) in
/-- The function `u` with values in the unit quaternions is a gauge transformation on the open set
`O`. -/
structure IsLocalGauge (q : G → ℍ[ℝ]) (O : Set M) (u : M → ℍ[ℝ]) : Prop where
  isOpen : IsOpen O
  norm_eq_one (x : M) : ‖u x‖ = 1
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u O
  smul (g : G) {x : M} : x ∈ O → g • x ∈ O → u (g • x) = q g * u x * (q g)⁻¹

omit [Fintype ι] in
theorem IsLocalGauge.ne_zero (hu : IsLocalGauge I q O u) (x : M) : u x ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [hu.norm_eq_one])

theorem IsLocalGauge.inv (hu : IsLocalGauge I q O u) : IsLocalGauge I q O fun x => (u x)⁻¹ where
  isOpen := hu.isOpen
  norm_eq_one x := by rw [norm_inv, hu.norm_eq_one, inv_one]
  contMDiffOn x hx := by
    have h1 : ContDiffAt ℝ ∞ Inv.inv (u x) := by
      simpa [Ring.inverse_eq_inv'] using
        contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (u x) (hu.ne_zero x))
    exact h1.contMDiffAt.comp_contMDiffWithinAt x (hu.contMDiffOn x hx)
  smul g x hx hgx := by rw [hu.smul g hx hgx, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

/-- Gauge transformations near the paths act on the transports and on their first variation. -/
theorem IsLocalGauge.holonomy_eq (hu : IsLocalGauge I q O u) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hB : IsConnection I q B)
    (h : ∀ i, ∀ y ∈ O, B i y = gaugeTransform e u A i y)
    {γ : PathSystem e G x₀} (hx : x ∈ γ.source) (hxO : x ∈ O)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, γ.point (s, x) ∈ O) :
    γ.holonomy q B x = (u x)⁻¹ * γ.holonomy q A x * u x₀ ∧ ∀ a : ι → M → ℍ[ℝ],
      γ.holonomyDeriv q B (fun i y => (u y)⁻¹ * a i y * u y) x =
        (u x)⁻¹ * γ.holonomyDeriv q A a x * u x₀ := by
  have ha := PathSystem.isImaginaryPath_along (fun i => (hA i).1.continuous) (fun i => (hA i).2.1)
    hx
  have hb := PathSystem.isImaginaryPath_along (fun i => (hB i).1.continuous) (fun i => (hB i).2.1)
    hx
  have h0 := hγ 0 (by simp)
  have h1 := hγ 1 (by simp)
  rw [γ.point_zero hx] at h0
  rw [γ.point_one hx] at h1
  obtain ⟨F, F', hF, hFab, hF1, hFu⟩ := ha.exists_eqOn hb (f := fun s => u (γ.point (s, x)))
    (fun s hs => (γ.hasVelocityAt hx s).hasDerivAt_comp ((hu.contMDiffOn.contMDiffAt
      (hu.isOpen.mem_nhds (hγ s hs))).mdifferentiableAt (by simp))) (fun s hs => by
      have h2 : ∀ i, frameDeriv e i u (γ.point (s, x)) +
          A i (γ.point (s, x)) * u (γ.point (s, x)) =
            u (γ.point (s, x)) * B i (γ.point (s, x)) := fun i => by
        rw [h i _ (hγ s hs), gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (hu.ne_zero _), one_mul, one_mul, add_comm]
      simp only [PathSystem.along, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc,
        ← h2, smul_add, Finset.sum_add_distrib])
    (hu.norm_eq_one _)
  have hF0 : F 0 = u x₀ := (hFu (by simp)).symm.trans (congrArg u (γ.point_zero hx))
  have hFx : F 1 = q γ.element * u x * (q γ.element)⁻¹ :=
    (hFu (by simp)).symm.trans ((congrArg u (γ.point_one hx)).trans (hu.smul γ.element hxO h1))
  have key : ∀ v v' : ℍ[ℝ], F 1 * v = v' * F 0 →
      (q γ.element)⁻¹ * v = (u x)⁻¹ * ((q γ.element)⁻¹ * v') * u x₀ := fun v v' hv => by
    rw [hFx, hF0] at hv
    rw [mul_assoc _ _ (u x₀), mul_assoc _ _ (u x₀), ← hv]
    simp only [mul_assoc, inv_mul_cancel_left₀ (ht.ne_zero γ.element),
      inv_mul_cancel_left₀ (hu.ne_zero x)]
  refine ⟨key _ _ (ha.mul_transport_eq hb hF hFab 1), fun a => key _ _ ?_⟩
  rw [← ha.mul_transportDeriv_eq hb hF hFab hF1]
  refine congrArg (fun y => F 1 * -(transport (γ.along B x) 1 * y))
    (intervalIntegral.integral_congr fun s hs => ?_)
  rw [uIcc_of_le zero_le_one] at hs
  simp only [dressed, ← hFu hs, PathSystem.along, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]

/-- Gauge transformations near the paths act on the sums of transports. -/
theorem IsLocalGauge.transportSum_eq (hu : IsLocalGauge I q O u) (ht : IsTwist e q)
    (hA : IsConnection I q A) (hB : IsConnection I q B)
    (h : ∀ i, ∀ y ∈ O, B i y = gaugeTransform e u A i y) {κ : Type*} [Fintype κ]
    {γ : κ → PathSystem e G x₀} {w : κ → M → ℝ} (hw : IsTransportWeight γ w)
    (hγ : ∀ k, ∀ y ∈ O, y ∈ tsupport (w k) → ∀ s ∈ Icc (0 : ℝ) 1, (γ k).point (s, y) ∈ O)
    (hx : x ∈ O) : transportSum q γ w B x = (u x)⁻¹ * transportSum q γ w A x * u x₀ ∧
      ∀ a : ι → M → ℍ[ℝ], transportSumDeriv q γ w B (fun i y => (u y)⁻¹ * a i y * u y) x =
        (u x)⁻¹ * transportSumDeriv q γ w A a x * u x₀ := by
  have h1 : ∀ k v v', (x ∈ tsupport (w k) → v = (u x)⁻¹ * v' * u x₀) →
      w k x • v = (u x)⁻¹ * (w k x • v') * u x₀ := fun k v v' hv => by
    by_cases hk : x ∈ tsupport (w k)
    · rw [hv hk, mul_smul_comm, smul_mul_assoc]
    · rw [image_eq_zero_of_notMem_tsupport hk, zero_smul, zero_smul, mul_zero, zero_mul]
  have h2 := fun k (hk : x ∈ tsupport (w k)) =>
    hu.holonomy_eq ht hA hB h (hw.tsupport_subset k hk) hx (hγ k x hx hk)
  simp only [transportSum, transportSumDeriv, Finset.mul_sum, Finset.sum_mul]
  exact ⟨Finset.sum_congr rfl fun k _ => h1 k _ _ fun hk => (h2 k hk).1,
    fun a => Finset.sum_congr rfl fun k _ => h1 k _ _ fun hk => (h2 k hk).2 a⟩

end Local

namespace Insertions.IsAdmissible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι κ Φ : Type*} [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {C : Insertions e G ι κ Φ} {P : Perturbation (I := I) e q} (hC : C.IsAdmissible P)
  {A B : Fin 4 → M → ℍ[ℝ]} (ht : IsTwist e q) (hA : IsConnection I q A) (hB : IsConnection I q B)
  {u : ι → M → ℍ[ℝ]} (hu : ∀ i, IsLocalGauge I q (C.region i) (u i))
  (h : ∀ i k, ∀ y ∈ C.region i, B k y = gaugeTransform e (u i) A k y) {x : ι → M}
  (hx : ∀ i, x i ∈ C.region i)

include hC ht hA hB hu h hx

/-- Gauge transformations on the regions act on the conditions and their derivatives. -/
theorem conditionTurn_eq : C.value q B x =
      conditionTurn Φ (fun i => (u i (x i))⁻¹) (fun i => u i (C.base i)) (C.value q A x) ∧
    (∀ a : Fin 4 → M → ℍ[ℝ], ∀ b : Fin 4 → M → ℍ[ℝ],
      (∀ i k, ∀ y ∈ C.region i, b k y = (u i y)⁻¹ * a k y * u i y) → C.derivForm q B b x =
        conditionTurn Φ (fun i => (u i (x i))⁻¹) (fun i => u i (C.base i)) (C.derivForm q A a x)) ∧
    (C.value q A x = 0 → C.derivPoints q B x = conditionTurn Φ (fun i => (u i (x i))⁻¹)
      (fun i => u i (C.base i)) ∘L C.derivPoints q A x) := by
  have h1 : ∀ i, ∀ y ∈ C.region i, _ := fun i y hy => (hu i).transportSum_eq ht hA hB (h i)
    (hC.isTransportWeight i) (fun k y => hC.point_mem i k) hy
  refine ⟨funext fun i => Prod.ext (h1 i _ (hx i)).1 rfl, fun a b hab =>
    funext fun i => Prod.ext (Eq.trans ?_ ((h1 i _ (hx i)).2 a)) rfl, fun hx0 => ?_⟩
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : x i ∈ tsupport (C.weight i k)
    · rw [PathSystem.holonomyDeriv_congr q B (b := fun j y => (u i y)⁻¹ * a j y * u i y)
        fun s hs j => hab i j _ (hC.point_mem i k (hx i) hk s hs)]
    · rw [image_eq_zero_of_notMem_tsupport hk, zero_smul, zero_smul]
  · refine ContinuousLinearMap.ext fun ξ => funext fun i => Prod.ext ?_ rfl
    have hd := ((hC.isTransportWeight i).contMDiff_transportSum (q := q) hA).mdifferentiable
      (by simp) (x i)
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (u i y)⁻¹) (x i) :=
      ((hasMFDerivAt_iff_hasFDerivAt.2 (hasFDerivAt_inv' (𝕜 := ℝ) ((hu i).ne_zero _))).comp (x i)
        ((((hu i).contMDiffOn.contMDiffAt ((hC.isOpen_region i).mem_nhds (hx i))).mdifferentiableAt
          (by simp)).hasMFDerivAt)).mdifferentiableAt
    have h3 : transportSum q (C.path i) (C.weight i) A (x i) = 0 :=
      congrArg Prod.fst (congrFun hx0 i)
    have h4 : ∀ j, frameDeriv e j (transportSum q (C.path i) (C.weight i) B) (x i) =
        (u i (x i))⁻¹ * frameDeriv e j (transportSum q (C.path i) (C.weight i) A) (x i) *
          u i (C.base i) := fun j => by
      have h5 : transportSum q (C.path i) (C.weight i) B =ᶠ[𝓝 (x i)] fun y =>
          (u i y)⁻¹ * transportSum q (C.path i) (C.weight i) A y * u i (C.base i) := by
        filter_upwards [(hC.isOpen_region i).mem_nhds (hx i)] with y hy
        exact (h1 i y hy).1
      rw [frameDeriv, h5.mfderiv_eq]
      refine (frameDeriv_fun_mul e j (h2.mul hd)
        (mdifferentiableAt_const (c := u i (C.base i)))).trans ?_
      rw [frameDeriv_fun_const, mul_zero, zero_add]
      refine congrArg (· * u i (C.base i)) ((frameDeriv_fun_mul e j h2 hd).trans ?_)
      rw [h3, mul_zero, add_zero]
    rw [ContinuousLinearMap.comp_apply, conditionTurn_apply, derivPoints_apply, derivPoints_apply]
    simp only [frameDifferential_apply, h4, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]

end Insertions.IsAdmissible

section Field

/-- Conjugation by a quaternion does not depend on its sign. -/
private theorem twistForm_eq {X : Type*} {w u : X → ℍ[ℝ]} {x : X} (h : w x = u x ∨ w x = -u x) :
    twistForm w x = twistForm u x := by
  refine ContinuousLinearMap.ext fun a => ?_
  ext i : 1
  rcases h with h | h <;> simp [h, inv_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {w : M → ℍ[ℝ]} {A B : Fin 4 → M → ℍ[ℝ]}

/-- The inverse gauge transformation at a point. -/
private theorem gaugeTransform_inv_apply {u : M → ℍ[ℝ]} {x : M}
    (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u x) (h0 : u x ≠ 0)
    (hB : ∀ i, B i x = gaugeTransform e u A i x) (i : Fin 4) :
    gaugeTransform e (fun y => (u y)⁻¹) B i x = A i x := by
  rw [gaugeTransform, hB, gaugeTransform, frameDeriv_inv hu h0]
  simp only [inv_inv, mul_add, add_mul, mul_neg, mul_assoc, mul_inv_cancel_left₀ h0,
    mul_inv_cancel₀ h0, mul_one]
  abel

variable (e) in
/-- The function `w` with values in the unit quaternions is smooth and twisted up to sign, and it
carries the form `A` to the form `B`. -/
structure IsDoubleGauge (q : G → ℍ[ℝ]) (w : M → ℍ[ℝ]) (A B : Fin 4 → M → ℍ[ℝ]) : Prop where
  norm_eq_one (x : M) : ‖w x‖ = 1
  smul (g : G) (x : M) : w (g • x) = q g * w x * (q g)⁻¹ ∨ w (g • x) = -(q g * w x * (q g)⁻¹)
  exists_contMDiffAt (x : M) : ∃ u : M → ℍ[ℝ], ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧
    (∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y) ∧ ∀ i, B i x = gaugeTransform e u A i x

namespace IsDoubleGauge

variable (h : IsDoubleGauge e q w A B)
include h

theorem ne_zero (x : M) : w x ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_eq_one])

/-- The functions which are equal to `w` up to sign. -/
private theorem ne_zero_of_eventually {u : M → ℍ[ℝ]} {x : M}
    (hwu : ∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y) : u x ≠ 0 := fun h0 => by
  have h1 := hwu.self_of_nhds
  rw [h0, neg_zero, or_self] at h1
  exact h.ne_zero x h1

omit h in
/-- The derivatives of the conjugation. -/
private theorem frameDeriv_twistForm_eq {u : M → ℍ[ℝ]} {x : M}
    (hwu : ∀ᶠ y in 𝓝 x, w y = u y ∨ w y = -u y) (k : Fin 4) :
    frameDeriv e k (twistForm w) x = frameDeriv e k (twistForm u) x :=
  frameDeriv_eq_of_eventuallyEq (hwu.mono fun _ hy => twistForm_eq hy) k

/-- The inverse. -/
theorem inv : IsDoubleGauge e q (fun x => (w x)⁻¹) B A where
  norm_eq_one x := by rw [norm_inv, h.norm_eq_one, inv_one]
  smul g x := (h.smul g x).imp (fun h => by rw [h, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc])
    fun h => by rw [h, inv_neg, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  exists_contMDiffAt x := by
    obtain ⟨u, hu, hwu, hB⟩ := h.exists_contMDiffAt x
    have h0 := h.ne_zero_of_eventually hwu
    have h1 : ContDiffAt ℝ ∞ Inv.inv (u x) := by
      simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := ∞) (Units.mk0 (u x) h0)
    exact ⟨fun y => (u y)⁻¹, h1.comp_contMDiffAt hu, hwu.mono fun y hy => hy.imp (by rw [·])
      fun hy => by rw [hy, inv_neg], fun i => (gaugeTransform_inv_apply
        (hu.mdifferentiableAt (by simp)) h0 hB i).symm⟩

/-- Conjugation by a double-valued gauge transformation is a smooth field. -/
theorem contMDiff_twistForm : ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (twistForm w) :=
  fun x => by
    obtain ⟨u, hu, hwu, -⟩ := h.exists_contMDiffAt x
    exact (contMDiffAt_twistForm hu (h.ne_zero_of_eventually hwu)).congr_of_eventuallyEq
      (hwu.mono fun y hy => twistForm_eq hy)

/-- The conjugation is compatible with the action of the group. -/
theorem isTwistedField (hq : ∀ g, q g ≠ 0) :
    IsTwistedField (twistForm w) (twistForm q) imaginaryForms (twistForm q) imaginaryForms where
  mem x a ha i := by
    rw [twistForm_apply, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (h.ne_zero x), one_mul]
    exact ha i
  smul g x a := by
    ext i : 1
    simp only [twistForm_apply]
    rcases h.smul g x with h1 | h1 <;> rw [h1] <;>
      simp only [inv_neg, neg_mul, mul_neg, neg_neg, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left₀ (hq g)]

/-- The conjugates of a twisted form. -/
theorem isConnection_conj (hq : ∀ g, q g ≠ 0) {a : Fin 4 → M → ℍ[ℝ]} (ha : IsConnection I q a) :
    IsConnection I q fun k y => w y * a k y * (w y)⁻¹ := fun k => by
  refine ⟨?_, fun x => ?_, fun g x => ?_⟩
  · have h1 : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun x => (WithLp.toLp 2 fun k => a k x : FormSpace) :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.contMDiff.comp
        (contMDiff_pi_space.2 fun k => (ha k).1)
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k).contDiff.comp_contMDiff
      (h.contMDiff_twistForm.clm_apply h1)
  · rw [re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (h.ne_zero x), one_mul]
    exact (ha k).2.1 x
  · rcases h.smul g x with h1 | h1 <;>
      simp only [h1, (ha k).2.2 g x, inv_neg, neg_mul, mul_neg, neg_neg, mul_inv_rev, inv_inv,
        mul_assoc, inv_mul_cancel_left₀ (hq g)]

/-- The conjugation acts on jets if the forms are bounded. -/
theorem isBoundedField (hA : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hB : ∃ C, ∀ i x, ‖B i x‖ ≤ C) :
    IsBoundedField e (twistForm w) := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have h1 : ∀ x, ‖twistForm w x‖ ≤ 1 := fun x =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a => by
      rw [norm_twistForm_apply (h.norm_eq_one x), one_mul]
  refine ⟨h.contMDiff_twistForm, max 1 (2 * (b + a)), fun x => ⟨(h1 x).trans (le_max_left _ _),
    fun i => le_trans ?_ (le_max_right _ _)⟩⟩
  obtain ⟨u, hu, hwu, hB⟩ := h.exists_contMDiffAt x
  have h0 := h.ne_zero_of_eventually hwu
  have hu1 : ‖u x‖ = 1 := by
    rw [← h.norm_eq_one x]
    rcases hwu.self_of_nhds with h2 | h2 <;> simp [h2]
  rw [frameDeriv_twistForm_eq hwu]
  refine (norm_frameDeriv_twistForm_le hu hu1 i).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  rw [frameDeriv_eq_of_gaugeTransform h0, ← hB]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, hu1, one_mul, mul_one]
  exact add_le_add (hb i x) (ha i x)

/-- The conjugation carries the deformation operators to each other. -/
theorem deformation_twistForm [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (v : FormSpace) (a : Fin 4 → FormSpace) :
    ∑ k, deformationSymbol k (twistForm w x (a k) + frameDeriv e k (twistForm w) x v) +
        deformationPotential he A x (twistForm w x v) =
      twistForm w x (∑ k, deformationSymbol k (a k) + deformationPotential he B x v) := by
  obtain ⟨u, hu, hwu, hB⟩ := h.exists_contMDiffAt x
  have h0 := h.ne_zero_of_eventually hwu
  have h1 := deformation_twistForm_of_ne_zero he B hu h0 v a
  rw [deformationPotential_eq he (gaugeTransform _ _ _)] at h1
  simp only [gaugeTransform_inv_apply (hu.mdifferentiableAt (by simp)) h0 hB] at h1
  rw [← deformationPotential_eq he A] at h1
  simp only [frameDeriv_twistForm_eq hwu, twistForm_eq hwu.self_of_nhds]
  exact h1

/-- The form `B` is the transform of `A` by any gauge transformation which is equal to `w` up to
sign. -/
theorem eq_gaugeTransform {O : Set M} {u : M → ℍ[ℝ]} (hu : IsLocalGauge I q O u)
    (hwu : ∀ y ∈ O, w y = u y ∨ w y = -u y) (i : Fin 4) {x : M} (hx : x ∈ O) :
    B i x = gaugeTransform e u A i x := by
  obtain ⟨v, hv, hwv, hB⟩ := h.exists_contMDiffAt x
  have hO := hu.isOpen.mem_nhds hx
  have h0 := h.ne_zero_of_eventually hwv
  have h1 := (hu.contMDiffOn.contMDiffAt hO).continuousAt
  have h2 : ∀ᶠ y in 𝓝 x, u y = v y ∨ u y = -v y := by
    filter_upwards [hO, hwv] with y h3 h4
    rcases hwu y h3 with h5 | h5 <;> rcases h4 with h6 | h6
    · exact .inl (h5.symm.trans h6)
    · exact .inr (h5.symm.trans h6)
    · exact .inr (neg_eq_iff_eq_neg.1 (h5.symm.trans h6))
    · exact .inl (neg_inj.1 (h5.symm.trans h6))
  have key : ∀ {v' : M → ℍ[ℝ]}, ContinuousAt v' x → v' x ≠ 0 → u x = v' x →
      (∀ᶠ y in 𝓝 x, u y = v' y ∨ u y = -v' y) → u =ᶠ[𝓝 x] v' := fun {v'} hv' h0 hx h3 => by
    filter_upwards [h3, (h1.add hv').eventually_ne (by
      rw [hx, ← two_smul ℝ]
      exact smul_ne_zero two_ne_zero h0 : u x + v' x ≠ 0)] with y h4 h5
    exact h4.resolve_right fun h6 => h5 (by rw [Pi.add_apply, h6, neg_add_cancel])
  rw [hB, gaugeTransform, gaugeTransform]
  rcases h2.self_of_nhds with h3 | h3
  · have h4 := key hv.continuousAt h0 h3 h2
    rw [h3, frameDeriv, frameDeriv, h4.mfderiv_eq]
    rfl
  · have h4 := key (v' := -v) hv.continuousAt.neg (neg_ne_zero.2 h0) h3 (h2.mono fun y hy => by
      rw [Pi.neg_apply, neg_neg]
      exact hy.symm)
    have h5 : frameDeriv e i u x = -frameDeriv e i v x := by
      rw [frameDeriv, h4.mfderiv_eq]
      exact frameDeriv_clm_apply e i (-ContinuousLinearMap.id ℝ ℍ[ℝ])
        (hv.mdifferentiableAt (by simp))
    rw [h3, h5, inv_neg]
    simp only [neg_mul, mul_neg, neg_neg]

end IsDoubleGauge

end Field

section Sign

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P P' : Perturbation (I := I) e q}
  {A B : Fin 4 → M → ℍ[ℝ]} {K₀ : ℝ≥0} (ht : IsTwist e q) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ Φ} (hC : C.IsAdmissible P)
  (hC' : C.IsAdmissible P') {x : ι → M} {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)
  (hP : P.HasCompactDomain) {τ : M → ℝ}
  (hτ : IsExhaustion e τ) {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
  {w : M → ℍ[ℝ]}

omit [SigmaCompactSpace M] [Fintype G] [Fintype ι] [FiniteDimensional ℂ Φ] in
include hC in
/-- The linearised equation with insertions at the transform is the one at the connection between
operators which commute with the complex structures. -/
private theorem IsInsertionLinearization.exists_doubleGauge (hA : IsConnection I q A)
    (hB : IsConnection I q B) (hA' : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hB' : ∃ C, ∀ i x, ‖B i x‖ ≤ C)
    (hw : IsDoubleGauge e q w A B)
    (hPw : ∀ a : Fin 4 → M → ℍ[ℝ], IsConnection I q a → ∀ i x,
      P'.deriv B (fun k y => (w y)⁻¹ * a k y * w y) i x = (w x)⁻¹ * P.deriv A a i x * w x)
    (hwC : ∀ i, ∃ u, IsLocalGauge I q (C.region i) u ∧ ∀ y ∈ C.region i, w y = u y ∨ w y = -u y)
    (hxC : ∀ i, x i ∈ C.region i) (hx : C.value q A x = 0)
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
    (hl : IsInsertionLinearization P C A x D l) :
    ∃ (V : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
        TwistedJets (twistForm q) imaginaryForms he)
      (U : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) →L[ℝ]
        TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) (a b : ι → ℍ[ℝ]),
      V.IsInvertible ∧ U.IsInvertible ∧ (∀ i, ‖a i‖ = 1) ∧ (∀ i, ‖b i‖ = 1) ∧
      (∀ {s} (hs : IsComplexField he G s), V ∘L leftJets ht hs = leftJets ht hs ∘L V ∧
        U ∘L leftLp q hs = leftLp q hs ∘L U) ∧
      IsInsertionLinearization P' C B x (U ∘L D ∘L V) (conditionTurn Φ a b ∘L l ∘L V) ∧
      C.derivPoints q B x = conditionTurn Φ a b ∘L C.derivPoints q A x := by
  choose u hu hwu using hwC
  -- the conjugation by `w` on jets and by its inverse on forms
  have hb := hw.isBoundedField hA' hB'
  have hb' := hw.inv.isBoundedField hB' hA'
  have hq := hw.isTwistedField ht.ne_zero
  have hq' := hw.inv.isTwistedField ht.ne_zero
  have hw1 := twistForm_inv_twistForm hw.ne_zero
  have hw2 := twistForm_twistForm_inv hw.ne_zero
  set V := twistedJetMul he ht hb hq
  set U := twistedField (frameVolume e) _ hb'.memLp_top hq'
  have hV : V.IsInvertible := isInvertible_twistedJetMul he ht _ _ hb' hq' hw2 hw1
  have hU : U.IsInvertible := isInvertible_twistedField _ _ hb.memLp_top hq hw1 hw2
  have hD' : IsLinearization he P' B (U ∘L D ∘L V) := fun J a ha => by
    have h1 : ∀ i x, twistForm w x (frameDeriv e i a x) + frameDeriv e i (twistForm w) x (a x) =
        frameDeriv e i (fun x => twistForm w x (a x)) x := fun i x => by
      have h2 := frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (FormSpace →L[ℝ] FormSpace))
        (hw.contMDiff_twistForm.mdifferentiableAt (x := x) (by simp))
        (ha.contMDiff.mdifferentiableAt (by simp))
      exact (add_comm _ _).trans h2.symm
    have h2 : IsSmoothJet (V J) fun x => twistForm w x (a x) :=
      { contMDiff := hw.contMDiff_twistForm.clm_apply ha.contMDiff
        isCarried := ⟨fun x => hq.mem x _ (ha.isCarried.mem x), fun g x => by
          rw [ha.isCarried.smul, hq.smul]⟩
        ae_eq := by
          filter_upwards [coeFn_twistedJetMul he ht hb hq J, ha.ae_eq] with x h3 h4
          rw [h3, h4]
          exact Prod.ext rfl (funext fun i => h1 i x) }
    filter_upwards [coeFn_twistedField hb'.memLp_top hq' (D (V J)),
      hl.isLinearization _ _ h2] with x h3 h4
    refine h3.trans ?_
    rw [h4]
    simp only [← h1]
    rw [hw.deformation_twistForm he x (a x) fun k => frameDeriv e k a x, map_add, hw1]
    congr 1
    have h5 := hPw _ h2.isConnection
    have h6 : (fun k y => (w y)⁻¹ * components (fun x => twistForm w x (a x)) k y * w y) =
        components a := by
      funext k y
      simp [components, mul_assoc, hw.ne_zero y]
    rw [h6] at h5
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [selfDualForm]
    · simp only [selfDualForm, Fin.cons_succ, twistForm_apply, h5, inv_inv]
  obtain ⟨-, hL1, hL2⟩ := hC.conditionTurn_eq ht hA hB hu
    (fun i k y hy => hw.eq_gaugeTransform (hu i) (hwu i) k hy) hxC
  refine ⟨V, U, fun i => (u i (x i))⁻¹, fun i => u i (C.base i), hV, hU,
    fun i => by rw [norm_inv, (hu i).norm_eq_one, inv_one], fun i => (hu i).norm_eq_one _,
    fun hs => ⟨twistedJetMul_comm he ht _ _ _ _ fun x v => mapForm_formLeft _ _ v,
      twistedField_comm _ _ _ _ fun x v => mapForm_formLeft _ _ v⟩, ⟨hD', fun {J a} hJ ha => ?_⟩,
    hL2 hx⟩
  have h1 : D (V J) = 0 := (injective_iff_map_eq_zero _).1 hU.injective _ hJ
  have h2 : ∀ i, HasValueOn (V J) (C.region i) fun y => twistForm w y (a y) := fun i => by
    refine ⟨hw.contMDiff_twistForm.continuous.continuousOn.clm_apply (ha i).1, ?_⟩
    filter_upwards [(ha i).2, ae_restrict_of_ae (coeFn_twistedJetMul he ht hb hq J)] with y h3 h4
    rw [h4, ← h3]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hl.eq_derivForm h1 h2]
  refine (hL1 _ _ fun i k y hy => ?_).symm
  rcases hwu i y hy with h4 | h4 <;>
    simp [components, h4, mul_assoc, inv_neg, (hu i).ne_zero y]

omit [FiniteDimensional ℂ Φ] in
/-- The bordered operators at the transform and at the connection. -/
private theorem border_doubleGauge {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {U : F' →L[ℝ] F'} {D : F →L[ℝ] F'} {V : F →L[ℝ] F}
    {L : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ} {l : F →L[ℝ] ι → ℍ[ℝ] × Φ}
    {d : (ι → ℍ[ℝ]) →L[ℝ] ι → ℍ[ℝ] × Φ} (hU : U.IsInvertible) (hV : V.IsInvertible)
    (hL : L.IsInvertible) (h : (border D l d).IsInvertible) :
    border (U ∘L D ∘L V) (L ∘L l ∘L V) (L ∘L d) = U.prodMap (.id ℝ _) ∘L
      border D (L ∘L l) (L ∘L d) ∘L V.prodMap (.id ℝ _) ∧
    (border D (L ∘L l) (L ∘L d)).IsInvertible ∧
    (border (U ∘L D ∘L V) (L ∘L l ∘L V) (L ∘L d)).IsInvertible := by
  have h1 : border (U ∘L D ∘L V) (L ∘L l ∘L V) (L ∘L d) = U.prodMap (.id ℝ _) ∘L
      border D (L ∘L l) (L ∘L d) ∘L V.prodMap (.id ℝ _) := ContinuousLinearMap.ext fun _ => rfl
  have h2 : border D (L ∘L l) (L ∘L d) =
      ContinuousLinearMap.prodMap (.id ℝ _) L ∘L border D l d :=
    ContinuousLinearMap.ext fun _ => by simp
  have h3 : (border D (L ∘L l) (L ∘L d)).IsInvertible :=
    h2 ▸ (ContinuousLinearMap.IsInvertible.prodMap ⟨.refl ℝ F', rfl⟩ hL).comp h
  exact ⟨h1, h3, h1 ▸ (hU.prodMap ⟨.refl ℝ _, rfl⟩).comp (h3.comp (hV.prodMap ⟨.refl ℝ _, rfl⟩))⟩

omit [SigmaCompactSpace M] [Fintype G] [FiniteDimensional ℂ Φ] in
include ht hC in
/-- **Double-valued gauge transformations** carry regular solutions to regular solutions. -/
theorem IsRegularInsertion.of_isDoubleGauge (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hA' : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hB' : ∃ C, ∀ i x, ‖B i x‖ ≤ C)
    (hw : IsDoubleGauge e q w A B)
    (hPw : ∀ a : Fin 4 → M → ℍ[ℝ], IsConnection I q a → ∀ i x,
      P'.deriv B (fun k y => (w y)⁻¹ * a k y * w y) i x = (w x)⁻¹ * P.deriv A a i x * w x)
    (hwC : ∀ i, ∃ u, IsLocalGauge I q (C.region i) u ∧ ∀ y ∈ C.region i, w y = u y ∨ w y = -u y)
    (hxC : ∀ i, x i ∈ C.region i) (hx : C.value q A x = 0) (h : IsRegularInsertion he P C A x) :
    IsRegularInsertion he P' C B x := by
  obtain ⟨⟨D, l⟩, hl, hinv⟩ := h
  obtain ⟨V, U, a, b, hV, hU, ha, hb, -, hl', hd⟩ :=
    hl.exists_doubleGauge ht hC hA hB hA' hB' hw hPw hwC hxC hx
  refine ⟨(_, _), hl', ?_⟩
  rw [hd]
  exact (border_doubleGauge hU hV (isInvertible_conditionTurn
    (fun i => norm_ne_zero_iff.1 (by simp [ha i])) fun i => norm_ne_zero_iff.1 (by simp [hb i]))
      hinv).2.2

include ht hK₀ hd hC hC' hP hτ hN in
/-- Double-valued gauge transformations carry regular solutions to regular solutions with the same
sign. -/
theorem IsRegularInsertion.doubleGauge (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hA' : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hB' : ∃ C, ∀ i x, ‖B i x‖ ≤ C)
    (hw : IsDoubleGauge e q w A B)
    (hPw : ∀ a : Fin 4 → M → ℍ[ℝ], IsConnection I q a → ∀ i x,
      P'.deriv B (fun k y => (w y)⁻¹ * a k y * w y) i x = (w x)⁻¹ * P.deriv A a i x * w x)
    (hwC : ∀ i, ∃ u, IsLocalGauge I q (C.region i) u ∧ ∀ y ∈ C.region i, w y = u y ∨ w y = -u y)
    (hxC : ∀ i, x i ∈ C.region i) (hx : C.value q A x = 0) (h : IsRegularInsertion he P C A x) :
    IsRegularInsertion he P' C B x ∧
      insertionSign P' C B x ht hs = insertionSign P C A x ht hs := by
  have hm := memLp_top_deformationPotential (he := he) (fun i => (hA i).1.continuous) hN
    hA'.choose_spec
  have hm' := memLp_top_deformationPotential (he := he) (fun i => (hB i).1.continuous) hN
    hB'.choose_spec
  have hreg := h.of_isDoubleGauge ht hC hA hB hA' hB' hw hPw hwC hxC hx
  obtain ⟨⟨D, l⟩, hl, hinv⟩ := h
  dsimp only at hl hinv
  obtain ⟨V, U, a, b, hV, hU, ha, hb, hcomm, hl', hdx⟩ :=
    hl.exists_doubleGauge ht hC hA hB hA' hB' hw hPw hwC hxC hx
  set L := conditionTurn Φ a b
  have hL : L.IsInvertible := isInvertible_conditionTurn
    (fun i => norm_ne_zero_iff.1 (by simp [ha i])) fun i => norm_ne_zero_iff.1 (by simp [hb i])
  have hLd : 0 < LinearMap.det L.toLinearMap := det_conditionTurn_pos ha hb
  have hV' : IsComplexIso (leftJets ht hs) (leftJets ht hs) V := ⟨hV, (hcomm hs).1⟩
  have hU' : IsComplexIso (leftLp q hs) (leftLp q hs) U := ⟨hU, (hcomm hs).2⟩
  have hDc : IsAlmostComplex (leftJets ht hs) (leftLp q hs) D := by
    rw [hl.isLinearization.eq hd (isLinearization_sliceDeriv ht hA hm hK₀ hd)]
    exact isAlmostComplex_sliceDeriv hA ht hK₀ hd hP hτ hs hm 0
  have hDc' := (hDc.comp_right hV'.comm).comp_left hU'.comm
  obtain ⟨hb1, hinv2, hinv1⟩ := border_doubleGauge hU hV hL hinv
  rw [← hdx] at hinv1
  have hJ := leftJets_comp_self ht hs
  have hJ' := leftLp_comp_self q hs
  have hK := pointLeft_comp_self ι
  have hK' := valueLeft_comp_self ι Φ
  refine ⟨hreg, ?_⟩
  rw [insertionSign_eq ht hB hm' hK₀ hd hC' hs hl' hinv1 hDc',
    insertionSign_eq ht hA hm hK₀ hd hC hs hl hinv hDc, hdx, hb1,
    complexSign_comp (prodMap_comp_self hJ hK) (prodMap_comp_self hJ' hK')
      (hU'.prodMap (isComplexIso_id _)) (hV'.prodMap (isComplexIso_id _)) hinv2
      (hDc.border _ _ _ _), complexSign_border_comp hJ hJ' hK hK' hinv hDc hL, sign_pos hLd]
  simp

include hK₀ hd hC hC' hP hτ hN in
/-- **The sign with insertions** is invariant under double-valued gauge transformations which are
gauge transformations on the regions of the insertions. -/
theorem insertionSign_eq_of_isDoubleGauge (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hA' : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hB' : ∃ C, ∀ i x, ‖B i x‖ ≤ C)
    (hw : IsDoubleGauge e q w A B)
    (hPw : ∀ a : Fin 4 → M → ℍ[ℝ], IsConnection I q a → ∀ i x,
      P'.deriv B (fun k y => (w y)⁻¹ * a k y * w y) i x = (w x)⁻¹ * P.deriv A a i x * w x)
    (hwC : ∀ i, ∃ u, IsLocalGauge I q (C.region i) u ∧ ∀ y ∈ C.region i, w y = u y ∨ w y = -u y)
    (hxC : ∀ i, x i ∈ C.region i) (hx : C.value q A x = 0) :
    insertionSign P C A x ht hs = insertionSign P' C B x ht hs := by
  by_cases hreg : IsRegularInsertion he P C A x
  · exact (hreg.doubleGauge ht hK₀ hd hC hC' hs hP hτ hN hA hB hA' hB' hw hPw hwC hxC hx).2.symm
  · have hreg' : ¬IsRegularInsertion he P' C B x := fun h' => by
      choose u hu hwu using hwC
      have h1 := (hC.conditionTurn_eq ht hA hB hu
        (fun i k y hy => hw.eq_gaugeTransform (hu i) (hwu i) k hy) hxC).1
      rw [hx, map_zero] at h1
      refine hreg (h'.of_isDoubleGauge ht hC' hB hA hB' hA' hw.inv (fun a ha i x => ?_)
        (fun i => ⟨_, (hu i).inv, fun y hy => ?_⟩) hxC h1)
      · have h2 := hPw _ (hw.isConnection_conj ht.ne_zero ha) i x
        have h3 : (fun k y => (w y)⁻¹ * (w y * a k y * (w y)⁻¹) * w y) = a := by
          funext k y
          simp [mul_assoc, hw.ne_zero y]
        rw [h3] at h2
        simp [h2, mul_assoc, hw.ne_zero x]
      · rcases hwu i y hy with h2 | h2 <;> simp [h2, inv_neg]
    rw [insertionSign, dif_neg hreg, insertionSign, dif_neg hreg']

end Sign

end FurtherProofs.PropertyP
