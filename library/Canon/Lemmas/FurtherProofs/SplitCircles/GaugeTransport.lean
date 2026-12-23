/-
Gauge transformations in split coordinates.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Coordinates
import Canon.Lemmas.FurtherProofs.SplitCircles.Sections

/-!
# Gauge transformations in split coordinates

A gauge transformation of an orbifold conjugates the transports through the discs of split
coordinates.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.intertwines_gaugeTransform`
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.angleTransport_gaugeTransform`
-/

open scoped Manifold Quaternion
open Set Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {D : Set (ℝ × ℝ)} {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : X → ℍ[ℝ]}

/-- A gauge transformation intertwines the connections in split coordinates. -/
theorem QuaternionBundle.IsSplit.intertwines_gaugeTransform (h : F.IsSplit D q U) (hD : IsOpen D)
    (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D) (hu : u ∈ F.gaugeGroup) :
    IsTwisted D (fun p => U p (u (val (q p)))) ∧
      Intertwines (wide D) (T.onRegular.pullForm q U (A ∘ val))
        (T.onRegular.pullForm q U (F.gaugeTransform u A ∘ val)) fun p => U p (u (val (q p))) := by
  have hF := F.isBelow_onRegular
  have hg := h.isTwisted hD hD' (hF.isSmooth_comp hu.1)
  refine ⟨hg, fun p hp => ⟨(hg.contDiffOn.contDiffAt (h.isOpen.mem_nhds hp)).differentiableAt
    (by simp), fun v => ?_⟩⟩
  have h1 (a : RegularPart I X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : T.onRegular.pullForm q U a p v =
      U p (∑ i, T.onRegular.coeff i (q p) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I q p v) • a (q p) i) :=
    congrArg (U p) (T.onRegular.value_apply _ _ _)
  have h2 (i : Fin 3) : F.onRegular.gradient (u ∘ val) (q p) i =
      u (val (q p)) * F.gaugeTransform u A (val (q p)) i - A (val (q p)) i * u (val (q p)) := by
    refine (hF.deriv_comp (hu.1.isDiffAt _) i).trans ?_
    rw [QuaternionBundle.gaugeTransform_apply, mul_add, mul_assoc,
      mul_inv_cancel_left₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu _),
      mul_inv_cancel_left₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu _), add_sub_cancel_left]
  refine ((h.isSmoothAt hp hg.contDiffOn (.of_forall fun _ => rfl)).2 v).symm.trans ?_
  rw [h1, h1, h1, ← h.map_mul _ _ hp, ← h.map_mul _ _ hp, ← map_sub, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine congrArg (U p) (Finset.sum_congr rfl fun i _ => ?_)
  rw [h2, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rfl

/-- **The transport through a disc** at a gauge transform. -/
theorem QuaternionBundle.IsSplit.angleTransport_gaugeTransform [CompactSpace X]
    (h : F.IsSplit D q U) (hD : IsOpen D)
    (hD' : ∀ y z, (y + 2 * Real.pi, z) ∈ D ↔ (y, z) ∈ D) (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) {x : ℝ × ℝ} (hx : x ∈ D) :
    angleTransport (T.onRegular.pullForm q U (F.gaugeTransform u A ∘ val)) x (2 * Real.pi) =
      star (U (0, x) (u (val (q (0, x))))) *
        angleTransport (T.onRegular.pullForm q U (A ∘ val)) x (2 * Real.pi) *
          U (0, x) (u (val (q (0, x)))) := by
  obtain ⟨hg, hi⟩ := h.intertwines_gaugeTransform (A := A) hD hD' hu
  set g : ℝ × ℝ × ℝ → ℍ[ℝ] := fun p => U p (u (val (q p)))
  set α := T.onRegular.pullForm q U (A ∘ val)
  set β := T.onRegular.pullForm q U (F.gaugeTransform u A ∘ val)
  have hx' (s : ℝ) : (s, x) ∈ wide D := .inr fun h => (hD.frontier_eq ▸ h).2 hx
  have ha := (h.isConnection hD hD' hA).isImaginaryPath hD hx
  have hb := (h.isConnection hD hD' (hA.gaugeTransform hu)).isImaginaryPath hD hx
  have h1 (s : ℝ) : HasDerivAt (fun s => g (s, x))
      (g (s, x) * β (s, x) (1, 0) - α (s, x) (1, 0) * g (s, x)) s := by
    have h2 := (hi (s, x) (hx' s)).1.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))
    rwa [(hi (s, x) (hx' s)).2] at h2
  have h2 := hb.eq_transport_mul
    (u := fun s => star (g (s, x)) * angleTransport α x s * g (0, x)) (fun s => ?_) (2 * Real.pi)
  · have h3 : g (2 * Real.pi, x) = g (0, x) := by simpa using hg.add_of_mem (t := 0) hx
    have h4 : angleTransport α x 0 = 1 := PropertyP.transport_zero ha.continuous
    have h5 : star (g (0, x)) * g (0, x) = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
        LinearIsometryEquiv.norm_map, hu.2, one_mul, Quaternion.coe_one]
    rw [h3, h4, mul_one, h5, mul_one] at h2
    exact h2.symm
  · have h3 := PropertyP.conjugation.hasFDerivAt.comp_hasDerivAt s (h1 s)
    have h4 : HasDerivAt (angleTransport α x) (-(α (s, x) (1, 0) * angleTransport α x s)) s :=
      PropertyP.hasDerivAt_transport ha.continuous s
    have h5 : star (α (s, x) (1, 0)) = -α (s, x) (1, 0) := Quaternion.star_eq_neg.2 (ha.re s)
    have h6 : star (β (s, x) (1, 0)) = -β (s, x) (1, 0) := Quaternion.star_eq_neg.2 (hb.re s)
    refine ((h3.mul h4).mul_const (g (0, x))).congr_deriv ?_
    show _ = -(β (s, x) (1, 0) * _)
    simp only [PropertyP.conjugation_apply, star_sub, star_mul, Function.comp_apply, h5, h6]
    noncomm_ring

end FurtherProofs.Orbifold
