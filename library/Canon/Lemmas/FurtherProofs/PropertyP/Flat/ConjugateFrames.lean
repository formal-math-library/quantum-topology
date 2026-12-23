/-
Conjugates of flat connections by the quaternions of a twist.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CarriedFrames
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Rigidity

/-!
# Conjugates of flat connections

The quaternions of a twist with a commutative group commute up to signs.  So the conjugates of an
isomorphism of flat connections along maps are isomorphisms of their conjugates.

## Main results

* `FurtherProofs.PropertyP.CarriesFrames.conj`: isomorphisms of the conjugates.
* `FurtherProofs.PropertyP.CarriesFrames.isGaugeEquivalent_conj`: connections which are isomorphic
  to one which is equivalent to its conjugate.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {ι' : Type*} {e' : ι' → (x : M') → TangentSpace I' x} {A' : ι' → M' → ℍ[ℝ]}
  {Y : Type*} [TopologicalSpace Y] {f : Y → M} {f' : Y → M'} {S : Set Y} {y : Y}
  {u v : Y → unitary ℍ[ℝ]} {G : Type*} [Group G] {q : G → ℍ[ℝ]}

/-- The frames of the conjugate of a connection. -/
theorem IsFlatFrameAt.conj (h : IsFlatFrameAt I e A f y v) (c : unitary ℍ[ℝ]) :
    IsFlatFrameAt I e (fun i x => (c : ℍ[ℝ])⁻¹ * A i x * c) f y fun z => v z * c := by
  have hc : (c : ℍ[ℝ]) ≠ 0 := norm_ne_zero_iff.1 (by simp)
  obtain ⟨V, k, hV, hyV, hk, h⟩ := h
  refine ⟨V, fun x => k x * c, hV, hyV, ⟨?_, fun i x hx => ?_⟩,
    h.mono fun z hz => congrArg (· * c) hz⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.comp_contMDiffOn
      (hk.contMDiffOn.prodMk_space contMDiffOn_const)
  · have h1 := frameDeriv_fun_mul e i (p := fun y => (k y : ℍ[ℝ])) (q := fun _ => (c : ℍ[ℝ]))
      (hk.mdifferentiableAt hV hx) mdifferentiableAt_const
    simp only [Submonoid.coe_mul]
    rw [h1, frameDeriv_fun_const, mul_zero, zero_add, hk.frameDeriv_eq i x hx]
    simp only [mul_assoc, mul_inv_cancel_left₀ hc]

variable [MulAction G Y] [MulAction G M]

/-- **Isomorphisms of conjugates.** -/
theorem CarriesFrames.conj (ht : IsTwist e q) (hG : ∀ k l : G, k * l = l * k)
    (h : CarriesFrames q (IsFlatFrameAt I e A f) (IsFlatFrameAt I' e' A' f') S u) (k : G) :
    ∃ v, CarriesFrames q (IsFlatFrameAt I e (fun i x => (q k)⁻¹ * A i x * q k) f)
      (IsFlatFrameAt I' e' (fun i x => (q k)⁻¹ * A' i x * q k) f') S v := by
  obtain ⟨c, hc⟩ : ∃ c : unitary ℍ[ℝ], (c : ℍ[ℝ]) = q k :=
    ⟨⟨q k, mem_unitary_of_norm (ht.norm_eq_one k)⟩, rfl⟩
  have hk := ht.ne_zero k
  have hinv : ((c⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]) = (q k)⁻¹ := by
    rw [← hc, Unitary.coe_inv]
  refine ⟨fun y => c⁻¹ * u y * c, fun y hy w hw => ?_, fun g y hy => ?_⟩
  · have h1 := hw.conj c⁻¹
    have h2 : (fun i x => ((c⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ])⁻¹ * ((q k)⁻¹ * A i x * q k) *
        ((c⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ])) = A := by
      funext i x
      rw [hinv, inv_inv]
      simp only [mul_assoc, mul_inv_cancel₀ hk, mul_one, mul_inv_cancel_left₀ hk]
    rw [h2] at h1
    have h3 := (h.frame_mul y hy _ h1).conj c
    rw [hc] at h3
    simpa only [mul_assoc] using h3
  · have h1 : (u (g • y) : ℍ[ℝ]) = q g * u y * (q g)⁻¹ :=
      (eq_mul_inv_iff_mul_eq₀ (ht.ne_zero g)).2 (h.smul_eq g y hy)
    simp only [Submonoid.coe_mul, hinv, hc]
    rw [h1, ht.conj_comm hG, inv_mul_cancel_right₀ (ht.ne_zero g)]

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M'] [Fintype ι'] {f' : M → M'}
  {u v : M → unitary ℍ[ℝ]}

/-- **Connections which are equivalent to their conjugates.**  A flat connection is if it is
isomorphic to such a connection along a map. -/
theorem CarriesFrames.isGaugeEquivalent_conj (ht : IsTwist e q) (hG : ∀ k l : G, k * l = l * k)
    (h : CarriesFrames q (IsFlatFrameAt I e A id) (IsFlatFrameAt I' e' A' f') univ u)
    (he' : IsLocalFrameOn I' E' ∞ e' univ) (hA' : ∀ i x, (A' i x).re = 0) (hf' : Continuous f')
    (hA : ∀ x, ∃ v, IsFlatFrameAt I e A id x v) {k : G}
    (hv : CarriesFrames q (IsFlatFrameAt I' e' A' f')
      (IsFlatFrameAt I' e' (fun i x => (q k)⁻¹ * A' i x * q k) f') univ v) :
    IsGaugeEquivalent e q A fun i x => (q k)⁻¹ * A i x * q k := by
  obtain ⟨w, hw⟩ := h.conj ht hG k
  refine ((h.trans hv).trans (hw.symm he' (fun i x => ?_) (fun y _ => hf'.continuousAt)
    fun y _ => ?_)).isGaugeEquivalent hA
  · rw [re_mul_comm, ← mul_assoc, mul_inv_cancel₀ (ht.ne_zero k), one_mul, hA']
  · obtain ⟨v, hv⟩ := hA y
    exact ⟨_, hv.conj ⟨q k, mem_unitary_of_norm (ht.norm_eq_one k)⟩⟩

end FurtherProofs.PropertyP
