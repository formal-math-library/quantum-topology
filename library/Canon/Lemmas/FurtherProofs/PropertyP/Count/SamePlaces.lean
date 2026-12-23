/-
Insertions with the same sums of transports at the same places.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Congruence
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Pointwise

/-!
# Insertions at the same places

The number of solutions with insertions depends on the sums of transports and on the functions of
the points near their zeros, up to factors without zeros.

## Main result

* `FurtherProofs.PropertyP.Insertions.isSimilar_of_eq`: such conditions are similar.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Turn

variable {ι : Type*} (Φ : Type*) [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]

/-- The multiplication of the values of the functions of the points by complex numbers. -/
def placeTurn (c : ι → ℂ) : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ :=
  .pi fun i => (ContinuousLinearMap.id ℝ ℍ[ℝ]).prodMap
    ((c i • .id ℂ Φ : Φ →L[ℂ] Φ).restrictScalars ℝ) ∘L .proj i

variable {Φ} {c : ι → ℂ}

@[simp]
theorem placeTurn_apply (v : ι → ℍ[ℝ] × Φ) (i : ι) :
    placeTurn Φ c v i = ((v i).1, c i • (v i).2) := rfl

theorem isInvertible_placeTurn (hc : ∀ i, c i ≠ 0) : (placeTurn Φ c).IsInvertible := by
  refine .of_inverse (g := placeTurn Φ fun i => (c i)⁻¹) ?_ ?_
  · exact ContinuousLinearMap.ext fun v => funext fun i =>
      Prod.ext rfl (smul_inv_smul₀ (hc i) (v i).2)
  · exact ContinuousLinearMap.ext fun v => funext fun i =>
      Prod.ext rfl (inv_smul_smul₀ (hc i) (v i).2)

/-- **The multiplication of the functions of the points by complex numbers** preserves the
orientation of the values. -/
theorem det_placeTurn_pos [Fintype ι] [FiniteDimensional ℂ Φ] (hc : ∀ i, c i ≠ 0) :
    0 < LinearMap.det (placeTurn Φ c).toLinearMap := by
  have := FiniteDimensional.complexToReal Φ
  have hcont : Continuous fun c : ι → ℂ => placeTurn Φ c := by
    refine continuous_clm_apply.2 fun v => continuous_pi fun i => ?_
    simp only [placeTurn_apply]
    fun_prop
  have hdet : Continuous fun c : ι → ℂ => (placeTurn Φ c).det :=
    ContinuousLinearMap.continuous_det.comp hcont
  have hconn : IsPreconnected {c : ι → ℂ | ∀ i, c i ≠ 0} := by
    have h1 := isPreconnected_univ_pi fun _ : ι =>
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected
    convert h1 using 1
    ext c
    simp
  by_contra h
  have h1 : placeTurn Φ (1 : ι → ℂ) = .id ℝ _ :=
    ContinuousLinearMap.ext fun v => funext fun i => by simp
  obtain ⟨p, hp, hp0⟩ := hconn.intermediate_value (a := c) (b := 1) hc (by simp) hdet.continuousOn
    (show (0 : ℝ) ∈ _ from ⟨not_lt.1 h, by simp [h1, ContinuousLinearMap.det]⟩)
  obtain ⟨L, hL⟩ := isInvertible_placeTurn (Φ := Φ) hp
  exact L.toLinearEquiv.isUnit_det'.ne_zero ((congrArg ContinuousLinearMap.det hL).trans hp0)

end Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {ι κ κ' : Type*} [Fintype ι] [Fintype κ] [Fintype κ'] {C : Insertions e G ι κ ℂ}
  {C' : Insertions e G ι κ' ℂ}

/-- **Insertions at the same places**, with the same sums of transports, are similar. -/
theorem Insertions.isSimilar_of_eq
    (hzero : ∀ i x, x ∈ C'.domain i ∧ C'.place i x = 0 ↔ x ∈ C.domain i ∧ C.place i x = 0)
    (hsum : ∀ i, ∀ x ∈ C.domain i, C.place i x = 0 → ∀ A,
      transportSum q (C'.path i) (C'.weight i) A =ᶠ[𝓝 x] transportSum q (C.path i) (C.weight i) A ∧
        ∀ a, transportSumDeriv q (C'.path i) (C'.weight i) A a x =
          transportSumDeriv q (C.path i) (C.weight i) A a x)
    {u : ι → M → ℂ} (hu : ∀ i, ∀ x ∈ C.domain i, C.place i x = 0 →
      MDifferentiableAt I 𝓘(ℝ, ℂ) (u i) x ∧ u i x ≠ 0 ∧
        C'.place i =ᶠ[𝓝 x] fun y => u i y * C.place i y)
    (hplace : ∀ i, MDifferentiable I 𝓘(ℝ, ℂ) (C.place i)) : C.IsSimilar he C' q where
  mem_and_eq_zero_iff {A} hA x i := by
    have h1 := hzero i (x i)
    have h2 : x i ∈ C.domain i → C.place i (x i) = 0 →
        transportSum q (C'.path i) (C'.weight i) A (x i) =
          transportSum q (C.path i) (C.weight i) A (x i) := fun h h' =>
      (hsum i _ h h' A).1.eq_of_nhds
    simp only [value, Prod.mk_eq_zero]
    constructor
    · rintro ⟨h3, h4, h5⟩
      obtain ⟨h6, h7⟩ := h1.1 ⟨h3, h5⟩
      exact ⟨h6, (h2 h6 h7).symm.trans h4, h7⟩
    · rintro ⟨h3, h4, h5⟩
      obtain ⟨h6, h7⟩ := h1.2 ⟨h3, h5⟩
      exact ⟨h6, (h2 h3 h5).trans h4, h7⟩
  exists_isTurn {A} hA {x} hx hval := by
    have h0 : ∀ i, C.place i (x i) = 0 := fun i => congrArg Prod.snd (congrFun hval i)
    have h1 := fun i => hu i (x i) (hx i) (h0 i)
    have h2 := fun i => hsum i (x i) (hx i) (h0 i) A
    obtain ⟨L, hL⟩ := isInvertible_placeTurn (Φ := ℂ) fun i => (h1 i).2.1
    have hLv : ∀ v, L v = placeTurn ℂ _ v := fun v => congrArg (fun L => L v) hL
    refine ⟨L, ?_, fun ξ => ?_, fun {J w} _ _ => ?_⟩
    · rw [hL]
      exact det_placeTurn_pos fun i => (h1 i).2.1
    · rw [hLv]
      refine funext fun i => Prod.ext ?_ ?_
      · simp only [derivPoints_apply, placeTurn_apply, frameDifferential_apply,
          fun j => (frameDeriv_congr_of_eventuallyEq (e := e) (h2 i).1 j).eq_of_nhds]
      · have h3 : ∀ j, frameDeriv e j (C'.place i) (x i) =
            u i (x i) * frameDeriv e j (C.place i) (x i) := fun j => by
          rw [(frameDeriv_congr_of_eventuallyEq (h1 i).2.2 j).eq_of_nhds,
            frameDeriv_fun_mul e j (h1 i).1 (hplace i (x i)), h0, mul_zero, add_zero]
        simp only [derivPoints_apply, placeTurn_apply, frameDifferential_apply, h3, smul_eq_mul,
          Finset.mul_sum, mul_smul_comm]
    · rw [hLv]
      exact funext fun i => Prod.ext ((h2 i).2 _) (mul_zero (u i (x i))).symm

end FurtherProofs.PropertyP
