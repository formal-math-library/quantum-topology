/-
Regular solutions with an insertion on a manifold with translations and rotations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Sign

/-!
# Regular solutions with an insertion

Let the insertion consist of one point of the fibre over one, at which a sum of transports vanishes.
If the deformation operator with a weight is onto and its kernel has dimension two, then the kernel
is given by the translations and the rotations, and the linearised problem is an isomorphism at the
zeros of the moved sum of transports which are not degenerate.

## Main result

* `FurtherProofs.PropertyP.IsPlaneMotion.isInvertible_weightedProblem`
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} {s : M → ℍ[ℝ]}
  {τ : M → ℝ} {δ : ℝ} {K₀ : ℝ≥0} (ht : IsTwist e q)
  (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
  (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hδ : 0 ≤ δ)
  (hs : IsComplexField he G s) (h0 : ∀ x, leftCommutator he s x = 0)
  {ι κ : Type*} [Unique ι] [Fintype κ] {C : Insertions e G ι κ ℂ} {x : ι → M}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × ℂ} {v : Fin 4 → M → ℂ}
  {ρ : M → ℂ} {μ : ℂ → M → M}

include hK₀ hd hs h0 in
/-- **Regular solutions with an insertion**: if the deformation operator with a weight is onto and
its kernel has dimension two, then the linearised problem is an isomorphism at the zeros of the
moved sum of transports which are not degenerate. -/
theorem IsPlaneMotion.isInvertible_weightedProblem (h : IsPlaneMotion G e v ρ μ)
    (hw : IsTransportWeight (C.path default) (C.weight default))
    (hF : ∀ i x, selfDualCurvature he A i x = 0)
    (hI : ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x)
    (hF2 : ∀ i j, MemLp (fun x => Real.exp (δ * τ x) • curvature he A i j x) 2 (frameVolume e))
    (hne : ∃ x i j, curvature he A i j x ≠ 0)
    (hl : IsInsertionLinearization 0 C A x (deformationOperator ht hA hm) l)
    (hsurj : Function.Surjective (weightedDeformation ht hA hm hτ hτG δ))
    (hker : finrank ℝ (weightedDeformation ht hA hm hτ hτG δ).ker = 2)
    (hx : transportSum q (C.path default) (C.weight default) A (x default) = 0)
    (hC : C.place default = fun x => ρ x - 1) (hρ : ρ (x default) = 1)
    (hdet : quaternionBasis.det
      (movedDeriv e ρ q (C.path default) (C.weight default) μ A (x default)) ≠ 0) :
    (weightedProblem l (C.derivPoints q A x) ht hA hm hτ hτG hδ).IsInvertible := by
  obtain ⟨k, hk, -, hk0⟩ := h.exists_kernel ht hA hm hτ hτG hδ hF2 hF hs h0 hI hne
  -- the motions give the kernel
  have hk1 : k.range = (weightedDeformation ht hA hm hτ hτG δ).ker := by
    have := FiniteDimensional.of_finrank_pos (hker ▸ two_pos)
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact (hk0 c).1
    · rw [hker, LinearMap.finrank_range_of_inj hk, Complex.finrank_real_complex]
  set y := x default
  -- the conditions on the kernel
  have hlk : ∀ c, (l ∘L expJets ht he hτ hτG hδ) (k c) default =
      (transportSumDeriv q (C.path default) (C.weight default) A (moveForm he v A c) y, 0) :=
    fun c => by
      have h1 : deformationOperator ht hA hm (expJets ht he hτ hτG hδ (k c)) = 0 := by
        rw [deformationOperator_expJets ht hA hm hK₀ hd, (hk0 c).1, map_zero]
      exact congrFun (hl.eq_derivForm h1 fun i => ⟨(hk0 c).2.contMDiff.continuous.continuousOn,
        ae_restrict_of_ae ((hk0 c).2.ae_eq.mono fun x hx => congrArg Prod.fst hx)⟩) default
  have hinj : ∀ c ξ, (l ∘L expJets ht he hτ hτG hδ) (k c) + C.derivPoints q A x ξ = 0 →
      c = 0 ∧ ξ = 0 := fun c ξ hξ => by
    have h1 := congrFun hξ default
    have h2 : transportSumDeriv q (C.path default) (C.weight default) A (moveForm he v A c) y +
        ∑ i, quaternionBasis.repr (ξ default) i •
          frameDeriv e i (transportSum q (C.path default) (C.weight default) A) y = 0 := by
      rw [← frameDifferential_eq_sum]
      refine Eq.trans ?_ (congrArg Prod.fst h1)
      exact congrArg (·.1 + _) (hlk c).symm
    have h3 : ∑ i, quaternionBasis.repr (ξ default) i • frameDeriv e i (C.place default) y = 0 := by
      rw [← frameDifferential_eq_sum]
      refine Eq.trans ?_ (congrArg Prod.snd h1)
      exact (zero_add _).symm.trans (congrArg (·.2 + _) (hlk c).symm)
    have h4 : ∑ i, quaternionBasis.repr (ξ default) i • placeRate e ρ i y = 0 := by
      have h4 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have h5 : ∀ i, frameDeriv e i (C.place default) y = 2 * Real.pi * placeRate e ρ i y :=
        fun i => by
          have h5 := frameDeriv_fun_add e i (h.contMDiff_place.mdifferentiable (by simp) y)
            (mdifferentiableAt_const (c := (-1 : ℂ)))
          rw [frameDeriv_fun_const, add_zero] at h5
          simp only [hC, sub_eq_add_neg]
          rw [h5, placeRate, hρ, mul_one, mul_div_cancel₀ _ h4]
      simp only [h5, ← mul_smul_comm, ← Finset.mul_sum] at h3
      exact (mul_eq_zero.1 h3).resolve_left h4
    let t (i : Fin 4) : ℝ := quaternionBasis.repr (ξ default) i + inner ℝ c (v i y)
    have h5 : ∑ i, t i • placeRate e ρ i y = c := by
      simp only [t, add_smul, Finset.sum_add_distrib, h4, zero_add]
      exact h.sum_inner_placeRate c y
    have h6 : ∑ i, t i • movedDeriv e ρ q (C.path default) (C.weight default) μ A y i = 0 := by
      simp only [movedDeriv, smul_add, Finset.sum_add_distrib, ← map_smul, ← map_sum]
      rw [h5, h.fderiv_movedSum he hw ht hA, hx, zero_mul, mul_zero, sub_zero, add_zero, ← h2]
      simp only [t, add_smul, Finset.sum_add_distrib]
      abel
    have h7 : t = 0 := funext (Fintype.linearIndependent_iff.1
      ((Basis.is_basis_iff_det quaternionBasis).2 hdet.isUnit).1 t h6)
    have h8 : c = 0 := by
      rw [← h5, h7]
      simp
    refine ⟨h8, funext fun i => ?_⟩
    rw [Unique.eq_default i]
    refine quaternionBasis.ext_elem fun i => ?_
    have h9 := congrFun h7 i
    simp only [t, h8] at h9
    simpa using h9
  refine isInvertible_border_iff.2 ⟨hsurj, fun J ξ hJ hξ => ?_, fun w => ?_⟩
  · obtain ⟨c, rfl⟩ := hk1.ge hJ
    obtain ⟨rfl, rfl⟩ := hinj c ξ hξ
    exact ⟨map_zero k, rfl⟩
  · let B : ℂ × (ι → ℍ[ℝ]) →ₗ[ℝ] ι → ℍ[ℝ] × ℂ :=
      (((l ∘L expJets ht he hτ hτG hδ) ∘L k).coprod (C.derivPoints q A x)).toLinearMap
    have h1 : Function.Injective B := (injective_iff_map_eq_zero B).2 fun p hp => by
      obtain ⟨h1, h2⟩ := hinj p.1 p.2 hp
      exact Prod.ext h1 h2
    have h2 : finrank ℝ (ℂ × (ι → ℍ[ℝ])) = finrank ℝ (ι → ℍ[ℝ] × ℂ) := by
      rw [finrank_prod, finrank_pi_fintype, finrank_pi_fintype]
      simp [Quaternion.finrank_eq_four]
    obtain ⟨p, hp⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2).1 h1 w
    exact ⟨k p.1, p.2, (hk0 _).1, hp⟩

end FurtherProofs.PropertyP
