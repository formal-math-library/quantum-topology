/-
The sign of an approximate solution with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Approximate

/-!
# The sign of an approximate solution with insertions

The linear conditions of an approximate solution with insertions are close to the derivative of the
conditions at this approximate solution.  So its sign is that of the linearised problem with the
linear conditions.

## Main results

* `FurtherProofs.PropertyP.IsApproximateInsertion.norm_deriv_sub_le`: the linear conditions.
* `FurtherProofs.PropertyP.IsApproximateInsertion.insertionSign_eq`: the sign.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} [BoundarylessManifold I M]
  {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} {K₀ K c ε δ : ℝ≥0} {A : Fin 4 → M → ℍ[ℝ]}
  {ψ : (ι → ℍ[ℝ]) → ι → M}
  {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}
  {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}

/-- **The linear conditions are close to the derivative of the conditions** on forms which nearly
solve the linearised equation. -/
theorem IsApproximateInsertion.norm_deriv_sub_le (h : IsApproximateInsertion he P C A ψ l K c ε δ)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hD : IsLinearization he P A D)
    {J : TwistedJets (twistForm q) imaginaryForms he} {u : M → FormSpace}
    (hu : IsKernelValue he A (⋃ i, C.region i) J u) {ξ : ι → ℍ[ℝ]} {r : ℝ} (hr : 0 < r)
    (hJ : c * ‖D J‖ ≤ δ * r) (hy : ‖l J + C.derivPoints q A (ψ 0) ξ‖ ≤ r) :
    ‖C.derivForm q A (components u) (ψ 0) + C.derivPoints q A (ψ 0) ξ -
      (l J + C.derivPoints q A (ψ 0) ξ)‖ ≤ 1 / 4 * r := by
  obtain ⟨D', T, hD', hT, hTc, hmod⟩ := h.exists_equiv
  obtain rfl := hD'.eq hd hD
  have h1 := IsSmoothJet.zero (twistForm q) imaginaryForms he
  have h0 : A + components (0 : M → FormSpace) = A := add_zero A
  set y := l J + C.derivPoints q A (ψ 0) ξ
  have h2 : (J, ξ) - T.symm (0, y) = T.symm (D' J, 0) := by
    have h3 : (J, ξ) = T.symm (D' J, y) := by
      rw [← border_apply D' l _ (J, ξ), hT, ContinuousLinearEquiv.coe_coe, T.symm_apply_apply]
    rw [sub_eq_iff_eq_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact h3
  have h3 : ‖(J, ξ) - T.symm (0, y)‖ ≤ δ * r := by
    rw [h2]
    refine (hTc _).trans ?_
    rwa [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  have h4 := hmod.norm_deriv_sub_le (K := J) (F := J - (T.symm (0, y)).1) (y := y) (v := 0) (ξ := ξ)
    h1 isLocalSolution_zero (by rwa [h0]) (by simp) (by simp) hr hy
    ((norm_fst_le ((J, ξ) - T.symm (0, y))).trans h3) (by
      have h5 : J - (T.symm (0, y)).1 - (J - (T.symm (0, y)).1) = 0 := sub_self _
      exact h5 ▸ zero_mem _) ((norm_snd_le ((J, ξ) - T.symm (0, y))).trans h3)
  rwa [h0] at h4

variable [SigmaCompactSpace M] [T2Space M] [Fintype G] [FiniteDimensional ℂ Φ]
  (h : IsApproximateInsertion he P C A ψ l K c ε δ) (hC : C.IsAdmissible P) (ht : IsTwist e q)
  {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hD : IsLinearization he P A D)
  (hDc : IsAlmostComplex (leftJets ht hs) (leftLp q hs) D)
include h hC hK₀ hd hD hDc

/-- **The linearised conditions at an approximate solution** make the linearised problem invertible,
with the same sign as the linear conditions. -/
theorem IsApproximateInsertion.exists_isInsertionLinearization :
    ∃ l', IsInsertionLinearization P C A (ψ 0) D l' ∧
      (border D l' (C.derivPoints q A (ψ 0))).IsInvertible ∧
      complexSign ((leftJets ht hs).prodMap (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
        (border D l' (C.derivPoints q A (ψ 0))) = complexSign ((leftJets ht hs).prodMap
          (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
            (border D l (C.derivPoints q A (ψ 0))) := by
  have := FiniteDimensional.complexToReal Φ
  obtain ⟨D', T, hD', hT, hTc, -⟩ := h.exists_equiv
  obtain rfl := hD'.eq hd hD
  have hA := h.isConnection
  have hm := h.isSliceBound.memLp_deformationPotential hA
  have h1 : (border D' l (C.derivPoints q A (ψ 0))).IsInvertible := ⟨T, hT.symm⟩
  have h2 : ∀ z, (c + 1 : ℝ)⁻¹ * ‖z‖ ≤ ‖border D' l (C.derivPoints q A (ψ 0)) z‖ := fun z => by
    rw [inv_mul_le_iff₀ (by positivity), hT]
    have h3 := hTc (T z)
    rw [T.symm_apply_apply] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have := finiteDimensional_ker_of_border h1
  obtain ⟨l', hl'⟩ := FurtherProofs.PropertyP.exists_isInsertionLinearization ht hA hm hK₀ hd hC
    (fun i => hC.domain_subset i (h.mem_domain (norm_zero.trans_le δ.coe_nonneg) i)) hD
  refine ⟨l', hl', complexSign_border_eq_of_near (leftJets_comp_self ht hs) (leftLp_comp_self q hs)
    (pointLeft_comp_self ι) (valueLeft_comp_self ι Φ) h1 h2 hDc hDc (by
      rw [sub_self, norm_zero]
      positivity) fun J ξ hJ => le_of_forall_pos_le_add fun t ht0 => ?_⟩
  obtain ⟨u, hu⟩ := exists_isKernelValue_of_isLinearization ht hA hm hK₀ hd hD
    (isOpen_iUnion hC.isOpen_region) (disjoint_iUnion_left.2 hC.disjoint_support) hJ
  rw [hl'.eq_derivForm hJ fun i => hu.hasValueOn (hC.isOpen_region i) (subset_iUnion C.region i)]
  have h3 := h.norm_deriv_sub_le hd hD hu (ξ := ξ)
    (r := ‖l J + C.derivPoints q A (ψ 0) ξ‖ + t) (by positivity) (by
      rw [hJ, norm_zero, mul_zero]
      positivity) (by linarith)
  linarith [norm_nonneg (l J + C.derivPoints q A (ψ 0) ξ)]

/-- **The sign of an approximate solution with insertions.** -/
theorem IsApproximateInsertion.insertionSign_eq : insertionSign P C A (ψ 0) ht hs =
    complexSign ((leftJets ht hs).prodMap (pointLeft ι)) ((leftLp q hs).prodMap (valueLeft ι Φ))
      (border D l (C.derivPoints q A (ψ 0))) := by
  obtain ⟨l', h1, h2, h3⟩ := h.exists_isInsertionLinearization hC ht hs hK₀ hd hD hDc
  have hA := h.isConnection
  exact (FurtherProofs.PropertyP.insertionSign_eq ht hA
    (h.isSliceBound.memLp_deformationPotential hA) hK₀ hd hC hs h1 h2 hDc).trans h3

end FurtherProofs.PropertyP
