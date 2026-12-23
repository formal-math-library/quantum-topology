/-
The deformation operator of the flat connection is bijective where an odd torus acts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TwistedPair
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Deformation
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelField
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Translation
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.FieldAdjoint

/-!
# Odd tori

Two parallel fields of a framed four-manifold whose flows lead to elements of the group with
anticommuting quaternions form an odd torus.  Twisted functions are then bounded by their
derivatives along the two fields, and these by the deformation operator of the flat connection and
by its formal adjoint.  So the operator is bijective, without conditions on the rest of the
manifold.

## Main definition

* `FurtherProofs.PropertyP.IsOddTorus he q p ℓ g`: odd tori.

## Main result

* `FurtherProofs.PropertyP.IsOddTorus.bijective_deformationOperator`.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- A form with imaginary values is bounded by its differences from two twists. -/
theorem norm_le_of_anticommute {G : Type*} {q : G → ℍ[ℝ]} (hq : ∀ g, ‖q g‖ = 1) {g g' : G}
    (h : q g * q g' = -(q g' * q g)) {a : FormSpace} (ha : a ∈ imaginaryForms) :
    ‖a‖ ≤ 2 * (‖twistForm q g a - a‖ + ‖twistForm q g' a - a‖) := by
  have h1 : ∀ i, ‖a i‖ ≤ ‖(twistForm q g a - a) i‖ + ‖(twistForm q g' a - a) i‖ := fun i => by
    have h2 : ∀ k, ‖(twistForm q k a - a) i‖ = ‖a i * q k - q k * a i‖ := fun k => by
      have h3 : q k ≠ 0 := norm_ne_zero_iff.1 (by simp [hq k])
      have h4 : (twistForm q k a - a) i = (q k * a i - a i * q k) * (q k)⁻¹ := by
        rw [PiLp.sub_apply, twistForm_apply, sub_mul, mul_assoc (a i), mul_inv_cancel₀ h3, mul_one]
      rw [h4, norm_mul, norm_inv, hq, inv_one, mul_one, norm_sub_rev]
    rw [h2, h2]
    exact norm_le_of_norm_anticommutator_le (mem_imaginaryForms.1 ha i) (hq g) (hq g') (by
      rw [h, neg_add_cancel, norm_zero]
      exact zero_le_one)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h2 : ‖a‖ ^ 2 ≤ 2 * (‖twistForm q g a - a‖ ^ 2 + ‖twistForm q g' a - a‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2).trans ?_
    nlinarith [sq_nonneg (‖(twistForm q g a - a) i‖ - ‖(twistForm q g' a - a) i‖)]
  nlinarith [norm_nonneg (twistForm q g a - a), norm_nonneg (twistForm q g' a - a),
    mul_nonneg (norm_nonneg (twistForm q g a - a)) (norm_nonneg (twistForm q g' a - a))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {G : Type*} [Group G] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

/-- The fields `p k` of the frame are parallel, their flows for the times `ℓ k` are the actions of
the elements `g k` of the group, and the quaternions of these anticommute. -/
structure IsOddTorus (he : IsLocalFrameOn I E ∞ e univ) (q : G → ℍ[ℝ]) (p : Fin 2 → Fin 4)
    (ℓ : Fin 2 → ℝ) (g : Fin 2 → G) : Prop where
  isParallelField (k : Fin 2) : IsParallelField he (p k)
  exists_isTranslation (k : Fin 2) : ∃ Θ, IsTranslation e (p k) (ℓ k) (g k) Θ
  anticommute : q (g 0) * q (g 1) = -(q (g 1) * q (g 0))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  in
/-- The part of order zero at the form zero commutes with linear maps of the coefficients. -/
theorem deformationPotential_zero_mapForm (he : IsLocalFrameOn I E ∞ e univ) (x : M)
    (T : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a : FormSpace) : deformationPotential he 0 x (mapForm T a) =
      mapForm T (deformationPotential he 0 x a) := by
  ext i : 1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [deformationPotential_apply_zero, Ring.lie_def]
  · simp [deformationPotential_apply_succ, selfDual, Ring.lie_def]

namespace IsOddTorus

variable {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]} {p : Fin 2 → Fin 4} {ℓ : Fin 2 → ℝ}
  {g : Fin 2 → G} {τ : M → ℝ} [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  (h : IsOddTorus he q p ℓ g) (hτ : IsExhaustion e τ) (ht : IsTwist e q)

include h hτ ht

/-- **Twisted functions are bounded by their derivatives along the torus.** -/
theorem norm_jetValue_le {K : ↥(frameSobolevJets FormSpace he)} (hK : jetValue he FormSpace K ∈
    twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :
    ‖jetValue he FormSpace K‖ ≤ 2 * (|ℓ 0| * ‖jetDeriv he FormSpace (p 0) K‖ +
      |ℓ 1| * ‖jetDeriv he FormSpace (p 1) K‖) := by
  set f := jetValue he FormSpace K with hf
  set d : Fin 2 → Lp FormSpace 2 (frameVolume e) := fun k =>
    Lp.compMeasurePreserving _ (ht.measurePreserving (g k)) f - f with hd
  have h1 : ∀ k, ‖d k‖ ≤ |ℓ k| * ‖jetDeriv he FormSpace (p k) K‖ := fun k => by
    obtain ⟨Θ, hΘ⟩ := h.exists_isTranslation k
    exact hΘ.norm_compMeasurePreserving_sub_le hτ ht K
  obtain ⟨f', hff', hf'⟩ := hK
  have h2 : ∀ k, d k =ᵐ[frameVolume e] fun x => twistForm q (g k) (f' x) - f' x := fun k => by
    filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving _ (ht.measurePreserving (g k)) f) f,
      Lp.coeFn_compMeasurePreserving f (ht.measurePreserving (g k)), hff',
      (ht.measurePreserving (g k)).quasiMeasurePreserving.ae_eq_comp hff'] with x a1 a2 a3 a4
    rw [a1, Pi.sub_apply, a2, a4, a3, Function.comp_apply, hf'.smul]
  have h3 : ‖f‖ ≤ 2 * (‖d 0‖ + ‖d 1‖) := by
    set n : Fin 2 → Lp ℝ 2 (frameVolume e) := fun k => (Lp.memLp (d k)).norm.toLp _ with hn
    have h4 : ∀ k, ‖n k‖ = ‖d k‖ := fun k => by
      rw [hn, Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
    rw [← h4, ← h4]
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := n 0 + n 1) ?_).trans
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_two)
    filter_upwards [hff', h2 0, h2 1, (Lp.memLp (d 0)).norm.coeFn_toLp,
      (Lp.memLp (d 1)).norm.coeFn_toLp, Lp.coeFn_add (n 0) (n 1)] with x a1 a2 a3 a4 a5 a6
    rw [a6, Pi.add_apply, a4, a5, a2, a3, a1, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact norm_le_of_anticommute ht.norm_eq_one h.anticommute (hf'.mem x)
  exact h3.trans (mul_le_mul_of_nonneg_left (add_le_add (h1 0) (h1 1)) zero_le_two)

/-- The constant of the estimates. -/
theorem norm_jetValue_le_mul {γ : Fin 4 → FormSpace →L[ℝ] FormSpace}
    {B : M → FormSpace →L[ℝ] FormSpace} (hγ : IsDiracSymbol γ)
    (hs : ∀ k, IsSplitField he γ B (p k)) (hB : MemLp B ∞ (frameVolume e))
    {K : ↥(frameSobolevJets FormSpace he)} (hK : jetValue he FormSpace K ∈
      twistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) :
    ‖jetValue he FormSpace K‖ ≤
      2 * (|ℓ 0| + |ℓ 1|) * ‖diracOperator he γ (fieldMulL (frameVolume e) B hB) K‖ := by
  refine (h.norm_jetValue_le hτ ht hK).trans ?_
  rw [mul_assoc, add_mul]
  have h1 := fun k => (hs k).norm_jetDeriv_le hτ hγ hB K
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (h1 0) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (h1 1) (abs_nonneg _))) zero_le_two

variable [Fintype G] {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
  (h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]))
  (hm : MemLp (deformationPotential he 0) ∞ (frameVolume e))

include hN in
/-- **The deformation operator of the flat connection is bijective.** -/
theorem bijective_deformationOperator : Function.Bijective (deformationOperator ht h0 hm) := by
  have hs := ht.isTwistedSymbol_deformationSymbol
  have hB := ht.isTwistedField_deformationPotential (he := he) h0
  have hB' : IsTwistedField (fun x => ContinuousLinearMap.adjoint (deformationPotential he 0 x))
      (twistForm q) imaginaryForms (twistForm q) imaginaryForms :=
    hB.adjoint_of_starProjection hs.source hs.target fun x v => by
      rw [starProjection_imaginaryForms, starProjection_imaginaryForms]
      exact deformationPotential_zero_mapForm he x imaginaryPart v
  set D := deformationOperator ht h0 hm with hD
  have hDv : ∀ J, (D J).1 = diracOperator he deformationSymbol
      (fieldMulL (frameVolume e) _ hm) J.1 := fun J => by
    refine (coe_twistedOperator ht hs J).trans ?_
    rw [diracOperator_eq_add (B := fieldMulL (frameVolume e) _ hm)]
    rfl
  have h1 : ∀ J, ‖jetValue he FormSpace J.1‖ ≤ 2 * (|ℓ 0| + |ℓ 1|) * ‖D J‖ := fun J => by
    have h2 := h.norm_jetValue_le_mul hτ ht isDiracSymbol_deformationSymbol
      (fun k => (h.isParallelField k).isSplitField) hm (jetValue_mem_twistedLp J.2)
    rw [← hDv] at h2
    exact h2
  refine ⟨(injective_iff_map_eq_zero D).2 fun J hJ => Subtype.ext (injective_jetValue he ?_), ?_⟩
  · have h2 := h1 J
    rw [hJ, norm_zero, mul_zero] at h2
    exact (norm_le_zero_iff.1 h2).trans (map_zero _).symm
  set C := diracConstant deformationSymbol N * (1 + ‖fieldMulL (frameVolume e) _ hm‖) with hC
  have hC0 : 0 ≤ C := mul_nonneg (diracConstant_pos _ N).le (by positivity)
  have h3 : ∀ J, ‖J‖ ≤ (C * (1 + 2 * (|ℓ 0| + |ℓ 1|))).toNNReal * ‖D J‖ := fun J => by
    rw [Real.coe_toNNReal _ (by positivity), mul_assoc, add_mul, one_mul]
    refine (norm_le_diracOperator hτ isDiracSymbol_deformationSymbol hN
      (fieldMulL (frameVolume e) _ hm) J.1).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [← hDv]
    exact add_le_add le_rfl (h1 J)
  have h4 : IsClosed (D.range : Set (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))) :=
    (AddMonoidHomClass.antilipschitz_of_bound D h3).isClosed_range D.uniformContinuous
  have : CompleteSpace ↥D.range := h4.completeSpace_coe
  have h5 : D.range = ⊤ := by
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro w hw
    obtain ⟨K, hK, rfl⟩ := (mem_orthogonal_range_twistedOperator hτ ht hs hN w).1 hw
    have h6 := h.norm_jetValue_le_mul hτ ht isDiracSymbol_deformationSymbol.adjoint
      (fun k => (h.isParallelField k).isSplitField.adjoint isDiracSymbol_deformationSymbol)
      ((memLp_top_adjoint hm).sub (memLp_top_divergence hN _)) (jetValue_mem_twistedLp K.2)
    have h7 := coe_twistedAdjoint_twistedField ht hs hN hm hB hB' K
    have h8 : twistedAdjoint ht hs hN (twistedField (frameVolume e) _ hm hB) K = 0 := hK
    rw [h8] at h7
    have h9 := h6.trans_eq (congrArg (fun f => 2 * (|ℓ 0| + |ℓ 1|) * ‖f‖) h7.symm)
    have h10 : ‖(0 : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)).1‖ = 0 :=
      norm_zero (E := TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
    rw [h10, mul_zero] at h9
    exact Subtype.ext (norm_le_zero_iff.1 h9)
  exact fun w => (Submodule.eq_top_iff'.1 h5 w)

end IsOddTorus

end FurtherProofs.PropertyP
