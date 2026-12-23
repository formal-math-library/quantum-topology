/-
The deformation operator of a connection on twisted forms of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Potential
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# The deformation operator on twisted forms

The deformation operator of a connection with bounded coefficients maps the twisted forms of class
`L²_1` with imaginary values to those of class `L²`, if the structure functions of the frame are
bounded.  It is an operator of Dirac type with symmetry.

## Main definitions

* `FurtherProofs.PropertyP.deformationOperator`: the operator.

## Main results

* `FurtherProofs.PropertyP.IsTwist.isTwistedSymbol_deformationSymbol`: the symmetry of the symbol.
* `FurtherProofs.PropertyP.coeFn_deformationOperator`: the values of the operator.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open MeasureTheory Set Manifold
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **The symbol commutes with the action** of a twist, and preserves imaginary values. -/
theorem IsTwist.isTwistedSymbol_deformationSymbol (ht : IsTwist e q) :
    IsTwistedSymbol deformationSymbol (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms where
  isDiracSymbol := isDiracSymbol_deformationSymbol
  source := ht.isIsometricAction_twistForm
  target := ht.isIsometricAction_twistForm
  map_map k _ v := deformationSymbol_mapForm _ k v
  mem_iff k v := by
    refine ⟨fun h => ?_, deformationSymbol_mem_imaginaryForms k⟩
    have h1 : ∀ a : FormSpace, mapForm imaginaryPart a = a ↔ a ∈ imaginaryForms := fun a =>
      ⟨fun ha i => by rw [← ha]; rfl, fun ha => by ext i : 1; exact eq_im (ha i)⟩
    rw [← h1, ← deformationSymbol_mapForm] at h
    have h2 := isDiracSymbol_deformationSymbol.adjoint_apply_apply k
    exact (h1 v).1 (by rw [← h2 (mapForm _ v), h, h2])

variable [IsManifold I ∞ M] {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]}

/-- The part of order zero is bounded by the structure functions and the connection. -/
theorem norm_deformationPotential_le {N K : ℝ} {x : M}
    (hN : ∀ i j k, |structureFunction he i j k x| ≤ N) (hK : ∀ i, ‖A i x‖ ≤ K) :
    ‖deformationPotential he A x‖ ≤ 64 * (N + K) := by
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0 0 0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  have hl : ∀ i j, ‖⁅A i x, a j⁆‖ ≤ 2 * (K * ‖a‖) := fun i j => by
    have h1 : ‖A i x‖ * ‖a j‖ ≤ K * ‖a‖ :=
      mul_le_mul (hK i) (PiLp.norm_apply_le a j) (norm_nonneg _) hK0
    have h2 := norm_sub_le (A i x * a j) (a j * A i x)
    rw [norm_mul, norm_mul, mul_comm ‖a j‖] at h2
    rw [Ring.lie_def]
    linarith
  have hs : ∀ i j, ‖∑ k, structureFunction he i j k x • a k‖ ≤ 4 * (N * ‖a‖) := fun i j => by
    refine (norm_sum_le_of_le _ fun k _ => ?_).trans_eq (by simp : ∑ _ : Fin 4, N * ‖a‖ = _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hN i j k) (PiLp.norm_apply_le a k) (norm_nonneg _) hN0
  have hd : ∀ k, ‖frameDivergence he k x • a k‖ ≤ 4 * (N * ‖a‖) := fun k => by
    have h1 : |frameDivergence he k x| ≤ 4 * N :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hN j k j).trans_eq
        (by simp))
    rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
    exact mul_le_mul h1 (PiLp.norm_apply_le a k) (norm_nonneg _) (by positivity)
  have hNa := mul_nonneg hN0 (norm_nonneg a)
  have hKa := mul_nonneg hK0 (norm_nonneg a)
  have hi : ∀ i, ‖deformationPotential he A x a i‖ ≤ 16 * ((N + K) * ‖a‖) := fun i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [deformationPotential_apply_zero]
      refine (norm_sum_le_of_le _ fun k _ => norm_add_le_of_le (hd k) (hl k k)).trans ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
    · have hF : ∀ j l, ‖⁅A j x, a l⁆ - ⁅A l x, a j⁆ - ∑ k, structureFunction he j l k x • a k‖ ≤
          2 * (K * ‖a‖) + 2 * (K * ‖a‖) + 4 * (N * ‖a‖) := fun j l =>
        norm_sub_le_of_le (norm_sub_le_of_le (hl j l) (hl l j)) (hs j l)
      rw [deformationPotential_apply_succ]
      refine (norm_add_le_of_le (hF _ _) (hF _ _)).trans ?_
      linarith
  refine (norm_le_sum_norm _).trans ((Finset.sum_le_sum fun i _ => hi i).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

section Operator

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {N K : ℝ}

/-- The part of order zero is essentially bounded. -/
theorem memLp_top_deformationPotential (hA : ∀ i, Continuous (A i))
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hK : ∀ i x, ‖A i x‖ ≤ K) :
    MemLp (deformationPotential he A) ∞ (frameVolume e) := by
  refine memLp_top_of_bound (E := FormSpace →L[ℝ] FormSpace)
    (continuous_deformationPotential he hA).aestronglyMeasurable (64 * (N + K))
    (ae_of_all _ fun x => ?_)
  exact norm_deformationPotential_le (hN x) fun i => hK i x

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The part of order zero is compatible with the action. -/
theorem IsTwist.isTwistedField_deformationPotential (ht : IsTwist e q) (hA : IsConnection I q A) :
    IsTwistedField (deformationPotential he A) (twistForm q) imaginaryForms (twistForm q)
      imaginaryForms where
  mem x v hv := by
    have h := mem_imaginaryForms.1 hv
    rw [deformationPotential_eq, add_apply]
    refine imaginaryForms.add_mem (fun i => Fin.cases ?_ (fun i => ?_) i)
      (formBracket_mem_imaginaryForms _ v)
    · simp [deformationPotential_apply_zero, Fin.sum_univ_four, h, Ring.lie_def]
    · simp [deformationPotential_apply_succ, selfDual, Fin.sum_univ_four, h, Ring.lie_def]
  smul g x v := by
    have := FiniteDimensional.complete ℝ E
    exact deformationPotential_smul ht he (fun i => (hA i).2.2) g x v

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]

/-- **The deformation operator** of a connection on twisted forms of class `L²_1`, if its part of
order zero is bounded. -/
def deformationOperator (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) :
    TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) :=
  twistedOperator ht ht.isTwistedSymbol_deformationSymbol he
    (twistedField (frameVolume e) _ hm (ht.isTwistedField_deformationPotential hA))

/-- The values of the deformation operator. -/
theorem coeFn_deformationOperator (ht : IsTwist e q) (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    (deformationOperator ht hA hm J).1 =ᵐ[frameVolume e] fun x =>
      ∑ k, deformationSymbol k ((J.1.1 x).2 k) + deformationPotential he A x (J.1.1 x).1 := by
  have h := coe_twistedOperator (b := twistedField (frameVolume e) _ hm
    (ht.isTwistedField_deformationPotential hA)) ht ht.isTwistedSymbol_deformationSymbol J
  have h1 : (deformationOperator ht hA hm J).1 = diracOperator he deformationSymbol 0 J.1 +
      fieldMulL (frameVolume e) _ hm (jetValue he FormSpace J.1) := h
  rw [h1]
  filter_upwards [Lp.coeFn_add (diracOperator he deformationSymbol 0 J.1)
      (fieldMulL (frameVolume e) _ hm (jetValue he FormSpace J.1)),
    coeFn_diracOperator_zero (γ := deformationSymbol) J.1, coeFn_jetValue he J.1,
    coeFn_fieldMulL hm (jetValue he FormSpace J.1)] with x h2 h3 h4 h5
  rw [h2, Pi.add_apply, h3, h5, h4]

end Operator

end FurtherProofs.PropertyP
