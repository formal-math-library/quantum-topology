/-
The degrees of the critical connections off split circles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Minimum
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.CrossingFlow
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.IntegralDifference
import Canon.Lemmas.FurtherProofs.SplitCircles.DiscTerm
import Canon.Lemmas.FurtherProofs.SplitCircles.Kernel
import Canon.Lemmas.FurtherProofs.SplitCircles.NegativeDiscs
import Canon.Lemmas.FurtherProofs.SplitCircles.SomeDiscs
import Canon.Lemmas.FurtherProofs.SplitCircles.TurnedHessian

/-!
# Degrees off split circles

Let the regular part of a closed orbifold of dimension three be a torus times the line, without the
boundaries of `n` discs in a row, and let the Chern-Simons function be perturbed by the holonomies
through the discs.  There are `2 ^ n` classes of critical connections: every set of discs is the set
of those with the holonomy `- 1`, for one class.  Modulo four the spectral flow between two classes
is twice the sum of the numbers of these discs.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.exists_criticalClass_equiv`: the classes.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.exists_isRegular_degree`: their degrees.
-/

open scoped Manifold NNReal Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (inner_pairSymbol isDiracSymbol_pairSymbol pairSymbol)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace SplitCircles QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] [CompactSpace X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {K L : Set ℝ} {r R : ℝ}
  {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

section Classes

variable [CompactSpace (Cover I X)] (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U)
  (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ)
include hK h ht

/-- **The half turn for some of the discs.** -/
theorem QuaternionBundle.IsSplit.exists_isHalfTurn_of_subset (hL : L ⊆ K)
    (hL' : ∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L) :
    ∃ χ V b, IsTurnWeight (discs K r) unitJ χ ∧ F.IsHalfTurn q U unitJ χ V b ∧
      EqOn χ 1 (discs L r) ∧ EqOn χ 0 (discs (K \ L) r) ∧
        negativeDiscs T K q U b = Subtype.val ⁻¹' L := by
  obtain ⟨χ, hχ, h1, h0⟩ := hK.exists_isTurnWeight_unitJ hL hL'
  obtain ⟨V, b, hV⟩ := h.exists_isHalfTurn hK ht hχ
  refine ⟨χ, V, b, hχ, hV, h1, h0, Set.ext fun c => ?_⟩
  have h2 {K : Set ℝ} (hc : c.1 ∈ K) : (c.1, (0 : ℝ)) ∈ discs K r :=
    mem_biUnion (t := fun c => disc c r) hc (hK.mem_disc_self c)
  rw [negativeDiscs, mem_ofPred_eq, hV.angleTransport_two_pi hχ h (isOpen_discs K r)
    (fun _ _ => hK.add_mem_discs_iff) (h2 c.2.1), mem_preimage]
  by_cases hc : c.1 ∈ L
  · simp [h1 (h2 hc), hc]
  · have h3 : (1 : ℍ[ℝ]) ≠ -1 := fun h => by
      have := congrArg QuaternionAlgebra.re h
      norm_num at this
    simp [h0 (h2 ⟨c.2.1, hc⟩), hc, h3]

variable [MeasurableSpace X] [BorelSpace X] {S : SliceTerm F} {ψ : ℝ × ℝ → ℝ}

/-- **The classes of critical connections are the sets of discs.** -/
theorem QuaternionBundle.IsSplit.exists_criticalClass_equiv (hS : S.IsDiscTerm q U ψ)
    (hψ : Continuous ψ) (hψD : tsupport ψ ⊆ discs K r)
    (hψ0 : ∀ c ∈ K, ∫ x in disc c r, ψ x ≠ 0 ∧ |∫ x in disc c r, ψ x| < Real.pi) :
    ∃ s : S.CriticalClass ≃ Set ↥(K ∩ Ico 0 (2 * Real.pi)),
      ∀ A, s ⟦A⟧ = negativeDiscs T K q U A.1 := by
  let s : S.CriticalClass → Set ↥(K ∩ Ico 0 (2 * Real.pi)) :=
    Quotient.lift (fun A => negativeDiscs T K q U A.1) fun A B ⟨u, hu, hAB⟩ => by
      rw [← hAB, h.negativeDiscs_gaugeTransform hK A.2.1 hu]
  refine ⟨.ofBijective s ⟨?_, fun N => ?_⟩, fun A => rfl⟩
  · rintro ⟨A⟩ ⟨B⟩ hAB
    exact Quotient.sound (h.isGaugeEquivalent_of_negativeDiscs_eq hK hS hψ hψD hψ0 ht A.2 B.2 hAB)
  · obtain ⟨L, hL, hL', rfl⟩ := hK.exists_preimage_eq N
    obtain ⟨χ, V, b, hχ, hV, -, -, hb⟩ := h.exists_isHalfTurn_of_subset hK ht hL hL'
    exact ⟨⟦⟨b, hV.isCritical hχ h (isOpen_discs K r) (fun _ _ => hK.add_mem_discs_iff) hS
      fun x hx => hψD (subset_tsupport _ hx)⟩⟧, hb⟩

end Classes

section Degrees

variable [MeasurableSpace X] [BorelSpace X] [IsInvolutive I X] {S S₀ P : SliceTerm F}
  {ψ : ℝ × ℝ → ℝ} (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U)
  (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ)
include hK h ht

/-- The flow from the connection of the coordinates to that of a half turn. -/
private theorem eq_neg_ncard (hψ : Continuous ψ) (hψD : tsupport ψ ⊆ discs K r)
    (hψ0 : ∀ c ∈ K, ∫ x in disc c r, ψ x ∈ Ioo 0 Real.pi) (hS : S.IsDiscTerm q U ψ) (hL : L ⊆ K)
    (hL' : ∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L)
    (hS₀ : S₀.IsDiscTerm q U ((discs (K \ L) r).indicator ψ))
    (hP : P.IsDiscTerm q U ((discs L r).indicator ψ))
    (hP0 : ∀ A, F.IsConnection A → P.function 0 ≤ P.function A) {χ : ℝ × ℝ → ℝ}
    {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hχ : IsTurnWeight (discs K r) unitJ χ) (hV : F.IsHalfTurn q U unitJ χ V b)
    (h1 : EqOn χ 1 (discs L r)) (h0 : EqOn χ 0 (discs (K \ L) r)) {m : ℤ}
    (hm : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (S.hessian isConnection_zero)
      (S.hessian hV.isConnection) m) : m = -(2 * (L ∩ Ico 0 (2 * Real.pi)).ncard) := by
  classical
  have hz := isConnection_zero (F := F)
  have hβ := F.isParallelSymbol_imaginaryPairs
  -- the Hessians for both signs of the weight of the discs `L`
  have h2 : S.hessian hz = S₀.hessian hz + P.hessianTerm hz := by
    have h3 := hS₀.add_smul hP 1
    rw [hK.indicator_add_eq hL hψD 1] at h3
    simp only [ite_self, one_mul] at h3
    rw [h.hessian_zero_eq hK hS hψD h3, SliceTerm.hessian_add_smul, one_smul]
  have h3 : (S₀ + (-1 : ℝ) • P).hessian hz = S₀.hessian hz - P.hessianTerm hz := by
    rw [SliceTerm.hessian_add_smul, neg_smul, one_smul, sub_eq_add_neg]
  obtain ⟨Φ, hΦ, hΦ'⟩ := hV.exists_involution hχ hK h hS hψD (S' := S₀ + (-1 : ℝ) • P) (by
    have h4 := hS₀.add_smul hP (-1)
    rw [hK.indicator_add_eq hL hψD (-1)] at h4
    refine (funext fun x => ?_ : _ = fun x => Real.cos (Real.pi * χ x) * ψ x) ▸ h4
    split_ifs with hx
    · rw [h1 hx, Pi.one_apply, mul_one, Real.cos_pi]
    · by_cases hx' : x ∈ discs (K \ L) r
      · rw [h0 hx', Pi.zero_apply, mul_zero, Real.cos_zero]
      · rw [eq_zero_of_notMem_discs hψD hx hx', mul_zero, mul_zero])
  obtain ⟨l, hl⟩ : ∃ l, IsSliceFlow (F := F.imaginaryPairs) pairSymbol
      ((S₀ + (-1 : ℝ) • P).hessian hz) (S.hessian hz) l :=
    ⟨_, _, _, (SliceTerm.exists_isExtension_hessian _ hz).choose_spec,
      (S.exists_isExtension_hessian hz).choose_spec, rfl⟩
  have h4 := (hl.add hβ isDiracSymbol_pairSymbol inner_pairSymbol (SliceTerm.isSymmetric_hessian _)
    (SliceTerm.isSymmetric_hessian _) (SliceTerm.isSymmetric_hessian _) hm).eq_zero_of_involutive hβ
      isDiracSymbol_pairSymbol inner_pairSymbol (SliceTerm.isSymmetric_hessian _)
      (SliceTerm.isSymmetric_hessian _) Φ hΦ hΦ'
  rw [h2, h3] at hl
  have h5 := hl.eq_finrank_ker hβ isDiracSymbol_pairSymbol inner_pairSymbol
    (SliceTerm.solvableOperator_hessian _) (SliceTerm.isSymmetric_hessian _)
    (SliceTerm.isSymmetric_hessianTerm _) (fun u => P.norm_hessianTerm_le hz u)
    (P.inner_hessianTerm_nonneg hz hP0) fun c hc hc0 =>
      h.surjective_hessian_add_smul hK ht hψ hψD hψ0 hL hS₀ hP (abs_le.2 hc) hc0
  rw [h.finrank_ker_hessian hK ht hψD hψ0 hL hL' hS₀] at h5
  push_cast at h5
  linarith

/-- **Split circles have `2 ^ n` classes of critical connections** for a small perturbation, and the
spectral flows between them are given modulo four by the numbers of the discs with holonomy
`- 1`. -/
theorem QuaternionBundle.IsSplit.exists_isRegular_degree {η : ℝ≥0} (hη : 0 < η) :
    ∃ S : SliceTerm F, S.IsSmoothTerm ∧ S.bound ≤ η ∧ S.IsRegular ∧
      ∃ s : S.CriticalClass ≃ Set ↥(K ∩ Ico 0 (2 * Real.pi)),
        ∀ (A B : {A // S.IsCritical A}) (k : ℤ),
          IsSliceFlow (F := F.imaginaryPairs) pairSymbol (S.hessian A.2.1) (S.hessian B.2.1) k →
            (4 : ℤ) ∣ k - 2 * ((s ⟦A⟧).ncard + (s ⟦B⟧).ncard) := by
  obtain ⟨S, ψ, hS, hSη, hSψ, hψ, hψD, hψ0, hψL⟩ := h.exists_isDiscTerm_indicator hK hη
  have hψ1 (c : ℝ) (hc : c ∈ K) : ∫ x in disc c r, ψ x ≠ 0 ∧ |∫ x in disc c r, ψ x| < Real.pi :=
    ⟨(hψ0 c hc).1.ne', by rw [abs_of_pos (hψ0 c hc).1]; exact (hψ0 c hc).2⟩
  have hf {A B : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
      (hB : F.IsConnection B) : ∃ l, IsSliceFlow (F := F.imaginaryPairs) pairSymbol (S.hessian hA)
        (S.hessian hB) l := ⟨_, _, _, (S.exists_isExtension_hessian hA).choose_spec,
    (S.exists_isExtension_hessian hB).choose_spec, rfl⟩
  have hadd {A B C : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {hA : F.IsConnection A}
      {hB : F.IsConnection B} {hC : F.IsConnection C} {k l : ℤ}
      (h : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (S.hessian hA) (S.hessian hB) k)
      (h' : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (S.hessian hB) (S.hessian hC) l) :
      IsSliceFlow (F := F.imaginaryPairs) pairSymbol (S.hessian hA) (S.hessian hC) (k + l) :=
    h.add F.isParallelSymbol_imaginaryPairs isDiracSymbol_pairSymbol inner_pairSymbol
      (SliceTerm.isSymmetric_hessian _) (SliceTerm.isSymmetric_hessian _)
      (SliceTerm.isSymmetric_hessian _) h'
  -- the flow from the connection of the coordinates
  have h1 {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : S.IsCritical A) {m : ℤ}
      (hm : IsSliceFlow (F := F.imaginaryPairs) pairSymbol (S.hessian isConnection_zero)
        (S.hessian hA.1) m) : (4 : ℤ) ∣ m + 2 * (negativeDiscs T K q U A).ncard := by
    obtain ⟨L, hL, hL', hLA⟩ := hK.exists_preimage_eq (negativeDiscs T K q U A)
    obtain ⟨χ, V, b, hχ, hV, h1, h0, hb⟩ := h.exists_isHalfTurn_of_subset hK ht hL hL'
    obtain ⟨S₀, hS₀, -⟩ := hψL (K \ L) sdiff_subset fun c => by
      simp only [mem_sdiff, hK.add_mem_iff, hL']
    obtain ⟨P, hP, hP0⟩ := hψL L hL hL'
    have hb' : S.IsCritical b := hV.isCritical hχ h (isOpen_discs K r)
      (fun _ _ => hK.add_mem_discs_iff) hSψ fun x hx => hψD (subset_tsupport _ hx)
    obtain ⟨u, hu, rfl⟩ := h.isGaugeEquivalent_of_negativeDiscs_eq hK hSψ hψ hψD hψ1 ht hb' hA
      (hb.trans hLA)
    obtain ⟨l, hl⟩ := hf isConnection_zero hb'.1
    obtain ⟨k, hk⟩ := hf hb'.1 (hb'.1.gaugeTransform hu)
    obtain ⟨j, hj⟩ := exists_int_chernSimonsDifference IsInvolutive.isLocallyDouble hb'.1 hu
    have h2 := S.eq_four_mul hb'.1 hu hk
    rw [hj] at h2
    have h3 : k = 4 * j := by exact_mod_cast h2
    have h4 : (L ∩ Ico 0 (2 * Real.pi)).ncard =
        (negativeDiscs T K q U (F.gaugeTransform u b)).ncard := by
      rw [← hLA, ← ncard_image_of_injective _ Subtype.val_injective, Subtype.image_preimage_coe]
      exact congrArg ncard (ext fun c =>
        ⟨fun hc => ⟨⟨hL hc.1, hc.2⟩, hc.1⟩, fun hc => ⟨hc.2, hc.1.2⟩⟩)
    have h5 := eq_neg_ncard hK h ht hψ hψD hψ0 hSψ hL hL' hS₀ hP hP0 hχ hV h1 h0 hl
    exact ⟨j, by rw [hm.unique (hadd hl hk), h5, h3, h4]; ring⟩
  obtain ⟨s, hs⟩ := h.exists_criticalClass_equiv hK ht hSψ hψ hψD hψ1
  refine ⟨S, hS, hSη, h.isRegular hK ht hSψ hψ hψD hψ1, s, fun A B k hk => ?_⟩
  obtain ⟨l, hl⟩ := hf isConnection_zero A.2.1
  obtain ⟨a, ha⟩ := h1 A.2 hl
  obtain ⟨b, hb⟩ := h1 B.2 (hadd hl hk)
  rw [hs, hs]
  exact ⟨b - a - (negativeDiscs T K q U B.1).ncard, by linarith⟩

end Degrees

end FurtherProofs.Orbifold
