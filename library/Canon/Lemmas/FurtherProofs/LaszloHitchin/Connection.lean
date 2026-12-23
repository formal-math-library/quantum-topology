/-
The operators of the heat equation from families of operators near the points of Teichmüller space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Quantum
import Canon.Lemmas.FurtherTheory.Faithful.Operator.CoordinateOperator
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Operator
import Canon.Lemmas.FurtherProofs.LaszloHitchin.OperatorAt
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The heat equation from local families of operators

Smooth families of operators with the properties of Hitchin's, each over a neighbourhood of a point
of the coordinate space of Teichmüller space, are glued with a partition of unity to operators with
the laws of the heat equation.

## Main results

* `LaszloHitchin.exists_hasHeatLaws_of_isOperatorAt`
-/

noncomputable section

open FurtherTheory.Faithful FlatConnection FurtherNotions.ExplicitFormula QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g n M : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}

/-- **Operators of the heat equation from local families of operators.**  Near every point of the
coordinate space of Teichmüller space and in every direction there is a smooth family of operators
with the properties of Hitchin's. -/
theorem exists_hasHeatLaws_of_isOperatorAt (C : TeichmullerCoordinates g M)
    (H : ∀ (y₀ : EuclideanSpace ℝ (Fin M)) (i : Fin M), ∃ (W₀ : Set (EuclideanSpace ℝ (Fin M)))
      (U : EuclideanSpace ℝ (Fin M) → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ), IsOpen W₀ ∧ y₀ ∈ W₀ ∧
      (∀ y ∈ W₀, IsOperatorAt Q k (C.lift y) (C.isTeichmullerPoint_lift y)
        (variation Q C.lift C.isTeichmullerPoint_lift (EuclideanSpace.single i 1) y) (U y)) ∧
      ∀ s : ℝ → IrrTotal Q → ℂ, (∀ x, s x ∈ Q.smoothSections k) →
        ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
          (fun q : ℝ × IrrTotal Q => s q.1 q.2) →
        ∀ q : (EuclideanSpace ℝ (Fin M) × ℝ) × IrrTotal Q, q.1.1 ∈ W₀ →
          ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin M) × ℝ).prod (𝓡 (moduliDim g n + 1)))
            𝓘(ℝ, ℂ) ∞ (fun q : (EuclideanSpace ℝ (Fin M) × ℝ) × IrrTotal Q =>
              U q.1.1 (s q.1.2) q.2) q) :
    ∃ u, HasHeatLaws Q k u := by
  choose W V hW hyW hV hVs using H
  choose f hf using fun i => SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin M)) isClosed_univ (fun y => W y i) (fun y => hW y i)
    fun y _ => Set.mem_iUnion.2 ⟨y, hyW y i⟩
  let U : EuclideanSpace ℝ (Fin M) → Fin M → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ :=
    fun y i s p => ∑ᶠ j, f i j y • V j i y s p
  have hU : ∀ y i, IsCoordinateOperator Q C k y i (U y i) := fun y i => by
    have h1 : ∑ j : (f i).finsupport y, f i j y = 1 := by
      rw [Finset.sum_coe_sort ((f i).finsupport y) fun j => f i j y]
      exact (f i).sum_finsupport y (Set.mem_univ y)
    have h2 := IsCoordinateOperator.sum h1 (U := fun j => V j i y) fun j =>
      have h := hV j i y (hf i j (subset_tsupport _ (((f i).mem_finsupport y).1 j.2)))
      (⟨h.mem_smoothSections, h.map_add, h.map_smul, h.solves_locally, h.continuous_extension,
        h.symbol, h.commutesWithTwists⟩ : IsCoordinateOperator Q C k y i _)
    convert h2 using 1
    funext s p
    simp only [U, ← (f i).sum_finsupport_smul_eq_finsum y fun j y => V j i y s p]
    rw [← Finset.sum_coe_sort, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => Complex.real_smul
  have hUs : IsCoordinateFamily Q C k U := by
    refine ⟨fun y i => (hU y i).mem_smoothSections, fun y i => (hU y i).map_add,
      fun y i => (hU y i).map_smul, fun s hs hss i => ?_, fun y i => (hU y i).solves_locally,
      fun y i => (hU y i).continuous_extension, fun y i => (hU y i).symbol,
      fun y i => (hU y i).commutesWithTwists⟩
    have hpr : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin M) × ℝ).prod (𝓡 (moduliDim g n + 1)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin M)) ∞
        fun x : (EuclideanSpace ℝ (Fin M) × ℝ) × IrrTotal Q => x.1.1 :=
      contDiff_fst.contMDiff.comp contMDiff_fst
    refine contMDiff_finsum (fun j x => ?_) (((f i).locallyFinite.preimage_continuous
      (continuous_fst.comp continuous_fst)).subset fun j x hx h => hx ?_)
    · by_cases hx : x.1.1 ∈ tsupport (f i j)
      · exact ((f i j).contMDiff.comp hpr).contMDiffAt.smul (hVs j i s hs hss x (hf i j hx))
      · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(hpr x).continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.1 hx)] with x' hx'
        rw [hx', Pi.zero_apply, zero_smul]
    · change f i j x.1.1 • _ = _
      rw [show f i j x.1.1 = 0 from h, zero_smul]
  obtain ⟨u, hu, -⟩ := exists_hasHeatLaws_of_isCoordinateFamily
    (fun _ _ e m => complexStructure_congr Q e m)
    (fun m X => (contDiff_complexStructure (hasHolomorphicFamilies_charted Q.toPrequantumModuli)
      C.isTeichmullerPoint_lift C.contDiff_lift m X).differentiable (by simp)) hUs
  exact ⟨u, hu⟩

end LaszloHitchin
