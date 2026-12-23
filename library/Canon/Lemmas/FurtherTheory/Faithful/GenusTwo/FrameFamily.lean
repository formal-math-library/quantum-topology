/-
Hitchin's operators from homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameDeformation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameSymbol
import Canon.Lemmas.FurtherTheory.Faithful.Operator.CoordinateOperator
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Hitchin's operators from homogeneous coordinates of the moduli space

Where the complex structures of the points of Teichmüller space near a given one have homogeneous
coordinates as in `IsHitchinFrame`, they define operators with the properties of Hitchin's.  A
partition of unity glues them to a family over Teichmüller space.

## Main results

* `FurtherTheory.Faithful.IsHitchinFrame.isCoordinateOperator`
* `FurtherTheory.Faithful.exists_isCoordinateFamily_of_isHitchinFrame`
-/

open FlatConnection Filter Function QuantumRep.SUn Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

/-- The operators in homogeneous coordinates have the properties of Hitchin's operators. -/
theorem IsHitchinFrame.isCoordinateOperator {W : Set (EuclideanSpace ℝ (Fin N))}
    {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
    {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
    (hF : IsHitchinFrame Q C W Z q) (hm : moduliDim g n + 2 = 2 * m)
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
    {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) (k : ℕ+) (i : Fin N) :
    IsCoordinateOperator Q C k y i (frameOperator Z q k (Nat.gcd n d.val) y i) where
  mem_smoothSections _ hs := hF.frameOperator_mem hy hm _ i hs
  map_add _ hs _ hs' := hF.frameOperator_add hy hm _ i hs hs'
  map_smul a _ hs := hF.frameOperator_smul hy hm _ i a hs
  solves_locally := hF.holdsWhereLocally_frameOperator hy hm hD _ i
  continuous_extension _ hs := hF.hasContinuousExtension_frameOperator hy hm _ i hs
  symbol := hF.hasSecondOrderSymbol_frameOperator hy hm _ i
  commutesWithTwists _ Ψ := hF.commutesWithPullback_frameOperator hy hm _ i Ψ

/-- **Hitchin's operators from homogeneous coordinates.** -/
theorem exists_isCoordinateFamily_of_isHitchinFrame (hm : moduliDim g n + 2 = 2 * m)
    (hD : ∀ (m : irreducibleModuli g n d) (X : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Differentiable ℝ fun y =>
        Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m X)
    (hex : ∀ y₀, ∃ W, y₀ ∈ W ∧ ∃ (Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ)
      (q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ),
        IsHitchinFrame Q C W Z q) (k : ℕ+) : ∃ U, IsCoordinateFamily Q C k U := by
  choose W hW Z q hF using hex
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, EuclideanSpace ℝ (Fin N)) isClosed_univ W (fun y => (hF y).isOpen)
    fun y _ => Set.mem_iUnion.2 ⟨y, hW y⟩
  let V := fun j y i => frameOperator (Q := Q) (Z j) (q j) k (Nat.gcd n d.val) y i
  let U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ :=
    fun y i s p => ∑ᶠ j, f j y • V j y i s p
  have hU : ∀ y i, IsCoordinateOperator Q C k y i (U y i) := fun y i => by
    have h1 : ∑ j : f.finsupport y, f j y = 1 := by
      rw [Finset.sum_coe_sort (f.finsupport y) fun j => f j y]
      exact f.sum_finsupport y (Set.mem_univ y)
    have h2 := IsCoordinateOperator.sum h1 (U := fun j => V j y i) fun j =>
      (hF j).isCoordinateOperator hm hD (hf j (subset_tsupport _ ((f.mem_finsupport y).1 j.2))) k i
    convert h2 using 1
    funext s p
    simp only [U, ← f.sum_finsupport_smul_eq_finsum y fun j y => V j y i s p]
    rw [← Finset.sum_coe_sort, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => Complex.real_smul
  refine ⟨U, fun y i => (hU y i).mem_smoothSections, fun y i => (hU y i).map_add,
    fun y i => (hU y i).map_smul, fun s hs hss i => ?_, fun y i => (hU y i).solves_locally,
    fun y i => (hU y i).continuous_extension, fun y i => (hU y i).symbol,
    fun y i => (hU y i).commutesWithTwists⟩
  have hpr : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ).prod (𝓡 (moduliDim g n + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞
      fun x : (EuclideanSpace ℝ (Fin N) × ℝ) × IrrTotal Q => x.1.1 :=
    contDiff_fst.contMDiff.comp contMDiff_fst
  refine contMDiff_finsum (fun j x => ?_) ((f.locallyFinite.preimage_continuous
    (continuous_fst.comp continuous_fst)).subset fun j x hx h => hx ?_)
  · by_cases hx : x.1.1 ∈ tsupport (f j)
    · exact ((f j).contMDiff.comp hpr).contMDiffAt.smul
        ((hF j).contMDiffAt_frameOperator (hf j hx) hm hs hss _ i x.1.2 x.2)
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(hpr x).continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.1 hx)] with x' hx'
      rw [hx', Pi.zero_apply, zero_smul]
  · change f j x.1.1 • _ = _
    rw [show f j x.1.1 = 0 from h, zero_smul]

end FurtherTheory.Faithful

end
