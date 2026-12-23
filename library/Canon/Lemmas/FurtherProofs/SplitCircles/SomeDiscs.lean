/-
Perturbations with different weights for two sets of discs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.SplitCircles.Areas
import Canon.Lemmas.FurtherProofs.SplitCircles.DiscWeights
import Canon.Lemmas.FurtherProofs.SplitCircles.Regular

/-!
# Two sets of discs

Let an orbifold have split coordinates off two circles.  The sum of the perturbation by the
holonomies through some discs in a row and of a multiple of that for the other discs has a regular
extended Hessian at the connection of the coordinates, if the factor is not zero and not too large.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsDiscTerm.add_smul`: sums of perturbations.
* `FurtherProofs.SplitCircles.indicator_add_eq`: their weights.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.surjective_hessian_add_smul`: the Hessian.
-/

open scoped Manifold Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

namespace SplitCircles

variable {K L : Set ℝ} {r R : ℝ} {ψ : ℝ × ℝ → ℝ}

/-- Different discs do not meet. -/
theorem IsRow.notMem_discs_diff (hK : IsRow K r R) (hL : L ⊆ K) {x : ℝ × ℝ}
    (hx : x ∈ discs L r) : x ∉ discs (K \ L) r := fun hx' => by
  obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 hx
  obtain ⟨c', hc', hx'⟩ := mem_iUnion₂.1 hx'
  obtain rfl := hK.eq_of_abs_lt (hL hc) hc'.1 ((abs_lt_of_mem_disc hK.pos hx).1.trans hK.lt).le
    ((abs_lt_of_mem_disc hK.pos hx').1.trans hK.lt)
  exact hc'.2 hc

/-- Off the discs the weight vanishes. -/
theorem eq_zero_of_notMem_discs (hψD : tsupport ψ ⊆ discs K r) {x : ℝ × ℝ} (hx : x ∉ discs L r)
    (hx' : x ∉ discs (K \ L) r) : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hxψ => by
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hψD hxψ)
  by_cases hcL : c ∈ L
  · exact hx (mem_biUnion (t := fun c => disc c r) hcL hxc)
  · exact hx' (mem_biUnion (t := fun c => disc c r) ⟨hc, hcL⟩ hxc)

open scoped Classical in
/-- The sum of the weight of some of the discs and of a multiple of that of the other ones. -/
theorem IsRow.indicator_add_eq (hK : IsRow K r R) (hL : L ⊆ K) (hψD : tsupport ψ ⊆ discs K r)
    (c : ℝ) : (fun x => (discs (K \ L) r).indicator ψ x + c * (discs L r).indicator ψ x) =
      fun x => (if x ∈ discs L r then c else 1) * ψ x := funext fun x => by
  split_ifs with hx
  · rw [indicator_of_notMem (hK.notMem_discs_diff hL hx), indicator_of_mem hx, zero_add]
  · rw [indicator_of_notMem hx, mul_zero, add_zero, one_mul]
    by_cases hx' : x ∈ discs (K \ L) r
    · exact indicator_of_mem hx' ψ
    · rw [indicator_of_notMem hx', eq_zero_of_notMem_discs hψD hx hx']

/-- The weight of some of the discs is continuous. -/
theorem IsRow.continuous_indicator (hK : IsRow K r R) (hL : L ⊆ K) (hψD : tsupport ψ ⊆ discs K r)
    (hψ : Continuous ψ) : Continuous ((discs L r).indicator ψ) :=
  continuous_iff_continuousAt.2 fun x => by
    have h0 : ContinuousAt (fun _ : ℝ × ℝ => (0 : ℝ)) x := continuousAt_const
    by_cases hx : x ∈ tsupport ψ
    · obtain ⟨c, hc, hx⟩ := mem_iUnion₂.1 (hψD hx)
      by_cases hcL : c ∈ L
      · refine hψ.continuousAt.congr ?_
        filter_upwards [(isOpen_discs L r).mem_nhds (mem_biUnion (t := fun c => disc c r) hcL hx)]
          with y hy using (indicator_of_mem hy ψ).symm
      · refine h0.congr ?_
        filter_upwards [(isOpen_discs (K \ L) r).mem_nhds
          (mem_biUnion (t := fun c => disc c r) ⟨hc, hcL⟩ hx)] with y hy using
            (indicator_of_notMem (fun hy' => hK.notMem_discs_diff hL hy' hy) ψ).symm
    · refine h0.congr ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hx] with y hy using
        (indicator_apply_eq_zero.2 fun _ => image_eq_zero_of_notMem_tsupport hy).symm

end SplitCircles

namespace Orbifold

open OrbifoldSpace SplitCircles QuaternionBundle
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {K L : Set ℝ}
  {r R : ℝ} {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {S P : SliceTerm F} {ψ ψ' : ℝ × ℝ → ℝ}

/-- **The sum of a perturbation and a multiple of another one.** -/
theorem SliceTerm.IsDiscTerm.add_smul (hS : S.IsDiscTerm q U ψ) (hP : P.IsDiscTerm q U ψ')
    (c : ℝ) : (S + c • P).IsDiscTerm q U fun x => ψ x + c * ψ' x := fun A hA t ht x => by
  have h1 (v w : ℝ × ℝ × ℝ) : T.onRegular.pullArea q U ((S + c • P).toFun A ∘ val) (t, x) v w =
      T.onRegular.pullArea q U (S.toFun A ∘ val) (t, x) v w +
        c • T.onRegular.pullArea q U (P.toFun A ∘ val) (t, x) v w := by
    rw [InstantonKnot.MetricFrame.pullArea, InstantonKnot.MetricFrame.pullArea,
      InstantonKnot.MetricFrame.pullArea, ← map_smul, ← map_add, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine congrArg (U (t, x)) (Finset.sum_congr rfl fun i _ => ?_)
    rw [smul_comm c, ← smul_add]
    rfl
  obtain ⟨h2, h3⟩ := hS A hA t ht x
  obtain ⟨h4, h5⟩ := hP A hA t ht x
  refine ⟨fun v => by rw [h1, h2, h4, smul_zero, add_zero], ?_⟩
  rw [h1, h3, h5]
  dsimp only
  rw [smul_neg, smul_smul, _root_.add_smul, neg_add]

/-- The extended Hessian for the sum of a perturbation and a multiple of another one. -/
theorem SliceTerm.hessian_add_smul {A : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnection A)
    (c : ℝ) : (S + c • P).hessian hA = S.hessian hA + c • P.hessianTerm hA := by
  rw [hessian, hessian, add_assoc]
  refine congrArg (F.hessian hA.1 + ·) (LinearMap.ext fun u => DFunLike.ext _ _ fun x =>
    Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)))
  exact ((congrArg (0 + ·) (smul_zero c)).trans (add_zero (0 : ℍ[ℝ]))).symm

/-- **The extended Hessian for two sets of discs** is surjective at the connection of the
coordinates. -/
theorem QuaternionBundle.IsSplit.surjective_hessian_add_smul [T2Space X] [CompactSpace (Cover I X)]
    (hK : IsRow K r R) (h : F.IsSplit (discs K r) q U)
    (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ) (hψ : Continuous ψ)
    (hψD : tsupport ψ ⊆ discs K r) (hψ0 : ∀ c ∈ K, ∫ x in disc c r, ψ x ∈ Ioo 0 Real.pi)
    (hL : L ⊆ K) (hS : S.IsDiscTerm q U ((discs (K \ L) r).indicator ψ))
    (hP : P.IsDiscTerm q U ((discs L r).indicator ψ)) {c : ℝ} (hc : |c| ≤ 1) (hc0 : c ≠ 0) :
    Function.Surjective (S.hessian (isConnection_zero (F := F)) +
      c • P.hessianTerm isConnection_zero) := by
  classical
  rw [← SliceTerm.hessian_add_smul]
  have hSP := hS.add_smul hP c
  have h1 := hK.indicator_add_eq hL hψD c
  refine ((SliceTerm.solvableOperator_hessian _).exists_gap (h.isRegular hK ht hSP
    ((hK.continuous_indicator sdiff_subset hψD hψ).add
      (continuous_const.mul (hK.continuous_indicator hL hψD hψ))) ?_ (fun c' hc' => ?_) 0
      (h.isCritical_zero (isOpen_discs K r) (fun _ _ => hK.add_mem_discs_iff) hSP))).1
  · rw [h1]
    exact tsupport_mul_subset_right.trans hψD
  obtain ⟨d, hd, hd0, h2⟩ : ∃ d : ℝ, |d| ≤ 1 ∧ d ≠ 0 ∧ ∀ x ∈ disc c' r,
      (if x ∈ discs L r then c else 1) = d := by
    by_cases hcL : c' ∈ L
    · exact ⟨c, hc, hc0, fun x hx => if_pos (mem_biUnion hcL hx)⟩
    · exact ⟨1, abs_one.le, one_ne_zero, fun x hx => if_neg fun hx' => hK.notMem_discs_diff hL hx'
        (mem_biUnion (t := fun c => disc c r) ⟨hc', hcL⟩ hx)⟩
  have h3 : ∫ x in disc c' r, (discs (K \ L) r).indicator ψ x + c * (discs L r).indicator ψ x =
      d * ∫ x in disc c' r, ψ x := by
    rw [h1, ← integral_const_mul]
    exact setIntegral_congr_fun (isOpen_disc c' r).measurableSet fun x hx =>
      congrArg (· * ψ x) (h2 x hx)
  obtain ⟨h4, h5⟩ := hψ0 c' hc'
  rw [h3]
  refine ⟨mul_ne_zero hd0 h4.ne', ?_⟩
  rw [abs_mul, abs_of_pos h4]
  exact (mul_le_of_le_one_left h4.le hd).trans_lt h5

end Orbifold

end FurtherProofs
