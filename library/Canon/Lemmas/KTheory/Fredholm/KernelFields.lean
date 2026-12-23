import Canon.KTheory.RepresentableKO
import Canon.Lemmas.FurtherNotions.FredholmPaths.Invertible
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Fields of projections as kernels

Every continuous field of real projections, over any space, is the field of kernels of a family of
surjective operators of `ℓ²`: on the sequences in `ℝⁿ` a projection `p` gives the operator that
shifts the component in the image of `p` to the left and leaves the other one.

## Main results

* `KTheory.exists_copies_realHilbert`: countably many copies of `ℓ²` in itself, orthogonal to each
  other.
* `KTheory.exists_surjective_of_projection`: the family.
-/

open FurtherNotions Matrix

open scoped InnerProductSpace

noncomputable section

namespace KTheory

/-- There are countably many copies of `ℓ²` in itself, orthogonal to each other. -/
theorem exists_copies_realHilbert (n : Type*) [Countable n] [DecidableEq n] :
    ∃ v w : n → RealHilbert →L[ℝ] RealHilbert, ∀ i j x, w i (v j x) = if i = j then x else 0 := by
  obtain ⟨φ, hφ⟩ := exists_injective_nat (n × ℕ)
  let e : HilbertBasis ℕ ℝ RealHilbert := ⟨.refl ℝ _⟩
  have he i : Orthonormal ℝ fun k => e (φ (i, k)) :=
    e.orthonormal.comp _ fun k l h => (Prod.ext_iff.1 (hφ h)).2
  let v i : RealHilbert →ₗᵢ[ℝ] RealHilbert := (he i).orthogonalFamily.linearIsometry
  refine ⟨fun i => (v i).toContinuousLinearMap,
    fun i => ContinuousLinearMap.adjoint (v i).toContinuousLinearMap, fun i j x => ?_⟩
  split_ifs with h
  · subst h
    exact congr($(adjoint_isometry_comp_self (v i)) x)
  · refine congr($(adjoint_comp_eq_zero (v i).toContinuousLinearMap (v j).toContinuousLinearMap
      fun y z => ?_) x)
    refine inner_linearIsometry_eq_zero (he i).orthogonalFamily (fun k c => ?_) y
    rw [real_inner_comm]
    refine inner_linearIsometry_eq_zero (he j).orthogonalFamily (fun l d => ?_) z
    have : ⟪e (φ (i, k)), e (φ (j, l))⟫_ℝ = 0 :=
      e.orthonormal.2 fun hij => h (Prod.ext_iff.1 (hφ hij)).1
    simp [inner_smul_left, inner_smul_right, this]

/-- **Projections as kernels.** Every continuous field `p` of real projections is the field of
kernels of a family `B` of surjective operators of `ℓ²`: it has a right inverse `R`, and `a` and `b`
identify the image of `p` with the kernel of `B`. -/
theorem exists_surjective_of_projection {Y n : Type*} [TopologicalSpace Y] [Fintype n]
    [DecidableEq n] (p : C(Y, Matrix n n ℝ)) (hp : ∀ y, p y * p y = p y) :
    ∃ (B R : C(Y, RealHilbert →L[ℝ] RealHilbert)) (a : C(Y, (n → ℝ) →L[ℝ] RealHilbert))
      (b : C(Y, RealHilbert →L[ℝ] (n → ℝ))), B * R = 1 ∧ (∀ y v, B y (a y v) = 0) ∧
      (∀ y x, a y (b y x) = x - R y (B y x)) ∧ ∀ y v, b y (a y v) = p y *ᵥ v := by
  obtain ⟨v, w, hwv⟩ := exists_copies_realHilbert n
  have hc i j : Continuous fun y => p y i j := p.continuous.matrix_elem i j
  let u (y : Y) (i : n) : RealHilbert →L[ℝ] RealHilbert := ∑ j, p y i j • w j
  have hu i : Continuous fun y => u y i := by fun_prop
  have huv y i k x : u y i (v k x) = p y i k • x := by
    simp [u, hwv]
  have hpu y i x : ∑ k, p y i k • u y k x = u y i x := by
    simp_rw [u, _root_.sum_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    nth_rw 3 [← hp y]
    simp [Matrix.mul_apply, Finset.sum_smul, smul_smul]
  -- an operator `T` of `ℓ²`, on the image of `p` only
  let ext (T : RealHilbert →L[ℝ] RealHilbert) : C(Y, RealHilbert →L[ℝ] RealHilbert) :=
    ⟨fun y => 1 + ∑ i, v i ∘L (T - 1) ∘L u y i, by fun_prop⟩
  have hext T y x : ext T y x = x + ∑ i, v i (T (u y i x) - u y i x) := by
    simp [ext]
  have hue T y i x : u y i (ext T y x) = T (u y i x) := by
    have : ∑ k, p y i k • T (u y k x) = T (u y i x) := by
      simp only [← map_smul T, ← map_sum T, hpu]
    rw [hext, map_add, map_sum]
    simp only [huv, smul_sub, Finset.sum_sub_distrib, hpu, this]
    abel
  have hmul T T' y x : ext T y (ext T' y x) = ext (T * T') y x := by
    rw [hext T, hext (T * T')]
    simp only [hue]
    rw [hext, add_assoc, ← Finset.sum_add_distrib]
    simp only [← map_add]
    simp
  let s : ℝ →L[ℝ] RealHilbert := lp.singleContinuousLinearMap ℝ (fun _ => ℝ) 2 0
  let t : RealHilbert →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ => ℝ) 2 0
  have hts c : t (s c) = c := lp.single_apply_self (E := fun _ : ℕ => ℝ) 2 0 c
  have hs c : seqTail (s c) = 0 := by
    ext n
    exact lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 0 c n.succ_ne_zero
  have hst x : s (t x) = x - consZero (seqTail x) :=
    eq_sub_of_add_eq (single_add_consZero_seqTail x)
  let a : C(Y, (n → ℝ) →L[ℝ] RealHilbert) :=
    ⟨fun y => ∑ i, v i ∘L s ∘L ∑ j, p y i j • .proj j, by fun_prop⟩
  let b : C(Y, RealHilbert →L[ℝ] (n → ℝ)) :=
    ⟨fun y => ∑ i, .single ℝ (fun _ => ℝ) i ∘L t ∘L u y i, by fun_prop⟩
  have ha y c : a y c = ∑ i, v i (s ((p y *ᵥ c) i)) := by
    simp [a, mulVec, dotProduct]
  have hb y x i : b y x i = t (u y i x) := by
    simp [b, Pi.single_apply]
  have hua y i c : u y i (a y c) = s ((p y *ᵥ c) i) := by
    rw [ha, map_sum]
    simp only [huv, ← map_smul s, ← map_sum s]
    exact congr(s ($((mulVec_mulVec c (p y) (p y)).trans congr($(hp y) *ᵥ c)) i))
  refine ⟨ext seqTail, ext consZero, a, b, ?_, fun y c => ?_, fun y x => ?_, fun y c => ?_⟩
  · ext y x : 2
    refine (hmul _ _ y x).trans ?_
    rw [hext, Finset.sum_eq_zero fun i _ => ?_]
    · exact add_zero x
    · rw [show (seqTail * consZero : RealHilbert →L[ℝ] RealHilbert) = 1 from rfl]
      simp
  · rw [hext, ha y c, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← ha, hua, hs, ← map_add]
    simp
  · rw [ha, hmul, hext, sub_add_eq_sub_sub, sub_self, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_neg, neg_sub]
    congr 1
    refine .trans ?_ (hst _)
    congr 1
    rw [← hpu y i x, map_sum]
    simp [mulVec, dotProduct, hb]
  · ext i
    rw [hb, hua, hts]

end KTheory
