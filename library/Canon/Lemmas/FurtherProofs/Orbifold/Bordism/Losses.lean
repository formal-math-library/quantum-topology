/-
Trajectories which are lost at the ends of a bordism over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix

/-!
# Lost trajectories over orbifolds

At the end of a family of dimension one the solutions on a bordism lose a trajectory at one of the
ends.  The numbers of these pairs are given by the differentials of the ends.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.lossNumber`: the number of pairs of a solution
  and a trajectory at an end.

## Main results

* `FurtherProofs.Orbifold.Bordism.sum_lossNumber_inl`,
  `FurtherProofs.Orbifold.Bordism.sum_lossNumber_inr`: the differentials of the ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

open Classical in
/-- The number of pairs of a solution and a trajectory which is lost at the end `k`.  There are
`m x` solutions with the limits `x`, and `n k s t` trajectories from `s` to `t`. -/
def lossNumber (W : F.Ends N ε) (r : κ → ℕ) (d : ∀ k, (N k).CriticalClass → ZMod 2)
    (n : ∀ k, (N k).CriticalClass → (N k).CriticalClass → ℤ) (m : (∀ k, (N k).CriticalClass) → ℤ)
    (x : ∀ k, (N k).CriticalClass) (k : κ) : ℤ :=
  ∑ᶠ s, W.changeSign r d x k s * (if 0 < ε k then n k s (x k) else n k (x k) s) *
    m (update x k s)

end QuaternionBundle.Ends

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  (W : F.Ends (slice N N') (endSign ι κ))

/-- The numbers of trajectories at the ends. -/
def trajectories (N : ι → FloerSlice) (N' : κ → FloerSlice) (e : ι ⊕ κ)
    (s t : (slice N N' e).CriticalClass) : ℤ :=
  (Sum.elim N N' e).differential s t

omit [NormedAddCommGroup E] in
theorem update_limits_inl [DecidableEq ι] {_ : DecidableEq (ι ⊕ κ)}
    (x : ∀ i, (N i).Generator) (y : ∀ k, (N' k).Generator) (i : ι) (s : (N i).Generator) :
    update (limits x y) (.inl i) s = limits (update x i s) y := by
  funext e
  rcases e with j | k
  · by_cases hj : j = i
    · subst hj
      exact (update_self ..).trans (update_self j s x).symm
    · exact (update_of_ne (fun h => hj (Sum.inl.inj h)) _ _).trans (update_of_ne hj _ _).symm
  · exact update_of_ne (by simp) _ _

theorem update_limits_inr [DecidableEq κ] {_ : DecidableEq (ι ⊕ κ)}
    (x : ∀ i, (N i).Generator) (y : ∀ k, (N' k).Generator) (k : κ) (s : (N' k).Generator) :
    update (limits x y) (.inr k) s = limits x (update y k s) := by
  funext e
  rcases e with i | j
  · exact update_of_ne (by simp) _ _
  · by_cases hj : j = k
    · subst hj
      exact (update_self ..).trans (update_self j s y).symm
    · exact (update_of_ne (fun h => hj (Sum.inr.inj h)) _ _).trans (update_of_ne hj _ _).symm

private theorem pow_val_eq (a : ZMod 2) : ((-1) ^ a.val : ℤ) = degreeSign a := by
  revert a
  decide

variable [Fintype ι] [Fintype κ] {r : ι → ℕ} {r' : κ → ℕ} (x : ∀ i, (N i).Generator)
  (y : ∀ k, (N' k).Generator)

private theorem changeSign_inl {i : ι} {s : (N i).Generator}
    (hs : (N i).degree s = degrees x i + 1) :
    W.changeSign (Sum.elim r r') (fun e => (Sum.elim N N' e).degree) (limits x y) (.inl i) s =
      degreeSign (∑ j with r i < r j, degrees x j) := by
  have h2 : (∑ᶠ (j : ι ⊕ κ) (_ : endSign ι κ j = endSign ι κ (.inl i) ∧
      Sum.elim r r' (.inl i) < Sum.elim r r' j), (Sum.elim N N' j).degree (limits x y j)) =
        ∑ j with r i < r j, degrees x j := by
    classical
    rw [Finset.sum_filter, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_eq_zero fun k _ => ?_)).trans (add_zero _)
    · rw [finsum_eq_if]
      refine if_congr ?_ rfl rfl
      simp [endSign]
    · rw [finsum_eq_if, if_neg]
      norm_num [endSign]
  refine (congrArg (fun a : ZMod 2 => ((-1) ^ a.val : ℤ)) ?_).trans (pow_val_eq _)
  refine (congrArg₂ (· * ·) (congrArg₂ (· + ·) rfl hs) h2).trans ?_
  rw [← add_assoc]
  exact (congrArg (fun a : ZMod 2 => (a + 1) * _) (CharTwo.add_self_eq_zero _)).trans
    ((congrArg (· * _) (zero_add _)).trans (one_mul _))

private theorem changeSign_inr {k : κ} {s : (N' k).Generator}
    (hs : degrees y k = (N' k).degree s + 1) :
    W.changeSign (Sum.elim r r') (fun e => (Sum.elim N N' e).degree) (limits x y) (.inr k) s =
      degreeSign (∑ j with r' k < r' j, degrees y j) := by
  have h1 : (N' k).degree s = degrees y k + 1 := by
    rw [hs, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have h2 : (∑ᶠ (j : ι ⊕ κ) (_ : endSign ι κ j = endSign ι κ (.inr k) ∧
      Sum.elim r r' (.inr k) < Sum.elim r r' j), (Sum.elim N N' j).degree (limits x y j)) =
        ∑ j with r' k < r' j, degrees y j := by
    classical
    rw [Finset.sum_filter, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_)
      (Finset.sum_congr rfl fun j _ => ?_)).trans (zero_add _)
    · rw [finsum_eq_if, if_neg]
      norm_num [endSign]
    · rw [finsum_eq_if]
      refine if_congr ?_ rfl rfl
      simp [endSign]
  refine (congrArg (fun a : ZMod 2 => ((-1) ^ a.val : ℤ)) ?_).trans (pow_val_eq _)
  refine (congrArg₂ (· * ·) (congrArg₂ (· + ·) rfl h1) h2).trans ?_
  rw [← add_assoc]
  exact (congrArg (fun a : ZMod 2 => (a + 1) * _) (CharTwo.add_self_eq_zero _)).trans
    ((congrArg (· * _) (zero_add _)).trans (one_mul _))

variable (m : (∀ e, (slice N N' e).CriticalClass) → ℤ)
  (h : ∀ {N : FloerSlice} {s t : N.Generator}, N.differential s t ≠ 0 → N.degree t = N.degree s + 1)
include h

/-- **Lost trajectories at the incoming ends.** -/
theorem sum_lossNumber_inl [DecidableEq ι] : ∑ i, W.lossNumber (Sum.elim r r')
    (fun e => (Sum.elim N N' e).degree) (trajectories N N') m (limits x y) (.inl i) =
      Entries.differentialRight r (fun x y => m (limits x y)) x y := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (finsum_eq_sum_of_fintype (α := (N i).Generator) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬ 0 < endSign ι κ (.inl i) := by norm_num [endSign]
  rw [if_neg h1, update_limits_inl]
  change _ * (N i).differential (x i) s * _ = _
  by_cases hs : (N i).differential (x i) s = 0
  · simp [hs]
  · rw [changeSign_inl W x y (h hs), mul_assoc]
    rfl

/-- **Lost trajectories at the outgoing ends.** -/
theorem sum_lossNumber_inr [DecidableEq κ] : ∑ k, W.lossNumber (Sum.elim r r')
    (fun e => (Sum.elim N N' e).degree) (trajectories N N') m (limits x y) (.inr k) =
      Entries.differentialLeft r' (fun x y => m (limits x y)) x y := by
  classical
  refine Finset.sum_congr rfl fun k _ => ?_
  refine (finsum_eq_sum_of_fintype (α := (N' k).Generator) _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : 0 < endSign ι κ (.inr k) := by norm_num [endSign]
  rw [if_pos h1, update_limits_inr]
  change _ * (N' k).differential s (y k) * _ = _
  by_cases hs : (N' k).differential s (y k) = 0
  · simp [hs]
  · rw [changeSign_inr W x y (h hs), mul_assoc]
    rfl

end Bordism

end FurtherProofs.Orbifold
