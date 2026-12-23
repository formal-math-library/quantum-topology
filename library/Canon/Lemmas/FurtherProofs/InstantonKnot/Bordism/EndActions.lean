/-
Maps on the chains of the ends of a bordism act on the numbers of solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.EndMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Losses

/-!
# Actions at the ends

A matrix on the critical classes of an end acts on numbers which depend on the limits.  For a
bordism this is a product with the matrix of its map, with signs if the degree is odd.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.sum_act_trajectories`: the differentials of the ends.
* `FurtherProofs.InstantonKnot.Bordism.act_eq_endMap`: matrices of even degree.
-/

open Function Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

open Classical in
/-- The action of a matrix on the critical classes of an end on numbers which depend on the
limits. -/
def act (W : F.Ends N ε) (r : κ → ℕ) (d : ∀ e, (N e).CriticalClass → ZMod 2) (e : κ)
    (A : (N e).CriticalClass → (N e).CriticalClass → ℂ) (φ : (∀ e, (N e).CriticalClass) → ℂ)
    (x : ∀ e, (N e).CriticalClass) : ℂ :=
  ∑ᶠ s : (N e).CriticalClass, ((by
      exact W.changeSign r d x e s : ℤ) : ℂ) *
    (if ε e = 1 then A s (x e) else A (x e) s) * φ (update x e s)

open Classical in
/-- **Matrices of even degree** act without signs. -/
theorem act_eq_finsum (W : F.Ends N ε) (r : κ → ℕ) {d : ∀ e, (N e).CriticalClass → ZMod 2} {e : κ}
    {A : (N e).CriticalClass → (N e).CriticalClass → ℂ} (hA : ∀ s t, A s t ≠ 0 → d e t = d e s)
    (φ : (∀ e, (N e).CriticalClass) → ℂ) (x : ∀ e, (N e).CriticalClass) :
    W.act r d e A φ x = ∑ᶠ s, (if ε e = 1 then A s (x e) else A (x e) s) * φ (update x e s) := by
  refine finsum_congr fun s => ?_
  by_cases h : (if ε e = 1 then A s (x e) else A (x e) s) = 0
  · rw [h, mul_zero]
  · have h1 : d e (x e) + d e s = 0 := by
      split_ifs at h
      · rw [hA _ _ h, CharTwo.add_self_eq_zero]
      · rw [hA _ _ h, CharTwo.add_self_eq_zero]
    rw [changeSign, h1, zero_mul, ZMod.val_zero, pow_zero, Int.cast_one, one_mul]

end QuaternionBundle.Ends

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  (W : F.Ends (slice N N') (endSign ι κ))
  (φ : (∀ e, (slice N N' e).CriticalClass) → ℂ) (x : ∀ i, (N i).Generator)
  (y : ∀ k, (N' k).Generator) [DecidableEq ι] [DecidableEq κ]

/-- **The differentials of the ends** act on the numbers of solutions. -/
theorem sum_act_trajectories [Fintype ι] [Fintype κ] {r : ι → ℕ} {r' : κ → ℕ}
    (h : ∀ {N : FloerSlice} {s t : N.Generator}, N.differential s t ≠ 0 →
      N.parity t = N.parity s + 1) :
    ∑ e, W.act (Sum.elim r r') (fun e => (Sum.elim N N' e).degree) e (trajectories N N' e) φ
      (limits x y) = Entries.boundary r r' (fun x y => φ (limits x y)) x y := by
  refine Eq.trans ?_ ((Fintype.sum_sum_type _).trans
    (congrArg₂ (· + ·) (sum_lossNumber_inl W x y φ h) (sum_lossNumber_inr W x y φ h)))
  refine Finset.sum_congr rfl fun e _ => finsum_congr fun s =>
    congrArg (_ * · * _) (if_congr ?_ rfl rfl)
  rcases e with i | k <;> norm_num [endSign]

/-- **Matrices of even degree** on the chains of the ends act on the numbers of solutions. -/
theorem act_eq_endMap (r : ι ⊕ κ → ℕ) {e : ι ⊕ κ}
    {A : Matrix (Sum.elim N N' e).Generator (Sum.elim N N' e).Generator ℂ}
    (hA : ∀ s t, A s t ≠ 0 → (Sum.elim N N' e).parity t = (Sum.elim N N' e).parity s) :
    W.act r (fun e => (Sum.elim N N' e).degree) e
      (fun s t => A ((Sum.elim N N' e).classEquiv s) ((Sum.elim N N' e).classEquiv t)) φ
        (limits x y) = Entries.endMap e A (fun x y => φ (limits x y)) x y := by
  refine (W.act_eq_finsum r (fun s t => hA _ _) φ _).trans ?_
  rcases e with i | k
  · refine (finsum_comp_equiv (N i).classEquiv.symm).symm.trans
      ((finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun s _ => ?_))
    exact congrArg₂ (· * ·) ((if_neg (by norm_num [endSign])).trans (congrArg₂ A
      ((N i).classEquiv.apply_symm_apply _) ((N i).classEquiv.apply_symm_apply _)))
      (congrArg φ (update_limits_inl x y i s))
  · refine (finsum_comp_equiv (N' k).classEquiv.symm).symm.trans
      ((finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun s _ => ?_))
    exact congrArg₂ (· * ·) ((if_pos rfl).trans (congrArg₂ A
      ((N' k).classEquiv.apply_symm_apply _) ((N' k).classEquiv.apply_symm_apply _)))
      (congrArg φ (update_limits_inr x y k s))

end Bordism

end FurtherProofs.InstantonKnot
