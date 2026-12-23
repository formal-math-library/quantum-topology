/-
Operators of order zero on the smooth vectors of a solvable operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.SolvablePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.ScalePath

/-!
# Operators of order zero

An operator on the vectors of a solvable operator `T` has order zero here when it is bounded in
order zero and in every high order of the scale of `T`.  Such operators form an algebra, a symmetric
one keeps `T` solvable, and combinations of them with coefficients that are bounded with all
derivatives are terms of order zero of the equation on paths.

## Main definition

* `FurtherProofs.InstantonKnot.IsBoundedTerm hT K`: order zero.

## Main results

* `FurtherProofs.InstantonKnot.IsBoundedTerm.solvableOperator_add`: solvability.
* `FurtherProofs.InstantonKnot.exists_isOrderZero_sum`: terms of the equation on paths.
-/

open Set Module UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- The operator `K` is bounded in order zero and in every high order of the scale of `T`. -/
structure IsBoundedTerm (hT : SolvableOperator T) (K : End ℝ S) : Prop where
  isScaleBounded_zero : hT.IsScaleBounded 0 0 K
  exists_isScaleBounded : ∃ k, ∀ n, k ≤ n → hT.IsScaleBounded n n K

variable {hT : SolvableOperator T} {K L : End ℝ S} {m n : ℕ}

theorem isScaleBounded_add (hK : hT.IsScaleBounded m n K) (hL : hT.IsScaleBounded m n L) :
    hT.IsScaleBounded m n (K + L) := by
  obtain ⟨C, hC⟩ := hK
  obtain ⟨D, hD⟩ := hL
  refine ⟨C + D, fun u => ?_⟩
  rw [LinearMap.add_apply, map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC u) (hD u))

theorem isScaleBounded_smul (hK : hT.IsScaleBounded m n K) (c : ℝ) :
    hT.IsScaleBounded m n (c • K) := by
  obtain ⟨C, hC⟩ := hK
  refine ⟨|c| * C, fun u => ?_⟩
  rw [LinearMap.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC u) (abs_nonneg c)

namespace IsBoundedTerm

theorem add (hK : IsBoundedTerm hT K) (hL : IsBoundedTerm hT L) : IsBoundedTerm hT (K + L) := by
  obtain ⟨k, hk⟩ := hK.2
  obtain ⟨l, hl⟩ := hL.2
  exact ⟨isScaleBounded_add hK.1 hL.1, max k l, fun n hn =>
    isScaleBounded_add (hk n (le_of_max_le_left hn)) (hl n (le_of_max_le_right hn))⟩

theorem smul (hK : IsBoundedTerm hT K) (c : ℝ) : IsBoundedTerm hT (c • K) :=
  ⟨isScaleBounded_smul hK.1 c, hK.2.imp fun _ hk n hn => isScaleBounded_smul (hk n hn) c⟩

theorem neg (hK : IsBoundedTerm hT K) : IsBoundedTerm hT (-K) := by
  simpa using hK.smul (-1)

theorem sub (hK : IsBoundedTerm hT K) (hL : IsBoundedTerm hT L) : IsBoundedTerm hT (K - L) := by
  rw [sub_eq_add_neg]
  exact hK.add hL.neg

theorem comp (hK : IsBoundedTerm hT K) (hL : IsBoundedTerm hT L) :
    IsBoundedTerm hT (K ∘ₗ L) := by
  obtain ⟨k, hk⟩ := hK.2
  obtain ⟨l, hl⟩ := hL.2
  exact ⟨hK.1.comp hL.1, max k l, fun n hn =>
    (hk n (le_of_max_le_left hn)).comp (hl n (le_of_max_le_right hn))⟩

/-- The extension to the completion. -/
def extension (hK : IsBoundedTerm hT K) : Completion S →L[ℝ] Completion S :=
  SolvableOperator.scaleMap hK.1

@[simp]
theorem extension_coe (hK : IsBoundedTerm hT K) (u : S) :
    hK.extension (u : Completion S) = (K u : Completion S) :=
  SolvableOperator.scaleMap_embed hK.1 u

/-- The extension of a symmetric operator is symmetric. -/
theorem inner_extension (hK : IsBoundedTerm hT K) (hs : K.IsSymmetric) (x y : Completion S) :
    ⟪hK.extension x, y⟫ = ⟪x, hK.extension y⟫ := by
  induction x, y using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih u v => simp [Completion.inner_coe, hs u v]

/-- **A symmetric term of order zero keeps the operator solvable.** -/
theorem solvableOperator_add (hc : HasSmoothCore hT) (hK : IsBoundedTerm hT K)
    (hs : K.IsSymmetric) : SolvableOperator (T + K) :=
  let ⟨_, hk⟩ := hK.2
  FarTopology.InstantonClosed.solvableOperator_add_of_isScaleBounded hT hs hK.1 hk hc

end IsBoundedTerm

/-- **Combinations of operators of order zero** with coefficients that are bounded with all
derivatives are terms of order zero of the equation on paths. -/
theorem exists_isOrderZero_sum {κ : Type*} [Fintype κ] {K : κ → End ℝ S}
    (hK : ∀ k, IsBoundedTerm hT (K k)) {c : κ → ℝ → ℝ} (hc : ∀ k j, IsBddSmooth j (c k)) :
    ∃ B : ℝ →ᵇ (Completion S →L[ℝ] Completion S), IsOrderZero hT (fun t => ∑ k, c k t • K k) B := by
  classical
  choose C hC using fun k => (hc k 0).exists_bound
  choose l hl using fun k => (hK k).exists_isScaleBounded
  set N := Finset.univ.sup l
  have hN : ∀ n, N ≤ n → ∀ k, hT.IsScaleBounded n n (K k) := fun n hn k =>
    hl k n ((Finset.le_sup (Finset.mem_univ k)).trans hn)
  set L : ℕ → κ → Completion S →L[ℝ] Completion S := fun n k =>
    if hn : N ≤ n then SolvableOperator.scaleMap (hN n hn k) else 0
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun t => ∑ k, c k t • (hK k).extension)
    (continuous_finsetSum _ fun k _ => ((hc k 0).continuous).smul continuous_const)
    (∑ k, C k * ‖(hK k).extension‖) fun t => (norm_sum_le _ _).trans (Finset.sum_le_sum
      fun k _ => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hC k t) (norm_nonneg _))),
    isOrderZero_of_isBddSmooth (L := fun n t => ∑ k, c k t • L n k) (k := N) (fun t u => ?_)
      (fun n hn j => ?_) fun n hn t x => ?_⟩
  · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, _root_.sum_apply, smul_apply,
      IsBoundedTerm.extension_coe, ← Completion.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact (map_sum toCompletion _ _).symm
  · have h : ∀ s : Finset κ, IsBddSmooth j fun t => ∑ k ∈ s, c k t • L n k := fun s => by
      induction s using Finset.induction with
      | empty => simpa using isBddSmooth_zero j
      | insert a s ha ih =>
        simpa [Finset.sum_insert ha] using ((hc a j).map
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (L n a))).add ih
    exact h Finset.univ
  · simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, _root_.sum_apply, smul_apply,
      map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    simp only [L, dif_pos hn]
    refine DFunLike.congr_fun (SolvableOperator.ext_embed (hT := hT) (m := n)
      (f := (hT.inclusion ^ n).comp (SolvableOperator.scaleMap (hN n hn k)))
      (f' := (hK k).extension.comp (hT.inclusion ^ n)) fun u => ?_) x
    simp only [ContinuousLinearMap.comp_apply, SolvableOperator.scaleMap_embed,
      inclusion_pow_embed_self, IsBoundedTerm.extension_coe]

end FurtherProofs.InstantonKnot
