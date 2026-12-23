/-
The defining properties of the regularised bracket of series of observables.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Flow
import Canon.Lemmas.FieldTheory.BV.Quantum.Product.SecondOrder

/-!
# The regularised bracket of series of observables

For a smooth kernel of degree one the bracket at that kernel is what the Laplacian of a product of
series leaves over, for factors of any degrees; it is graded symmetric and a graded derivation in
each factor.

## Main results

* `FurtherTheory.BV.regularisedBracket_eq_bvLaplacian`: the failure of the Leibniz rule.
* `FurtherTheory.BV.regularisedBracket_comm`: graded symmetry.
* `FurtherTheory.BV.regularisedBracket_seriesMul`: the Leibniz rule of the bracket.
-/

open scoped Manifold ContDiff
open Finset

noncomputable section

universe u

namespace FurtherTheory.BV

open BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {E : FieldBundle n M} {K : Kernel E 2} {p q r : ℤ}
  {A B C : Series E}

omit [T2Space M] in
/-- The product of series on a smooth array sees its second factor on smooth arrays and, where
that factor consists of functionals with compact support, the first too. -/
theorem seriesMul_congr_smooth {A' B' : Series E}
    (hA : ∀ j l v, IsSmoothKernel v → A' j l v = A j l v)
    (hB : ∀ j l v, IsSmoothKernel v → B' j l v = B j l v)
    (hBq : ∀ j, IsClassicalObservable Set.univ q (B j)) (i m : ℕ) {w : Kernel E m}
    (hw : IsSmoothKernel w) : seriesMul A' B' i m w = seriesMul A B i m w := by
  simp only [seriesMul, jetMul, Finset.sum_apply, castFunctional, shuffleProduct]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun π _ => ?_
  have hs : IsSmoothKernel (reindex π (castKernel (Finset.mem_antidiagonal.mp b.2).symm w)) :=
    (hw.castKernel _).reindex π
  rw [tensor_apply, tensor_apply,
    show (fun x α => B' a.2 b.1.2 (tensorSlice x α
        (reindex π (castKernel (Finset.mem_antidiagonal.mp b.2).symm w))) : Kernel E b.1.1) =
      fun x α => B a.2 b.1.2 (tensorSlice x α
        (reindex π (castKernel (Finset.mem_antidiagonal.mp b.2).symm w))) from
      funext fun x => funext fun α => hB _ _ _ (hs.tensorSlice x α)]
  exact hA _ _ _ (isSmoothKernel_apply_tensorSlice ((hBq _).isDistribution _)
    ((hBq _).hasCompactSupportIn _).isCompact_distSupport hs)

variable (hK : IsSmoothKernel K) (hKe : ∀ x α, E.wordDegree α ≠ 1 → K x α = 0)
  (hA : ∀ j, IsClassicalObservable Set.univ p (A j))
  (hB : ∀ j, IsClassicalObservable Set.univ q (B j))
include hK hKe hA hB

/-- The cross terms of two series of observables are one of degree `p + q + 1`. -/
theorem isClassicalObservable_cross (i : ℕ) :
    IsClassicalObservable Set.univ (p + q + 1)
      (∑ a ∈ antidiagonal i, observableCross K (A a.1) (B a.2)) :=
  isClassicalObservable_of_coeff fun m => by
    rw [Finset.sum_apply]
    refine Submodule.sum_mem _ fun a _ => ?_
    have h := ((hA a.1).observableCross hK hKe (hB a.2)).coeff m
    rwa [Set.union_self] at h

/-- On smooth arrays the bracket is the signed cross contraction. -/
theorem regularisedBracket_eq_cross (i m : ℕ) {w : Kernel E m} (hw : IsSmoothKernel w) :
    regularisedBracket K A B i m w =
      (-1 : ℝ) ^ (p + q) * (∑ a ∈ antidiagonal i, observableCross K (A a.1) (B a.2)) m w := by
  obtain ⟨hd, hc, -, hdeg⟩ := (isClassicalObservable_cross hK hKe hA hB i).coeff m
  simp only [regularisedBracket]
  rw [seriesCross_eq_jets K A B i hw.parity, hdeg.apply_parity hd hc.isCompact_distSupport hw,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) (p + q) 1, zpow_one]
  ring

omit hB in
/-- On smooth arrays the Laplacian is the signed contraction. -/
theorem bvLaplacian_eq_contract (j l : ℕ) {v : Kernel E l} (hv : IsSmoothKernel v) :
    bvLaplacian K (A j (2 + l)) v =
      ((-1 : ℝ) ^ p • observableContract K (A j)) l v := by
  obtain ⟨hd, hc, -, hdeg⟩ := ((hA j).observableContract hK hKe).coeff l
  have h := hdeg.apply_parity hd hc.isCompact_distSupport hv
  simp only [observableContract, onSmooth_apply _ hv.parity, onSmooth_apply _ hv] at h
  simp only [bvLaplacian, Pi.smul_apply, smul_eq_mul, observableContract, onSmooth_apply _ hv, h,
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) p 1, zpow_one]
  ring

/-- **The bracket is what the Laplacian of a product leaves over**, for factors of any degrees:
`{A, B}_K = Δ_K (A B) - (Δ_K A) B - (-1)^p A (Δ_K B)` for `A` of degree `p`. -/
theorem regularisedBracket_eq_bvLaplacian (i m : ℕ) {w : Kernel E m} (hw : IsSmoothKernel w) :
    regularisedBracket K A B i m w =
      bvLaplacian K (seriesMul A B i (2 + m)) w -
        seriesMul (fun j l => bvLaplacian K (A j (2 + l))) B i m w -
          (-1 : ℝ) ^ p * seriesMul A (fun j l => bvLaplacian K (B j (2 + l))) i m w := by
  have hAB := seriesObservableMul_mem hA hB
  have hLA : ∀ j, IsClassicalObservable Set.univ (p + 1) (observableContract K (A j)) :=
    fun j => (hA j).observableContract hK hKe
  have hLB : ∀ j, IsClassicalObservable Set.univ (q + 1) (observableContract K (B j)) :=
    fun j => (hB j).observableContract hK hKe
  have e0 : bvLaplacian K (seriesMul A B i (2 + m)) w =
      bvLaplacian K (seriesObservableMul A B i (2 + m)) w := by
    simp only [bvLaplacian, contract]
    rw [seriesObservableMul_apply A B i (2 + m) (hK.insertKernel hw.parity)]
  rw [e0, bvLaplacian_eq_contract hK hKe hAB i m hw,
    seriesMul_congr_smooth (A := fun j => (-1 : ℝ) ^ p • observableContract K (A j))
      (fun j l v hv => bvLaplacian_eq_contract hK hKe hA j l hv) (fun _ _ _ _ => rfl) hB i m hw,
    seriesMul_congr_smooth (A := A) (B := fun j => (-1 : ℝ) ^ q • observableContract K (B j))
      (fun _ _ _ _ => rfl) (fun j l v hv => bvLaplacian_eq_contract hK hKe hB j l hv)
      (fun j => isClassicalObservable_of_coeff fun l =>
        Submodule.smul_mem _ _ ((hLB j).coeff l)) i m hw,
    ← seriesObservableMul_apply _ _ _ _ hw, ← seriesObservableMul_apply _ _ _ _ hw,
    regularisedBracket_eq_cross hK hKe hA hB i m hw]
  simp only [seriesObservableMul, observableMul_smul_left, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, observableContract_finsetSum,
    observableContract_observableMul hK hKe (hA _) (hB _),
    observableMul_smul_right (hA _) _ (hLB _), Pi.add_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) p q, one_mul]
  linear_combination -((-1 : ℝ) ^ p *
    observableMul (observableContract K (A a.1)) (B a.2) m w) * neg_one_zpow_mul_self q

/-- **The bracket is graded symmetric**: `{B, A}_K = (-1)^(p q) {A, B}_K`. -/
theorem regularisedBracket_comm (i m : ℕ) {w : Kernel E m} (hw : IsSmoothKernel w) :
    regularisedBracket K B A i m w = (-1 : ℝ) ^ (p * q) * regularisedBracket K A B i m w := by
  rw [regularisedBracket_eq_cross hK hKe hA hB i m hw,
    regularisedBracket_eq_cross hK hKe hB hA i m hw, add_comm q p,
    sum_antidiagonal_swap' i fun a b => observableCross K (B a) (A b)]
  simp only [observableCross_comm hK (hA _) (hB _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The cross contraction is a signed derivation in the second factor. -/
theorem observableCross_observableMul_right (hC : ∀ j, IsClassicalObservable Set.univ r (C j))
    (a b c : ℕ) :
    observableCross K (A a) (observableMul (B b) (C c)) =
      (-1 : ℝ) ^ r • observableMul (observableCross K (A a) (B b)) (C c) +
        (-1 : ℝ) ^ (p * q) • observableMul (B b) (observableCross K (A a) (C c)) := by
  have hX : IsClassicalObservable Set.univ (p + q + 1) (observableCross K (A a) (B b)) := by
    simpa using (hA a).observableCross hK hKe (hB b)
  have hY : IsClassicalObservable Set.univ (p + r + 1) (observableCross K (A a) (C c)) := by
    simpa using (hA a).observableCross hK hKe (hC c)
  rw [observableCross_comm hK (observableMul_mem (hB b) (hC c)) (hA a),
    observableCross_observableMul_left hK (hB b) (hC c) (hA a),
    observableCross_comm hK (hA a) (hC c), observableCross_comm hK (hA a) (hB b),
    observableMul_smul_right (hB b) _ hY, observableMul_smul_right (hC c) _ hX,
    observableMul_comm (hC c) hX, negOnePow_smul_eq]
  simp only [smul_add, smul_smul, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  rw [add_comm]
  refine congrArg₂ (fun s t : ℝ => s • observableMul (observableCross K (A a) (B b)) (C c) +
    t • observableMul (B b) (observableCross K (A a) (C c)))
    (neg_one_zpow_congr ?_) (neg_one_zpow_congr ?_)
  all_goals
    push_cast
    generalize (p : ZMod 2) = x
    generalize (q : ZMod 2) = y
    generalize (r : ZMod 2) = z
    revert x y z
    decide

/-- **The bracket with a series is a graded derivation**:
`{A, B C}_K = {A, B}_K C + (-1)^((p + 1) q) B {A, C}_K`. -/
theorem regularisedBracket_seriesMul (hC : ∀ j, IsClassicalObservable Set.univ r (C j))
    (i m : ℕ) {w : Kernel E m} (hw : IsSmoothKernel w) :
    regularisedBracket K A (seriesMul B C) i m w =
      seriesMul (regularisedBracket K A B) C i m w +
        (-1 : ℝ) ^ ((p + 1) * q) * seriesMul B (regularisedBracket K A C) i m w := by
  have hBC := seriesObservableMul_mem hB hC
  have hcr := isClassicalObservable_cross hK hKe hA hC
  have eL : regularisedBracket K A (seriesMul B C) i m w =
      regularisedBracket K A (seriesObservableMul B C) i m w := by
    simp only [regularisedBracket, seriesCross_apply, crossContract_apply]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      congrArg (_ * ·) (Finset.sum_congr rfl fun π _ => ?_))
    rw [tensor_apply, tensor_apply]
    congr 1
    funext x α
    exact (seriesObservableMul_apply _ _ _ _ ((isSmoothKernel_crossArray hK π
      (hw.parity.castKernel _)).tensorSlice x α)).symm
  rw [eL, regularisedBracket_eq_cross hK hKe hA hBC i m hw,
    seriesMul_congr_smooth
      (A := fun j => (-1 : ℝ) ^ (p + q) • ∑ a ∈ antidiagonal j, observableCross K (A a.1) (B a.2))
      (fun j l v hv => regularisedBracket_eq_cross hK hKe hA hB j l hv) (fun _ _ _ _ => rfl) hC
      i m hw,
    seriesMul_congr_smooth (A := B)
      (B := fun j => (-1 : ℝ) ^ (p + r) • ∑ a ∈ antidiagonal j, observableCross K (A a.1) (C a.2))
      (fun _ _ _ _ => rfl) (fun j l v hv => regularisedBracket_eq_cross hK hKe hA hC j l hv)
      (fun j => isClassicalObservable_of_coeff fun l =>
        Submodule.smul_mem _ _ ((hcr j).coeff l)) i m hw,
    ← seriesObservableMul_apply _ _ _ _ hw, ← seriesObservableMul_apply _ _ _ _ hw]
  have hsum : ∀ (a : ℕ) (t : Finset (ℕ × ℕ)) (Y : ℕ × ℕ → Jet E),
      (∀ b, IsClassicalObservable Set.univ (q + r) (Y b)) →
      observableCross K (A a) (∑ b ∈ t, Y b) = ∑ b ∈ t, observableCross K (A a) (Y b) := by
    intro a t Y hY
    have hs : IsClassicalObservable Set.univ (q + r) (∑ b ∈ t, Y b) :=
      isClassicalObservable_of_coeff fun l => by
        rw [Finset.sum_apply]
        exact Submodule.sum_mem _ fun b _ => (hY b).coeff l
    rw [observableCross_comm hK hs (hA a), observableCross_finsetSum_left, Finset.smul_sum]
    exact Finset.sum_congr rfl fun b _ => (observableCross_comm hK (hY b) (hA a)).symm
  have hsum' : ∀ (b : ℕ) (t : Finset (ℕ × ℕ)),
      observableMul (B b) (∑ a ∈ t, observableCross K (A a.1) (C a.2)) =
        ∑ a ∈ t, observableMul (B b) (observableCross K (A a.1) (C a.2)) := fun b t =>
    observableMul_sum_right (e := p + r + 1) t (hB b) fun a _ => by
      simpa using (hA a.1).observableCross hK hKe (hC a.2)
  have lhs : (∑ a ∈ antidiagonal i, observableCross K (A a.1) (seriesObservableMul B C a.2)) =
      (-1 : ℝ) ^ r • (∑ c ∈ antidiagonal i, ∑ a ∈ antidiagonal c.1,
          observableMul (observableCross K (A a.1) (B a.2)) (C c.2)) +
        (-1 : ℝ) ^ (p * q) • (∑ b ∈ antidiagonal i, ∑ a ∈ antidiagonal b.2,
          observableMul (B b.1) (observableCross K (A a.1) (C a.2))) := by
    rw [sum_antidiagonal_triple i fun a b c => observableMul (observableCross K (A a) (B b)) (C c),
      sum_antidiagonal_antidiagonal i fun b a c =>
        observableMul (B b) (observableCross K (A a) (C c))]
    simp only [seriesObservableMul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsum _ _ _ fun b => observableMul_mem (hB b.1) (hC b.2)]
    exact Finset.sum_congr rfl fun b _ =>
      observableCross_observableMul_right hK hKe hA hB hC a.1 b.1 b.2
  rw [lhs]
  simp only [seriesObservableMul, observableMul_smul_left,
    observableMul_smul_right (hB _) _ (hcr _),
    observableMul_sum_left, hsum', Finset.sum_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul, mul_add, ← mul_assoc, ← Finset.mul_sum,
    ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  refine congrArg₂ (· + ·) (congrArg (· * _) (neg_one_zpow_congr ?_))
    (congrArg (· * _) (neg_one_zpow_congr ?_))
  all_goals
    push_cast
    generalize (p : ZMod 2) = x
    generalize (q : ZMod 2) = y
    generalize (r : ZMod 2) = z
    revert x y z
    decide

end FurtherTheory.BV
