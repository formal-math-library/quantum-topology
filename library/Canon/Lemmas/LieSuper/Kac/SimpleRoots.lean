/-
Simple roots: reached roots are non-negative combinations, and differences of simple roots.
-/
import Canon.Lemmas.LieSuper.Kac.ChevalleyOfRoots

/-!
# Simple roots and reached roots

A vector reached from a family `α` is a non-negative integer combination of the family.  If the
family is linearly independent, which holds as soon as its Gram matrix for some bilinear form is
invertible, and every element of a set `Δ` or its opposite is reached, then no difference
`α i - α j` lies in `Δ`.  With this the Chevalley generators of
`LieSuperalgebraB.IsCartanSubspace.exists_cartanDatum_of_isReached_of_eq_smul` exist without the
hypothesis on the differences of the simple roots.

## Main definitions and statements

* `LieSuperalgebraB.IsReached.exists_sum_nsmul`: a reached vector is a non-negative combination.
* `LieSuperalgebraB.linearIndependent_of_det_gram_ne_zero`: a family with invertible Gram matrix
  is linearly independent.
* `LieSuperalgebraB.IsReached.sub_notMem`: no difference of two members of the family is in `Δ`.
* `LieSuperalgebraB.IsCartanSubspace.weightBilin`: the pairing of the linear forms on a Cartan
  subspace, as a bilinear form.
* `LieSuperalgebraB.IsCartanSubspace.exists_cartanDatum_of_isReached_of_gram`: the Chevalley
  generators of a system of simple roots.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- A vector reached from a family is a combination of the family with natural coefficients. -/
theorem IsReached.exists_sum_nsmul {V : Type*} [AddCommMonoid V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Δ : Set V} {α : ι → V} {β : V} (hβ : IsReached Δ α β) :
    ∃ n : ι → ℕ, β = ∑ i, n i • α i := by
  induction hβ with
  | base i =>
    refine ⟨fun k => if k = i then 1 else 0, ?_⟩
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  | @add i γ _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨fun k => n k + if k = i then 1 else 0, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← hn]

/-- A family of vectors whose Gram matrix for a bilinear form is invertible is linearly
independent. -/
theorem linearIndependent_of_det_gram_ne_zero {V : Type*} [AddCommGroup V] [Module K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (F : LinearMap.BilinForm K V) {α : ι → V}
    (hdet : (Matrix.of fun i j => F (α i) (α j)).det ≠ 0) : LinearIndependent K α := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : Matrix.vecMul c (Matrix.of fun i j => F (α i) (α j)) = 0 := by
    ext j
    have h2 : F (∑ i, c i • α i) (α j) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
    rw [map_sum, LinearMap.sum_apply] at h2
    rw [Pi.zero_apply, Matrix.vecMul, dotProduct, ← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact fun i => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hdet h1) i

/-- If every element of `Δ` or its opposite is reached from a linearly independent family `α`,
then no difference of two distinct members of the family lies in `Δ`. -/
theorem IsReached.sub_notMem [CharZero K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}
    [Fintype ι] [DecidableEq ι] {Δ : Set V} {α : ι → V} (hα : LinearIndependent K α)
    (hreach : ∀ β ∈ Δ, IsReached Δ α β ∨ IsReached Δ α (-β)) {i j : ι} (hij : i ≠ j) :
    α i - α j ∉ Δ := by
  -- a non-negative combination is not `α a - α b`
  have key : ∀ a b : ι, a ≠ b → ∀ n : ι → ℕ, α a - α b ≠ ∑ k, n k • α k := by
    intro a b hab n hn
    have h1 : ∑ k, ((n k : K) - (if k = a then 1 else 0) + (if k = b then 1 else 0)) • α k
        = 0 := by
      simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Nat.cast_smul_eq_nsmul]
      rw [← hn]
      abel
    have h2 := Fintype.linearIndependent_iff.mp hα _ h1 b
    rw [if_neg (Ne.symm hab), if_pos rfl, sub_zero] at h2
    have h3 : ((n b + 1 : ℕ) : K) = 0 := by rw [Nat.cast_add, Nat.cast_one, h2]
    exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.mp h3)
  intro hmem
  rcases hreach _ hmem with hr | hr
  · obtain ⟨n, hn⟩ := hr.exists_sum_nsmul
    exact key i j hij n hn
  · obtain ⟨n, hn⟩ := hr.exists_sum_nsmul
    rw [neg_sub] at hn
    exact key j i (Ne.symm hij) n hn

/-- The pairing of the linear forms on a Cartan subspace of a metrized Lie superalgebra, as a
bilinear form. -/
noncomputable def IsCartanSubspace.weightBilin [FiniteDimensional K L]
    (hH : g.IsCartanSubspace H) (h : g.IsMetrized B) : LinearMap.BilinForm K (Module.Dual K H) :=
  LinearMap.mk₂ K (weightForm B H)
    (fun a b c => by
      rw [weightForm, weightForm, weightForm, hH.coweight_add h, map_add])
    (fun c a b => hH.weightForm_smul_left h c a b)
    (fun a b c => weightForm_add_right B H a b c)
    (fun c a b => weightForm_smul_right B H c a b)

/-- The values of the bilinear form `hH.weightBilin h` are the pairings `weightForm B H` of the
linear forms. -/
@[simp]
theorem IsCartanSubspace.weightBilin_apply [FiniteDimensional K L] (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (a b : Module.Dual K H) : hH.weightBilin h a b = weightForm B H a b :=
  rfl

/-- **Chevalley generators from simple roots.**  In the situation of
`LieSuperalgebraB.IsCartanSubspace.exists_cartanDatum_of_isReached_of_eq_smul` the hypothesis on
the differences of the simple roots follows from the others. -/
theorem IsCartanSubspace.exists_cartanDatum_of_isReached_of_gram [CharZero K]
    [FiniteDimensional K L] (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hz : ∀ x : L, g.bracket x = 0 → x = 0)
    (hone : ∀ c : Module.Dual K H, c ≠ 0 → ∀ v ∈ g.weightSpace H c, v ≠ 0 →
      ∀ w ∈ g.weightSpace H c, ∃ k : K, w = k • v)
    (hbr : ∀ a b : Module.Dual K H, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → g.weightSpace H (a + b) ≠ ⊥ →
      ∀ x ∈ g.weightSpace H a, x ≠ 0 → ∀ y ∈ g.weightSpace H b, y ≠ 0 → g.bracket x y ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → Module.Dual K H) (p : ι → ZMod 2)
    (hα : ∀ i, g.weightSpace H (α i) ⊓ g.part (p i) ≠ ⊥)
    {G : Matrix ι ι K} {s : K} (hs : s ≠ 0) (hG : G.det ≠ 0)
    (hgram : ∀ i j, weightForm B H (α i) (α j) = s * G i j)
    (hreach : ∀ β : Module.Dual K H, β ≠ 0 → g.weightSpace H β ≠ ⊥ →
      IsReached {γ | γ ≠ 0 ∧ g.weightSpace H γ ≠ ⊥} α β ∨
        IsReached {γ | γ ≠ 0 ∧ g.weightSpace H γ ≠ ⊥} α (-β)) :
    ∃ d : g.CartanDatum ι, d.HasGram G p := by
  have h1 : (Matrix.of fun i j => hH.weightBilin h (α i) (α j)) = s • G := by
    ext i j
    rw [Matrix.of_apply, hH.weightBilin_apply, hgram, Matrix.smul_apply, smul_eq_mul]
  have hdet : (Matrix.of fun i j => hH.weightBilin h (α i) (α j)).det ≠ 0 := by
    rw [h1, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hs) hG
  have hli : LinearIndependent K α := linearIndependent_of_det_gram_ne_zero _ hdet
  refine hH.exists_cartanDatum_of_isReached_of_eq_smul h hz hone hbr α p hα
    (fun i j hij => ?_) hs hG hgram hreach
  by_contra hne
  have h0 : α i - α j ≠ 0 := fun h0 => hij (hli.injective (sub_eq_zero.mp h0))
  exact IsReached.sub_notMem (K := K) hli (fun β hβ => hreach β hβ.1 hβ.2) hij ⟨h0, hne⟩

end LieSuperalgebraB
