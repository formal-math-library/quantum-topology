import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign

/-!
# The decomposable elements at a point of a commutative dg algebra

Let `ε : R → k` be an augmentation that vanishes outside degree zero and on boundaries. The
decomposable elements at `ε` are the combinations of `1` and of the products of two elements in
the kernel of `ε`. A linear map kills them exactly when it is a derivation over `ε`, and they form
a graded subcomplex, whose quotient is the complex of indecomposables at the point.

## Main definitions

* `CommDGAlgCat.pointDecomposables R ε`: the decomposable elements.

## Main results

* `CommDGAlgCat.mul_mem_pointDecomposables`: products in the kernel of `ε` are decomposable.
* `CommDGAlgCat.mul_sub_mem_pointDecomposables`: the Leibniz rule modulo decomposables.
* `CommDGAlgCat.d_mem_pointDecomposables`, `CommDGAlgCat.decompose_mem_pointDecomposables`.
-/

universe u

open DirectSum

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] (R : CommDGAlgCat.{u} k) (ε : R.obj.carrier →ₐ[k] k)

/-- The combinations of `1` and of products of homogeneous elements killed by `ε`. -/
def pointDecomposables : Submodule k R.obj.carrier :=
  Submodule.span k ({1} ∪ {z | ∃ (m n : ℤ) (a b : R.obj.carrier), a ∈ R.obj.deg m ∧
    b ∈ R.obj.deg n ∧ ε a = 0 ∧ ε b = 0 ∧ a * b = z})

theorem one_mem_pointDecomposables : (1 : R.obj.carrier) ∈ pointDecomposables R ε :=
  Submodule.subset_span (Or.inl rfl)

theorem algebraMap_mem_pointDecomposables (r : k) :
    algebraMap k R.obj.carrier r ∈ pointDecomposables R ε := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_pointDecomposables R ε)

variable {R ε} (hε : ∀ n : ℤ, n ≠ 0 → ∀ x ∈ R.obj.deg n, ε x = 0)

include hε in
/-- The augmentation sees only the part of degree zero. -/
theorem apply_decompose (x : R.obj.carrier) (m : ℤ) :
    ε (decompose R.obj.deg x m : R.obj.carrier) = if m = 0 then ε x else 0 := by
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl]
    induction x using DirectSum.Decomposition.inductionOn R.obj.deg with
    | zero => simp
    | add x y hx hy => simp [decompose_add, hx, hy]
    | @homogeneous i a =>
      obtain ⟨a, ha⟩ := a
      by_cases hi : i = 0
      · subst hi; rw [decompose_of_mem_same _ ha]
      · rw [decompose_of_mem_ne _ ha hi, map_zero, hε i hi a ha]
  · rw [if_neg hm]
    exact hε m hm _ (decompose R.obj.deg x m).2

include hε in
/-- A product of two elements killed by `ε` is decomposable. -/
theorem mul_mem_pointDecomposables {a b : R.obj.carrier} (ha : ε a = 0) (hb : ε b = 0) :
    a * b ∈ pointDecomposables R ε := by
  classical
  rw [← sum_support_decompose R.obj.deg a, ← sum_support_decompose R.obj.deg b, Finset.sum_mul]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun n _ => Submodule.subset_span (Or.inr ⟨m, n, _, _,
    (decompose R.obj.deg a m).2, (decompose R.obj.deg b n).2, ?_, ?_, rfl⟩)
  · rw [apply_decompose hε, ha, ite_self]
  · rw [apply_decompose hε, hb, ite_self]

include hε in
/-- Modulo decomposables a product obeys the Leibniz rule over `ε`. -/
theorem mul_sub_mem_pointDecomposables (a b : R.obj.carrier) :
    a * b - (ε a • b + ε b • a) ∈ pointDecomposables R ε := by
  have h := mul_mem_pointDecomposables hε (a := a - algebraMap k _ (ε a))
    (b := b - algebraMap k _ (ε b)) (by simp) (by simp)
  have e : a * b - (ε a • b + ε b • a) =
      (a - algebraMap k _ (ε a)) * (b - algebraMap k _ (ε b)) -
        algebraMap k _ (ε a * ε b) := by
    rw [sub_mul, mul_sub, mul_sub, ← map_mul, Algebra.smul_def, Algebra.smul_def,
      ← Algebra.commutes (ε b) a]
    abel
  rw [e]
  exact sub_mem h (algebraMap_mem_pointDecomposables R ε _)

include hε in
/-- A linear map that kills the decomposables is a derivation over `ε`. -/
theorem map_mul_of_pointDecomposables {M : Type*} [AddCommGroup M] [Module k M]
    (L : R.obj.carrier →ₗ[k] M) (hL : ∀ z ∈ pointDecomposables R ε, L z = 0)
    (a b : R.obj.carrier) : L (a * b) = ε a • L b + ε b • L a := by
  have h := hL _ (mul_sub_mem_pointDecomposables hε a b)
  rwa [map_sub, map_add, map_smul, map_smul, sub_eq_zero] at h

/-- A linear map kills the decomposables when it kills the unit and the products in the kernel
of `ε`. -/
theorem map_eq_zero_of_mem_pointDecomposables {M : Type*} [AddCommGroup M] [Module k M]
    (L : R.obj.carrier →ₗ[k] M) (h₁ : L 1 = 0)
    (h₂ : ∀ a b, ε a = 0 → ε b = 0 → L (a * b) = 0)
    {z : R.obj.carrier} (hz : z ∈ pointDecomposables R ε) : L z = 0 := by
  refine LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker L)).2 ?_ hz)
  rintro _ (rfl | ⟨m, n, a, b, -, -, ha, hb, rfl⟩)
  exacts [h₁, h₂ a b ha hb]

/-- The decomposables are graded. -/
theorem decompose_mem_pointDecomposables {x : R.obj.carrier} (hx : x ∈ pointDecomposables R ε)
    (m : ℤ) : (decompose R.obj.deg x m : R.obj.carrier) ∈ pointDecomposables R ε := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l, hl⟩ : ∃ l, z ∈ R.obj.deg l := by
      rcases hz with rfl | ⟨i, j, a, b, ha, hb, -, -, rfl⟩
      exacts [⟨0, SetLike.one_mem_graded _⟩, ⟨i + j, SetLike.mul_mem_graded ha hb⟩]
    by_cases h : l = m
    · subst h
      rw [decompose_of_mem_same _ hl]
      exact Submodule.subset_span hz
    · rw [decompose_of_mem_ne _ hl h]
      exact zero_mem _
  | zero => simp
  | add y z _ _ hy hz =>
    rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
    exact add_mem hy hz
  | smul r y _ hy =>
    rw [decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
    exact Submodule.smul_mem _ r hy

include hε in
/-- The differential preserves the decomposables when `ε` kills boundaries. -/
theorem d_mem_pointDecomposables (hεd : ∀ x, ε (R.obj.d x) = 0) {x : R.obj.carrier}
    (hx : x ∈ pointDecomposables R ε) : R.obj.d x ∈ pointDecomposables R ε := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | ⟨i, j, a, b, ha, -, hεa, hεb, rfl⟩
    · rw [DGAlgCat.d_unit]; exact zero_mem _
    · rw [R.obj.d_mul b ha]
      exact add_mem (mul_mem_pointDecomposables hε (hεd a) hεb)
        (zsmul_mem (mul_mem_pointDecomposables hε hεa (hεd b)) _)
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ r hy

end CommDGAlgCat
