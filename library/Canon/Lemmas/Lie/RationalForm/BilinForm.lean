import Canon.Lemmas.Lie.RationalForm.Basic
import Mathlib.Algebra.Lie.InvariantForm

/-!
# The rational form of an invariant bilinear form

Let `B` be an invariant bilinear form on `g` and `c` a scalar such that the `c * B (h i) (h i)`
are rational numbers.  Then `c * B x y` is a rational number for all `x`, `y` in the rational
form: the elements `x` of the rational form for which this holds for all `y` form an ideal of
the rational form that contains the `h i`.
-/

namespace LieAlgebra.Basis

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Finite I]
  {g : Type*} [LieRing g] [LieAlgebra k g] [LieAlgebra ℚ g] [IsScalarTower ℚ k g]
  {H : LieSubalgebra k g}

/-- An invariant bilinear form `B` on a Lie algebra with Chevalley generators over a commutative
`ℚ`-algebra, multiplied by a scalar `c` for which the `c * B (h i) (h i)` are rational, takes
rational values on the rational form.  Here `ρ` is a rational combination of the `h i` whose
eigenspaces for the integers decompose the rational form, the part of degree `0` being spanned
by the `h i`. -/
theorem mul_bilinForm_mem_range_algebraMap (b : Basis I H) (B : LinearMap.BilinForm k g)
    (hinv : B.lieInvariant g) (ρ : g) (hρh : ρ ∈ Submodule.span ℚ (Set.range b.h))
    (hdec : b.ratForm.toSubmodule ≤ ⨆ d : ℤ, b.ratForm.toSubmodule ⊓ principalGrade ρ d)
    (hzero : b.ratForm.toSubmodule ⊓ principalGrade ρ 0 ≤ Submodule.span ℚ (Set.range b.h))
    (c : k) (q : I → ℚ) (hq : ∀ i, c * B (b.h i) (b.h i) = algebraMap ℚ k (q i))
    {x y : g} (hx : x ∈ b.ratForm) (hy : y ∈ b.ratForm) :
    c * B x y ∈ (algebraMap ℚ k).range := by
  -- the form is linear over the rational numbers in both arguments
  have hsmulL : ∀ (r : ℚ) (u v : g), B (r • u) v = algebraMap ℚ k r * B u v := by
    intro r u v
    rw [← algebraMap_smul k r u, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hsmulR : ∀ (r : ℚ) (u v : g), B u (r • v) = algebraMap ℚ k r * B u v := by
    intro r u v
    rw [← algebraMap_smul k r v, map_smul, smul_eq_mul]
  -- a scalar whose double is rational is rational
  have hhalf : ∀ X : k, X + X ∈ (algebraMap ℚ k).range → X ∈ (algebraMap ℚ k).range := by
    rintro X ⟨r, hr⟩
    refine ⟨r / 2, ?_⟩
    have h2 : algebraMap ℚ k (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
      norm_num
    rw [div_eq_mul_one_div, map_mul, hr]
    linear_combination X * h2
  -- the values on the `h i`
  have hhh : ∀ i j, c * B (b.h i) (b.h j) ∈ (algebraMap ℚ k).range := by
    intro i j
    have key : ∀ l, B (b.h l) (b.h j) = (b.A j l : k) * B (b.e j) (b.f j) := by
      intro l
      have h1 := hinv (b.e j) (b.h l) (b.f j)
      rw [← lie_skew, b.lie_h_e, (b.sl2 j).lie_e_f, ← Int.cast_smul_eq_zsmul k, map_neg,
        map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, neg_inj] at h1
      exact h1.symm
    have key2 : B (b.h j) (b.h j) = B (b.e j) (b.f j) + B (b.e j) (b.f j) := by
      have h1 := hinv (b.e j) (b.h j) (b.f j)
      rw [← lie_skew, (b.sl2 j).lie_h_e_nsmul, (b.sl2 j).lie_e_f, two_nsmul, map_neg, map_add,
        LinearMap.neg_apply, LinearMap.add_apply, neg_inj] at h1
      exact h1.symm
    obtain ⟨r, hr⟩ := hhalf (c * B (b.e j) (b.f j)) ⟨q j, by rw [← hq j, key2, mul_add]⟩
    refine ⟨(b.A j i : ℚ) * r, ?_⟩
    rw [map_mul, hr, key i, map_intCast]
    ring
  -- the `h i` are orthogonal to the eigenvectors of `ad ρ` for the integers other than `0`
  have hρ0 : ∀ i, ⁅ρ, b.h i⁆ = 0 := by
    intro i
    refine Submodule.span_induction (p := fun u _ => ⁅u, b.h i⁆ = 0) ?_ ?_ ?_ ?_ hρh
    · rintro _ ⟨j, rfl⟩
      exact b.lie_h_h j i
    · exact zero_lie _
    · intro u v _ _ hu hv
      rw [add_lie, hu, hv, add_zero]
    · intro r u _ hu
      rw [smul_lie, hu, smul_zero]
  have horth : ∀ i (d : ℤ), d ≠ 0 → ∀ v ∈ principalGrade ρ d, B (b.h i) v = 0 := by
    intro i d hd v hv
    have h1 := hinv ρ (b.h i) v
    rw [hρ0 i, map_zero, LinearMap.zero_apply, mem_principalGrade_iff.1 hv, hsmulR] at h1
    have h2 : algebraMap ℚ k (1 / (d : ℚ)) * algebraMap ℚ k (d : ℚ) = 1 := by
      rw [← map_mul, one_div_mul_cancel (Int.cast_ne_zero.2 hd), map_one]
    linear_combination algebraMap ℚ k (1 / (d : ℚ)) * h1 - B (b.h i) v * h2
  -- the values of the `h i` against the rational form
  have hh : ∀ i, ∀ v ∈ b.ratForm, c * B (b.h i) v ∈ (algebraMap ℚ k).range := by
    intro i v hv
    refine Submodule.iSup_induction (fun d : ℤ => b.ratForm.toSubmodule ⊓ principalGrade ρ d)
      (motive := fun v => c * B (b.h i) v ∈ (algebraMap ℚ k).range) (hdec hv) ?_ ?_ ?_
    · intro d v hvd
      by_cases hd : d = 0
      · subst hd
        refine Submodule.span_induction
          (p := fun v _ => c * B (b.h i) v ∈ (algebraMap ℚ k).range) ?_ ?_ ?_ ?_ (hzero hvd)
        · rintro _ ⟨j, rfl⟩
          exact hhh i j
        · rw [map_zero, mul_zero]
          exact zero_mem _
        · intro u v _ _ hu hv
          rw [map_add, mul_add]
          exact add_mem hu hv
        · intro r u _ hu
          rw [hsmulR, mul_left_comm]
          exact mul_mem ⟨r, rfl⟩ hu
      · rw [horth i d hd v hvd.2, mul_zero]
        exact zero_mem _
    · rw [map_zero, mul_zero]
      exact zero_mem _
    · intro u v hu hv
      rw [map_add, mul_add]
      exact add_mem hu hv
  -- the elements with rational values against the rational form are stable under brackets
  have hstab : ∀ z ∈ b.ratForm, ∀ u : g,
      (∀ v ∈ b.ratForm, c * B u v ∈ (algebraMap ℚ k).range) →
        ∀ v ∈ b.ratForm, c * B ⁅z, u⁆ v ∈ (algebraMap ℚ k).range := by
    intro z hz u hu v hv
    rw [hinv z u v, mul_neg]
    exact neg_mem (hu _ (b.ratForm.lie_mem hz hv))
  have he : ∀ i, ∀ v ∈ b.ratForm, c * B (b.e i) v ∈ (algebraMap ℚ k).range := by
    intro i v hv
    have h1 := hstab (b.e i) (b.e_mem_ratForm i) (b.h i) (hh i) v hv
    rw [← lie_skew, (b.sl2 i).lie_h_e_nsmul, two_nsmul, map_neg, map_add, LinearMap.neg_apply,
      LinearMap.add_apply, mul_neg, mul_add] at h1
    exact hhalf _ (neg_mem_iff.1 h1)
  have hf : ∀ i, ∀ v ∈ b.ratForm, c * B (b.f i) v ∈ (algebraMap ℚ k).range := by
    intro i v hv
    have h1 := hstab (b.f i) (b.f_mem_ratForm i) (b.h i) (hh i) v hv
    rw [← lie_skew, (b.sl2 i).lie_h_f_nsmul, neg_neg, two_nsmul, map_add, LinearMap.add_apply,
      mul_add] at h1
    exact hhalf _ h1
  -- they contain the generators, hence the rational form
  have hall : ∀ u ∈ b.ratForm, ∀ v ∈ b.ratForm, c * B u v ∈ (algebraMap ℚ k).range := by
    intro u hu
    induction hu using LieSubalgebra.lieSpan_induction with
    | mem u hu =>
      rcases hu with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact he i
      · exact hf i
    | zero =>
      intro v _
      rw [map_zero, LinearMap.zero_apply, mul_zero]
      exact zero_mem _
    | add u w _ _ hu hw =>
      intro v hv
      rw [map_add, LinearMap.add_apply, mul_add]
      exact add_mem (hu v hv) (hw v hv)
    | smul r u _ hu =>
      intro v hv
      rw [hsmulL, mul_left_comm]
      exact mul_mem ⟨r, rfl⟩ (hu v hv)
    | lie u w hu _ _ hw => exact hstab u hu w hw
  exact hall x hx y hy

end LieAlgebra.Basis
