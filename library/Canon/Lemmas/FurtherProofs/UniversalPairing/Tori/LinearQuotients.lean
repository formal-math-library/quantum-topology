/-
Finite quotients of a linear group in which two elements are not conjugate.
-/
import Canon.Lemmas.GroupTheory.CongruenceGluing.Linear

/-!
# Elements of a linear group that are not conjugate in finite quotients

Let `H` be a finitely generated group of matrices over a field of characteristic zero, and let a
linear form on the matrices take conjugate elements of `H` to the same value.  If its value at `x`
is not `c`, then for almost every prime `p` there is a finite quotient in which `x` is conjugate to
no element with the value `c`, and every unipotent element has order dividing `p`: the reduction at
a finite residue field of characteristic `p` of a finitely generated ring which contains all the
data.

## Main results

* `UniversalPairing.exists_quotient_not_conj`
-/

namespace UniversalPairing

variable {H : Type*} [Group H] [Group.FG H] {F : Type*} [Field F] [CharZero F]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An element is not conjugate to those with another value of a linear class function in finite
quotients at almost all primes, in which unipotent elements of bounded degree have order dividing
the prime. -/
theorem exists_quotient_not_conj (f : H →* Matrix ι ι F) (t : Matrix ι ι F →ₗ[F] F)
    (ht : ∀ g h, t (f (g * h * g⁻¹)) = t (f h)) {x : H} {c : F} (hx : t (f x) ≠ c) (n : ℕ) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p → ∃ K : Subgroup H, K.Normal ∧ K.FiniteIndex ∧
      (∀ g, (f g - 1) ^ n = 0 → g ^ p ∈ K) ∧
      ∀ y, t (f y) = c → ∀ g, g * y * g⁻¹ * x⁻¹ ∉ K := by
  classical
  obtain ⟨A₀, f₀, hft₀, hf₀⟩ := Group.exists_finiteType_matrix f
  let U : Set F := Set.range (fun u : ι × ι => t (Matrix.single u.1 u.2 1)) ∪
    {(c - t (f x))⁻¹}
  have hU : U.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  let A : Subalgebra ℤ F := A₀ ⊔ Algebra.adjoin ℤ U
  have : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType _).1
    (((Subalgebra.fg_iff_finiteType _).2 hft₀).sup (Subalgebra.fg_def.2 ⟨U, hU, rfl⟩))
  have hUA : ∀ z ∈ U, z ∈ A := fun z hz =>
    (le_sup_right : Algebra.adjoin ℤ U ≤ A) (Algebra.subset_adjoin hz)
  let f₁ : H →* Matrix ι ι A :=
    (Subalgebra.inclusion (le_sup_left : A₀ ≤ A)).toRingHom.mapMatrix.toMonoidHom.comp f₀
  have hf₁ : ∀ g i j, (f₁ g i j : F) = f g i j := fun g i j => hf₀ g i j
  -- the linear form has its coefficients in the ring
  let d : ι → ι → A := fun i j => ⟨t (Matrix.single i j 1), hUA _ (Or.inl ⟨(i, j), rfl⟩)⟩
  let s : H → A := fun g => ∑ i, ∑ j, f₁ g i j * d i j
  have hs : ∀ g, (s g : F) = t (f g) := fun g => by
    conv_rhs => rw [Matrix.matrix_eq_sum_single (f g)]
    simp only [s, d, map_sum, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, hf₁]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  obtain ⟨N, hN⟩ := GroupRing.exists_finite_field_ringHom A
  refine ⟨max N n, fun p hp hNp => ?_⟩
  obtain ⟨k, _, _, _, φ, -⟩ := hN p hp (le_of_max_le_left hNp)
  have : Fact p.Prime := ⟨hp⟩
  let red : H →* Matrix ι ι k := φ.mapMatrix.toMonoidHom.comp f₁
  have hred : ∀ g i j, red g i j = φ (f₁ g i j) := fun g i j => rfl
  refine ⟨red.toHomUnits.ker, inferInstance, Subgroup.finiteIndex_ker _, fun g hg => ?_,
    fun y hy g hg => ?_⟩
  · refine MonoidHom.mem_ker.2 (Units.ext ?_)
    rw [MonoidHom.coe_toHomUnits, map_pow, Units.val_one]
    have hnil : (f₁ g - 1) ^ n = 0 := by
      refine Matrix.map_injective (f := A.val) Subtype.val_injective ?_
      change A.val.toRingHom.mapMatrix ((f₁ g - 1) ^ n) = A.val.toRingHom.mapMatrix 0
      rw [map_pow, map_sub, map_one, map_zero, ← hg]
      congr 2
      exact Matrix.ext fun i i' => hf₁ _ i i'
    have hnp : (red g - 1) ^ p = 0 := by
      have h := congrArg φ.mapMatrix hnil
      rw [map_pow, map_sub, map_one, map_zero] at h
      exact pow_eq_zero_of_le (le_of_max_le_right hNp) h
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact Subsingleton.elim _ _
    · rwa [sub_pow_char_of_commute (p := p) (Commute.one_right (red g)), one_pow,
        sub_eq_zero] at hnp
  · have h1 : red (g * y * g⁻¹ * x⁻¹) = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hg)
    have h2 : red (g * y * g⁻¹) = red x := by
      rw [← inv_mul_cancel_right (g * y * g⁻¹) x, map_mul, h1, one_mul]
    have h3 : φ (s (g * y * g⁻¹)) = φ (s x) := by
      simp only [s, map_sum, map_mul φ, ← hred, h2]
    have h4 : s (g * y * g⁻¹) = s y := Subtype.ext (by rw [hs, hs, ht])
    rw [h4, ← sub_eq_zero, ← map_sub] at h3
    refine IsUnit.ne_zero (IsUnit.map φ ?_) h3
    refine IsUnit.of_mul_eq_one ⟨_, hUA _ (Or.inr rfl)⟩ (Subtype.ext ?_)
    rw [MulMemClass.coe_mul, AddSubgroupClass.coe_sub, hs, hs, hy]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hx.symm)

end UniversalPairing
