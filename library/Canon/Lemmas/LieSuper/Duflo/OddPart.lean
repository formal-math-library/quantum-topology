import Canon.Lemmas.LieSuper.Duflo.ConvExp

/-!
# Maps that vanish on the odd part of the enveloping algebra

The linear maps `U(s) → A` that vanish on the odd part of `U(s)` contain the unit of the
convolution algebra and are closed under convolution and under the convolution exponential.
-/

namespace LieSuper

namespace UniversalEnveloping

open scoped TensorProduct

section Even

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
  (s : LieSuperalgebraB R W) {A : Type*} [Ring A] [Algebra R A]

/-- The unit of the convolution algebra vanishes on the odd part. -/
theorem one_apply_of_mem_part_one {u : UniversalEnveloping s} (hu : u ∈ part s 1) :
    (1 : WithConv (UniversalEnveloping s →ₗ[R] A)).ofConv u = 0 := by
  rw [one_ofConv_apply, counit_of_mem_part_one hu, map_zero]

/-- The coproduct of an element of degree `i` is a sum of tensors `a ⊗ b` of homogeneous
elements whose degrees add up to `i`: the coproduct is even. -/
theorem comul_mem_span_tmul_of_mem_part {i : ZMod 2} {u : UniversalEnveloping s}
    (hu : u ∈ part s i) :
    comul s u ∈ Submodule.span R {t : UniversalEnveloping s ⊗[R] UniversalEnveloping s |
      ∃ (j l : ZMod 2) (a b : UniversalEnveloping s),
        j + l = i ∧ a ∈ part s j ∧ b ∈ part s l ∧ t = a ⊗ₜ[R] b} := by
  refine part_induction_left (P := fun i u =>
    comul s u ∈ Submodule.span R {t : UniversalEnveloping s ⊗[R] UniversalEnveloping s |
      ∃ (j l : ZMod 2) (a b : UniversalEnveloping s),
        j + l = i ∧ a ∈ part s j ∧ b ∈ part s l ∧ t = a ⊗ₜ[R] b}) ?_ ?_ ?_ ?_ ?_ hu
  · rw [comul_one]
    exact Submodule.subset_span ⟨0, 0, 1, 1, add_zero 0,
      Submodule.subset_span one_mem_partGen, Submodule.subset_span one_mem_partGen, rfl⟩
  · intro i
    rw [map_zero]
    exact Submodule.zero_mem _
  · intro i a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro i r a ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha
  · intro i j x u hx _ h
    rw [comul_ι_mul hx]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.span_induction (p := fun t _ =>
        TensorProduct.map (LinearMap.mulLeft R (ι s x)) LinearMap.id t ∈ _) ?_ ?_ ?_ ?_ h
      · rintro _ ⟨j', l, a, b, hjl, ha, hb, rfl⟩
        rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, LinearMap.id_apply]
        exact Submodule.subset_span ⟨j + j', l, ι s x * a, b, by rw [add_assoc, hjl],
          part_mul_le _ _ (Submodule.mul_mem_mul (ι_mem_part hx) ha), hb, rfl⟩
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro t t' _ _ ht ht'
        rw [map_add]
        exact Submodule.add_mem _ ht ht'
      · intro r t _ ht
        rw [map_smul]
        exact Submodule.smul_mem _ r ht
    · refine Submodule.span_induction (p := fun t _ =>
        TensorProduct.map ((parityHom s).toLinearMap ^ j.val) (LinearMap.mulLeft R (ι s x)) t
          ∈ _) ?_ ?_ ?_ ?_ h
      · rintro _ ⟨j', l, a, b, hjl, ha, hb, rfl⟩
        rw [TensorProduct.map_tmul, LinearMap.mulLeft_apply, parityHom_pow_of_mem ha,
          ← TensorProduct.smul_tmul']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j', j + l, a, ι s x * b,
          by rw [add_left_comm, hjl], ha,
          part_mul_le _ _ (Submodule.mul_mem_mul (ι_mem_part hx) hb), rfl⟩)
      · rw [map_zero]
        exact Submodule.zero_mem _
      · intro t t' _ _ ht ht'
        rw [map_add]
        exact Submodule.add_mem _ ht ht'
      · intro r t _ ht
        rw [map_smul]
        exact Submodule.smul_mem _ r ht

/-- The convolution of two maps that vanish on the odd part vanishes on the odd part. -/
theorem mul_apply_of_mem_part_one {f h : WithConv (UniversalEnveloping s →ₗ[R] A)}
    (hf : ∀ u ∈ part s 1, f.ofConv u = 0) (hh : ∀ u ∈ part s 1, h.ofConv u = 0)
    {u : UniversalEnveloping s} (hu : u ∈ part s 1) : (f * h).ofConv u = 0 := by
  rw [mul_ofConv_apply]
  refine Submodule.span_induction (p := fun t _ =>
    LinearMap.mul' R A (TensorProduct.map f.ofConv h.ofConv t) = 0) ?_ ?_ ?_ ?_
    (comul_mem_span_tmul_of_mem_part s hu)
  · rintro _ ⟨j, l, a, b, hjl, ha, hb, rfl⟩
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
    by_cases hj : j = 1
    · rw [hf a (hj ▸ ha), zero_mul]
    · have key : ∀ j l : ZMod 2, j + l = 1 → j ≠ 1 → l = 1 := by decide
      rw [hh b (key j l hjl hj ▸ hb), mul_zero]
  · rw [map_zero, map_zero]
  · intro t t' _ _ ht ht'
    rw [map_add, map_add, ht, ht', add_zero]
  · intro r t _ ht
    rw [map_smul, map_smul, ht, smul_zero]

/-- The convolution powers of a map that vanishes on the odd part vanish on the odd part. -/
theorem pow_apply_of_mem_part_one {f : WithConv (UniversalEnveloping s →ₗ[R] A)}
    (hf : ∀ u ∈ part s 1, f.ofConv u = 0) (n : ℕ) {u : UniversalEnveloping s}
    (hu : u ∈ part s 1) : (f ^ n).ofConv u = 0 := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero]
    exact one_apply_of_mem_part_one s hu
  | succ n ih =>
    rw [pow_succ]
    exact mul_apply_of_mem_part_one s (fun v hv => ih hv) hf hu

/-- The convolution exponential of a map that vanishes on the odd part vanishes on the odd
part. -/
theorem cexp_apply_of_mem_part_one {k : Type*} [Field k] [CharZero k] {V : Type*}
    [AddCommGroup V] [Module k V] {t : LieSuperalgebraB k V} {ht : t.bracket = 0} {B : Type*}
    [Ring B] [Algebra k B] {f : WithConv (UniversalEnveloping t →ₗ[k] B)}
    (hf : ∀ u ∈ part t 1, f.ofConv u = 0) {u : UniversalEnveloping t} (hu : u ∈ part t 1) :
    (cexp t ht f).ofConv u = 0 := by
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero t ht u
  rw [ofConv_cexp, byDegree_eq_sum t ht _ u hN]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [LinearMap.smul_apply, convPow_eq_pow, WithConv.ofConv_toConv,
    pow_apply_of_mem_part_one t hf m (degreeComp_mem_part t ht hu n), smul_zero]

end Even

end UniversalEnveloping

end LieSuper
