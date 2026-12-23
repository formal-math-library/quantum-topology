/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CliffordAlgebra.ComplexEven
import Canon.Lemmas.LinearAlgebra.CliffordAlgebra.ComplexModules

/-!
# Isometries and `Pin^c`

Every isometry of a Euclidean space is covered by an element of `Pin^c`, which is even if the
isometry keeps the orientation and odd if it reverses it.  So the complex volume element of a space
of even dimension is that of its orientation.

## Main results

* `InnerProductSpace.ComplexClifford.exists_ad_eq`: isometries lift to `Pin^c`.
* `InnerProductSpace.ComplexClifford.volumeElement_eq_iff`: the complex volume element depends only
  on the orientation.
-/

noncomputable section

open CliffordAlgebra Module
open scoped TensorProduct

namespace InnerProductSpace.ComplexClifford

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The grading involution of the complex Clifford algebra. -/
abbrev involution :
    ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V) →ₐ[ℂ] ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V) :=
  Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) involute

/-- The involution reverses vectors. -/
theorem involution_vec (v : V) : involution (vec v) = -vec v := by
  rw [vec_apply, Algebra.TensorProduct.map_tmul, involute_ι, TensorProduct.tmul_neg]
  rfl

/-- The square of a vector. -/
theorem vec_mul_vec_self (v : V) : vec v * vec v = -((‖v‖ ^ 2 : ℝ) • 1) := by
  rw [vec_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ι_sq_scalar,
    Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
    ← neg_smul]
  congr 1
  simp [negNormSq]

/-- The anticommutator of two vectors. -/
theorem vec_mul_vec_add (u v : V) :
    vec u * vec v + vec v * vec u = -((2 * inner ℝ u v : ℝ) • 1) := by
  have h := vec_mul_vec_self (u + v)
  rw [map_add, add_mul, mul_add, mul_add, vec_mul_vec_self, vec_mul_vec_self,
    norm_add_sq_real] at h
  linear_combination (norm := module) h

/-- Vectors lie in the complex Clifford algebra. -/
theorem vec_injective : Function.Injective (vec (V := V)) :=
  (injective_iff_map_eq_zero _).2 fun v hv => by
    have h := vec_mul_vec_self v
    rw [hv, zero_mul, eq_comm, neg_eq_zero, smul_eq_zero] at h
    simpa using h.resolve_right (complex_tensor_one_ne_zero _)

/-- Elements of `Pin^c(V)` carry vectors to vectors. -/
theorem involution_mul_vec (x : pinc V) (v : V) :
    involution (x.1 : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) * vec v = vec (ad V x v) * x.1 := by
  have h : involution (x.1 : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) * vec v * (x.1⁻¹).val =
      vec (ad V x v) := Classical.choose_spec
    (p := fun g : V ≃ₗᵢ[ℝ] V => ∀ w, involution (x.1 : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) *
      vec w * (x.1⁻¹).val = vec (g w)) _ v
  rw [← h, Units.inv_mul_cancel_right]

/-- The isometry under an element of `Pin^c(V)` is what carries vectors along. -/
theorem ad_eq {x : pinc V} {A : V ≃ₗᵢ[ℝ] V}
    (h : ∀ v, involution (x.1 : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) * vec v = vec (A v) * x.1) :
    ad V x = A :=
  LinearIsometryEquiv.ext fun v => vec_injective <|
    x.1.mul_left_inj.1 <| (involution_mul_vec x v).symm.trans (h v)

section Units

variable {A : Type*} [Ring A] {a b : A}

/-- A square root of `-1` is a unit. -/
theorem mul_neg_self_of_mul_self (h : a * a = -1) : a * -a = 1 ∧ -a * a = 1 :=
  ⟨by rw [mul_neg, h, neg_neg], by rw [neg_mul, h, neg_neg]⟩

/-- Conjugation by a square root of `-1` is a reflection. -/
theorem neg_mul_eq_of_mul_self [Algebra ℝ A] {c : ℝ} (h : a * a = -1)
    (h' : a * b + b * a = -(c • 1)) : -a * b = (b - c • a) * a := by
  rw [sub_mul, smul_mul_assoc, h, neg_mul, neg_eq_iff_eq_neg]
  linear_combination (norm := module) h'

/-- Products of elements that are carried along up to a factor. -/
theorem prod_mul_of_forall_mul_eq [Algebra ℝ A] {x : A} {r : ℝ} : ∀ {n : ℕ} {e f : Fin n → A},
    (∀ i, f i * x = r • (x * e i)) →
      (List.ofFn f).prod * x = r ^ n • (x * (List.ofFn e).prod)
  | 0, _, _, _ => by simp
  | n + 1, e, f, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, mul_assoc,
      prod_mul_of_forall_mul_eq fun i => h i.succ, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc,
      smul_smul, pow_succ, mul_assoc]

end Units

/-- A unit vector covers the reflection in its orthogonal complement. -/
theorem exists_ad_eq_reflection {u : V} (hu : ‖u‖ = 1) :
    ∃ x : pinc V, x.1.val = vec u ∧ ad V x = (ℝ ∙ u)ᗮ.reflection := by
  obtain ⟨h1, h2⟩ := mul_neg_self_of_mul_self (vec_mul_self hu)
  refine ⟨⟨⟨vec u, -vec u, h1, h2⟩, Subgroup.subset_closure (.inr ⟨u, hu, rfl⟩)⟩, rfl,
    ad_eq fun v => ?_⟩
  show involution (vec u) * vec v = _ * vec u
  have h3 : (ℝ ∙ u)ᗮ.reflection v = v - (2 * inner ℝ u v) • u := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hu]
    simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one]
    module
  rw [involution_vec, h3, map_sub, map_smul]
  exact neg_mul_eq_of_mul_self (vec_mul_self hu) (vec_mul_vec_add u v)

/-- **Every isometry lifts to `Pin^c`**, to an even element if it keeps the orientation and to an
odd element if it reverses it. -/
theorem exists_ad_eq [FiniteDimensional ℝ V] (A : V ≃ₗᵢ[ℝ] V) : ∃ x : pinc V, ad V x = A ∧
    involution (x.1 : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) =
      LinearMap.det (A.toLinearEquiv : V →ₗ[ℝ] V) • x.1.val := by
  have hA : A ∈ Subgroup.closure (Set.range fun v : V => (ℝ ∙ v)ᗮ.reflection) := by
    rw [LinearIsometryEquiv.reflections_generate]
    exact Subgroup.mem_top A
  induction hA using Subgroup.closure_induction with
  | mem A hA =>
    obtain ⟨v, rfl⟩ := hA
    by_cases hv : v = 0
    · have h : (ℝ ∙ v)ᗮ.reflection = 1 := by
        subst hv
        refine LinearIsometryEquiv.ext fun w => Submodule.reflection_mem_subspace_eq_self ?_
        simp
      refine ⟨1, (map_one _).trans h.symm, ?_⟩
      dsimp only
      rw [h]
      show involution 1 = LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) • 1
      rw [map_one, LinearMap.det_id, one_smul]
    · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      obtain ⟨x, hx, hx'⟩ := exists_ad_eq_reflection (u := ‖v‖⁻¹ • v) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      have h : ℝ ∙ (‖v‖⁻¹ • v) = ℝ ∙ v :=
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero hn)) v
      simp only [h] at hx'
      refine ⟨x, hx', ?_⟩
      have hd : LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv : V →ₗ[ℝ] V) = -1 := by
        refine (Submodule.det_reflection _).trans ?_
        rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one]
      rw [hd, hx, involution_vec, neg_one_smul]
  | one =>
    refine ⟨1, map_one _, ?_⟩
    show involution 1 = LinearMap.det (LinearMap.id : V →ₗ[ℝ] V) • 1
    rw [map_one, LinearMap.det_id, one_smul]
  | mul A B _ _ hA hB =>
    obtain ⟨x, hx, hx'⟩ := hA
    obtain ⟨y, hy, hy'⟩ := hB
    refine ⟨x * y, by rw [map_mul, hx, hy], ?_⟩
    show involution (x.1.val * y.1.val) = LinearMap.det ((A.toLinearEquiv : V →ₗ[ℝ] V) ∘ₗ
      (B.toLinearEquiv : V →ₗ[ℝ] V)) • (x.1.val * y.1.val)
    rw [map_mul, hx', hy', LinearMap.det_comp, smul_mul_smul_comm]
  | inv A _ hA =>
    obtain ⟨x, hx, hx'⟩ := hA
    refine ⟨x⁻¹, by rw [map_inv, hx], ?_⟩
    have h1 : LinearMap.det (A.toLinearEquiv : V →ₗ[ℝ] V) *
        LinearMap.det ((A⁻¹).toLinearEquiv : V →ₗ[ℝ] V) = 1 := by
      rw [← LinearMap.det_comp]
      refine (congrArg LinearMap.det (LinearMap.ext fun v => ?_)).trans LinearMap.det_id
      exact A.apply_symm_apply v
    refine (IsUnit.mul_right_inj (x.1.isUnit.map involution)).1 ?_
    rw [← map_mul, hx', smul_mul_smul_comm, h1, one_smul]
    exact (congrArg involution x.1.mul_inv).trans ((map_one _).trans x.1.mul_inv.symm)

/-- The determinant of an isometry is a sign. -/
theorem det_eq_one_or_eq_neg_one [FiniteDimensional ℝ V] (A : V ≃ₗᵢ[ℝ] V) :
    LinearMap.det (A.toLinearEquiv : V →ₗ[ℝ] V) = 1 ∨
      LinearMap.det (A.toLinearEquiv : V →ₗ[ℝ] V) = -1 := by
  let b := stdOrthonormalBasis ℝ V
  have h := b.toBasis.det_comp (A.toLinearEquiv : V →ₗ[ℝ] V) b.toBasis
  rw [b.toBasis.det_self, mul_one] at h
  have h' : ((A.toLinearEquiv : V →ₗ[ℝ] V) ∘ b.toBasis) = b.map A := funext fun i => by simp
  rw [← h, h']
  exact b.det_to_matrix_orthonormalBasis_real (b.map A)

/-- **The complex volume element depends only on the orientation**: two orthonormal bases of a space
of even dimension have the same one up to the sign of the change of basis. -/
theorem volumeElement_eq_det_smul {n : ℕ} (hn : Even n) (b b' : OrthonormalBasis (Fin n) ℝ V) :
    volumeElement b' = b.toBasis.det b' • volumeElement b := by
  have := b.toBasis.finiteDimensional_of_finite
  obtain ⟨x, hx, hx'⟩ := exists_ad_eq (b.equiv b' (.refl _))
  have hd : LinearMap.det ((b.equiv b' (.refl _)).toLinearEquiv : V →ₗ[ℝ] V) =
      b.toBasis.det b' := by
    have h := b.toBasis.det_comp ((b.equiv b' (.refl _)).toLinearEquiv : V →ₗ[ℝ] V) b.toBasis
    rw [b.toBasis.det_self, mul_one] at h
    rw [← h]
    congr 1
    funext i
    simp
  rw [hd] at hx'
  have hr : b.toBasis.det b' * b.toBasis.det b' = 1 := by
    rcases b.det_to_matrix_orthonormalBasis_real b' with h | h <;> rw [h] <;> norm_num
  set r := b.toBasis.det b'
  have h : ∀ i, vec (b' i) * x.1.val = r • (x.1.val * vec (b i)) := fun i => by
    have h1 := involution_mul_vec x (b i)
    rw [hx, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, hx', smul_mul_assoc] at h1
    exact h1.symm
  have h2 := volumeElement_mul_of_even b hn x.1.val
  have h3 := prod_mul_of_forall_mul_eq h
  obtain ⟨k, rfl⟩ := hn
  rw [pow_add, ← mul_pow, hr, one_pow, one_smul] at h3
  refine (IsUnit.mul_left_inj x.1.isUnit).1 ?_
  rw [smul_mul_assoc, h2, hx', smul_mul_assoc, smul_smul, hr, one_smul, volumeElement,
    smul_mul_assoc, h3, volumeElement, mul_smul_comm]

/-- Two orthonormal bases of a space of even dimension have the same complex volume element exactly
if they have the same orientation. -/
theorem volumeElement_eq_iff {n : ℕ} (hn : Even n) (b b' : OrthonormalBasis (Fin n) ℝ V) :
    volumeElement b' = volumeElement b ↔ b'.toBasis.orientation = b.toBasis.orientation := by
  rw [volumeElement_eq_det_smul hn b b']
  by_cases h : b.toBasis.orientation = b'.toBasis.orientation
  · rw [b.det_to_matrix_orthonormalBasis_of_same_orientation b' h, one_smul]
    exact iff_of_true rfl h.symm
  · rw [b.det_to_matrix_orthonormalBasis_of_opposite_orientation b' h]
    refine iff_of_false (fun h' => ?_) fun h' => h h'.symm
    have h1 : (2 : ℝ) • volumeElement b = 0 := by
      linear_combination (norm := module) -h'
    have h2 := volumeElement_mul_self b
    rw [(smul_eq_zero.1 h1).resolve_left two_ne_zero, zero_mul] at h2
    exact complex_tensor_one_ne_zero _ h2.symm

end InnerProductSpace.ComplexClifford
