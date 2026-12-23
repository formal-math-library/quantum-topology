/-
Irreducible modules over the complex Clifford algebra of a Euclidean space.
-/
import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Canon.Lemmas.Checks.KTheory.SpinorRank
import Canon.Lemmas.FurtherNotions.MathlibLinks.SpinorClifford
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedBlocks
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv

/-!
# Spinors

An irreducible module over the complex Clifford algebra of a Euclidean space of dimension `n` has
dimension `2 ^ ⌊n / 2⌋`, for even `n` there is only one up to isomorphism, and the complex volume
element splits it in two irreducible representations of `Spin^c` of equal dimension.

## Main results

* `InnerProductSpace.ComplexClifford.volumeElement_mul_self`: the complex volume element
  `i ^ ⌊(n + 1) / 2⌋ e₁ ⋯ eₙ` squares to one.
* `InnerProductSpace.ComplexClifford.finrank_eq`: the dimension of an irreducible module.
* `InnerProductSpace.ComplexClifford.exists_linearEquiv_of_even`: uniqueness in even dimension.
* `InnerProductSpace.ComplexClifford.isCompl_eigenspace`, `finrank_eigenspace`,
  `eq_bot_or_eq_eigenspace`: the half-spin representations.
-/

open CliffordAlgebra Module
open scoped TensorProduct

noncomputable section

namespace InnerProductSpace.ComplexClifford

section Products

variable {A : Type*} [Ring A]

/-- An element that anticommutes with `n` elements passes their product with the sign `(-1) ^ n`. -/
theorem prod_mul_of_anticomm {x : A} : ∀ {n : ℕ} {e : Fin n → A}, (∀ i, e i * x = -(x * e i)) →
    (List.ofFn e).prod * x = (-1) ^ n * (x * (List.ofFn e).prod)
  | 0, _, _ => by simp
  | n + 1, e, h => by
    have ih := prod_mul_of_anticomm (e := fun i : Fin n => e i.succ) fun i => h i.succ
    have hc : e 0 * (-1) ^ n = (-1) ^ n * e 0 := ((Commute.neg_one_right _).pow_right n).eq
    rw [List.ofFn_succ, List.prod_cons, mul_assoc, ih, ← mul_assoc, hc, mul_assoc,
      ← mul_assoc (e 0), h 0, pow_succ]
    noncomm_ring

/-- One of `n` anticommuting elements passes their product with the sign `(-1) ^ (n + 1)`. -/
theorem prod_mul_self_of_anticomm : ∀ {n : ℕ} {e : Fin n → A},
    (∀ i j, i ≠ j → e i * e j = -(e j * e i)) → ∀ j,
      (List.ofFn e).prod * e j = (-1) ^ (n + 1) * (e j * (List.ofFn e).prod)
  | 0, _, _ => fun j => j.elim0
  | n + 1, e, h => by
    have hs : ∀ i j : Fin n, i ≠ j → i.succ ≠ j.succ := fun i j hij hij' =>
      hij (Fin.succ_injective _ hij')
    rw [List.ofFn_succ, List.prod_cons]
    refine Fin.cases ?_ fun j => ?_
    · have hc : e 0 * (-1) ^ n = (-1) ^ n * e 0 := ((Commute.neg_one_right _).pow_right n).eq
      rw [mul_assoc, prod_mul_of_anticomm fun i => h i.succ 0 (Fin.succ_ne_zero i), ← mul_assoc, hc,
        mul_assoc, pow_succ, pow_succ]
      noncomm_ring
    · have hc : e 0 * (-1) ^ (n + 1) = (-1) ^ (n + 1) * e 0 :=
        ((Commute.neg_one_right _).pow_right (n + 1)).eq
      rw [mul_assoc, prod_mul_self_of_anticomm (fun i j hij => h _ _ (hs i j hij)) j, ← mul_assoc,
        hc, mul_assoc, ← mul_assoc (e 0), h 0 j.succ (Fin.succ_ne_zero j).symm, pow_succ _ (n + 1)]
      noncomm_ring

/-- The square of the product of `n` anticommuting square roots of `-1`. -/
theorem prod_mul_prod_of_anticomm : ∀ {n : ℕ} {e : Fin n → A}, (∀ i, e i * e i = -1) →
    (∀ i j, i ≠ j → e i * e j = -(e j * e i)) →
      (List.ofFn e).prod * (List.ofFn e).prod = (-1) ^ (n * (n + 1) / 2)
  | 0, _, _, _ => by simp
  | n + 1, e, h1, h => by
    have hs : ∀ i j : Fin n, i ≠ j → i.succ ≠ j.succ := fun i j hij hij' =>
      hij (Fin.succ_injective _ hij')
    have ih := prod_mul_prod_of_anticomm (e := fun i : Fin n => e i.succ) (fun i => h1 i.succ)
      fun i j hij => h _ _ (hs i j hij)
    have hc : e 0 * (-1) ^ n = (-1) ^ n * e 0 := ((Commute.neg_one_right _).pow_right n).eq
    have hn : (n + 1) * (n + 1 + 1) / 2 = n + 1 + n * (n + 1) / 2 := by
      rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ two_pos, add_comm]
    rw [List.ofFn_succ, List.prod_cons, hn, pow_add, ← ih]
    set P := (List.ofFn fun i : Fin n => e i.succ).prod with hP
    calc e 0 * P * (e 0 * P) = e 0 * (P * e 0) * P := by noncomm_ring
      _ = e 0 * (-1) ^ n * e 0 * P * P := by
        rw [hP, prod_mul_of_anticomm fun i => h i.succ 0 (Fin.succ_ne_zero i)]
        noncomm_ring
      _ = (-1) ^ n * (e 0 * e 0) * P * P := by
        rw [hc]
        noncomm_ring
      _ = (-1) ^ (n + 1) * (P * P) := by
        rw [h1 0, pow_succ]
        noncomm_ring

/-- An odd number of anticommuting elements has a product that commutes with each of them. -/
theorem prod_mul_self_of_odd {n : ℕ} {e : Fin n → A} (hn : Odd n)
    (h : ∀ i j, i ≠ j → e i * e j = -(e j * e i)) (j : Fin n) :
    (List.ofFn e).prod * e j = e j * (List.ofFn e).prod := by
  rw [prod_mul_self_of_anticomm h, hn.add_one.neg_one_pow, one_mul]

/-- An even number of anticommuting elements has a product that anticommutes with each of them. -/
theorem prod_mul_self_of_even {n : ℕ} {e : Fin n → A} (hn : Even n)
    (h : ∀ i j, i ≠ j → e i * e j = -(e j * e i)) (j : Fin n) :
    (List.ofFn e).prod * e j = -(e j * (List.ofFn e).prod) := by
  rw [prod_mul_self_of_anticomm h, hn.add_one.neg_one_pow, neg_one_mul]

/-- The square of the product of `n` anticommuting square roots of `-1` is the sign of
`⌊(n + 1) / 2⌋`. -/
theorem prod_mul_prod_eq_or {n : ℕ} {e : Fin n → A} (h1 : ∀ i, e i * e i = -1)
    (h : ∀ i j, i ≠ j → e i * e j = -(e j * e i)) :
    Even ((n + 1) / 2) ∧ (List.ofFn e).prod * (List.ofFn e).prod = 1 ∨
      Odd ((n + 1) / 2) ∧ (List.ofFn e).prod * (List.ofFn e).prod = -1 := by
  rw [prod_mul_prod_of_anticomm h1 h]
  have hp : Even (n * (n + 1) / 2) ↔ Even ((n + 1) / 2) := by
    obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
    · rw [show (2 * j + 1) / 2 = j by omega,
        show 2 * j * (2 * j + 1) = 2 * (j * (2 * j + 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos, Nat.even_mul]
      simp
    · rw [show (2 * j + 1 + 1) / 2 = j + 1 by omega,
        show (2 * j + 1) * (2 * j + 1 + 1) = 2 * ((2 * j + 1) * (j + 1)) by ring,
        Nat.mul_div_cancel_left _ two_pos, Nat.even_mul]
      simp [Nat.even_add_one]
  rcases Nat.even_or_odd ((n + 1) / 2) with he | ho
  · exact Or.inl ⟨he, (hp.2 he).neg_one_pow⟩
  · refine Or.inr ⟨ho, (Nat.not_even_iff_odd.1 fun h' => ?_).neg_one_pow⟩
    exact Nat.not_even_iff_odd.2 ho (hp.1 h')

end Products

section Vectors

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The vectors in the complex Clifford algebra. -/
def vec : V →ₗ[ℝ] ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V) :=
  Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ ι (negNormSq V)

/-- A vector `v` is `1 ⊗ v`. -/
theorem vec_apply (v : V) : vec v = (1 : ℂ) ⊗ₜ[ℝ] ι (negNormSq V) v :=
  rfl

/-- A unit vector squares to `-1`. -/
theorem vec_mul_self {v : V} (hv : ‖v‖ = 1) : vec v * vec v = -1 := by
  rw [vec_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ι_sq_scalar]
  have h : negNormSq V v = -1 := by
    simp only [negNormSq, neg_apply, LinearMap.BilinMap.toQuadraticMap_apply,
      innerₗ_apply_apply, real_inner_self_eq_norm_sq, hv, one_pow]
  rw [h, map_neg, map_one, TensorProduct.tmul_neg]
  rfl

/-- Orthogonal vectors anticommute. -/
theorem vec_mul_vec {u v : V} (h : inner ℝ u v = 0) : vec u * vec v = -(vec v * vec u) := by
  rw [vec_apply, vec_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, ι_mul_ι_comm_of_isOrtho, TensorProduct.tmul_neg]
  have h' : inner ℝ v u = 0 := by rw [real_inner_comm, h]
  simp only [QuadraticMap.IsOrtho, negNormSq, neg_apply,
    LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply, inner_add_left, inner_add_right,
    h, h']
  ring

/-- An orthonormal family squares to `-1`. -/
theorem vec_mul_self_of_orthonormal {J : Type*} {c : J → V} (hc : Orthonormal ℝ c) (j : J) :
    vec (c j) * vec (c j) = -1 :=
  vec_mul_self (hc.1 j)

/-- The members of an orthonormal family anticommute. -/
theorem vec_mul_vec_of_orthonormal {J : Type*} {c : J → V} (hc : Orthonormal ℝ c) (i j : J)
    (hij : i ≠ j) : vec (c i) * vec (c j) = -(vec (c j) * vec (c i)) :=
  vec_mul_vec (hc.2 hij)

/-- A property of the complex Clifford algebra that holds for vectors and passes to sums, products
and complex multiples holds everywhere. -/
theorem induction_vec {p : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V) → Prop} (hone : p 1)
    (hvec : ∀ v, p (vec v))
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ x y, p x → p y → p (x * y))
    (hsmul : ∀ (z : ℂ) x, p x → p (z • x)) (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) : p x := by
  have h : ∀ y : CliffordAlgebra (negNormSq V), p ((1 : ℂ) ⊗ₜ[ℝ] y) := fun y => by
    induction y using CliffordAlgebra.induction with
    | algebraMap r =>
      have h1 := hsmul (r : ℂ) 1 hone
      convert h1 using 1
      rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.smul_def, mul_one]
      rfl
    | ι v => exact hvec v
    | mul x y hx hy =>
      have := hmul _ _ hx hy
      rwa [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at this
    | add x y hx hy =>
      rw [TensorProduct.tmul_add]
      exact hadd _ _ hx hy
  induction x using TensorProduct.induction_on with
  | zero => simpa using hsmul 0 1 hone
  | tmul z y =>
    have := hsmul z _ (h y)
    rwa [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at this
  | add x y hx hy => exact hadd _ _ hx hy

end Vectors

section Volume

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  (b : OrthonormalBasis (Fin n) ℝ V)

/-- The complex volume element `i ^ ⌊(n + 1) / 2⌋ e₁ ⋯ eₙ` of an orthonormal basis. -/
def volumeElement : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V) :=
  Complex.I ^ ((n + 1) / 2) • (List.ofFn fun i => vec (b i)).prod

/-- **The complex volume element squares to one.** -/
theorem volumeElement_mul_self : volumeElement b * volumeElement b = 1 := by
  rw [volumeElement, smul_mul_smul_comm, ← mul_pow, Complex.I_mul_I]
  rcases prod_mul_prod_eq_or (fun i => vec_mul_self_of_orthonormal b.orthonormal i)
    (vec_mul_vec_of_orthonormal b.orthonormal) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1.neg_one_pow, h2, one_smul]
  · rw [h1.neg_one_pow, h2, neg_smul, one_smul, neg_neg]

/-- In odd dimension the complex volume element commutes with vectors. -/
theorem volumeElement_mul_vec_of_odd (hn : Odd n) (v : V) :
    volumeElement b * vec v = vec v * volumeElement b := by
  rw [← b.toBasis.sum_repr v, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc, b.coe_toBasis, volumeElement, smul_mul_assoc,
    prod_mul_self_of_odd hn (vec_mul_vec_of_orthonormal b.orthonormal), mul_smul_comm]

/-- In even dimension the complex volume element anticommutes with vectors. -/
theorem volumeElement_mul_vec_of_even (hn : Even n) (v : V) :
    volumeElement b * vec v = -(vec v * volumeElement b) := by
  rw [← b.toBasis.sum_repr v, map_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, mul_smul_comm, smul_mul_assoc, b.coe_toBasis, volumeElement, smul_mul_assoc,
    prod_mul_self_of_even hn (vec_mul_vec_of_orthonormal b.orthonormal), mul_smul_comm, smul_neg,
    smul_neg]

/-- In odd dimension the complex volume element is central. -/
theorem volumeElement_comm (hn : Odd n) (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) :
    volumeElement b * x = x * volumeElement b := by
  induction x using induction_vec with
  | hone => rw [mul_one, one_mul]
  | hvec v => exact volumeElement_mul_vec_of_odd b hn v
  | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]
  | hmul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | hsmul z x hx => rw [mul_smul_comm, smul_mul_assoc, hx]

/-- In even dimension the complex volume element passes an element with the grading involution. -/
theorem volumeElement_mul_of_even (hn : Even n) (x : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) :
    volumeElement b * x =
      Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) involute x * volumeElement b := by
  induction x using induction_vec with
  | hone => rw [mul_one, map_one, one_mul]
  | hvec v =>
    rw [volumeElement_mul_vec_of_even b hn, vec_apply, Algebra.TensorProduct.map_tmul,
      involute_ι, AlgHom.id_apply, TensorProduct.tmul_neg, neg_mul]
  | hadd x y hx hy => rw [mul_add, map_add, add_mul, hx, hy]
  | hmul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, map_mul, mul_assoc]
  | hsmul z x hx => rw [mul_smul_comm, map_smul, smul_mul_assoc, hx]

end Volume

section Modules

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type*} [AddCommGroup W]
  [Module ℂ W] {f : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V) →ₐ[ℂ] End ℂ W}

/-- A subspace that vectors map into itself is a submodule. -/
theorem apply_mem_of_vec {U : Submodule ℂ W} (h : ∀ v, ∀ w ∈ U, f (vec v) w ∈ U)
    (a : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) :
    ∀ w ∈ U, f a w ∈ U := by
  induction a using induction_vec with
  | hone => exact fun w hw => by rwa [map_one]
  | hvec v => exact h v
  | hadd x y hx hy =>
    intro w hw
    rw [map_add]
    exact U.add_mem (hx w hw) (hy w hw)
  | hmul x y hx hy =>
    intro w hw
    rw [map_mul]
    exact hx _ (hy w hw)
  | hsmul z x hx =>
    intro w hw
    rw [map_smul]
    exact U.smul_mem z (hx w hw)

/-- A subspace that the vectors of a basis map into itself is a submodule. -/
theorem apply_mem_of_basis {J : Type*} [Fintype J] (b : OrthonormalBasis J ℝ V)
    {U : Submodule ℂ W} (h : ∀ j, ∀ w ∈ U, f (vec (b j)) w ∈ U)
    (a : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) :
    ∀ w ∈ U, f a w ∈ U := by
  refine apply_mem_of_vec (fun v w hw => ?_) a
  rw [← b.toBasis.sum_repr v, map_sum, map_sum, LinearMap.sum_apply]
  refine U.sum_mem fun j _ => ?_
  rw [map_smul, b.coe_toBasis, ← smul_one_smul ℂ, map_smul]
  exact U.smul_mem _ (h j w hw)

/-- A module in which `2 m` orthonormal vectors leave no subspace invariant has dimension
`2 ^ m`. -/
theorem finrank_eq_of_pairs [Nontrivial W] {m : ℕ} {c : Fin 2 × Fin m → V} (hc : Orthonormal ℝ c)
    (hi : ∀ U : Submodule ℂ W, (∀ j, ∀ w ∈ U, f (vec (c j)) w ∈ U) → U = ⊥ ∨ U = ⊤) :
    finrank ℂ W = 2 ^ m := by
  have hsq : ∀ j w, f (vec (c j)) (f (vec (c j)) w) = -w := fun j w => by
    rw [← End.mul_apply, ← map_mul, vec_mul_self_of_orthonormal hc, map_neg, map_one]
    rfl
  have hanti : ∀ i j, i ≠ j → ∀ w,
      f (vec (c i)) (f (vec (c j)) w) = -f (vec (c j)) (f (vec (c i)) w) := fun i j hij w => by
    rw [← End.mul_apply, ← map_mul, vec_mul_vec_of_orthonormal hc i j hij, map_neg, map_mul]
    rfl
  let g : Fin 2 × Fin m → End ℂ W := fun j => Complex.I • f (vec (c j))
  have hg : ∀ j w, g j w = Complex.I • f (vec (c j)) w := fun _ _ => rfl
  have h1 : ∀ j w, g j (g j w) = w := fun j w => by
    rw [hg, hg, map_smul, smul_smul, Complex.I_mul_I, hsq, neg_smul, one_smul, neg_neg]
  have h2 : ∀ i j, i ≠ j → ∀ w, g i (g j w) = -g j (g i w) := fun i j hij w => by
    rw [hg, hg, hg, hg, map_smul, map_smul, hanti i j hij, smul_neg, smul_neg]
  refine Checks.SpinorRank.finrank_eq_two_pow (a := fun i => g (0, i)) (b := fun i => g (1, i))
    { left_sq := fun i => h1 _
      right_sq := fun i => h1 _
      left_right := fun i j => h2 _ _ (by simp)
      left_left := fun i j hij => h2 _ _ (by simpa using hij)
      right_right := fun i j hij => h2 _ _ (by simpa using hij) }
    fun U hU => hi U fun j w hw => ?_
  have h3 : g j w ∈ U := by
    obtain ⟨i, k⟩ := j
    fin_cases i
    · exact hU (.inl k) w hw
    · exact hU (.inr k) w hw
  have h4 := U.smul_mem (-Complex.I) h3
  rwa [hg, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h4

/-- In an irreducible module a central element with square one is a sign. -/
theorem eq_one_or_eq_neg_one {z : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)} (h1 : z * z = 1)
    (hz : ∀ a, z * a = a * z)
    (hi : ∀ U : Submodule ℂ W, (∀ a w, w ∈ U → f a w ∈ U) → U = ⊥ ∨ U = ⊤) :
    (∀ w, f z w = w) ∨ ∀ w, f z w = -w := by
  have h2 : ∀ w, f z (f z w) = w := fun w => by
    rw [← End.mul_apply, ← map_mul, h1, map_one, End.one_apply]
  rcases hi (LinearMap.eqLocus (f z) LinearMap.id) fun a w hw => by
      rw [LinearMap.mem_eqLocus, LinearMap.id_apply] at hw ⊢
      rw [← End.mul_apply, ← map_mul, hz, map_mul, End.mul_apply, hw] with h | h
  · refine Or.inr fun w => ?_
    have h3 : w + f z w ∈ LinearMap.eqLocus (f z) LinearMap.id := by
      rw [LinearMap.mem_eqLocus, LinearMap.id_apply, map_add, h2, add_comm]
    rw [h, Submodule.mem_bot] at h3
    exact (neg_eq_of_add_eq_zero_right h3).symm
  · exact Or.inl fun w => LinearMap.mem_eqLocus.1 (h ▸ Submodule.mem_top (x := w))

variable [FiniteDimensional ℝ V]

/-- **The dimension of the spinors**: an irreducible module over the complex Clifford algebra of a
Euclidean space of dimension `n` has dimension `2 ^ ⌊n / 2⌋`. -/
theorem finrank_eq [Nontrivial W]
    (hi : ∀ U : Submodule ℂ W, (∀ a w, w ∈ U → f a w ∈ U) → U = ⊥ ∨ U = ⊤) :
    finrank ℂ W = 2 ^ (finrank ℝ V / 2) := by
  obtain ⟨m, hm | hm⟩ := (finrank ℝ V).even_or_odd'
  · let b := (stdOrthonormalBasis ℝ V).reindex ((finCongr hm).trans finProdFinEquiv.symm)
    rw [finrank_eq_of_pairs b.orthonormal fun U hU => hi U fun a w hw =>
      apply_mem_of_basis b hU a w hw, hm, Nat.mul_div_cancel_left _ two_pos]
  · let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hm)
    have hc : Orthonormal ℝ fun j : Fin 2 × Fin m => b (finProdFinEquiv j).castSucc :=
      b.orthonormal.comp _ ((Fin.castSucc_injective _).comp finProdFinEquiv.injective)
    rw [finrank_eq_of_pairs (f := f) hc fun U hU => hi U fun a w hw => ?_, hm]
    · congr 1
      omega
    · have hU' : ∀ i : Fin (2 * m), ∀ w ∈ U, f (vec (b i.castSucc)) w ∈ U := fun i w hw => by
        have := hU (finProdFinEquiv.symm i) w hw
        rwa [finProdFinEquiv.apply_symm_apply] at this
      refine apply_mem_of_basis b (fun i => ?_) a w hw
      refine Fin.lastCases ?_ hU' i
      intro w hw
      set P := (List.ofFn fun i : Fin (2 * m) => vec (b i.castSucc)).prod with hP
      have hPU : ∀ w ∈ U, f P w ∈ U :=
        List.prod_induction (fun x => ∀ w ∈ U, f x w ∈ U)
          (fun x y hx hy w hw => by
            rw [map_mul]
            exact hx _ (hy w hw))
          (fun w hw => by rwa [map_one]) fun x hx => by
            obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
            exact hU' i
      have hz : volumeElement b * vec (b (Fin.last _)) =
          -(Complex.I ^ ((2 * m + 1 + 1) / 2) • P) := by
        rw [volumeElement, List.ofFn_succ', List.prod_concat, ← hP, smul_mul_assoc, mul_assoc,
          vec_mul_self_of_orthonormal b.orthonormal, ← smul_neg]
        exact congrArg _ (mul_neg_one P)
      have h3 : f (volumeElement b) (f (vec (b (Fin.last _))) w) ∈ U := by
        rw [← End.mul_apply, ← map_mul, hz, map_neg, map_smul]
        exact U.neg_mem (U.smul_mem _ (hPU w hw))
      rcases eq_one_or_eq_neg_one (volumeElement_mul_self b)
        (volumeElement_comm b (odd_two_mul_add_one m)) hi with h | h
      · rwa [h] at h3
      · rw [h] at h3
        exact (U.neg_mem_iff).1 h3

/-- In even dimension an irreducible module identifies the complex Clifford algebra with the
endomorphisms of the module. -/
theorem bijective_of_even [Nontrivial W] (hn : Even (finrank ℝ V))
    (hi : ∀ U : Submodule ℂ W, (∀ a w, w ∈ U → f a w ∈ U) → U = ⊥ ∨ U = ⊤) :
    Function.Bijective f := by
  have hW := finrank_eq hi
  have : FiniteDimensional ℂ W := .of_finrank_pos (by rw [hW]; positivity)
  have hs : Function.Surjective f := by
    rw [← AlgHom.range_eq_top, eq_top_iff,
      ← Module.End.adjoin_eq_top_of_irreducible (S := Set.range f) fun U hU =>
        hi U fun a w hw => hU _ ⟨a, rfl⟩ w hw]
    exact Algebra.adjoin_le fun _ h => h
  have hd : finrank ℂ (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) = finrank ℂ (End ℂ W) := by
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [finrank_baseChange, FurtherNotions.SpinorClifford.finrank_cliffordAlgebra, finrank_linearMap,
      hW, ← pow_add, ← two_mul, Nat.two_mul_div_two_of_even hn]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) hd).2 hs, hs⟩

/-- **Uniqueness of the spinors in even dimension**: any two irreducible modules over the complex
Clifford algebra of a Euclidean space of even dimension are isomorphic. -/
theorem exists_linearEquiv_of_even {W' : Type*} [AddCommGroup W'] [Module ℂ W'] [Nontrivial W]
    [Nontrivial W'] {f' : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V) →ₐ[ℂ] End ℂ W'}
    (hn : Even (finrank ℝ V))
    (hi : ∀ U : Submodule ℂ W, (∀ a w, w ∈ U → f a w ∈ U) → U = ⊥ ∨ U = ⊤)
    (hi' : ∀ U : Submodule ℂ W', (∀ a w, w ∈ U → f' a w ∈ U) → U = ⊥ ∨ U = ⊤) :
    ∃ φ : W ≃ₗ[ℂ] W', ∀ a w, φ (f a w) = f' a (φ w) := by
  let e := AlgEquiv.ofBijective f (bijective_of_even hn hi)
  let e' := AlgEquiv.ofBijective f' (bijective_of_even hn hi')
  obtain ⟨φ, hφ⟩ := (e.symm.trans e').eq_linearEquivConjAlgEquiv
  refine ⟨φ, fun a w => ?_⟩
  have h := LinearMap.congr_fun (congrArg (fun g => g (f a)) hφ) (φ w)
  have h1 : (e.symm.trans e') (f a) = f' a :=
    congrArg e' (e.symm_apply_apply a)
  rw [h1] at h
  rw [h]
  simp [LinearEquiv.conjAlgEquiv_apply]

end Modules

section HalfSpinors

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type*} [AddCommGroup W]
  [Module ℂ W] {f : ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V) →ₐ[ℂ] End ℂ W}

/-- The product of two unit vectors lies in `Spin^c(V)`. -/
theorem exists_spinc_eq_vec_mul_vec {u v : V} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ g : spinc V, g.1.val = vec u * vec v := by
  have hunit : ∀ w : V, ‖w‖ = 1 →
      ∃ x : (ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V))ˣ, x.val = vec w := fun w hw =>
    ⟨⟨vec w, -vec w, (mul_neg _ _).trans ((congrArg _ (vec_mul_self hw)).trans (neg_neg 1)),
      (neg_mul _ _).trans ((congrArg _ (vec_mul_self hw)).trans (neg_neg 1))⟩, rfl⟩
  obtain ⟨x, hx⟩ := hunit u hu
  obtain ⟨y, hy⟩ := hunit v hv
  refine ⟨⟨x * y, mul_mem (Subgroup.subset_closure (Or.inr ⟨u, hu, hx⟩))
    (Subgroup.subset_closure (Or.inr ⟨v, hv, hy⟩)), Units.ext ?_⟩, ?_⟩
  · have h : ∀ w : V, Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) involute (vec w) = -vec w :=
      fun w => by
        rw [vec_apply, Algebra.TensorProduct.map_tmul, involute_ι, AlgHom.id_apply,
          TensorProduct.tmul_neg]
    rw [Units.coe_map, MonoidHom.id_apply, Units.val_mul, hx, hy]
    refine (map_mul _ _ _).trans ?_
    exact (congrArg₂ (· * ·) (h u) (h v)).trans
      (neg_mul_neg (α := ℂ ⊗[ℝ] CliffordAlgebra (negNormSq V)) (vec u) (vec v))
  · exact congrArg₂ (· * ·) hx hy

variable {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)

/-- The complex volume element splits a module in two complementary eigenspaces. -/
theorem isCompl_eigenspace :
    IsCompl (End.eigenspace (f (volumeElement b)) 1)
      (End.eigenspace (f (volumeElement b)) (-1)) := by
  have h2 : ∀ w, f (volumeElement b) (f (volumeElement b) w) = w := fun w => by
    rw [← End.mul_apply, ← map_mul, volumeElement_mul_self, map_one, End.one_apply]
  refine ⟨Submodule.disjoint_def.2 fun w h1 h3 => ?_, Submodule.codisjoint_iff_exists_add_eq.2
    fun w => ⟨(2 : ℂ)⁻¹ • (w + f (volumeElement b) w), (2 : ℂ)⁻¹ • (w - f (volumeElement b) w),
      ?_, ?_, ?_⟩⟩
  · rw [End.mem_eigenspace_iff] at h1 h3
    rw [h1, one_smul, neg_smul, one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h3
    exact (smul_eq_zero_iff_right two_ne_zero).1 h3
  · rw [End.mem_eigenspace_iff, map_smul, map_add, h2, one_smul, add_comm]
  · rw [End.mem_eigenspace_iff, map_smul, map_sub, h2, neg_smul, one_smul, ← smul_neg, neg_sub]
  · rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero]

/-- In even dimension a vector exchanges the two eigenspaces. -/
theorem vec_mem_eigenspace (hn : Even n) (v : V) {μ : ℂ} {w : W}
    (hw : w ∈ End.eigenspace (f (volumeElement b)) μ) :
    f (vec v) w ∈ End.eigenspace (f (volumeElement b)) (-μ) := by
  rw [End.mem_eigenspace_iff] at hw ⊢
  rw [← End.mul_apply, ← map_mul, volumeElement_mul_vec_of_even b hn, map_neg, map_mul]
  show -(f (vec v) (f (volumeElement b) w)) = _
  rw [hw, map_smul, neg_smul]

/-- In even dimension `Spin^c(V)` maps the two eigenspaces into themselves. -/
theorem spinc_mem_eigenspace (hn : Even n) (g : spinc V) {μ : ℂ} {w : W}
    (hw : w ∈ End.eigenspace (f (volumeElement b)) μ) :
    f g.1.val w ∈ End.eigenspace (f (volumeElement b)) μ := by
  have hg : Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) involute g.1.val =
      g.1.val := congrArg Units.val g.2.2
  rw [End.mem_eigenspace_iff] at hw ⊢
  rw [← End.mul_apply, ← map_mul, volumeElement_mul_of_even b hn, hg, map_mul, End.mul_apply, hw,
    map_smul]

/-- **The half-spin representations are irreducible**: in even positive dimension `Spin^c(V)`
leaves no subspace of an eigenspace of the complex volume element invariant, besides the trivial
ones. -/
theorem eq_bot_or_eq_eigenspace (hn : Even n) (h0 : 0 < n)
    (hi : ∀ U : Submodule ℂ W, (∀ a w, w ∈ U → f a w ∈ U) → U = ⊥ ∨ U = ⊤) {μ : ℂ}
    (hμ : μ = 1 ∨ μ = -1) {U : Submodule ℂ W} (hU : U ≤ End.eigenspace (f (volumeElement b)) μ)
    (hg : ∀ g : spinc V, ∀ w ∈ U, f g.1.val w ∈ U) :
    U = ⊥ ∨ U = End.eigenspace (f (volumeElement b)) μ := by
  have hb := b.orthonormal.1
  let e := b ⟨0, h0⟩
  have hpair : ∀ i j, ∀ w ∈ U, f (vec (b i)) (f (vec (b j)) w) ∈ U := fun i j w hw => by
    obtain ⟨g, h⟩ := exists_spinc_eq_vec_mul_vec (hb i) (hb j)
    rw [← End.mul_apply, ← map_mul, ← h]
    exact hg g w hw
  have hsq : ∀ w, f (vec e) (f (vec e) w) = -w := fun w => by
    rw [← End.mul_apply, ← map_mul, vec_mul_self (hb _), map_neg, map_one]
    rfl
  have hX : ∀ a w, w ∈ U ⊔ U.map (f (vec e)) → f a w ∈ U ⊔ U.map (f (vec e)) := fun a =>
    apply_mem_of_basis b (fun j w hw => by
      obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
      rw [map_add, add_comm]
      refine Submodule.add_mem_sup (hpair _ _ v hv) ⟨-f (vec e) (f (vec (b j)) u),
        U.neg_mem (hpair _ _ u hu), ?_⟩
      rw [map_neg, hsq, neg_neg]) a
  refine (hi _ hX).imp (fun h => ?_) fun h => le_antisymm hU fun w hw => ?_
  · exact (Submodule.eq_bot_iff U).2 fun u hu =>
      (Submodule.mem_bot ℂ).1 (h ▸ le_sup_left (a := U) hu)
  · obtain ⟨u, hu, _, ⟨v, hv, rfl⟩, hw'⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top (x := w))
    have h1 : f (vec e) v ∈ End.eigenspace (f (volumeElement b)) μ := by
      rw [← add_sub_cancel_left u (f (vec e) v), hw']
      exact Submodule.sub_mem _ hw (hU hu)
    have h2 := vec_mem_eigenspace b hn e (hU hv)
    have h3 : f (vec e) v = 0 := by
      rcases hμ with rfl | rfl
      · exact Submodule.disjoint_def.1 (isCompl_eigenspace b).disjoint _ h1 h2
      · rw [neg_neg] at h2
        exact Submodule.disjoint_def.1 (isCompl_eigenspace b).disjoint _ h2 h1
    rw [h3, add_zero] at hw'
    exact hw' ▸ hu

/-- **The half-spin representations have half the dimension of the spinors.** -/
theorem finrank_eigenspace [FiniteDimensional ℝ V] [Nontrivial W] (hn : Even n) (h0 : 0 < n)
    (hi : ∀ U : Submodule ℂ W, (∀ a w, w ∈ U → f a w ∈ U) → U = ⊥ ∨ U = ⊤) {μ : ℂ}
    (hμ : μ = 1 ∨ μ = -1) :
    finrank ℂ (End.eigenspace (f (volumeElement b)) μ) = 2 ^ (n / 2 - 1) := by
  have hW := finrank_eq hi
  have : FiniteDimensional ℂ W := .of_finrank_pos (by rw [hW]; positivity)
  have hb := b.orthonormal.1
  let e := b ⟨0, h0⟩
  have hle : ∀ ν : ℂ, finrank ℂ (End.eigenspace (f (volumeElement b)) ν) ≤
      finrank ℂ (End.eigenspace (f (volumeElement b)) (-ν)) := fun ν => by
    refine LinearMap.finrank_le_finrank_of_injective
      (f := (f (vec e)).restrict fun w hw => vec_mem_eigenspace b hn e hw) fun x y hxy => ?_
    have h := congrArg (f (vec e)) (congrArg Subtype.val hxy)
    have hsq : ∀ w, f (vec e) (f (vec e) w) = -w := fun w => by
      rw [← End.mul_apply, ← map_mul, vec_mul_self (hb _), map_neg, map_one]
      rfl
    refine Subtype.ext (neg_injective ?_)
    rw [← hsq, ← hsq]
    exact h
  have heq : finrank ℂ (End.eigenspace (f (volumeElement b)) 1) =
      finrank ℂ (End.eigenspace (f (volumeElement b)) (-1)) :=
    le_antisymm (hle 1) ((hle (-1)).trans_eq (by rw [neg_neg]))
  have hsum := Submodule.finrank_add_eq_of_isCompl (isCompl_eigenspace (f := f) b)
  have hV : finrank ℝ V = n := by rw [finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have hpow : 2 ^ (n / 2) = 2 * 2 ^ (n / 2 - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel]
    obtain ⟨k, rfl⟩ := hn
    omega
  rw [hW, hV, hpow] at hsum
  rcases hμ with rfl | rfl <;> omega

end HalfSpinors

end InnerProductSpace.ComplexClifford
