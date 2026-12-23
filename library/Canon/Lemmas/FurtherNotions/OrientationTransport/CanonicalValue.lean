/-
The canonical value of an element of the determinant line of a self-adjoint operator.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.Fredholm
import Mathlib.GroupTheory.Perm.Fin

/-!
# Canonical values

For a self-adjoint Fredholm operator `T` and a stabiliser `V`, each generator
`e ⊗ v^*` of the line of the stabilised operator comes from an element of the determinant line of
`T` with a canonical value, which is not zero.  Up to a sign which depends only on the dimension of
`V` the value is the leading coefficient, in `δ`, of the determinant of the projections to `V` of
frames which extend `e` to the kernels of the stabilised operators `T + δ`.

## Main results

* `FurtherNotions.OrientationTransport.exists_isAdapted`: adapted bases exist.
* `FurtherNotions.OrientationTransport.exists_hasCanonicalValue`: canonical values exist.
* `FurtherNotions.OrientationTransport.tendsto_det`: the canonical value as a leading coefficient.
-/

open Module Set Filter Topology
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.OrientationTransport

section Signs

/-- Powers of the rotation of `N` points. -/
theorem finRotate_pow_apply : ∀ (N : ℕ) (k : ℕ) (i : Fin N),
    ((finRotate N ^ k) i : ℕ) = (i + k) % N
  | 0, _, i => i.elim0
  | N + 1, k, i => by
    induction k with
    | zero => simp [Nat.mod_eq_of_lt i.2]
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, Fin.val_add, ih]
      simp [← Nat.add_assoc]

/-- The sign of the exchange of two blocks of `m` and of `n` numbers. -/
theorem sign_flip (m n : ℕ) :
    Equiv.Perm.sign ((finAddFlip : Fin (m + n) ≃ Fin (n + m)).trans (finCongr (Nat.add_comm n m))) =
      (-1) ^ (m * n) := by
  have key : ((finAddFlip : Fin (m + n) ≃ Fin (n + m)).trans (finCongr (Nat.add_comm n m))) =
      finRotate (m + n) ^ n := by
    ext i
    rw [finRotate_pow_apply]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [Equiv.trans_apply, finAddFlip_apply_castAdd, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, Fin.val_castAdd]
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    · simp only [Equiv.trans_apply, finAddFlip_apply_natAdd, finCongr_apply, Fin.val_cast,
        Fin.val_natAdd, Fin.val_castAdd]
      rw [show m + (k : ℕ) + n = k + (m + n) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [key, map_pow, sign_finRotate, ← pow_mul]
  refine neg_one_pow_congr ?_
  rcases n with _ | n
  · simp
  · rw [show m + (n + 1) - 1 = m + n by omega, Nat.even_mul, Nat.even_mul, Nat.even_add,
      Nat.even_add_one]
    tauto

/-- The signs `(-1)^(k (k + 1) / 2)` of a sum. -/
theorem neg_one_pow_triangle_add (a b : ℕ) :
    (-1 : ℝ) ^ ((a + b) * (a + b + 1) / 2) =
      (-1) ^ (a * (a + 1) / 2) * (-1) ^ (b * (b + 1) / 2) * (-1) ^ (a * b) := by
  rw [← pow_add, ← pow_add]
  congr 1
  obtain ⟨x, hx⟩ := (Nat.even_mul_succ_self a)
  obtain ⟨y, hy⟩ := (Nat.even_mul_succ_self b)
  have h1 : (a + b) * (a + b + 1) = (x + y + a * b) + (x + y + a * b) := by
    have : (a + b) * (a + b + 1) = a * (a + 1) + b * (b + 1) + 2 * (a * b) := by ring
    rw [this]
    rw [hx, hy]
    ring
  rw [h1, hx, hy]
  omega

end Signs

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {V : Submodule ℝ 𝓗}

/-- The projection on the cokernel kills the range. -/
theorem projection_coker_apply (x : X) : (coker T).orthogonalProjectionOnto (T x) = 0 :=
  Submodule.orthogonalProjectionOnto_eq_zero_iff.2
    (Submodule.le_orthogonal_orthogonal _ ⟨x, rfl⟩)

/-- In adapted bases the last coordinates of a vector of the stabiliser are those of its image in
the cokernel. -/
theorem repr_natAdd_of_isAdapted {p q m : ℕ}
    {ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))} {f : Basis (Fin m) ℝ (coker T)}
    {b : Basis (Fin (p + q)) ℝ (stabilisedKer T V)} {v : Basis (Fin (q + m)) ℝ V}
    (h : IsAdapted T V ξ f b v) (y : V) (i : Fin m) :
    v.repr y (Fin.natAdd q i) = f.repr ((coker T).orthogonalProjectionOnto (y : 𝓗)) i := by
  have key : v.coord (Fin.natAdd q i) = f.coord i ∘ₗ
      ((coker T).orthogonalProjectionOnto : 𝓗 →ₗ[ℝ] coker T) ∘ₗ V.subtype := by
    refine v.ext fun l => ?_
    refine Fin.addCases (fun k => ?_) (fun k => ?_) l
    · have h1 : (coker T).orthogonalProjectionOnto (v (Fin.castAdd m k) : 𝓗) = 0 := by
        have h2 := mem_stabilisedKer.1 (b (Fin.natAdd p k)).2
        rw [h.2.1, ← neg_eq_of_add_eq_zero_right h2, map_neg, projection_coker_apply, neg_zero]
      simp only [Basis.coord_apply, Basis.repr_self, LinearMap.comp_apply, Submodule.subtype_apply,
        ContinuousLinearMap.coe_coe, h1, map_zero]
      exact Finsupp.single_eq_of_ne (by simp [Fin.ext_iff]; omega)
    · simp only [Basis.coord_apply, Basis.repr_self, LinearMap.comp_apply, Submodule.subtype_apply,
        ContinuousLinearMap.coe_coe, h.2.2, Finsupp.single_apply, Fin.natAdd_inj]
  exact congrArg (fun g : V →ₗ[ℝ] ℝ => g y) key

/-- The determinant of the second parts of a frame of the kernels of nearby shifted operators, for
adapted bases. -/
theorem tendsto_det_of_isAdapted {p q : ℕ}
    {ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))} {f f' : Basis (Fin p) ℝ (coker T)}
    {b : Basis (Fin (p + q)) ℝ (stabilisedKer T V)} {v : Basis (Fin (q + p)) ℝ V}
    (h : IsAdapted T V ξ f b v) (hf' : ∀ i, (f' i : 𝓗) = j (ξ i))
    {w : ℝ → Fin (p + q) → X × V}
    (hw : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ i, w δ i ∈ stabilisedKer (T + δ • j) V)
    (hlim : ∀ i, Tendsto (fun δ => w δ i) (𝓝[≠] 0) (𝓝 (b i))) :
    Tendsto (fun δ => (v.reindex (finCongr (Nat.add_comm q p))).det (fun i => (w δ i).2) / δ ^ p)
      (𝓝[≠] 0) (𝓝 ((-1) ^ (p * q + p) * f.det f')) := by
  have hfinV : FiniteDimensional ℝ V := Module.Finite.of_basis v
  have hfinC : FiniteDimensional ℝ (coker T) := Module.Finite.of_basis f
  set P := (coker T).orthogonalProjectionOnto with hP
  set ψ : Fin q ⊕ Fin p ≃ Fin (p + q) := (Equiv.sumComm _ _).trans finSumFinEquiv with hψ
  set φ : Fin q ⊕ Fin p ≃ Fin (p + q) := finSumFinEquiv.trans (finCongr (Nat.add_comm q p)) with hφ
  -- the matrix with the last rows divided by `δ`
  set A : ℝ → Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ := fun δ => Matrix.of fun r c =>
    Sum.elim (fun k => v.repr (w δ (ψ c)).2 (Fin.castAdd p k))
      (fun i => -f.repr (P (j (w δ (ψ c)).1)) i) r with hA
  have hdet : ∀ᶠ δ in 𝓝[≠] (0 : ℝ),
      (v.reindex (finCongr (Nat.add_comm q p))).det (fun i => (w δ i).2) / δ ^ p =
        (-1) ^ (p * q) * (A δ).det := by
    filter_upwards [hw, self_mem_nhdsWithin] with δ hδ hδ0
    have hδ0' : δ ^ p ≠ 0 := pow_ne_zero _ hδ0
    set M := (v.reindex (finCongr (Nat.add_comm q p))).toMatrix fun i => (w δ i).2 with hM
    have e1 : M.submatrix φ ψ = Matrix.of fun r c =>
        Sum.elim (fun _ : Fin q => (1 : ℝ)) (fun _ : Fin p => δ) r * A δ r c := by
      ext r c
      rcases r with k | i
      · simp [hM, hφ, hA, Basis.toMatrix_apply]
      · have h2 : P ((w δ (ψ c)).2 : 𝓗) = -(δ • P (j (w δ (ψ c)).1)) := by
          have h3 := mem_stabilisedKer.1 (hδ (ψ c))
          rw [_root_.add_apply, _root_.smul_apply] at h3
          rw [← neg_eq_of_add_eq_zero_right h3, map_neg, map_add, projection_coker_apply, zero_add,
            map_smul]
        simp [hM, hφ, hA, Basis.toMatrix_apply, repr_natAdd_of_isAdapted h, ← hP, h2]
    have e2 : (M.submatrix φ ψ).det = (-1) ^ (p * q) * M.det := by
      have h3 : M.submatrix φ ψ = (M.submatrix φ φ).submatrix id (ψ.trans φ.symm) := by
        ext r c
        simp
      have h4 : Equiv.Perm.sign (ψ.trans φ.symm) = (-1) ^ (q * p) := by
        rw [← sign_flip q p, ← Equiv.Perm.sign_symm_trans_trans (ψ.trans φ.symm) finSumFinEquiv]
        exact congrArg Equiv.Perm.sign (Equiv.ext fun i => by simp [hψ, hφ, finAddFlip])
      rw [h3, Matrix.det_permute', h4, Matrix.det_submatrix_equiv_self, mul_comm q p]
      simp
    rw [e1, Matrix.det_mul_column, Fintype.prod_sum_type] at e2
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin] at e2
    have h5 : M.det = (-1) ^ (p * q) * (δ ^ p * (A δ).det) := by
      rw [e2, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    rw [Basis.det_apply, ← hM, h5]
    field_simp
  have hcv : ∀ r, Continuous fun y : V => v.repr y r := fun r =>
    (v.coord r).continuous_of_finiteDimensional
  have hcf : ∀ i, Continuous fun y : coker T => f.repr y i := fun i =>
    (f.coord i).continuous_of_finiteDimensional
  let L : Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℝ := Matrix.fromBlocks 1 0
    (Matrix.of fun i k => -f.repr (P (j (b (Fin.natAdd p k) : X × V).1)) i) (-f.toMatrix f')
  have hAlim : Tendsto A (𝓝[≠] 0) (𝓝 L) := by
    refine tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun c => ?_
    have h1 : Tendsto (fun δ => (w δ (ψ c)).1) (𝓝[≠] 0) (𝓝 (b (ψ c) : X × V).1) :=
      (continuous_fst.tendsto _).comp (hlim (ψ c))
    have h2 : Tendsto (fun δ => (w δ (ψ c)).2) (𝓝[≠] 0) (𝓝 (b (ψ c) : X × V).2) :=
      (continuous_snd.tendsto _).comp (hlim (ψ c))
    rcases r with k | i
    · have e : L (Sum.inl k) c = v.repr (b (ψ c) : X × V).2 (Fin.castAdd p k) := by
        rcases c with l | l
        · simp [L, hψ, ← h.2.1, Matrix.one_apply, Finsupp.single_apply, eq_comm]
        · simp [L, hψ, h.1]
      rw [e]
      exact ((hcv (Fin.castAdd p k)).tendsto _).comp h2
    · have e : L (Sum.inr i) c = -f.repr (P (j (b (ψ c) : X × V).1)) i := by
        rcases c with l | l
        · simp [L, hψ]
        · have h4 : P (j (ξ l)) = f' l := by
            rw [← hf', hP, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
          simp [L, hψ, h.1, h4, Basis.toMatrix_apply]
      rw [e]
      exact (((hcf i).tendsto _).comp ((P.continuous.tendsto _).comp
        ((j.continuous.tendsto _).comp h1))).neg
  have h1 := ((Continuous.matrix_det continuous_id).tendsto _).comp hAlim
  rw [Function.comp_def] at h1
  simp only [id] at h1
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_neg, ← Basis.det_apply,
    Fintype.card_fin] at h1
  refine Tendsto.congr' (hdet.mono fun _ h => h.symm) ?_
  rw [pow_add, mul_assoc]
  exact h1.const_mul _

/-- Determinants of two families of vectors of which one is a linear combination of the other. -/
theorem det_sum_smul {ι A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A] [Module ℝ A]
    (v : Basis ι ℝ A) (C : Matrix ι ι ℝ) (y : ι → A) :
    v.det (fun l => ∑ i, C i l • y i) = v.det y * C.det := by
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_mul]
  congr 1
  ext r l
  simp [Basis.toMatrix_apply, Matrix.mul_apply, mul_comm]

/-- **The canonical value as a limit.**  Let `r` be the canonical value of the element of the line
of the self-adjoint operator `T` which goes to `e ⊗ v^*` in that of the stabilised operator, and let
the bases `w δ` of the kernels of the stabilised shifted operators `T + δ` tend to `e`.  Then the
determinant of the second parts of `w δ`, divided by `δ` to the dimension of the kernel of `T`,
tends to `r` up to a sign which depends only on the number of vectors. -/
theorem tendsto_det {n : ℕ} {e : Basis (Fin n) ℝ (stabilisedKer T V)} {v : Basis (Fin n) ℝ V}
    {s : OperatorLine T} {r : ℝ} (hs : IsStabilised T V s (gen e v))
    (hr : HasCanonicalValue j T s r) {w : ℝ → Fin n → X × V}
    (hw : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), ∀ i, w δ i ∈ stabilisedKer (T + δ • j) V)
    (hlim : ∀ i, Tendsto (fun δ => w δ i) (𝓝[≠] 0) (𝓝 (e i))) :
    Tendsto (fun δ => v.det (fun i => (w δ i).2) /
      δ ^ finrank ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))) (𝓝[≠] 0)
      (𝓝 ((-1) ^ (n * (n + 1) / 2) * r)) := by
  obtain ⟨p, q, m, ξ, f, b, v', c, had, hsc, hs'⟩ := hs
  obtain ⟨p', ξ', f', c', hf', hsc', rfl⟩ := hr
  obtain rfl : p = p' := (finrank_eq_of_basis ξ).symm.trans (finrank_eq_of_basis ξ')
  obtain rfl : m = p := (finrank_eq_of_basis f).symm.trans (finrank_eq_of_basis f')
  obtain rfl : n = m + q := (finrank_eq_of_basis e).symm.trans (finrank_eq_of_basis b)
  rw [finrank_eq_of_basis ξ]
  -- the basis of the cokernel given by `ξ`
  set M := ξ'.equiv f' (Equiv.refl _) with hM
  have hMj : ∀ x, (M x : 𝓗) = j x := by
    have h1 : (coker T).subtype ∘ₗ (M : _ →ₗ[ℝ] coker T) =
        (j : X →ₗ[ℝ] 𝓗) ∘ₗ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)).subtype :=
      ξ'.ext fun i => by simp [hM, hf']
    exact fun x => congrArg (fun g : LinearMap.ker (T : X →ₗ[ℝ] 𝓗) →ₗ[ℝ] 𝓗 => g x) h1
  have hMj' : ∀ i, (ξ.map M i : 𝓗) = j (ξ i) := fun i => hMj (ξ i)
  have hf'M : f' = ξ'.map M := Basis.eq_of_apply_eq fun i => by simp [hM]
  have hgen : gen ξ' f' = gen ξ (ξ.map M) := by
    rw [gen_eq_smul ξ ξ' (ξ.map M) f', hf'M, Basis.det_map]
    have h1 : M.symm ∘ (ξ.map M) = ξ := by ext; simp
    rw [h1, Basis.det_mul_det, Basis.det_self, one_smul]
  have hc : c = c' * (ξ.map M).det f := by
    rw [hsc, hgen, gen_eq_smul ξ ξ f (ξ.map M), Basis.det_self, one_mul, smul_smul] at hsc'
    exact (smul_gen_inj ξ f).1 hsc'
  set v'' := v'.reindex (finCongr (Nat.add_comm q m)) with hv''
  have hscal : c * (-1) ^ ((m + (q + m)) * (m + (q + m) + 1) / 2) = b.det e * v.det v'' := by
    have h1 : gen b v' = gen b v'' := by
      have h2 := gen_reindex rfl (Nat.add_comm q m) b v'
      rw [← h2]
      congr 1
      exact Basis.eq_of_apply_eq fun i => by simp
    rw [h1, gen_eq_smul b e v'' v] at hs'
    exact ((smul_gen_inj b v'').1 hs').symm
  -- the frames with the adapted limit
  set C : Matrix (Fin (m + q)) (Fin (m + q)) ℝ := e.toMatrix b with hC
  have hb : ∀ l, (b l : X × V) = ∑ i, C i l • (e i : X × V) := fun l => by
    have h1 := congrArg (stabilisedKer T V).subtype (e.sum_repr (b l))
    rw [map_sum] at h1
    exact h1.symm
  have key := tendsto_det_of_isAdapted had hMj' (w := fun δ l => ∑ i, C i l • w δ i)
    (hw.mono fun δ hδ l => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hδ i))
    (fun l => by
      rw [hb]
      exact tendsto_finsetSum _ fun i _ => (hlim i).const_smul _)
  have h1 : ∀ δ, v''.det (fun l => (∑ i, C i l • w δ i).2) =
      v''.det (fun i => (w δ i).2) * e.det b := fun δ => by
    rw [Basis.det_apply e b, ← hC, ← det_sum_smul]
    congr 1
    ext l
    simp [Prod.snd_sum]
  have h2 : ∀ δ, v.det (fun i => (w δ i).2) = v.det v'' * v''.det (fun i => (w δ i).2) := by
    intro δ
    conv_lhs => rw [AlternatingMap.eq_smul_basis_det v'' v.det]
    simp
  have h3 : b.det e * e.det b = 1 := by rw [Basis.det_mul_det, Basis.det_self]
  have h4 : (fun δ => v.det (fun i => (w δ i).2) / δ ^ m) = fun δ =>
      (c * (-1) ^ ((m + (q + m)) * (m + (q + m) + 1) / 2)) *
        (v''.det (fun l => (∑ i, C i l • w δ i).2) / δ ^ m) := by
    funext δ
    rw [hscal, h1, h2]
    linear_combination (-(v.det v'' * v''.det (fun i => (w δ i).2) / δ ^ m)) * h3
  rw [h4]
  convert key.const_mul _ using 2
  have h5 : (ξ.map M).det f * f.det (ξ.map M) = 1 := by rw [Basis.det_mul_det, Basis.det_self]
  rw [hc, neg_one_pow_triangle_add m (q + m), Nat.add_comm q m]
  have h6 : ((-1 : ℝ) ^ (m * (m + q))) * (-1) ^ (m * q + m) = 1 := by
    rw [← pow_add]
    refine Even.neg_one_pow ?_
    rw [show m * (m + q) + (m * q + m) = m * (m + 1) + 2 * (m * q) by ring]
    exact (Nat.even_mul_succ_self m).add (even_two_mul _)
  set σ : ℝ := c' * (-1) ^ (m * (m + 1) / 2) * (-1) ^ ((m + q) * (m + q + 1) / 2)
  linear_combination -(σ * (-1) ^ (m * (m + q)) * (-1) ^ (m * q + m)) * h5 - σ * h6

omit [CompleteSpace 𝓗] in
/-- A basis of the kernel and one of the image of a linear map onto a space fit together to a basis
of its domain. -/
theorem exists_basis_append {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] {f : A →ₗ[ℝ] B} (hf : Function.Surjective f) {p q : ℕ}
    (x : Basis (Fin p) ℝ (LinearMap.ker f))
    (y : Basis (Fin q) ℝ B) : ∃ b : Basis (Fin (p + q)) ℝ A,
      (∀ i, b (Fin.castAdd q i) = x i) ∧ ∀ l, f (b (Fin.natAdd p l)) = y l := by
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hg' : ∀ z, f (g z) = z := fun z => congrArg (fun h : B →ₗ[ℝ] B => h z) hg
  obtain ⟨E, hE⟩ : ∃ E : (LinearMap.ker f × B) ≃ₗ[ℝ] A, ∀ a, E a = a.1 + g a.2 :=
    ⟨LinearEquiv.ofBijective ((LinearMap.ker f).subtype.coprod g) ⟨by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      rw [LinearMap.coprod_apply, Submodule.subtype_apply] at ha
      have h1 := congrArg f ha
      rw [map_add, LinearMap.mem_ker.1 a.1.2, hg', zero_add, map_zero] at h1
      rw [h1, map_zero, add_zero] at ha
      exact Prod.ext (Subtype.ext ha) h1, fun a => ⟨(⟨a - g (f a), by simp [hg']⟩, f a), by simp⟩⟩,
      fun _ => rfl⟩
  refine ⟨((x.prod y).map E).reindex finSumFinEquiv, fun i => ?_, fun l => ?_⟩
  · simp [hE]
  · simp [hE, hg']

/-- A stabiliser is projected onto the cokernel. -/
theorem surjective_projection_coker (hV : Function.Surjective (stabilised T V)) :
    Function.Surjective (((coker T).orthogonalProjectionOnto : 𝓗 →ₗ[ℝ] coker T) ∘ₗ V.subtype) :=
  fun y => by
    obtain ⟨⟨x, w⟩, hxw⟩ := hV y
    refine ⟨w, ?_⟩
    have h1 : T x + w = y := by simpa [stabilised] using hxw
    have h2 := congrArg (coker T).orthogonalProjectionOnto h1
    rwa [map_add, projection_coker_apply, zero_add,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h2

/-- Bases of the kernel and of the cokernel of an operator with closed range extend to adapted bases
for a stabiliser. -/
theorem exists_isAdapted_of_bases [FiniteDimensional ℝ V]
    (hT : IsClosed (LinearMap.range (T : X →ₗ[ℝ] 𝓗) : Set 𝓗))
    (hV : Function.Surjective (stabilised T V)) {p m : ℕ}
    (ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))) (f : Basis (Fin m) ℝ (coker T)) :
    ∃ (q : ℕ) (b : Basis (Fin (p + q)) ℝ (stabilisedKer T V)) (v : Basis (Fin (q + m)) ℝ V),
      IsAdapted T V ξ f b v := by
  set R : V →ₗ[ℝ] coker T := ((coker T).orthogonalProjectionOnto : 𝓗 →ₗ[ℝ] coker T) ∘ₗ V.subtype
  have hRapp : ∀ w : V, R w = (coker T).orthogonalProjectionOnto (w : 𝓗) := fun _ => rfl
  have hRs : Function.Surjective R := surjective_projection_coker hV
  -- the second part of an element of the kernel of the stabilised operator
  have hπ0 : ∀ a : stabilisedKer T V, (a : X × V).2 ∈ LinearMap.ker R := fun a => by
    have h2 := mem_stabilisedKer.1 a.2
    rw [LinearMap.mem_ker, hRapp, ← neg_eq_of_add_eq_zero_right h2, map_neg, projection_coker_apply,
      neg_zero]
  set π : stabilisedKer T V →ₗ[ℝ] LinearMap.ker R :=
    (LinearMap.snd ℝ X V ∘ₗ (stabilisedKer T V).subtype).codRestrict _ hπ0
  have hπapp : ∀ a, (π a : V) = (a : X × V).2 := fun _ => rfl
  have hπs : Function.Surjective π := by
    rintro ⟨w, hw⟩
    rw [LinearMap.mem_ker, hRapp, Submodule.orthogonalProjectionOnto_eq_zero_iff,
      Submodule.orthogonal_orthogonal_eq_closure, hT.submodule_topologicalClosure_eq] at hw
    obtain ⟨a, ha⟩ := hw
    have ha' : T a = w := ha
    exact ⟨⟨(-a, w), mem_stabilisedKer.2 (by rw [map_neg, ha', neg_add_cancel])⟩, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : LinearMap.ker (T : X →ₗ[ℝ] 𝓗) ≃ₗ[ℝ] LinearMap.ker π,
      ∀ x, ((N x : stabilisedKer T V) : X × V) = ((x : X), 0) := by
    refine ⟨LinearEquiv.ofBijective ((((LinearMap.inl ℝ X V).domRestrict _).codRestrict
      (stabilisedKer T V) fun x => mem_stabilisedKer.2 ?_).codRestrict (LinearMap.ker π)
        fun x => Subtype.ext rfl) ⟨fun x y hxy => Subtype.ext ?_, fun a => ?_⟩, fun x => rfl⟩
    · have hx : T x = 0 := x.2
      simp [hx]
    · exact congrArg (fun a : LinearMap.ker π => ((a : stabilisedKer T V) : X × V).1) hxy
    · have ha : ((a : stabilisedKer T V) : X × V).2 = 0 := congrArg Subtype.val a.2
      have h2 := mem_stabilisedKer.1 (a : stabilisedKer T V).2
      rw [ha, ZeroMemClass.coe_zero, add_zero] at h2
      exact ⟨⟨_, h2⟩, Subtype.ext (Subtype.ext (Prod.ext rfl ha.symm))⟩
  set g := finBasis ℝ (LinearMap.ker R)
  obtain ⟨v, hv1, hv2⟩ := exists_basis_append hRs g f
  obtain ⟨b, hb1, hb2⟩ := exists_basis_append hπs (ξ.map N) g
  exact ⟨_, b, v, fun i => by rw [hb1, Basis.map_apply, hN], fun k => by rw [hv1, ← hb2, hπapp],
    fun i => by rw [← hRapp, hv2]⟩

/-- A self-adjoint Fredholm operator and a stabiliser have adapted bases for which the basis of the
cokernel is that of the kernel. -/
theorem exists_isAdapted [FiniteDimensional ℝ V] (h : IsSelfAdjointFredholm j T)
    (hV : Function.Surjective (stabilised T V)) :
    ∃ (p q : ℕ) (ξ : Basis (Fin p) ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗)))
      (f : Basis (Fin p) ℝ (coker T)) (b : Basis (Fin (p + q)) ℝ (stabilisedKer T V))
      (v : Basis (Fin (q + p)) ℝ V),
      IsAdapted T V ξ f b v ∧ ∀ i, (f i : 𝓗) = j (ξ i) := by
  obtain ⟨M, hM⟩ := h.exists_equiv_coker
  have := h.finiteDimensional_ker
  set ξ := finBasis ℝ (LinearMap.ker (T : X →ₗ[ℝ] 𝓗))
  obtain ⟨q, b, v, hb⟩ := exists_isAdapted_of_bases h.isClosed_range hV ξ (ξ.map M)
  exact ⟨_, q, ξ, ξ.map M, b, v, hb, fun i => hM (ξ i)⟩

/-- Each generator of the line of the stabilised operator comes from an element of the line of the
self-adjoint operator, whose canonical value is not zero. -/
theorem exists_hasCanonicalValue (h : IsSelfAdjointFredholm j T)
    (hV : Function.Surjective (stabilised T V)) {n : ℕ} (e : Basis (Fin n) ℝ (stabilisedKer T V))
    (v : Basis (Fin n) ℝ V) :
    ∃ s r, r ≠ 0 ∧ IsStabilised T V s (gen e v) ∧ HasCanonicalValue j T s r := by
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  obtain ⟨p, q, ξ, f, b, v', had, hf⟩ := exists_isAdapted h hV
  obtain rfl : n = p + q := (finrank_eq_of_basis e).symm.trans (finrank_eq_of_basis b)
  set v'' := v'.reindex (finCongr (Nat.add_comm q p))
  have h1 : gen b v' = gen b v'' := by
    rw [← gen_reindex rfl (Nat.add_comm q p) b v']
    congr 1
    exact Basis.eq_of_apply_eq fun i => by simp
  have hne : b.det e * v.det v'' ≠ 0 :=
    mul_ne_zero (b.isUnit_det e).ne_zero (v.isUnit_det v'').ne_zero
  have hsq : ∀ k : ℕ, ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := fun k => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  set N := (p + (q + p)) * (p + (q + p) + 1) / 2
  refine ⟨(b.det e * v.det v'' * (-1) ^ N) • gen ξ f,
    b.det e * v.det v'' * (-1) ^ N * (-1) ^ (p * (p + 1) / 2), ?_,
    ⟨p, q, p, ξ, f, b, v', _, had, rfl, ?_⟩, p, ξ, f, _, hf, rfl, rfl⟩
  · exact mul_ne_zero (mul_ne_zero hne (by simp)) (by simp)
  · rw [mul_assoc, hsq, mul_one, h1, ← gen_eq_smul]

end FurtherNotions.OrientationTransport
