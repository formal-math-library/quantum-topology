/-
The orientation of the sum of two Lagrangian subspaces through an exact sequence.
-/
import Canon.Lemmas.Kuperberg.SignOrdering.LagrangianSign
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.Lemmas.LinearAlgebra.SymplecticPairs
import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-!
# The orientation of the sum of two Lagrangian subspaces

For two Lagrangian subspaces `L` and `L'` of a real symplectic space `V` there is an exact sequence
`0 → L ∩ L' → L ⊕ L' → V → (L ∩ L')* → 0`, and the orientation of `V` by its symplectic bases
induces along it an orientation of `L ⊕ L'`. The sign of a pair of bases of `L` and `L'` tells
whether they are together a positive basis.

Bases are compared by their exterior products. A linear map from `V × V` to `V` near the sum takes
the product of the bases of `L` and `L'` to a determinant which has the sign of the pair.

## Main results

* `Kuperberg.hasLagrangianSign_iff_exists`: the sign of the bases is that of the exact sequence.
-/

open Module Matrix ExteriorAlgebra Supplements.SignOrdering

namespace Kuperberg

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {n m : ℕ}

section Products

/-- The exterior product of as many vectors as the dimension is a multiple of that of a basis. -/
private theorem ιMulti_eq_det_smul {N : ℕ} (q : Basis (Fin N) ℝ V) (v : Fin N → V) :
    ιMulti ℝ N v = q.det v • ιMulti ℝ N q := by
  refine AlternatingMap.congr_fun (q.ext_alternating (f := ιMulti ℝ N)
    (g := q.det.smulRight (ιMulti ℝ N q)) fun i hi => ?_) v
  let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
  change ιMulti ℝ N (q ∘ σ) = q.det (q ∘ σ) • ιMulti ℝ N q
  simp [AlternatingMap.map_perm, Basis.det_self]

/-- The product of the vectors `v (inl 0), v (inr 0), v (inl 1), v (inr 1), …`. -/
private theorem prod_pairs_eq_ιMulti (v : Fin n ⊕ Fin n → V) :
    (List.ofFn fun i => ι ℝ (v (.inl i)) * ι ℝ (v (.inr i))).prod =
      ιMulti ℝ (2 * n) (v ∘ (Equiv.ofBijective _ (bijective_sumElim_even_odd n)).symm) := by
  set e := Equiv.ofBijective _ (bijective_sumElim_even_odd n) with he
  have h0 (i : Fin n) : e.symm ⟨2 * i, by omega⟩ = .inl i := by
    rw [Equiv.symm_apply_eq]
    rfl
  have h1 (i : Fin n) : e.symm ⟨2 * i + 1, by omega⟩ = .inr i := by
    rw [Equiv.symm_apply_eq]
    rfl
  rw [ιMulti_apply, List.ofFn_mul', List.prod_flatten, List.map_ofFn]
  congr 2
  funext i
  simp [h0, h1]

/-- Exterior products can be exchanged up to sign, and the vectors of one of them matter only up to
combinations of those of the other. -/
theorem ιMulti_mul_ιMulti_of_sub_mem {r : ℕ} (w : Fin m → V) (s s' : Fin r → V)
    (h : ∀ j, s j - s' j ∈ Submodule.span ℝ (Set.range w)) :
    ιMulti ℝ m w * ιMulti ℝ r s = (-1 : ℝ) ^ (m * r) • (ιMulti ℝ r s' * ιMulti ℝ m w) := by
  have h1 {m : ℕ} (w : Fin m → V) (v : V) :
      ιMulti ℝ m w * ι ℝ v = (-1 : ℝ) ^ m • (ι ℝ v * ιMulti ℝ m w) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ιMulti_succ_apply, mul_assoc, ih, mul_smul_comm, ← mul_assoc, ← mul_assoc,
        eq_neg_of_add_eq_zero_left (ι_add_mul_swap (w 0) v), pow_succ]
      simp
  have h2 : ∀ v ∈ Submodule.span ℝ (Set.range w), ι ℝ v * ιMulti ℝ m w = 0 := by
    refine fun v hv => LinearMap.mem_ker (f := LinearMap.mulRight ℝ (ιMulti ℝ m w) ∘ₗ ι ℝ).1
      (Submodule.span_le.2 ?_ hv)
    rintro _ ⟨i, rfl⟩
    exact ι_mul_prod_list w i
  induction r with
  | zero => simp
  | succ r ih =>
    have h3 : ι ℝ (s 0) * ιMulti ℝ m w = ι ℝ (s' 0) * ιMulti ℝ m w := by
      rw [← sub_eq_zero, ← sub_mul, ← map_sub, h2 _ (h 0)]
    rw [ιMulti_succ_apply, ← mul_assoc, h1, h3, smul_mul_assoc, mul_assoc,
      ih (vecTail s) (vecTail s') fun j => h _, mul_smul_comm, smul_smul, ← pow_add, mul_add_one,
      add_comm m, ιMulti_succ_apply, mul_assoc]

/-- The coefficient of the top exterior power: the determinant in a basis. -/
private theorem exists_topCoefficient (e : Basis (Fin n ⊕ Fin n) ℝ V) :
    ∃ μ : ExteriorAlgebra ℝ V →ₗ[ℝ] ℝ,
      (∀ v : Fin n ⊕ Fin n → V,
        μ (List.ofFn fun i => ι ℝ (v (.inl i)) * ι ℝ (v (.inr i))).prod = e.det v) ∧
      ∀ {N : ℕ} (v : Fin N → V), N = 2 * n → ιMulti ℝ N v =
        μ (ιMulti ℝ N v) • (List.ofFn fun i => ι ℝ (e (.inl i)) * ι ℝ (e (.inr i))).prod := by
  let q := e.reindex (Equiv.ofBijective _ (bijective_sumElim_even_odd n))
  refine ⟨liftAlternating (Pi.single (2 * n) q.det), fun v => ?_, ?_⟩
  · rw [prod_pairs_eq_ιMulti, liftAlternating_apply_ιMulti, Pi.single_eq_same, Basis.det_reindex,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
  · rintro _ v rfl
    rw [prod_pairs_eq_ιMulti, liftAlternating_apply_ιMulti, Pi.single_eq_same]
    exact (ιMulti_eq_det_smul q v).trans (by rw [Basis.coe_reindex])

/-- Independent vectors are completed to a basis, and the exterior product of every other basis is a
multiple of that of the new one. -/
private theorem exists_prod_eq_smul (p : Basis (Fin n ⊕ Fin n) ℝ V) {a : Fin m → V}
    (ha : LinearIndependent ℝ a) : m ≤ 2 * n ∧ ∃ (u : Fin (2 * n - m) → V) (c : ℝ),
      (List.ofFn fun i => ι ℝ (p (.inl i)) * ι ℝ (p (.inr i))).prod =
        c • (ιMulti ℝ m a * ιMulti ℝ (2 * n - m) u) := by
  have := p.finiteDimensional_of_finite
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range a))
  have h1 := Submodule.finrank_add_eq_of_isCompl hT
  have h2 : finrank ℝ V = 2 * n := by simp [finrank_eq_card_basis p, two_mul]
  rw [finrank_span_eq_card ha, h2, Fintype.card_fin] at h1
  let t := finBasisOfFinrankEq ℝ T (show finrank ℝ T = 2 * n - m by omega)
  have h3 : LinearIndependent ℝ (Fin.append a fun j => (t j : V)) := by
    refine (linearIndependent_equiv finSumFinEquiv).1 ?_
    refine (Fin.append_comp_sumElim (xs := a) (ys := fun j => (t j : V))).symm ▸
      ha.sum_type (t.linearIndependent.map' T.subtype T.ker_subtype) ?_
    refine hT.disjoint.mono_right (Submodule.span_le.2 ?_)
    rintro _ ⟨j, rfl⟩
    exact (t j).2
  have h4 : Fintype.card (Fin (m + (2 * n - m))) = finrank ℝ V := by
    rw [Fintype.card_fin, h2]
    omega
  have h5 {N : ℕ} (hN : N = 2 * n) (b : Basis (Fin N) ℝ V) (v : Fin (2 * n) → V) :
      ∃ c : ℝ, ιMulti ℝ (2 * n) v = c • ιMulti ℝ N b := by
    subst hN
    exact ⟨_, ιMulti_eq_det_smul b v⟩
  obtain ⟨c, hc⟩ := h5 (by omega) (Basis.mk h3 (h3.span_eq_top_of_card_eq_finrank' h4).ge) _
  refine ⟨by omega, fun j => t j, c, ?_⟩
  rw [prod_pairs_eq_ιMulti, hc, ιMulti_mul_ιMulti, Basis.coe_mk]

end Products

variable {ω : LinearMap.BilinForm ℝ V} {e : Basis (Fin n ⊕ Fin n) ℝ V} {L L' : Submodule ℝ V}

/-- A form with a symplectic basis is alternating and nondegenerate. -/
theorem isAlt_and_nondegenerate (he : ω.IsSymplecticBasis e) : ω.IsAlt ∧ ω.Nondegenerate := by
  have h1 : LinearMap.BilinForm.toMatrix e ω = (J (Fin n) ℝ)ᵀ := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, he, J_transpose, J, fromBlocks_neg, neg_neg, neg_zero]
  refine ⟨fun v => self_eq_neg.1 ?_, ?_⟩
  · have h2 : ω.flip = -ω := by
      refine LinearMap.BilinForm.ext_basis e fun i j => ?_
      have h3 := congrFun (congrFun h1 i) j
      have h4 := congrFun (congrFun h1 j) i
      rw [J_transpose] at h3
      rw [LinearMap.BilinForm.toMatrix_apply] at h3 h4
      simp [h3, h4]
    exact LinearMap.congr_fun₂ h2 v v
  · refine LinearMap.BilinForm.nondegenerate_of_det_ne_zero ω e ?_
    rw [h1, det_transpose]
    exact (isUnit_det_J _ _).ne_zero

/-- The determinant of two families of vectors in a symplectic basis is that of their products if
the second family is totally isotropic. -/
theorem det_sumElim_eq_det (he : ω.IsSymplecticBasis e) {p q : Fin n → V}
    (hq : ∀ i j, ω (q i) (q j) = 0) (hd : (of fun i j => ω (p i) (q j)).det ≠ 0) :
    e.det (Sum.elim p q) = (of fun i j => ω (p i) (q j)).det := by
  have hω := (isAlt_and_nondegenerate he).1
  set N := of fun i j => ω (p i) (q j)
  let A := of fun i j => ω (p i) (p j)
  set P := e.toMatrix (Sum.elim p q)
  have h1 : Pᵀ * J (Fin n) ℝ * P = fromBlocks (-A) (-N) Nᵀ 0 := by
    have h2 := LinearMap.BilinForm.toMatrix_comp e e ω (e.constr ℕ (Sum.elim p q))
      (e.constr ℕ (Sum.elim p q))
    have h3 : LinearMap.BilinForm.toMatrix e ω = -J (Fin n) ℝ := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, he, J, fromBlocks_neg, neg_neg, neg_zero]
    rw [h3, ← Basis.toMatrix_eq_toMatrix_constr, Matrix.mul_neg, Matrix.neg_mul,
      ← neg_eq_iff_eq_neg] at h2
    rw [← h2]
    ext (i | i) (j | j) <;> simp [A, N, hq, LinearMap.BilinForm.toMatrix_apply, hω.neg_eq]
  have hN : N * N⁻¹ = 1 := N.mul_nonsing_inv (isUnit_iff_ne_zero.2 hd)
  have hA : Aᵀ = -A := by
    ext i j
    exact (hω.neg_eq _ _).symm
  -- a symplectic matrix
  have h2 : P * fromBlocks 1 0 (-(1 / 2 : ℝ) • (N⁻¹ * A)) N⁻¹ ∈ symplecticGroup (Fin n) ℝ := by
    set R : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      fromBlocks 1 0 (-(1 / 2 : ℝ) • (N⁻¹ * A)) N⁻¹
    have h3 : (P * R)ᵀ * J (Fin n) ℝ * (P * R) = Rᵀ * (Pᵀ * J (Fin n) ℝ * P) * R := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    have h4 : N * (N⁻¹ * A) = A := by rw [← Matrix.mul_assoc, hN, Matrix.one_mul]
    have h5 : (N⁻¹)ᵀ * Nᵀ = 1 := by rw [← Matrix.transpose_mul, hN, Matrix.transpose_one]
    have h6 : -A + (2⁻¹ : ℝ) • A + (2⁻¹ : ℝ) • A = 0 := by module
    rw [SymplecticGroup.mem_iff', h3, h1, Matrix.mul_assoc, fromBlocks_multiply,
      fromBlocks_transpose, fromBlocks_multiply, J]
    simp [h4, h5, hN, hA, Matrix.mul_assoc, h6]
  have h3 := SymplecticGroup.det_eq_one h2
  have h4 := congrArg Matrix.det hN
  rw [Matrix.det_mul, det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at h3
  rw [Matrix.det_mul, Matrix.det_one] at h4
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h4) (h3.trans h4.symm)

/-- The common vectors of two Lagrangian subspaces are read from the products of bases. -/
private theorem sum_smul_eq_sum_smul (hω : ω.IsAlt) (hL : ω.IsLagrangianB L)
    (hL' : ω.IsLagrangianB L') (x : Basis (Fin n) ℝ L) (y : Basis (Fin n) ℝ L') :
    (∀ r s : Fin n → ℝ, ∑ i, r i • (x i : V) = ∑ j, s j • (y j : V) →
      r ᵥ* of (fun i j => ω (x i) (y j)) = 0 ∧ of (fun i j => ω (x i) (y j)) *ᵥ s = 0) ∧
    ∀ r : Fin n → ℝ, r ᵥ* of (fun i j => ω (x i) (y j)) = 0 →
      ∃ s : Fin n → ℝ, ∑ i, r i • (x i : V) = ∑ j, s j • (y j : V) := by
  have hr (r : Fin n → ℝ) (j) :
      (r ᵥ* of fun i j => ω (x i) (y j)) j = ω (∑ i, r i • (x i : V)) (y j) := by
    simp [vecMul, dotProduct]
  have hs (s : Fin n → ℝ) (i) :
      ((of fun i j => ω (x i) (y j)) *ᵥ s) i = ω (x i) (∑ j, s j • (y j : V)) := by
    simp [mulVec, dotProduct, mul_comm]
  refine ⟨fun r s h => ⟨funext fun j => ?_, funext fun i => ?_⟩, fun r h => ?_⟩
  · rw [hr, h]
    exact hL'.1 _ (Submodule.sum_mem _ fun j _ => L'.smul_mem _ (y j).2) _ (y j).2
  · rw [hs, ← h]
    exact hL.1 _ (x i).2 _ (Submodule.sum_mem _ fun i _ => L.smul_mem _ (x i).2)
  · have h1 : ∑ i, r i • (x i : V) ∈ L' := by
      refine hL'.mem_of_forall_apply_eq_zero hω fun b hb => ?_
      have h2 := congrArg L'.subtype (y.sum_repr ⟨b, hb⟩)
      rw [map_sum] at h2
      rw [show b = _ from h2.symm, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_smul, map_smul, Submodule.subtype_apply, ← hr, h, Pi.zero_apply, smul_zero]
    exact ⟨y.repr ⟨_, h1⟩, (congrArg L'.subtype (y.sum_repr ⟨_, h1⟩)).symm.trans (map_sum ..)⟩

/-- The sign of two bases, from vectors `u` of `L ⊕ L'` which complete a basis of `L ∩ L'` and
vectors `w` over the dual basis of `(L ∩ L')*`. -/
private theorem mul_pos_of_hasLagrangianSign (he : ω.IsSymplecticBasis e)
    {μ : ExteriorAlgebra ℝ V →ₗ[ℝ] ℝ}
    (hμ : ∀ v : Fin n ⊕ Fin n → V,
      μ (List.ofFn fun i => ι ℝ (v (.inl i)) * ι ℝ (v (.inr i))).prod = e.det v)
    (hL : ω.IsLagrangianB L) (hL' : ω.IsLagrangianB L') (x : Basis (Fin n) ℝ L)
    (y : Basis (Fin n) ℝ L') (hm : m ≤ 2 * n) (k : Basis (Fin m) ℝ ↥(L ⊓ L'))
    {u : Fin (2 * n - m) → V × V} {w : Fin m → V}
    (hw : ∀ i j, ω (k i) (w j) = if i = j then 1 else 0) {c σ : ℝ}
    (hc : (List.ofFn fun i => ι ℝ ((x i : V), (0 : V)) * ι ℝ ((0 : V), (y i : V))).prod =
      c • (ιMulti ℝ m (fun i => ((k i : V), -(k i : V))) * ιMulti ℝ (2 * n - m) u))
    (h : HasLagrangianSign (fun i => (x i : V)) (fun i => (y i : V)) (of fun i j => ω (x i) (y j))
      σ) :
    0 < σ * (c * μ (ιMulti ℝ (2 * n - m) (fun j => (u j).1 + (u j).2) * ιMulti ℝ m w)) := by
  have hω := (isAlt_and_nondegenerate he).1
  set d := μ (ιMulti ℝ (2 * n - m) (fun j => (u j).1 + (u j).2) * ιMulti ℝ m w) with hd
  -- a linear map near the sum
  let T (t : ℝ) : V × V →ₗ[ℝ] V :=
    (LinearMap.id - t • ∑ a, (ω.flip (w a)).smulRight (w a)).coprod LinearMap.id
  have hT (t : ℝ) (p : V × V) : T t p = p.1 - t • ∑ a, ω p.1 (w a) • w a + p.2 := by simp [T]
  have key (t : ℝ) : e.det (Sum.elim (fun i => T t (x i, 0)) fun i => y i) = t ^ m * (c * d) := by
    have h1 : map (T t) (List.ofFn fun i =>
        ι ℝ ((x i : V), (0 : V)) * ι ℝ ((0 : V), (y i : V))).prod =
          (List.ofFn fun i => ι ℝ (T t (x i, 0)) * ι ℝ (y i : V)).prod := by
      simp [map_list_prod, List.map_ofFn, Function.comp_def, hT]
    have h2 : map (T t) (ιMulti ℝ m fun i => ((k i : V), -(k i : V))) =
        (-t) ^ m • ιMulti ℝ m w := by
      rw [map_apply_ιMulti, ← Fin.prod_const, ← AlternatingMap.map_smul_univ]
      congr 1
      funext i
      simp only [Function.comp_apply, hT, hw, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      module
    have h3 := ιMulti_mul_ιMulti_of_sub_mem w (T t ∘ u) (fun j => (u j).1 + (u j).2) fun j => by
      have h4 : T t (u j) - ((u j).1 + (u j).2) = -t • ∑ a, ω (u j).1 (w a) • w a := by
        rw [hT]
        module
      rw [Function.comp_apply, h4]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨a, rfl⟩))
    have h4 : (-1 : ℝ) ^ m * (-1) ^ (m * (2 * n - m)) = 1 := by
      rw [← pow_add]
      refine Even.neg_one_pow ?_
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
      rw [hr, Nat.add_sub_cancel_left]
      have h5 := hr ▸ even_two_mul n
      rw [Nat.even_add] at h5 ⊢
      rw [Nat.even_mul]
      tauto
    have h5 := hμ (Sum.elim (fun i => T t (x i, 0)) fun i => y i)
    simp only [Sum.elim_inl, Sum.elim_inr] at h5
    rw [← h5, ← h1, hc, map_smul, map_mul, h2, map_apply_ιMulti, smul_mul_assoc, h3]
    simp only [map_smul, smul_eq_mul, ← hd]
    rw [neg_pow]
    linear_combination (c * t ^ m * d) * h4
  -- the determinant for small `t`
  let ℓ : V →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm ∘ₗ LinearMap.pi fun a => ω.flip (w a)
  have h1 := h.eventually ℓ (fun r s hrs h0 => ?_) (sum_smul_eq_sum_smul hω hL hL' x y).1
  · obtain ⟨t, ht, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
    have h2 : (of fun i j => ω (T t (x i, 0)) (y j)) = (of fun i j => ω (x i) (y j)) +
        t • innerMatrix ℓ (fun i => (x i : V)) fun j => (y j : V) := by
      ext i j
      rw [of_apply, hT]
      simp [innerMatrix, ℓ, PiLp.inner_apply, ← hω.neg_eq (y j : V), mul_comm]
    rw [← h2] at ht
    rw [← det_sumElim_eq_det he (fun i j => hL'.1 _ (y i).2 _ (y j).2)
      (right_ne_zero_of_mul ht.ne'), key] at ht
    exact (mul_pos_iff_of_pos_left (pow_pos ht0 m)).1 (ht.trans_eq (mul_left_comm ..))
  · have h2 : ∑ i, r i • (x i : V) ∈ L ⊓ L' :=
      ⟨Submodule.sum_mem _ fun i _ => L.smul_mem _ (x i).2,
        hrs ▸ Submodule.sum_mem _ fun j _ => L'.smul_mem _ (y j).2⟩
    have h3 (a) : k.repr ⟨_, h2⟩ a = 0 := by
      have h4 := congrArg (fun v : ↥(L ⊓ L') => ω v (w a)) (k.sum_repr ⟨_, h2⟩)
      refine Eq.trans ?_ (h4.trans (congrFun (congrArg WithLp.ofLp h0) a))
      simp [-Basis.sum_repr, hw]
    have h4 : (⟨_, h2⟩ : ↥(L ⊓ L')) = 0 := k.ext_elem fun a => by simp [h3]
    exact funext (Fintype.linearIndependent_iff.1
      (x.linearIndependent.map' L.subtype L.ker_subtype) r (congrArg Subtype.val h4))

/-- **The sign of bases `x` and `y` of two Lagrangian subspaces is that of the exact sequence**
`0 → L ∩ L' → L ⊕ L' → V → (L ∩ L')* → 0` with the maps `v ↦ (v, -v)`, `(v, v') ↦ v + v'` and
`z ↦ (v ↦ ω v z)`. Let `k` be a basis of `L ∩ L'`. The sign is positive exactly when there are
vectors `u` of `L ⊕ L'` and `w` of `V` such that `w` lies over the dual basis of `k`, and the vectors
`(k, -k)` and `u` have the orientation of `(x 0, 0), (0, y 0), (x 1, 0), …` if the images of `u` and
`w` have that of the symplectic bases of `V`, and the opposite one otherwise. -/
theorem hasLagrangianSign_iff_exists (he : ω.IsSymplecticBasis e) (hL : ω.IsLagrangianB L)
    (hL' : ω.IsLagrangianB L') (x : Basis (Fin n) ℝ L) (y : Basis (Fin n) ℝ L')
    (k : Basis (Fin m) ℝ ↥(L ⊓ L')) :
    HasLagrangianSign (fun i => (x i : V)) (fun i => (y i : V)) (of fun i j => ω (x i) (y j)) 1 ↔
      ∃ (u : Fin (2 * n - m) → V × V) (w : Fin m → V) (c d : ℝ), 0 < c * d ∧
        (∀ j, u j ∈ L.prod L') ∧ (∀ i j, ω (k i) (w j) = if i = j then 1 else 0) ∧
        (List.ofFn fun i => ι ℝ ((x i : V), (0 : V)) * ι ℝ ((0 : V), (y i : V))).prod =
          c • (ιMulti ℝ m (fun i => ((k i : V), -(k i : V))) * ιMulti ℝ (2 * n - m) u) ∧
        (List.ofFn fun i => ι ℝ (e (.inl i)) * ι ℝ (e (.inr i))).prod =
          d • (ιMulti ℝ (2 * n - m) (fun j => (u j).1 + (u j).2) * ιMulti ℝ m w) := by
  obtain ⟨hω, hnd⟩ := isAlt_and_nondegenerate he
  have := e.finiteDimensional_of_finite
  obtain ⟨μ, hμ, hμ'⟩ := exists_topCoefficient e
  have ha : LinearIndependent ℝ fun i =>
      (Submodule.inclusion inf_le_left (k i), -Submodule.inclusion inf_le_right (k i)) :=
    .of_comp (LinearMap.fst ℝ L L') (k.linearIndependent.map'
      (Submodule.inclusion (inf_le_left : L ⊓ L' ≤ L)) (Submodule.ker_inclusion _ _ _))
  obtain ⟨hm, u, c, hc⟩ := exists_prod_eq_smul (x.prod y) ha
  constructor
  · intro h
    obtain ⟨w, hw⟩ : ∃ w : Fin m → V, ∀ i j, ω (k i) (w j) = if i = j then 1 else 0 := by
      choose θ hθ using fun j => (k.coord j).exists_extend
      refine ⟨fun j => -(ω.toDual hnd).symm (θ j), fun i j => ?_⟩
      rw [map_neg, hω.neg_eq, ← LinearMap.BilinForm.toDual_def hnd, LinearEquiv.apply_symm_apply]
      exact (LinearMap.congr_fun (hθ j) (k i)).trans (by simp [Finsupp.single_apply])
    let p := L.subtype.prodMap L'.subtype
    have hc' : (List.ofFn fun i => ι ℝ ((x i : V), (0 : V)) * ι ℝ ((0 : V), (y i : V))).prod =
        c • (ιMulti ℝ m (fun i => ((k i : V), -(k i : V))) * ιMulti ℝ (2 * n - m) (p ∘ u)) := by
      simpa [p, map_list_prod, List.map_ofFn, Function.comp_def, map_apply_ιMulti] using
        congrArg (map p) hc
    have h1 := mul_pos_of_hasLagrangianSign he hμ hL hL' x y hm k hw hc' h
    rw [one_mul] at h1
    have h2 := hμ' (Fin.append (fun j => (p (u j)).1 + (p (u j)).2) w) (by omega)
    rw [← ιMulti_mul_ιMulti] at h2
    set d := μ (ιMulti ℝ (2 * n - m) (fun j => (p (u j)).1 + (p (u j)).2) * ιMulti ℝ m w)
    have hd : d ≠ 0 := right_ne_zero_of_mul h1.ne'
    refine ⟨p ∘ u, w, c, d⁻¹, ?_, fun j => ⟨(u j).1.2, (u j).2.2⟩, hw, hc', ?_⟩
    · rw [show c * d⁻¹ = c * d * d⁻¹ ^ 2 by field_simp]
      positivity
    · exact (inv_smul_smul₀ hd _).symm.trans (congrArg _ h2.symm)
  · rintro ⟨u, w, c, d, hcd, -, hw, hc, hd⟩
    by_contra h
    obtain ⟨h1, h2⟩ := sum_smul_eq_sum_smul hω hL hL' x y
    have h3 := mul_pos_of_hasLagrangianSign he hμ hL hL' x y hm k hw hc
      ((hasLagrangianSign_neg_one_iff (x.linearIndependent.map' L.subtype L.ker_subtype) h1 h2).2 h)
    have h4 := congrArg μ hd
    rw [hμ, e.det_self, map_smul, smul_eq_mul] at h4
    have h5 : c * d * (-1 * (c * μ (ιMulti ℝ (2 * n - m) (fun j => (u j).1 + (u j).2) *
        ιMulti ℝ m w))) = -c ^ 2 := by linear_combination c ^ 2 * h4
    exact (mul_pos hcd h3).not_ge (h5.trans_le (neg_nonpos.2 (sq_nonneg c)))

end Kuperberg
