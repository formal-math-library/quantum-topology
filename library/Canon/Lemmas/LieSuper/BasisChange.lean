import Canon.Lemmas.LieSuper.StateSum
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# The tensor of a diagram under a change of basis

The coefficients of the tensor of a Jacobi diagram in two bases of homogeneous vectors of a Lie
superalgebra are related by the matrix of the change of basis, one factor for each leg
(`LieSuperalgebraB.sum_tensorCoeff_mul_prod_repr`): the Casimir coefficients and the structure
constants change by this matrix at each of their indices, and the matrix respects the degrees, so
that the Koszul signs of the labellings agree. This holds for any bilinear form, also a
degenerate one, whose Casimir coefficients are zero in every basis.
-/

namespace Jacobi

namespace Diagram

variable {R : Type*} [CommRing R] {ι ι' : Type*} [Fintype ι] [Fintype ι'] {H : Type*} [Fintype H]

/-- A product over matched points is the product, over the edges taken from their first ends, of
the two factors at the ends of the edge. -/
theorem prod_eq_prod_first {r : H → ℕ} (hr : Function.Injective r) (π : Equiv.Perm H)
    (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (u : H → R) :
    ∏ h : H, u h = ∏ x : H, if r x < r (π x) then u x * u (π x) else 1 := by
  have h1 : ∀ h : H, u h = (if r h < r (π h) then u h else 1) *
      (if r h < r (π h) then 1 else u h) := by
    intro h
    split_ifs <;> simp
  have h2 : (∏ h : H, if r h < r (π h) then 1 else u h) =
      ∏ h : H, if r h < r (π h) then u (π h) else 1 := by
    rw [← Equiv.prod_comp π]
    refine Finset.prod_congr rfl fun h _ => ?_
    rw [hπ]
    have hne : r (π h) ≠ r h := fun e => hπ' h (hr e)
    by_cases hh : r h < r (π h)
    · rw [if_pos hh, if_neg (by omega)]
    · rw [if_neg hh, if_pos (by omega)]
  rw [Finset.prod_congr rfl fun h _ => h1 h, Finset.prod_mul_distrib, h2,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h _ => ?_
  split_ifs <;> simp

/-- The sum, over the labellings of matched points, of a product over the edges of factors that
depend on the labels of the two ends of the edge, is the product over the edges of the sums over
the two labels. -/
theorem sum_prod_edges [DecidableEq H] {r : H → ℕ} (hr : Function.Injective r) (π : Equiv.Perm H)
    (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (G : H → ι' → ι' → R) :
    ∑ l' : H → ι', ∏ x : H, (if r x < r (π x) then G x (l' x) (l' (π x)) else 1) =
      ∏ x : H, if r x < r (π x) then ∑ i', ∑ j', G x i' j' else 1 := by
  classical
  have hsub : ∀ f : H → R, (∏ x : H, if r x < r (π x) then f x else 1) =
      ∏ x : {x : H // r x < r (π x)}, f x := by
    intro f
    rw [← Finset.prod_filter]
    exact Finset.prod_subtype _ (by simp) f
  rw [hsub]
  simp_rw [hsub]
  have hpair : ∀ x : {x : H // r x < r (π x)},
      (∑ i', ∑ j', G x i' j') = ∑ q : ι' × ι', G x q.1 q.2 := by
    intro x
    rw [Fintype.sum_prod_type]
  rw [Finset.prod_congr rfl fun x _ => hpair x, Fintype.prod_sum]
  refine Fintype.sum_bijective
    (fun (l' : H → ι') (x : {x : H // r x < r (π x)}) => (l' x, l' (π x))) ⟨?_, ?_⟩ _ _
    fun l' => rfl
  · intro l₁ l₂ h
    funext y
    by_cases hy : r y < r (π y)
    · exact congrArg Prod.fst (congrFun h ⟨y, hy⟩)
    · have hne : r (π y) ≠ r y := fun e => hπ' y (hr e)
      have hy' : r (π y) < r (π (π y)) := by rw [hπ]; omega
      have := congrArg Prod.snd (congrFun h ⟨π y, hy'⟩)
      simpa [hπ] using this
  · intro q
    have hlt : ∀ y : H, ¬ r y < r (π y) → r (π y) < r (π (π y)) := by
      intro y hy
      have hne : r (π y) ≠ r y := fun e => hπ' y (hr e)
      rw [hπ]; omega
    refine ⟨fun y => if hy : r y < r (π y) then (q ⟨y, hy⟩).1 else (q ⟨π y, hlt y hy⟩).2, ?_⟩
    funext x
    obtain ⟨x, hx⟩ := x
    have hx' : ¬ r (π x) < r (π (π x)) := by rw [hπ]; omega
    refine Prod.ext ?_ ?_
    · simp only [dif_pos hx]
    · simp only [dif_neg hx']
      congr 2
      exact Subtype.ext (hπ x)

variable (p : ι → ZMod 2) (p' : ι' → ZMod 2) (Ω : ι → ι → R) (Ω' : ι' → ι' → R) (P : ι' → ι → R)

omit [Fintype ι] in
/-- The weight of a labelling of matched points under a change of the labels by a matrix `P`
that respects the degrees: if the coefficients `Ω` are obtained from `Ω'` by `P` at both ends,
the weights for `Ω'` of all labellings, each with the entries of `P` at all points, sum up to the
weight for `Ω`. -/
theorem sum_edgeWeight_mul_prod [DecidableEq H] (hP : ∀ i' i, P i' i ≠ 0 → p' i' = p i)
    (hΩ : ∀ i j, Ω i j = ∑ i', ∑ j', Ω' i' j' * (P i' i * P j' j))
    {r : H → ℕ} (hr : Function.Injective r) (π : Equiv.Perm H)
    (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (l : H → ι) :
    ∑ l' : H → ι', edgeWeight p' Ω' r π l' * ∏ h : H, P (l' h) (l h) =
      edgeWeight p Ω r π l := by
  unfold edgeWeight
  have h1 : ∀ l' : H → ι', koszul R (edgeRank r π) r (fun x => p' (l' x)) *
      (∏ x : H, if r x < r (π x) then Ω' (l' x) (l' (π x)) else 1) * ∏ h : H, P (l' h) (l h) =
      koszul R (edgeRank r π) r (fun x => p (l x)) *
        ∏ x : H, if r x < r (π x) then
          Ω' (l' x) (l' (π x)) * (P (l' x) (l x) * P (l' (π x)) (l (π x))) else 1 := by
    intro l'
    have h2 : (∏ x : H, if r x < r (π x) then Ω' (l' x) (l' (π x)) else 1) *
        ∏ h : H, P (l' h) (l h) = ∏ x : H, if r x < r (π x) then
          Ω' (l' x) (l' (π x)) * (P (l' x) (l x) * P (l' (π x)) (l (π x))) else 1 := by
      rw [prod_eq_prod_first hr π hπ hπ' fun h => P (l' h) (l h), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [mul_assoc, h2]
    by_cases h : ∀ x, P (l' x) (l x) ≠ 0
    · rw [show (fun x => p' (l' x)) = fun x => p (l x) from funext fun x => hP _ _ (h x)]
    · obtain ⟨x, hx⟩ := not_forall.mp h
      rw [not_not] at hx
      have hz : (∏ h : H, P (l' h) (l h)) = 0 := Finset.prod_eq_zero (Finset.mem_univ x) hx
      rw [← h2, hz, mul_zero, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun l' _ => h1 l', ← Finset.mul_sum,
    sum_prod_edges hr π hπ hπ'
      fun x i' j' => Ω' i' j' * (P i' (l x) * P j' (l (π x)))]
  congr 1
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [hΩ]

variable (F : ι → ι → ι → R) (F' : ι' → ι' → ι' → R)

/-- The state sum of a diagram under a change of the labels by a matrix `P` that respects the
degrees: if the coefficients `Ω` and the constants `F'` are obtained from `Ω'` and `F` by `P` at
all their indices, the state sums for `Ω'`, `F'`, each with the entries of `P` at the legs, sum
up to the state sum for `Ω`, `F`. -/
theorem sum_superStateSum_mul_prod (hP : ∀ i' i, P i' i ≠ 0 → p' i' = p i)
    (hΩ : ∀ i j, Ω i j = ∑ i', ∑ j', Ω' i' j' * (P i' i * P j' j))
    (hF : ∀ i' j' k', F' i' j' k' =
      ∑ t : Fin 3 → ι, P i' (t 0) * P j' (t 1) * P k' (t 2) * F (t 0) (t 1) (t 2))
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    ∑ a' : Fin m → ι', superStateSum p' Ω' F' D a' * ∏ l : Fin m, P (a' l) (a l) =
      superStateSum p Ω F D a := by
  classical
  unfold superStateSum
  have hv : ∀ s' : Fin n × Fin 3 → ι', (∏ v : Fin n, F' (s' (v, 0)) (s' (v, 1)) (s' (v, 2))) =
      ∑ s : Fin n × Fin 3 → ι, (∏ x : Fin n × Fin 3, P (s' x) (s x)) *
        ∏ v : Fin n, F (s (v, 0)) (s (v, 1)) (s (v, 2)) := by
    intro s'
    rw [Finset.prod_congr rfl fun v _ => hF _ _ _, Fintype.prod_sum,
      ← (Equiv.curry (Fin n) (Fin 3) ι).sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Fin.prod_univ_three]
    rfl
  have h1 : ∀ a' : Fin m → ι', (∑ s' : Fin n × Fin 3 → ι',
      edgeWeight p' Ω' rank D.pair (Sum.elim s' a') *
        ∏ v : Fin n, F' (s' (v, 0)) (s' (v, 1)) (s' (v, 2))) * ∏ l : Fin m, P (a' l) (a l) =
      ∑ s : Fin n × Fin 3 → ι, (∏ v : Fin n, F (s (v, 0)) (s (v, 1)) (s (v, 2))) *
        ∑ s' : Fin n × Fin 3 → ι', edgeWeight p' Ω' rank D.pair (Sum.elim s' a') *
          ∏ h : HalfEdge (Fin n) (Fin m), P (Sum.elim s' a' h) (Sum.elim s a h) := by
    intro a'
    simp_rw [hv, Finset.mul_sum, Finset.sum_mul, Fintype.prod_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
    ring
  rw [Finset.sum_congr rfl fun a' _ => h1 a', Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  rw [← sum_edgeWeight_mul_prod p p' Ω Ω' P hP hΩ (rank_injective n m) D.pair D.pair_pair
    D.pair_ne (Sum.elim s a), Finset.sum_comm,
    ← (Equiv.sumArrowEquivProdArrow (Fin n × Fin 3) (Fin m) ι').symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

end Diagram

end Jacobi

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

variable {R : Type*} [CommRing R] {L : Type*} [AddCommGroup L] [Module R L]
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {g : LieSuperalgebraB R L} {B : LinearMap.BilinForm R L}
  {b : Module.Basis ι R L} {b' : Module.Basis ι' R L} {p : ι → ZMod 2}
  {p' : ι' → ZMod 2}

omit [DecidableEq ι] in
/-- The coordinates of a homogeneous vector in a basis of homogeneous vectors vanish at the
basis vectors of the other degree. -/
theorem repr_eq_zero_of_mem_part (hb : ∀ i, b i ∈ g.part (p i)) {d : ZMod 2} {x : L}
    (hx : x ∈ g.part d) {i : ι} (hi : p i ≠ d) : b.repr x i = 0 := by
  classical
  have hd : Disjoint (g.part d) (g.part (d + 1)) := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) d with rfl | rfl
    · exact g.isCompl.disjoint
    · rw [show (1 : ZMod 2) + 1 = 0 from by decide]
      exact g.isCompl.disjoint.symm
  have hzm : ∀ e d : ZMod 2, e ≠ d → e = d + 1 := by decide
  have hdeg : ∀ j, p j ≠ d → p j = d + 1 := fun j h => hzm _ _ h
  set c : ι → R := fun j => if p j = d then 0 else b.repr x j with hc
  have hz1 : ∑ j, c j • b j ∈ g.part (d + 1) := by
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : p j = d
    · simp [hc, hj]
    · rw [← hdeg j hj]
      exact Submodule.smul_mem _ _ (hb j)
  have hz0 : ∑ j, c j • b j ∈ g.part d := by
    have h1 : ∑ j, (b.repr x j - c j) • b j ∈ g.part d := by
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases hj : p j = d
      · rw [← hj]
        exact Submodule.smul_mem _ _ (hb j)
      · simp [hc, hj]
    have h2 : ∑ j, c j • b j = x - ∑ j, (b.repr x j - c j) • b j := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      conv_rhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← add_smul]
      congr 1
      ring
    rw [h2]
    exact Submodule.sub_mem _ hx h1
  have hz : ∑ j, c j • b j = 0 := Submodule.disjoint_def.mp hd _ hz0 hz1
  have h3 : c i = 0 := by
    have := congrFun (b.repr_sum_self c) i
    rw [hz] at this
    simpa using this.symm
  simpa [hc, hi] using h3

omit [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] in
/-- The matrix of the change between two bases of homogeneous vectors respects the degrees. -/
theorem degree_eq_of_repr_ne_zero (hb : ∀ i, b i ∈ g.part (p i))
    (hb' : ∀ i, b' i ∈ g.part (p' i)) {i' : ι'} {i : ι}
    (h : b.repr (b' i') i ≠ 0) : p' i' = p i := by
  by_contra hne
  exact h (repr_eq_zero_of_mem_part hb (hb' i') (Ne.symm hne))

/-- The inverse of the matrix of a bilinear form after a change of basis with matrix `A`, for
`A'` inverse to `A` on both sides, also when the matrix of the form is not invertible. -/
theorem inv_transpose_mul_mul (A : Matrix ι ι' R) (A' : Matrix ι' ι R) (h : A * A' = 1)
    (h' : A' * A = 1) (G : Matrix ι ι R) :
    (A.transpose * G * A)⁻¹ = A' * G⁻¹ * A'.transpose := by
  have ht : A'.transpose * A.transpose = 1 := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  have ht' : A.transpose * A'.transpose = 1 := by
    rw [← Matrix.transpose_mul, h', Matrix.transpose_one]
  by_cases hG : IsUnit G.det
  · refine Matrix.inv_eq_right_inv ?_
    calc A.transpose * G * A * (A' * G⁻¹ * A'.transpose)
        = A.transpose * (G * ((A * A') * G⁻¹)) * A'.transpose := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, Matrix.one_mul, Matrix.mul_nonsing_inv G hG, Matrix.mul_one, ht']
  · have hG' : ¬ IsUnit (A.transpose * G * A).det := by
      intro hu
      apply hG
      have h1 : G * (A * (A.transpose * G * A)⁻¹ * A.transpose) = 1 := by
        calc G * (A * (A.transpose * G * A)⁻¹ * A.transpose)
            = (A'.transpose * A.transpose) * G * (A * (A.transpose * G * A)⁻¹ * A.transpose) := by
              rw [ht, Matrix.one_mul]
          _ = A'.transpose * ((A.transpose * G * A) * (A.transpose * G * A)⁻¹) * A.transpose := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, ht]
      exact Matrix.isUnit_det_of_right_inverse h1
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hG, Matrix.nonsing_inv_apply_not_isUnit _ hG']
    simp

/-- The Casimir coefficients in a basis `b` in terms of those in a basis `b'` and the
coordinates of the vectors of `b'` in `b`; no condition on the form is needed. -/
theorem casimirMatrix_eq_sum (B : LinearMap.BilinForm R L) (b : Module.Basis ι R L)
    (b' : Module.Basis ι' R L) (i j : ι) :
    casimirMatrix B b i j =
      ∑ i', ∑ j', casimirMatrix B b' i' j' * (b.repr (b' i') i * b.repr (b' j') j) := by
  have h1 : b.toMatrix b' * b'.toMatrix b = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b b'
  have h2 : b'.toMatrix b * b.toMatrix b' = 1 := Module.Basis.toMatrix_mul_toMatrix_flip b' b
  have hG : LinearMap.BilinForm.toMatrix b B =
      (b'.toMatrix b).transpose * LinearMap.BilinForm.toMatrix b' B * b'.toMatrix b :=
    (LinearMap.BilinForm.toMatrix_mul_basis_toMatrix b' b B).symm
  have hΩ : casimirMatrix B b =
      b.toMatrix b' * casimirMatrix B b' * (b.toMatrix b').transpose := by
    unfold casimirMatrix
    rw [hG, inv_transpose_mul_mul _ _ h2 h1]
  rw [hΩ, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.transpose_apply, Module.Basis.toMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  ring

omit [DecidableEq ι] in
/-- A sum over the triples of indices, written as functions on three points. -/
theorem sum_fin_three_arrow (f : ι → ι → ι → R) :
    ∑ t : Fin 3 → ι, f (t 0) (t 1) (t 2) = ∑ i, ∑ j, ∑ k, f i j k := by
  classical
  have h : ∑ i, ∑ j, ∑ k, f i j k = ∑ q : ι × ι × ι, f q.1 q.2.1 q.2.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
  rw [h]
  refine Fintype.sum_bijective (fun t : Fin 3 → ι => (t 0, t 1, t 2)) ⟨?_, ?_⟩ _ _ fun t => rfl
  · intro t t' h
    simp only [Prod.mk.injEq] at h
    funext c
    fin_cases c
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  · rintro ⟨i, j, k⟩
    exact ⟨![i, j, k], rfl⟩

omit [DecidableEq ι] in
/-- The structure constants at three vectors in terms of their coordinates in a basis. -/
theorem neg_form_bracket_eq_sum (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L)
    (b : Module.Basis ι R L) (x y z : L) :
    -B (g.bracket x y) z = ∑ t : Fin 3 → ι, b.repr x (t 0) * b.repr y (t 1) * b.repr z (t 2) *
      -B (g.bracket (b (t 0)) (b (t 1))) (b (t 2)) := by
  rw [sum_fin_three_arrow fun i j k => b.repr x i * b.repr y j * b.repr z k *
    -B (g.bracket (b i) (b j)) (b k)]
  have hx : ∀ y z : L, B (g.bracket x y) z = ∑ i, b.repr x i * B (g.bracket (b i) y) z := by
    intro y z
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hy : ∀ w z : L, B (g.bracket w y) z = ∑ j, b.repr y j * B (g.bracket w (b j)) z := by
    intro w z
    conv_lhs => rw [← b.sum_repr y]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hz : ∀ w : L, B w z = ∑ k, b.repr z k * B w (b k) := by
    intro w
    conv_lhs => rw [← b.sum_repr z]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hx, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hz, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- A homogeneous basis with its vectors indexed by another set, along a bijection of the index
sets. -/
noncomputable def HomogeneousBasis.reindex (b : g.HomogeneousBasis ι) (e : ι ≃ ι') :
    g.HomogeneousBasis ι' where
  basis := b.basis.reindex e
  degree := fun i => b.degree (e.symm i)
  mem_part := fun i => by
    rw [Module.Basis.reindex_apply]
    exact b.mem_part _

/-- The coefficients of the tensor of a diagram in two homogeneous bases: the coefficients in
the basis `b'`, each with the coordinates in `b` of the vectors of `b'` at the legs, sum up to
the coefficient in the basis `b`. Nothing is asked of the form. -/
theorem sum_tensorCoeff_mul_prod_repr (b : g.HomogeneousBasis ι) (b' : g.HomogeneousBasis ι')
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (a : Fin m → ι) :
    ∑ a' : Fin m → ι', g.tensorCoeff B b' D a' *
        ∏ l : Fin m, b.basis.repr (b'.basis (a' l)) (a l) = g.tensorCoeff B b D a :=
  sum_superStateSum_mul_prod b.degree b'.degree (casimirMatrix B b.basis)
    (casimirMatrix B b'.basis) (fun i' i => b.basis.repr (b'.basis i') i) _ _
    (fun _ _ h => degree_eq_of_repr_ne_zero b.mem_part b'.mem_part h)
    (casimirMatrix_eq_sum B b.basis b'.basis)
    (fun i' j' k' => neg_form_bracket_eq_sum g B b.basis (b'.basis i') (b'.basis j')
      (b'.basis k')) D a

end LieSuperalgebraB
