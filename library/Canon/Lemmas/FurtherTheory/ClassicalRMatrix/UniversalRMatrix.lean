/-
The standard R-matrices are the action of the universal R-matrix on the vector representation.
-/
import Canon.Hopf.FRT.Classical.RMatrix
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.Series
import Canon.Lemmas.FurtherTheory.ClassicalRMatrix.VectorModule
import Canon.Lemmas.Hopf.FRT.ClassicalA
import Canon.Lemmas.Hopf.FRT.ClassicalDuality
import Canon.QuantumGroup.RMatrixBraiding

/-!
# The flip after the standard matrix is the braiding given by the universal R-matrix

For a parameter `s` that is no root of unity and `t = s ^ D`, with `D` the determinant of the
Cartan matrix, the flip after the standard matrix, times a scalar, is
`QuantumGroup.IsRMatrixBraiding` on the vector representation: it intertwines, has the values
`q ^ (μ₀, μ)` on the tensors with the highest weight vector, and so is the series along each
simple root. The scalar is `1` outside type `A` and has the `n`-th power `t⁻¹` in type `A`.

* `FurtherTheory.ClassicalRMatrix.exists_intertwining`: the vector representation and the
  intertwining, at every such parameter.
* `FurtherTheory.ClassicalRMatrix.isRMatrixBraiding`: the flip after the matrix is the braiding.
-/

open QuantumGroup Matrix

open scoped TensorProduct

universe u v

namespace FurtherTheory.ClassicalRMatrix

open ClassicalSeries (A B C D)

variable {k : Type u} [Field k] {S : ClassicalSeries} {n : ℕ}

/-- The matrix of an element of the tensor square of the quantum group in a pair of copies of the
vector representation. -/
noncomputable def pairMatrix {U : Type*} [Semiring U] [Algebra k U] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (π : U →ₐ[k] Matrix ι ι k) (X : U ⊗[k] U) : Matrix (ι × ι) (ι × ι) k :=
  Matrix.of fun a b => (LinearMap.mul' k k ∘ₗ TensorProduct.map
    (Matrix.entryLinearMap k k a.1 b.1 ∘ₗ π.toLinearMap)
    (Matrix.entryLinearMap k k a.2 b.2 ∘ₗ π.toLinearMap)) X

/-- The vector representation exists and the standard matrix intertwines the two coproducts. -/
theorem exists_intertwining (hn : S.minParam ≤ n) (h2 : (2 : k) ≠ 0) {t : kˣ}
    (ht : ∀ m : ℕ, m ≠ 0 → t ^ m ≠ 1) :
    ∃ π : Uq k t (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
        Matrix (Fin (S.dim n)) (Fin (S.dim n)) k,
      S.IsVectorRepresentation n t π ∧ ∀ x,
        S.rMatrix n t * pairMatrix π (Coalgebra.comul x) =
          pairMatrix π (TensorProduct.comm k _ _ (Coalgebra.comul x)) * S.rMatrix n t := by
  rcases eq_or_ne S A with rfl | hS
  · obtain ⟨-, O, e, -, π, P, hπ, hR, -⟩ := ClassicalSeries.coordinateAlgebra_A_pairing (t := t)
      (Nat.lt_of_lt_of_le two_pos hn) fun m hm => ht m hm.ne'
    exact ⟨π, hπ, hR⟩
  · have hsc : 0 < S.scale := by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.scale]
    obtain ⟨-, O, e, -, π, P, hπ, hR, -⟩ := ClassicalSeries.exists_separating_pairing hS hn h2
      (t := t) fun m hm => by rw [← pow_mul]; exact ht _ (Nat.mul_pos hsc hm).ne'
    exact ⟨π, hπ, hR⟩

/-- The flip after an intertwiner of the two coproducts commutes with the coproduct. -/
theorem submatrix_swap_mul {U : Type*} [Semiring U] [Algebra k U] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (π : U →ₐ[k] Matrix ι ι k) {R : Matrix (ι × ι) (ι × ι) k} {X : U ⊗[k] U}
    (h : R * pairMatrix π X = pairMatrix π (TensorProduct.comm k U U X) * R) :
    R.submatrix Prod.swap id * pairMatrix π X = pairMatrix π X * R.submatrix Prod.swap id := by
  ext a b
  have h' := congrFun (congrFun h a.swap) b
  simp only [pairMatrix, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, id] at h' ⊢
  rw [h']
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun c => ?_
  congr 1
  clear h h'
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [mul_comm]
  | add u v hu hv => simp only [map_add, hu, hv]

variable {s : kˣ}
  {π : Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) →ₐ[k]
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) k}
  {V : Type v} [AddCommGroup V] [Module k V]
  [Module (Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n))) V]
  [IsScalarTower k
    (Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n))) V]
  {b : Module.Basis (Fin (S.dim n)) k V}
  (hb : ∀ x a, x • b a = ∑ r, π x r a • b r)
include hb

/-- The matrix of the action on the tensor square. -/
theorem toMatrix_tensorRep
    (x : Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n))) :
    LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)
        (Hopf.tensorRep
          (IsRMatrixBraiding.action k (s ^ (S.cartanDatum n).index)
            (RootDatum.rootLattice (S.cartanDatum n)) V)
          (IsRMatrixBraiding.action k (s ^ (S.cartanDatum n).index)
            (RootDatum.rootLattice (S.cartanDatum n)) V) x) =
      pairMatrix π (Coalgebra.comul x) := by
  rw [Hopf.tensorRep_eq_extTensorRep]
  induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
  | zero => ext; simp [pairMatrix]
  | tmul u v =>
    rw [Hopf.extTensorRep_tmul, TensorProduct.toMatrix_map, toMatrix_eq hb u _ fun _ => rfl,
      toMatrix_eq hb v _ fun _ => rfl]
    ext; simp [pairMatrix]
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv]
    ext; simp [pairMatrix]

omit hb [Module (Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n))) V]
  [IsScalarTower k
    (Uq k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n))) V] in
/-- The image of a tensor with the last vector first under the flip after the matrix. -/
theorem toLin_flip_last {top : Fin (S.dim n)} (htop : (top : ℕ) + 1 = S.dim n) (t : kˣ)
    (e : Fin (S.dim n)) :
    Matrix.toLin (b.tensorProduct b) (b.tensorProduct b)
        ((S.rMatrix n t).submatrix Prod.swap id) (b top ⊗ₜ[k] b e) =
      S.rMatrix n t (top, e) (top, e) • b e ⊗ₜ[k] b top := by
  rw [← Module.Basis.tensorProduct_apply, Matrix.toLin_self, Finset.sum_eq_single (e, top)
    (fun p _ hp => ?_) (by simp)]
  · simp
  · suffices h : S.rMatrix n t p.swap (top, e) = 0 by simp [h]
    obtain ⟨x, y⟩ := p
    have := x.isLt
    have := y.isLt
    have hlt : ¬ top < y := fun h => by have := Fin.lt_def.1 h; omega
    simp only [ClassicalSeries.rMatrix, Matrix.of_apply, Prod.swap_prod_mk, hlt, false_and,
      and_false, if_false, add_zero, sub_zero]
    exact if_neg fun h => hp (Prod.ext h.2.symm h.1.symm)

omit hb in
/-- The value on the highest weight vector in the form. -/
theorem zpow_scaledWeightForm_last (hn : S.minParam ≤ n) {top : Fin (S.dim n)}
    (htop : (top : ℕ) + 1 = S.dim n) (e : Fin (S.dim n)) :
    ((s ^ ((S.cartanDatum n).scaledWeightForm (coordinate S n top) (coordinate S n top) -
        (S.cartanDatum n).index * S.scale) : kˣ) : k) *
        S.rMatrix n (s ^ (S.cartanDatum n).index) (top, e) (top, e) =
      ((s ^ (S.cartanDatum n).scaledWeightForm (coordinate S n top) (coordinate S n e) : kˣ) :
        k) := by
  set D₀ := (S.cartanDatum n).index
  have key : (S.cartanDatum n).scaledWeightForm (coordinate S n top) (coordinate S n e) =
      (S.cartanDatum n).scaledWeightForm (coordinate S n top) (coordinate S n top) +
        D₀ * S.scale * ((if top = e then 1 else 0) -
          (if S ≠ A ∧ top = e.rev then 1 else 0) - 1) := by
    rcases eq_or_ne S A with rfl | hS
    · simp only [ClassicalSeries.minParam] at hn
      refine mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega) ?_
      rw [mul_add, mul_scaledWeightForm_A hn, mul_scaledWeightForm_A hn, if_pos rfl]
      simp only [ne_eq, not_true, false_and, if_false, ClassicalSeries.scale]
      push_cast
      ring
    · have hrev : top ≠ top.rev := fun h => by
        have h' := congrArg Fin.val h
        have := ClassicalSeries.two_mul_le_dim (n := n) hS
        have : 0 < n := lt_of_lt_of_le
          (by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.minParam]) hn
        rw [Fin.val_rev] at h'
        omega
      rw [scaledWeightForm_of_ne_A hS hn, scaledWeightForm_of_ne_A hS hn, if_pos rfl,
        if_neg hrev]
      simp only [hS, ne_eq, not_false_eq_true, true_and]
      ring
  have hrev' : e = top.rev ↔ top = e.rev := ⟨fun h => by simp [h], fun h => by simp [h]⟩
  simp only [ClassicalSeries.rMatrix, Matrix.of_apply, and_self, if_true, lt_irrefl, false_and,
    and_false, if_false, add_zero, sub_zero]
  rw [key]
  rcases eq_or_ne top e with rfl | hne
  · have : ¬(S ≠ A ∧ top = top.rev) := fun h => by
      have := congrArg Fin.val h.2
      have := ClassicalSeries.two_mul_le_dim (n := n) h.1
      have : 0 < n := lt_of_lt_of_le
        (by rcases S with _ | (_ | _) | _ <;> simp [ClassicalSeries.minParam]) hn
      rw [Fin.val_rev] at *
      omega
    simp only [if_true, if_neg this, sub_zero, mul_zero, sub_self, add_zero, ← Units.val_mul,
      D₀, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 2
    ring
  · by_cases h : S ≠ A ∧ e = top.rev
    · rw [if_neg hne, if_pos h, if_neg hne, if_pos ⟨h.1, hrev'.1 h.2⟩]
      simp only [← Units.val_mul, D₀, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add]
      congr 2
      ring
    · rw [if_neg hne, if_neg h, if_neg hne, if_neg fun h' => h ⟨h'.1, hrev'.2 h'.2⟩, mul_one]
      congr 2
      ring

/-- **The flip after the standard matrix, times a scalar, is the braiding given by the universal
R-matrix** on a module that is the vector representation. -/
theorem isRMatrixBraiding (hn : S.minParam ≤ n) (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)
    (hπ : S.IsVectorRepresentation n (s ^ (S.cartanDatum n).index) π)
    (hR : ∀ x, S.rMatrix n (s ^ (S.cartanDatum n).index) * pairMatrix π (Coalgebra.comul x) =
      pairMatrix π (TensorProduct.comm k _ _ (Coalgebra.comul x)) *
        S.rMatrix n (s ^ (S.cartanDatum n).index))
    {top : Fin (S.dim n)} (htop : (top : ℕ) + 1 = S.dim n) :
    IsRMatrixBraiding (S.cartanDatum n) s
      (((s ^ ((S.cartanDatum n).scaledWeightForm (coordinate S n top) (coordinate S n top) -
          (S.cartanDatum n).index * S.scale) : kˣ) : k) •
        Matrix.toLin (b.tensorProduct b) (b.tensorProduct b)
          ((S.rMatrix n (s ^ (S.cartanDatum n).index)).submatrix Prod.swap id)) := by
  set R := S.rMatrix n (s ^ (S.cartanDatum n).index) with hRdef
  set c := (((s ^ ((S.cartanDatum n).scaledWeightForm (coordinate S n top) (coordinate S n top) -
    (S.cartanDatum n).index * S.scale) : kˣ) : k) •
    Matrix.toLin (b.tensorProduct b) (b.tensorProduct b) (R.submatrix Prod.swap id)) with hc
  have hD := index_ne_zero hn
  have ht : ∀ m : ℕ, m ≠ 0 → (s ^ (S.cartanDatum n).index) ^ m ≠ 1 := fun m hm h => by
    rw [← zpow_natCast, ← zpow_mul] at h
    refine hs _ (Int.natAbs_ne_zero.2 (mul_ne_zero hD (Int.natCast_ne_zero.2 hm))) ?_
    rcases Int.natAbs_eq ((S.cartanDatum n).index * m) with e | e
    · rw [← zpow_natCast, ← e, h]
    · rw [e, zpow_neg, inv_eq_one, zpow_natCast] at h
      exact h
  have ht4 := ht 4 four_ne_zero
  -- the value on the highest weight vector
  have hval : ∀ (y : Fin (S.rank n) → ℤ) (w : V), w ∈ weightSpace (s ^ (S.cartanDatum n).index)
      (RootDatum.rootLattice (S.cartanDatum n)) V ((S.cartanDatum n).weight y) →
      c (b top ⊗ₜ[k] w) = ((s ^ (S.cartanDatum n).scaledWeightForm (coordinate S n top) y : kˣ) :
        k) • w ⊗ₜ[k] b top := by
    intro y w hw
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    obtain ⟨e, a, -, rfl, rfl⟩ := eq_smul_of_mem_weightSpace hb hπ hn ht hw hw0
    rw [TensorProduct.tmul_smul, map_smul, hc, LinearMap.smul_apply, hRdef,
      toLin_flip_last htop, smul_smul, smul_smul, ← TensorProduct.smul_tmul' (R' := k), smul_smul,
      mul_assoc, zpow_scaledWeightForm_last hn htop, mul_comm]
  -- the intertwining
  have hhom : ∀ x, c ∘ₗ Hopf.tensorRep (IsRMatrixBraiding.action k _ _ V)
      (IsRMatrixBraiding.action k _ _ V) x =
      Hopf.tensorRep (IsRMatrixBraiding.action k _ _ V)
        (IsRMatrixBraiding.action k _ _ V) x ∘ₗ c := fun x => by
    refine (LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b)).injective ?_
    rw [LinearMap.toMatrix_comp _ (b.tensorProduct b),
      LinearMap.toMatrix_comp _ (b.tensorProduct b),
      toMatrix_tensorRep hb, hc, map_smul, LinearMap.toMatrix_toLin, Matrix.smul_mul,
      Matrix.mul_smul, submatrix_swap_mul π (hR x)]
  have hF := ((isRepHom_tensorRep_iff (S.cartanDatum n) s c).1 hhom).2.1
  have hu := basis_mem_weightSpace hb hπ hn top
  have hE := E_smul_last hb hπ hn htop
  refine ⟨hD, hs, ?_, iSup_weightSpace_eq_top hb hπ hn, hhom, ?_, ?_⟩
  · rw [eq_top_iff, ← span_eq_top hb hπ hn ht4 htop]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨⟨_, hu⟩, hE⟩)
  · intro x y v w hv hEv hw
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    obtain ⟨a, l, hl, rfl, rfl⟩ := eq_smul_of_mem_weightSpace hb hπ hn ht hv hv0
    obtain rfl : a = top := Fin.ext (by
      have := index_eq_of_killed hb hπ hn fun i => by
        have h := hEv i
        rwa [smul_comm, smul_eq_zero, or_iff_right hl] at h
      omega)
    rw [← TensorProduct.smul_tmul' (R' := k), map_smul, hval y w hw, smul_comm,
      TensorProduct.tmul_smul]
  -- the series along a simple root
  intro i x y v w N hv hkill hN hw
  have conv : ∀ M, TensorProduct.comm k V V (∑ m ∈ Finset.range M, _) =
      ∑ m ∈ Finset.range M, rMatrixTerm (S.cartanDatum n) s i x y v w m := fun M => by
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by rw [map_smul, TensorProduct.comm_tmul]; rfl
  rw [conv N]
  rcases eq_or_ne v 0 with rfl | hv0
  · rw [TensorProduct.zero_tmul, map_zero]
    exact (Finset.sum_eq_zero fun m _ => rMatrixTerm_eq_zero i x y w (smul_zero _)).symm
  obtain ⟨a, l, hl, rfl, rfl⟩ := eq_smul_of_mem_weightSpace hb hπ hn ht hv hv0
  set Eᵢ := Uq.E k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) i
    with hEi
  set Fᵢ := Uq.F k (s ^ (S.cartanDatum n).index) (RootDatum.rootLattice (S.cartanDatum n)) i
    with hFi
  -- only `E i` moves the vectors on the way from `b a` to the last one
  have step : ∀ m a', (∃ l' : k, l' ≠ 0 ∧ Eᵢ ^ m • l • b a = l' • b a') →
      (a' : ℕ) + 1 = S.dim n ∨ ∃ r, S.vectorE n (s ^ (S.cartanDatum n).index) i r a' ≠ 0 := by
    rintro m a' ⟨l', hl', he⟩
    by_contra h
    push Not at h
    refine h.1 (index_eq_of_killed hb hπ hn fun j => ?_)
    rcases eq_or_ne j i with rfl | hj
    · exact E_smul_basis_eq_zero hb hπ h.2
    · have := hkill j hj m
      rwa [he, smul_comm, smul_eq_zero, or_iff_right hl'] at this
  have finish : ∀ M, Eᵢ ^ M • l • b a = 0 →
      (∀ j < M, Eᵢ ^ j • l • b a ≠ 0) →
      c (b a ⊗ₜ[k] w) =
        ∑ m ∈ Finset.range M, rMatrixTerm (S.cartanDatum n) s i (coordinate S n a) y (b a) w m →
      c ((l • b a) ⊗ₜ[k] w) = ∑ m ∈ Finset.range N,
        rMatrixTerm (S.cartanDatum n) s i (coordinate S n a) y (l • b a) w m := by
    intro M hM hpos h
    have hMN : M ≤ N := not_lt.1 fun h' => hpos N h' hN
    rw [sum_range_rMatrixTerm i _ y w hM hMN]
    simp only [rMatrixTerm_smul_left, ← Finset.smul_sum, ← TensorProduct.smul_tmul' (R' := k),
      map_smul, h]
  have hpow : ∀ {a₁ a₂ : Fin (S.dim n)},
      S.vectorE n (s ^ (S.cartanDatum n).index) i a₂ a₁ ≠ 0 →
      ∀ (m : ℕ) (l' : k), Eᵢ ^ m • l • b a = l' • b a₁ →
        Eᵢ ^ (m + 1) • l • b a =
          (l' * S.vectorE n (s ^ (S.cartanDatum n).index) i a₂ a₁) • b a₂ := by
    intro a₁ a₂ h m l' he
    rw [pow_succ', mul_smul, he, smul_comm, E_smul_basis hb hπ hn h, smul_smul]
  have hlast : ∀ m (l' : k), Eᵢ ^ m • l • b a = l' • b top →
      Eᵢ ^ (m + 1) • l • b a = 0 := fun m l' he => by
    rw [pow_succ', mul_smul, he, smul_comm, hE, smul_zero]
  rcases step 0 a ⟨l, hl, by rw [pow_zero, one_smul]⟩ with ha | ⟨r, hr⟩
  · obtain rfl : a = top := Fin.ext (by omega)
    refine finish 1 (hlast 0 l (by rw [pow_zero, one_smul])) (fun j hj => ?_) ?_
    · rw [show j = 0 by omega, pow_zero, one_smul]
      exact hv0
    · rw [Finset.sum_range_one, rMatrixTerm_zero, hval y w hw]
  have h1 := hpow hr 0 l (by rw [pow_zero, one_smul])
  have hl1 : l * S.vectorE n (s ^ (S.cartanDatum n).index) i r a ≠ 0 := mul_ne_zero hl hr
  have ha_eq : ∀ {a₁ a₂ : Fin (S.dim n)},
      S.vectorE n (s ^ (S.cartanDatum n).index) i a₂ a₁ ≠ 0 →
      b a₁ = (S.vectorF n (s ^ (S.cartanDatum n).index) i a₁ a₂)⁻¹ •
        (Fᵢ • b a₂) ∧
      coordinate S n a₁ = coordinate S n a₂ - (S.cartanDatum n).simpleRoot i := fun h =>
    ⟨by rw [F_smul_basis hb hπ hn ht4 h, inv_smul_smul₀ ((vectorF_ne_zero_iff ht4 i _ _).2 h)],
      by rw [coordinate_shift hn h, add_sub_cancel_right]⟩
  rcases step 1 r ⟨_, hl1, h1⟩ with hr' | ⟨r', hr'⟩
  · obtain rfl : r = top := Fin.ext (by omega)
    refine finish 2 (hlast 1 _ h1) (fun j hj => ?_) ?_
    · rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · rwa [pow_zero, one_smul]
      · rw [h1]
        exact smul_ne_zero hl1 (b.ne_zero _)
    · rw [(ha_eq hr).1, (ha_eq hr).2]
      simp only [rMatrixTerm_smul_left, ← Finset.smul_sum, ← TensorProduct.smul_tmul' (R' := k),
        map_smul]
      rw [apply_F_tmul hF hu hval i hw hs hD hE]
  have h2 := hpow hr' 1 _ h1
  have hl2 := mul_ne_zero hl1 hr'
  rcases step 2 r' ⟨_, hl2, h2⟩ with hr'' | ⟨r'', hr''⟩
  · obtain rfl : r' = top := Fin.ext (by omega)
    refine finish 3 (hlast 2 _ h2) (fun j hj => ?_) ?_
    · rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rwa [pow_zero, one_smul]
      · rw [h1]
        exact smul_ne_zero hl1 (b.ne_zero _)
      · rw [h2]
        exact smul_ne_zero hl2 (b.ne_zero _)
    · rw [(ha_eq hr).1, (ha_eq hr).2, (ha_eq hr').1, (ha_eq hr').2, smul_comm (Fᵢ)]
      simp only [rMatrixTerm_smul_left, ← Finset.smul_sum, ← TensorProduct.smul_tmul' (R' := k),
        map_smul]
      rw [apply_F_sq_tmul hF hu hval i hw hs hD hE]
  · exact (no_triple hn hr hr' hr'').elim

end FurtherTheory.ClassicalRMatrix
