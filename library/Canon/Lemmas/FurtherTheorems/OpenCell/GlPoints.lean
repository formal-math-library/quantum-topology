/-
The matrices of the complex points of the Borel subgroups of the general linear group.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.NaturalAction
import Canon.Lemmas.FurtherTheorems.OpenCell.Points
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Complex points of `GL_N` as matrices

The vector representation takes a complex point of the general linear group to a matrix.  The
invertible upper triangular matrices are those of the points of the Borel subgroup `B₊`, and the
lower triangular ones those of the opposite one.
-/

noncomputable section

open TensorProduct QuantumGroup QuantumGroup.ReductiveDatum QuantumGroup.QuiverFrobenius
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization AffineGroup

namespace FurtherTheorems.PuncturedSurface.OpenCell

attribute [local instance 100] LieRing.ofAssociativeRing

variable (N : ℕ)

/-- The vector representation of `U(𝔤𝔩_N)`. -/
def vectorRep : (gl N).envelopingAlgebra ℂ →ₐ[ℂ] Module.End ℂ (Fin N → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
    (lift (gl N) ℂ (lieVectorRep N))

variable {N}

theorem vectorRep_ι (x : (gl N).lieAlgebra ℂ) (v : Fin N → ℂ) :
    vectorRep N (ι (gl N) ℂ x) v = (lieVectorRep N x).mulVec v := by
  rw [vectorRep, AlgHom.comp_apply, lift_ι]
  rfl

theorem single_eq_smul (i : Fin N) (c : ℂ) : Pi.single i c = c • Pi.single i (1 : ℂ) := by
  rw [← Pi.single_smul, smul_eq_mul, mul_one]

/-- The weight of a basis vector. -/
theorem single_mem_weightSpace (i : Fin N) :
    Pi.single i (1 : ℂ) ∈ weightSpace (gl N) ℂ (vectorRep N) (Pi.single i 1) :=
  mem_weightSpace.2 fun μ => by
    rw [vectorRep_ι, lieVectorRep_h]
    ext j
    by_cases h : j = i <;> simp [coweightMatrix, Matrix.mulVec_diagonal, h]

variable (N) in
/-- The vector representation of `GL_N`. -/
def vector : ClassicalRep (gl N) ℂ where
  V := Fin N → ℂ
  ρ := vectorRep N
  locallyFinite _ := ⟨⊤, Submodule.mem_top, inferInstance, fun _ _ _ => Submodule.mem_top⟩
  iSup_weightSpace := Submodule.eq_top_iff'.2 fun v => by
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (Pi.single i 1) ?_
    rw [single_eq_smul]
    exact Submodule.smul_mem _ _ (single_mem_weightSpace i)

instance finite_vector : Module.Finite ℂ (vector N).V :=
  inferInstanceAs (Module.Finite ℂ (Fin N → ℂ))

/-- The matrix entries as functions on `GL_N`. -/
def entry (i j : Fin N) : ClassicalFunctions (gl N) :=
  ClassicalFunctions.coeff (vector N) (Pi.single j (1 : ℂ) : Fin N → ℂ)
    (LinearMap.proj i : (Fin N → ℂ) →ₗ[ℂ] ℂ)

/-- The matrix of a complex point of `GL_N`. -/
def toMatrix (x : Points ℂ (ClassicalFunctions (gl N)) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  .of fun i j => x.hom (entry i j)

/-- The entries of a product. -/
theorem comul_entry (i j : Fin N) :
    Coalgebra.comul (R := ℂ) (entry i j) = ∑ k, entry i k ⊗ₜ[ℂ] entry k j := by
  refine Hopf.DualSubalgebra.comul_eq
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual (gl N))) fun x y => ?_
  refine (LinearMap.congr_fun (map_sum (Hopf.DualSubalgebra.tensor
    (Hopf.FDRep.coeffSubalgebra (isGroupRep (gl N)))) _ _) _).trans ?_
  rw [LinearMap.sum_apply]
  change ∑ k, vectorRep N x (Pi.single k 1) i * vectorRep N y (Pi.single j 1) k =
    vectorRep N (x * y) (Pi.single j 1) i
  rw [map_mul, Module.End.mul_apply]
  conv_rhs => rw [← Finset.univ_sum_single (vectorRep N y (Pi.single j 1)), map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [single_eq_smul k (vectorRep N y _ k), map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem toMatrix_mul (x y : Points ℂ (ClassicalFunctions (gl N)) ℂ) :
    toMatrix (x * y) = toMatrix x * toMatrix y := by
  ext i j
  change Algebra.TensorProduct.lmul' ℂ (Algebra.TensorProduct.map x.hom y.hom
    (Coalgebra.comul (entry i j))) = _
  rw [comul_entry, map_sum, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by simp [toMatrix]

theorem toMatrix_one : toMatrix (1 : Points ℂ (ClassicalFunctions (gl N)) ℂ) = 1 := by
  ext i j
  change vectorRep N 1 (Pi.single j 1) i = _
  rw [map_one, Module.End.one_apply, Matrix.one_apply, Pi.single_apply]

/-- The matrix of a point is invertible. -/
theorem isUnit_det_toMatrix (x : Points ℂ (ClassicalFunctions (gl N)) ℂ) :
    IsUnit (toMatrix x).det := by
  refine IsUnit.of_mul_eq_one (toMatrix x⁻¹).det ?_
  rw [← Matrix.det_mul, ← toMatrix_mul, mul_inv_cancel, toMatrix_one, Matrix.det_one]

section Triangular

/-- The commutator of two elements of a ring with square zero. -/
theorem commutator_one_add {A : Type*} [Ring A] {a b : A} (ha : a * a = 0) (hb : b * b = 0)
    (hba : b * a = 0) : (1 + a) * (1 + b) * (1 + -a) * (1 + -b) = 1 + a * b := by
  have h : (1 + a) * (1 + b) * (1 + -a) * (1 + -b) = 1 + a * b - a * a + a * a * b - b * a -
      b * b + b * a * b - a * (b * a) - a * (b * b) + a * (b * a) * b := by noncomm_ring
  rw [h, ha, hb, hba]
  simp

/-- A set of matrices closed under products with the invertible diagonal matrices and the
elementary matrices of the simple roots contains every invertible upper triangular matrix. -/
theorem mem_of_blockTriangular (P : Set (Matrix (Fin N) (Fin N) ℂ))
    (hmul : ∀ A ∈ P, ∀ B ∈ P, A * B ∈ P)
    (hdiag : ∀ t : Fin N → ℂ, (∀ i, t i ≠ 0) → Matrix.diagonal t ∈ P)
    (hsimple : ∀ (p : Fin (N - 1)) (s : ℂ),
      Matrix.transvection (lowIndex N p) (highIndex N p) s ∈ P)
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : U.BlockTriangular id) (hdet : IsUnit U.det) : U ∈ P := by
  -- the elementary matrices of the positive roots are commutators
  have htrans : ∀ (n : ℕ) (i j : Fin N) (s : ℂ), (j : ℕ) = i + 1 + n →
      Matrix.transvection i j s ∈ P := by
    intro n
    induction n with
    | zero =>
      intro i j s hij
      have hj := j.isLt
      convert hsimple ⟨i, by omega⟩ s using 2
      exact Fin.ext hij
    | succ n ih =>
      intro i j s hij
      have hj := j.isLt
      let m : Fin N := ⟨i + 1, by omega⟩
      have hm : ∀ s, Matrix.transvection i m s ∈ P := fun s => by
        convert hsimple ⟨i, by omega⟩ s using 2
      have hmj : ∀ s, Matrix.transvection m j s ∈ P := fun s => ih m j s (by simp [m]; omega)
      have h1 : j ≠ i := fun h => by rw [h] at hij; omega
      have h2 : m ≠ i := fun h => by simpa [m] using congrArg Fin.val h
      have h3 : j ≠ m := fun h => by have := congrArg Fin.val h; simp [m] at this; omega
      have h := commutator_one_add (a := Matrix.single i m s) (b := Matrix.single m j (1 : ℂ))
        (Matrix.single_mul_single_of_ne _ _ _ _ h2 _) (Matrix.single_mul_single_of_ne _ _ _ _ h3 _)
        (Matrix.single_mul_single_of_ne _ _ _ _ h1 _)
      rw [Matrix.single_mul_single_same, mul_one] at h
      rw [Matrix.transvection, ← h]
      rw [Matrix.single_neg, Matrix.single_neg]
      exact hmul _ (hmul _ (hmul _ (hm s) _ (hmj 1)) _ (hm (-s))) _ (hmj (-1))
  -- clear the entries of the last columns first
  induction hn : (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ U p.1 p.2 ≠ 0).card
    using Nat.strong_induction_on generalizing U with
  | _ n ih =>
  have hne : ∀ i, U i i ≠ 0 := fun i => by
    rw [Matrix.det_of_isUpperTriangular hU] at hdet
    exact (Finset.prod_ne_zero_iff.1 hdet.ne_zero) i (Finset.mem_univ i)
  rcases (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2 ∧ U p.1 p.2 ≠ 0).eq_empty_or_nonempty
    with h0 | h0
  · convert hdiag (fun i => U i i) hne using 1
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Matrix.diagonal_apply_ne _ h.ne]
      by_contra hU0
      exact Finset.notMem_empty (i, j) (h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hU0⟩)
    · rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ h.ne', hU h]
  · obtain ⟨⟨i, j⟩, hij, hmax⟩ := Finset.exists_max_image _ (fun p => p.2) h0
    have hlt : i < j := (Finset.mem_filter.1 hij).2.1
    have hij0 : U i j ≠ 0 := (Finset.mem_filter.1 hij).2.2
    have hrow : ∀ k, j < k → U j k = 0 := fun k hk => by
      by_contra h
      exact (hmax (j, k) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, h⟩)).not_gt hk
    set c := U i j / U j j with hc
    have hzero : (Matrix.transvection i j (-c) * U) i j = 0 := by
      rw [Matrix.transvection_mul_apply_same, hc, neg_mul, div_mul_cancel₀ _ (hne j), add_neg_cancel]
    have hsame : ∀ a b, (a, b) ≠ (i, j) → (Matrix.transvection i j (-c) * U) a b = U a b := by
      intro a b hab
      by_cases ha : a = i
      · subst ha
        have hb : b ≠ j := fun h => hab (by rw [h])
        rw [Matrix.transvection_mul_apply_same]
        rcases hb.lt_or_gt with h | h
        · rw [hU h, mul_zero, add_zero]
        · rw [hrow b h, mul_zero, add_zero]
      · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ ha]
    have hU' : (Matrix.transvection i j (-c) * U).BlockTriangular id := fun a b hab => by
      rw [hsame a b, hU hab]
      rintro ⟨⟩
      exact lt_asymm hlt hab
    have hmem := ih _ ?_ hU' ?_ rfl
    · have hback : U = Matrix.transvection i j c * (Matrix.transvection i j (-c) * U) := by
        rw [← Matrix.mul_assoc, Matrix.transvection_mul_transvection_same _ _ hlt.ne,
          add_neg_cancel, Matrix.transvection_zero, Matrix.one_mul]
      rw [hback]
      exact hmul _ (htrans (j - i - 1) i j c (by omega)) _ hmem
    · rw [← hn]
      refine Finset.card_lt_card ⟨fun p hp => ?_, fun h => ?_⟩
      · obtain ⟨-, hp1, hp2⟩ := Finset.mem_filter.1 hp
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hp1, ?_⟩
        rwa [hsame p.1 p.2] at hp2
        rintro ⟨⟩
        exact hp2 hzero
      · exact (Finset.mem_filter.1 (h hij)).2.2 hzero
    · rw [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hlt.ne, one_mul]
      exact hdet

end Triangular

section Borel

open ShortProofs.GoodLocus

theorem lowIndex_ne_highIndex (p : Fin (N - 1)) : lowIndex N p ≠ highIndex N p := by
  simp [Fin.ext_iff]

theorem root_gl_ne_zero (p : Fin (N - 1)) : (gl N).root p ≠ 0 := fun h => by
  have := congrFun h (lowIndex N p)
  simp [gl, Fin.ext_iff] at this

/-- The value of an entry at an element of `U(𝔤𝔩_N)`. -/
theorem functional_entry (i j : Fin N) (a : (gl N).envelopingAlgebra ℂ) :
    functional (gl N) (entry i j) a = lift (gl N) ℂ (lieVectorRep N) a i j := by
  change (lift (gl N) ℂ (lieVectorRep N) a).mulVec (Pi.single j 1) i = _
  rw [Matrix.mulVec_single_one]
  rfl

/-- The subalgebra generated by the Cartan subalgebra and the elements `x p`. -/
abbrev borelAlgebra (x : Fin (N - 1) → (gl N).lieAlgebra ℂ) :
    Subalgebra ℂ ((gl N).envelopingAlgebra ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun μ => ι (gl N) ℂ (lieAlgebra.h (gl N) ℂ μ)) ∪
    Set.range fun p => ι (gl N) ℂ (x p))

/-- The matrices of the points of a Borel subgroup are triangular. -/
theorem blockTriangular_toMatrix {α : Type*} [LinearOrder α] {b : Fin N → α}
    {x : Fin (N - 1) → (gl N).lieAlgebra ℂ} (hx : ∀ p, (lieVectorRep N (x p)).BlockTriangular b)
    {y : Points ℂ (ClassicalFunctions (gl N)) ℂ} (hy : IsPointOf (borelAlgebra x) y) :
    (toMatrix y).BlockTriangular b := by
  have h : ∀ a ∈ borelAlgebra x, (lift (gl N) ℂ (lieVectorRep N) a).BlockTriangular b := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with ⟨μ, rfl⟩ | ⟨p, rfl⟩
      · simp only [lift_ι, lieVectorRep_h]
        exact Matrix.blockTriangular_diagonal _
      · simp only [lift_ι]
        exact hx p
    | algebraMap c =>
      rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal]
      exact Matrix.blockTriangular_diagonal _
    | add u v _ _ hu hv => rw [map_add]; exact hu.add hv
    | mul u v _ _ hu hv => rw [map_mul]; exact hu.mul hv
  exact fun i j hij => hy _ fun a ha => by rw [functional_entry]; exact h a ha hij

/-- A diagonal matrix as a point of the torus. -/
theorem exists_toMatrix_eq_diagonal (t : Fin N → ℂ) (ht : ∀ i, t i ≠ 0) :
    ∃ y : Points ℂ (ClassicalFunctions (gl N)) ℂ, (∀ x, IsPointOf (borelAlgebra x) y) ∧
      toMatrix y = Matrix.diagonal t := by
  obtain ⟨y, hy, hy'⟩ := exists_torusPoint (gl N) (fun w => ∏ i, t i ^ w i) (by simp)
    (fun v w => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => zpow_add₀ (ht i) _ _)
  refine ⟨y, fun x => hy _ fun μ => Algebra.subset_adjoin (.inl ⟨μ, rfl⟩), ?_⟩
  ext i j
  refine (hy' (vector N) _ _ (single_mem_weightSpace j) _).trans ?_
  change _ * (Pi.single j (1 : ℂ) : Fin N → ℂ) i = _
  rw [Fintype.prod_eq_single j fun k hk => by simp [hk]]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- An elementary matrix as a point of a one-parameter subgroup. -/
theorem exists_toMatrix_eq_transvection {x : Fin (N - 1) → (gl N).lieAlgebra ℂ} (p : Fin (N - 1))
    {β : Fin N → ℤ} (hβ : β ≠ 0)
    (hx : ∀ μ, ⁅lieAlgebra.h (gl N) ℂ μ, x p⁆ = (μ β : ℂ) • x p) {i j : Fin N} (hij : i ≠ j)
    (hp : lieVectorRep N (x p) = Matrix.single i j 1) (s : ℂ) :
    ∃ y : Points ℂ (ClassicalFunctions (gl N)) ℂ, IsPointOf (borelAlgebra x) y ∧
      toMatrix y = Matrix.transvection i j s := by
  obtain ⟨y, hy, hy'⟩ := exists_expPoint (x p) hβ hx s
  refine ⟨y, hy _ (Algebra.subset_adjoin (.inr ⟨p, rfl⟩)), ?_⟩
  ext k l
  refine (hy' (vector N) _ _ ?_).trans ?_
  · change vectorRep N _ (vectorRep N _ _) = 0
    rw [vectorRep_ι, vectorRep_ι, hp, Matrix.mulVec_mulVec,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.zero_mulVec]
  · change (Pi.single l (1 : ℂ) : Fin N → ℂ) k +
      s * vectorRep N (ι (gl N) ℂ (x p)) (Pi.single l 1) k = _
    rw [vectorRep_ι, hp, Matrix.mulVec_single_one, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Pi.single_apply]
    simp [Matrix.single_apply]

/-- Every invertible upper triangular matrix is that of a point of the Borel subgroup `B₊`. -/
theorem exists_toMatrix_eq_upper {U : Matrix (Fin N) (Fin N) ℂ} (hU : U.BlockTriangular id)
    (hdet : IsUnit U.det) :
    ∃ y : Points ℂ (ClassicalFunctions (gl N)) ℂ,
      IsPointOf (borelAlgebra (lieAlgebra.e (gl N) ℂ)) y ∧ toMatrix y = U := by
  refine mem_of_blockTriangular {M | ∃ y : Points ℂ (ClassicalFunctions (gl N)) ℂ,
      IsPointOf (borelAlgebra (lieAlgebra.e (gl N) ℂ)) y ∧ toMatrix y = M} ?_ (fun t ht => ?_)
    (fun p s => ?_) hU hdet
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x * y, hx.mul hy, toMatrix_mul x y⟩
  · obtain ⟨y, hy, h⟩ := exists_toMatrix_eq_diagonal t ht
    exact ⟨y, hy _, h⟩
  · exact exists_toMatrix_eq_transvection p (root_gl_ne_zero p)
      (fun μ => lieAlgebra.lie_h_e (gl N) ℂ μ p) (lowIndex_ne_highIndex p) (lieVectorRep_e N p) s

/-- Every invertible lower triangular matrix is that of a point of the Borel subgroup `B₋`. -/
theorem exists_toMatrix_eq_lower {L : Matrix (Fin N) (Fin N) ℂ}
    (hL : L.BlockTriangular OrderDual.toDual) (hdet : IsUnit L.det) :
    ∃ y : Points ℂ (ClassicalFunctions (gl N)) ℂ,
      IsPointOf (borelAlgebra (lieAlgebra.f (gl N) ℂ)) y ∧ toMatrix y = L := by
  refine mem_of_blockTriangular {M | ∃ y : Points ℂ (ClassicalFunctions (gl N)) ℂ,
      IsPointOf (borelAlgebra (lieAlgebra.f (gl N) ℂ)) y ∧ toMatrix y = M.transpose} ?_
    (fun t ht => ?_) (fun p s => ?_) (U := L.transpose) hL.transpose
    (by rwa [Matrix.det_transpose])
  · rintro A ⟨x, hx, hA⟩ B ⟨y, hy, hB⟩
    exact ⟨y * x, hy.mul hx, by rw [toMatrix_mul, hA, hB, Matrix.transpose_mul]⟩
  · obtain ⟨y, hy, h⟩ := exists_toMatrix_eq_diagonal t ht
    exact ⟨y, hy _, by rw [h, Matrix.diagonal_transpose]⟩
  · obtain ⟨y, hy, h⟩ := exists_toMatrix_eq_transvection p (neg_ne_zero.2 (root_gl_ne_zero p))
      (fun μ => by rw [lieAlgebra.lie_h_f, map_neg, Int.cast_neg, neg_smul])
      (lowIndex_ne_highIndex p).symm (lieVectorRep_f N p) s
    exact ⟨y, hy, by
      rw [h, Matrix.transvection, Matrix.transvection, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_single]⟩

end Borel

end FurtherTheorems.PuncturedSurface.OpenCell

end
