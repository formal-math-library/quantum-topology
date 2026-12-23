import Canon.Lemmas.BMW.MinusForm
import Canon.Lemmas.Links3.Kauffman.Matrices
import Canon.Lemmas.YangBaxter.SiteOperator
import Mathlib.LinearAlgebra.TensorProduct.Matrix

/-!
# A tensor model of the Kauffman skein relations on tensor powers

For a tensor model on the module `V` with basis `b`, the crossing and the cap followed by the cup
act on two neighbouring factors of a tensor power of `V`.  These operators satisfy the relations of
the Birman–Murakami–Wenzl algebra (`Published3.KauffmanMatrices.relations`).
-/

open TensorProduct
open scoped Kronecker

namespace Published3

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Type*}
  [AddCommGroup V] [Module k V] (b : Module.Basis ι k V)

/-- The operator on the tensor square of `V` with a given matrix. -/
noncomputable def squareOp : Matrix (ι × ι) (ι × ι) k ≃ₐ[k] Module.End k (V ⊗[k] V) :=
  Matrix.toLinAlgEquiv (b.tensorProduct b)

/-- The operator on the tensor cube of `V` with a given matrix. -/
noncomputable def cubeOp :
    Matrix ((ι × ι) × ι) ((ι × ι) × ι) k ≃ₐ[k] Module.End k ((V ⊗[k] V) ⊗[k] V) :=
  Matrix.toLinAlgEquiv ((b.tensorProduct b).tensorProduct b)

/-- An operator on the first two factors of the tensor cube. -/
theorem rTensor_squareOp (A : Matrix (ι × ι) (ι × ι) k) :
    LinearMap.rTensor V (squareOp b A) = cubeOp b (onFirstTwo A) := by
  have h := Matrix.toLin_kronecker (b.tensorProduct b) b (b.tensorProduct b) b A (1 : Matrix ι ι k)
  rw [Matrix.toLin_one] at h
  exact h.symm

/-- The matrix of `1 ⊗ M`, moved past the associativity isomorphism. -/
theorem one_kronecker_mul_submatrix (A : Matrix (ι × ι) (ι × ι) k) :
    ((1 : Matrix ι ι k) ⊗ₖ A) * (1 : Matrix _ _ k).submatrix id (Equiv.prodAssoc ι ι ι) =
      (1 : Matrix _ _ k).submatrix id (Equiv.prodAssoc ι ι ι) * onLastTwo A := by
  have h1 := Matrix.submatrix_mul_equiv (1 : Matrix (ι × ι × ι) (ι × ι × ι) k)
    ((1 : Matrix ι ι k) ⊗ₖ A) id (Equiv.prodAssoc ι ι ι) (Equiv.prodAssoc ι ι ι)
  have h2 := Matrix.submatrix_mul_equiv ((1 : Matrix ι ι k) ⊗ₖ A)
    (1 : Matrix (ι × ι × ι) (ι × ι × ι) k) id (Equiv.refl _) (Equiv.prodAssoc ι ι ι)
  rw [one_mul] at h1
  rw [mul_one] at h2
  exact h2.trans h1.symm

/-- An operator on the last two factors of the tensor cube. -/
theorem lTensorAssoc_squareOp (A : Matrix (ι × ι) (ι × ι) k) :
    YangBaxter.lTensorAssoc k V (squareOp b A) = cubeOp b (onLastTwo A) := by
  have h : LinearMap.lTensor V (squareOp b A) ∘ₗ (TensorProduct.assoc k V V V).toLinearMap =
      (TensorProduct.assoc k V V V).toLinearMap ∘ₗ cubeOp b (onLastTwo A) := by
    apply (LinearMap.toMatrix ((b.tensorProduct b).tensorProduct b)
      (b.tensorProduct (b.tensorProduct b))).injective
    have h1 : LinearMap.toMatrix (b.tensorProduct b) (b.tensorProduct b) (squareOp b A) = A :=
      LinearMap.toMatrix_toLin _ _ _
    have h2 : LinearMap.toMatrix ((b.tensorProduct b).tensorProduct b)
        ((b.tensorProduct b).tensorProduct b) (cubeOp b (onLastTwo A)) = onLastTwo A :=
      LinearMap.toMatrix_toLin _ _ _
    rw [LinearMap.toMatrix_comp _ (b.tensorProduct (b.tensorProduct b)) _,
      LinearMap.toMatrix_comp _ ((b.tensorProduct b).tensorProduct b) _,
      TensorProduct.toMatrix_assoc, LinearMap.lTensor, TensorProduct.toMatrix_map,
      LinearMap.toMatrix_id, h1, h2]
    exact one_kronecker_mul_submatrix A
  rw [YangBaxter.lTensorAssoc, h, ← LinearMap.comp_assoc]
  simp

section Triple

variable [Module.Free k V] [Module.Finite k V] {n : ℕ} {i j : Fin (n - 1)} (h : i.val + 1 = j.val)

/-- The operator on three neighbouring factors of a tensor power of `V`, for its matrix on the
tensor cube. -/
noncomputable def tripleOp :
    Matrix ((ι × ι) × ι) ((ι × ι) × ι) k →ₐ[k] Module.End k (⨂[k]^n V) :=
  (YangBaxter.threeSite (k := k) (V := V) (i := (⟨i.val, by omega⟩ : Fin n))
    (j := (⟨i.val + 1, by omega⟩ : Fin n)) (l := (⟨i.val + 2, by omega⟩ : Fin n))
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).comp
    (cubeOp b).toAlgHom

/-- An operator on the first two of three neighbouring factors. -/
theorem tripleOp_onFirstTwo (A : Matrix (ι × ι) (ι × ι) k) :
    tripleOp b h (onFirstTwo A) = YangBaxter.adjacentSite k V n i (squareOp b A) := by
  have h1 := YangBaxter.threeSite_rTensor (k := k) (V := V) (i := (⟨i.val, by omega⟩ : Fin n))
    (j := (⟨i.val + 1, by omega⟩ : Fin n)) (l := (⟨i.val + 2, by omega⟩ : Fin n))
    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (squareOp b A)
  rw [rTensor_squareOp] at h1
  exact h1

/-- An operator on the last two of three neighbouring factors. -/
theorem tripleOp_onLastTwo (A : Matrix (ι × ι) (ι × ι) k) :
    tripleOp b h (onLastTwo A) = YangBaxter.adjacentSite k V n j (squareOp b A) := by
  have h1 := YangBaxter.threeSite_lTensorAssoc (k := k) (V := V)
    (i := (⟨i.val, by omega⟩ : Fin n)) (j := (⟨i.val + 1, by omega⟩ : Fin n))
    (l := (⟨i.val + 2, by omega⟩ : Fin n)) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    (by simp [Fin.ext_iff]) (squareOp b A)
  rw [lTensorAssoc_squareOp] at h1
  refine h1.trans ?_
  unfold YangBaxter.adjacentSite
  congr 2 <;> simp [← h]

end Triple

namespace KauffmanMatrices

variable {z : k} {r : kˣ} (M : KauffmanMatrices z r ι) [Module.Free k V] [Module.Finite k V]
  (n : ℕ)

/-- The crossing on two neighbouring factors of a tensor power of `V`. -/
noncomputable def siteCrossing (i : Fin (n - 1)) : (Module.End k (⨂[k]^n V))ˣ :=
  Units.map ((YangBaxter.adjacentSite k V n i).comp (squareOp b).toAlgHom : _ →* _) M.crossing

/-- The cap followed by the cup on two neighbouring factors of a tensor power of `V`. -/
noncomputable def siteCupCap (i : Fin (n - 1)) : Module.End k (⨂[k]^n V) :=
  YangBaxter.adjacentSite k V n i (squareOp b M.cupCap)

variable {n}

/-- The crossing on two neighbouring factors, by its matrix. -/
theorem siteCrossing_val (i : Fin (n - 1)) : (M.siteCrossing b n i).val =
    YangBaxter.adjacentSite k V n i (squareOp b M.crossing.val) :=
  rfl

/-- The inverse crossing on two neighbouring factors, by its matrix. -/
theorem siteCrossing_inv (i : Fin (n - 1)) : (M.siteCrossing b n i)⁻¹.val =
    YangBaxter.adjacentSite k V n i (squareOp b M.crossing⁻¹.val) :=
  rfl

/-- The crossings at two neighbouring places, as operators of three neighbouring factors. -/
theorem siteCrossing_eq {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    (M.siteCrossing b n i).val = tripleOp b h (onFirstTwo M.crossing.val) ∧
      (M.siteCrossing b n j).val = tripleOp b h (onLastTwo M.crossing.val) :=
  ⟨(tripleOp_onFirstTwo b h _).symm, (tripleOp_onLastTwo b h _).symm⟩

/-- The operators cap followed by cup at two neighbouring places, as operators of three neighbouring
factors. -/
theorem siteCupCap_eq {i j : Fin (n - 1)} (h : i.val + 1 = j.val) :
    M.siteCupCap b n i = tripleOp b h (onFirstTwo M.cupCap) ∧
      M.siteCupCap b n j = tripleOp b h (onLastTwo M.cupCap) :=
  ⟨(tripleOp_onFirstTwo b h _).symm, (tripleOp_onLastTwo b h _).symm⟩

/-- Two places at distance one are neighbours, in one of the two orders. -/
theorem neighbour {i j : Fin (n - 1)} (h : Nat.dist i.val j.val = 1) :
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  rcases le_total i.val j.val with hij | hij
  · rw [Nat.dist_eq_sub_of_le hij] at h
    omega
  · rw [Nat.dist_eq_sub_of_le_right hij] at h
    omega

/-- The crossings and the operators cap followed by cup satisfy the relations of the
Birman–Murakami–Wenzl algebra. -/
theorem relations : BWMAlgebra.Relations r (M.cap ⬝ᵥ M.cup) (-z) (M.siteCrossing b n)
    (M.siteCupCap b n) where
  e_mul_e i := by
    rw [siteCupCap, ← map_mul, ← map_mul, M.cupCap_mul_cupCap, map_smul, map_smul]
  braid i j h := by
    rw [(M.siteCrossing_eq b h).1, (M.siteCrossing_eq b h).2, ← map_mul, ← map_mul, M.braid,
      map_mul, map_mul]
  g_comm i j h := (YangBaxter.adjacentSite_commute h _ _).eq
  g_e_comm i j h := by
    rcases le_total i.val j.val with hij | hij
    · rw [Nat.dist_eq_sub_of_le hij] at h
      exact (YangBaxter.adjacentSite_commute (by omega) _ _).eq
    · rw [Nat.dist_eq_sub_of_le_right hij] at h
      exact (YangBaxter.adjacentSite_commute (by omega) _ _).eq.symm
  e_comm i j h := (YangBaxter.adjacentSite_commute h _ _).eq
  e_e_e i j h := by
    rcases neighbour h with h | h
    · rw [(M.siteCupCap_eq b h).1, (M.siteCupCap_eq b h).2, ← map_mul, ← map_mul,
        M.cupCap_first_last_first]
    · rw [(M.siteCupCap_eq b h).1, (M.siteCupCap_eq b h).2, ← map_mul, ← map_mul,
        M.cupCap_last_first_last]
  g_g_e i j h := by
    rcases neighbour h with h | h
    · rw [(M.siteCupCap_eq b h).1, (M.siteCupCap_eq b h).2, (M.siteCrossing_eq b h).1,
        (M.siteCrossing_eq b h).2, ← map_mul, ← map_mul, ← map_mul,
        M.crossing_crossing_cupCap_first]
    · rw [(M.siteCupCap_eq b h).1, (M.siteCupCap_eq b h).2, (M.siteCrossing_eq b h).1,
        (M.siteCrossing_eq b h).2, ← map_mul, ← map_mul, ← map_mul,
        M.crossing_crossing_cupCap_last]
  e_g_g i j h := by
    rcases neighbour h with h | h
    · rw [(M.siteCupCap_eq b h).1, (M.siteCupCap_eq b h).2, (M.siteCrossing_eq b h).1,
        (M.siteCrossing_eq b h).2, ← map_mul, ← map_mul, ← map_mul,
        M.cupCap_crossing_crossing_first]
    · rw [(M.siteCupCap_eq b h).1, (M.siteCupCap_eq b h).2, (M.siteCrossing_eq b h).1,
        (M.siteCrossing_eq b h).2, ← map_mul, ← map_mul, ← map_mul,
        M.cupCap_crossing_crossing_last]
  skein i := by
    have h1 : M.crossing.val - M.crossing⁻¹.val = (-z) • (M.cupCap - 1) := by
      rw [M.skein, cupCap, neg_smul, ← smul_neg, neg_sub]
    have h2 := congrArg (fun X => YangBaxter.adjacentSite k V n i (squareOp b X)) h1
    simp only [map_sub, map_smul, map_one] at h2
    exact h2
  g_mul_e i := by
    rw [siteCrossing_val, siteCupCap, ← map_mul, ← map_mul, M.crossing_mul_cupCap, map_smul,
      map_smul]
  e_mul_g i := by
    rw [siteCrossing_val, siteCupCap, ← map_mul, ← map_mul, M.cupCap_mul_crossing, map_smul,
      map_smul]
  e_g_e i j h := by
    rcases neighbour h with h | h
    · rw [(M.siteCupCap_eq b h).1, (M.siteCrossing_eq b h).2, ← map_mul, ← map_mul,
        M.cupCap_crossing_cupCap_first, map_smul]
    · rw [(M.siteCupCap_eq b h).2, (M.siteCrossing_eq b h).1, ← map_mul, ← map_mul,
        M.cupCap_crossing_cupCap_last, map_smul]

end KauffmanMatrices

end Published3
