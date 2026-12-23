/-
The corner blocks of a reflection matrix.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Triangular
import Canon.Lemmas.ShortProofs.QuiverFinite.InverseEntries
import Canon.Lemmas.ShortProofs.QuiverFinite.ReflectionPowerEntry

/-!
# The corner blocks of a reflection matrix

The lower right block of a reflection matrix `A` is a reflection matrix, and its matrix of `ℓ`-th
powers is the block of that of `A`.  So the lower right corner blocks of `A` are invertible if
those of its matrix of `ℓ`-th powers are.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FurtherTheory.QuiverAzumaya

open Matrix TensorProduct QuantumGroup QuantumGroup.QuiverFrobenius ShortProofs.QuiverFinite
open scoped Kronecker

variable {k : Type*} [Field k] {q : kˣ} {N : ℕ} {B : Type*} [Ring B] [Algebra k B]

section Reflection

/-- A sum over an injective family of indices is the whole sum if the other terms vanish. -/
theorem submatrix_mul_of_forall {ι κ : Type*} [Fintype ι] [Fintype κ] {f : κ → ι}
    (hf : Function.Injective f) {X Y : Matrix ι ι B}
    (h : ∀ a b z, z ∉ Set.range f → X (f a) z * Y z (f b) = 0) :
    (X * Y).submatrix f f = X.submatrix f f * Y.submatrix f f := by
  ext a b
  rw [submatrix_apply, Matrix.mul_apply, Matrix.mul_apply]
  exact (Fintype.sum_of_injective f hf _ _ (h a b) fun _ => rfl).symm

/-- An entry of a product vanishes if every term does. -/
theorem mul_apply_eq_zero {ι : Type*} [Fintype ι] {X Y : Matrix ι ι B} {x y : ι}
    (h : ∀ w, X x w = 0 ∨ Y w y = 0) : (X * Y) x y = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  rcases h w with h | h <;> simp [h]

/-- The inclusion of the pairs of indices of the block. -/
abbrev pairSucc (x : Fin N × Fin N) : Fin (N + 1) × Fin (N + 1) := (x.1.succ, x.2.succ)

/-- The inclusion is injective. -/
theorem pairSucc_injective : Function.Injective (pairSucc (N := N)) := fun _ _ h =>
  Prod.ext (Fin.succ_injective _ (congrArg Prod.fst h))
    (Fin.succ_injective _ (congrArg Prod.snd h))

/-- A pair of indices outside the block has a zero. -/
theorem eq_zero_of_notMem_range {z : Fin (N + 1) × Fin (N + 1)} (h : z ∉ Set.range pairSucc) :
    z.1 = 0 ∨ z.2 = 0 := by
  by_contra! h'
  obtain ⟨a, ha⟩ := Fin.exists_succ_eq.2 h'.1
  obtain ⟨b, hb⟩ := Fin.exists_succ_eq.2 h'.2
  exact h ⟨(a, b), Prod.ext ha hb⟩

/-- The entries of the R-matrix between a pair in the block and one outside vanish. -/
theorem glRMatrix_pairSucc {z : Fin (N + 1) × Fin (N + 1)} (h : z ∉ Set.range pairSucc)
    (a : Fin N × Fin N) :
    glRMatrix q (N + 1) (pairSucc a) z = 0 ∧ glRMatrix q (N + 1) z (pairSucc a) = 0 := by
  have h₁ : z ≠ pairSucc a := fun e => h ⟨a, e.symm⟩
  have h₂ : z ≠ Prod.swap (pairSucc a) := fun e => h ⟨a.swap, e.symm⟩
  have h₃ : pairSucc a ≠ Prod.swap z := fun e => h₂ (by rw [e, Prod.swap_swap])
  simp only [glRMatrix_apply_eq, if_neg h₁, if_neg h₁.symm, if_neg h₂, if_neg h₃, add_zero,
    and_self]

/-- The block of the R-matrix. -/
theorem glRMatrix_submatrix :
    (glRMatrix q (N + 1)).submatrix pairSucc pairSucc = glRMatrix q N := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [glRMatrix_apply_eq, glRDiag, glROff, Prod.swap]

variable {A : Matrix (Fin (N + 1)) (Fin (N + 1)) B}

/-- **The block of a reflection matrix is a reflection matrix.** -/
theorem isReflection_submatrix (hA : IsReflection q A) :
    IsReflection q (A.submatrix Fin.succ Fin.succ) := by
  have hf := pairSucc_injective (N := N)
  have hR : ∀ (a : Fin N × Fin N) z, z ∉ Set.range pairSucc →
      (rMat q (N + 1) : Matrix _ _ B) (pairSucc a) z = 0 ∧
        (rMat q (N + 1) : Matrix _ _ B) z (pairSucc a) = 0 := fun a z hz =>
    ⟨(congrArg (algebraMap k B) (glRMatrix_pairSucc hz a).1).trans (map_zero _),
      (congrArg (algebraMap k B) (glRMatrix_pairSucc hz a).2).trans (map_zero _)⟩
  have hS : ∀ (a : Fin N × Fin N) z, z ∉ Set.range pairSucc →
      (rMat21 q (N + 1) : Matrix _ _ B) (pairSucc a) z = 0 ∧
        (rMat21 q (N + 1) : Matrix _ _ B) z (pairSucc a) = 0 := fun a z hz =>
    hR a.swap z.swap fun ⟨b, hb⟩ => hz ⟨b.swap, congrArg Prod.swap hb⟩
  have eR : (rMat q (N + 1) : Matrix _ _ B).submatrix pairSucc pairSucc = rMat q N := by
    rw [rMat, Matrix.submatrix_map, glRMatrix_submatrix]
  have eS : (rMat21 q (N + 1) : Matrix _ _ B).submatrix pairSucc pairSucc = rMat21 q N :=
    congrArg (fun Z : Matrix _ _ B => Z.submatrix Prod.swap Prod.swap) eR
  have e₁ : (legOne A (N + 1)).submatrix pairSucc pairSucc =
      legOne (A.submatrix Fin.succ Fin.succ) N := by
    ext x y
    simp [kroneckerMap_apply, Matrix.one_apply]
  have e₂ : (legTwo (N + 1) A).submatrix pairSucc pairSucc =
      legTwo N (A.submatrix Fin.succ Fin.succ) := by
    ext x y
    simp [kroneckerMap_apply, Matrix.one_apply]
  have z₁ : (rMat21 q (N + 1) * legOne A (N + 1)).submatrix pairSucc pairSucc =
      rMat21 q N * legOne (A.submatrix Fin.succ Fin.succ) N := by
    rw [submatrix_mul_of_forall hf fun a b z hz => by rw [(hS a z hz).1, zero_mul], eS, e₁]
  have z₂ : (rMat q (N + 1) * legTwo (N + 1) A).submatrix pairSucc pairSucc =
      rMat q N * legTwo N (A.submatrix Fin.succ Fin.succ) := by
    rw [submatrix_mul_of_forall hf fun a b z hz => by rw [(hR a z hz).1, zero_mul], eR, e₂]
  have z₃ : (legTwo (N + 1) A * rMat21 q (N + 1)).submatrix pairSucc pairSucc =
      legTwo N (A.submatrix Fin.succ Fin.succ) * rMat21 q N := by
    rw [submatrix_mul_of_forall hf fun a b z hz => by rw [(hS b z hz).2, mul_zero], eS, e₂]
  have z₄ : (legOne A (N + 1) * rMat q (N + 1)).submatrix pairSucc pairSucc =
      legOne (A.submatrix Fin.succ Fin.succ) N * rMat q N := by
    rw [submatrix_mul_of_forall hf fun a b z hz => by rw [(hR b z hz).2, mul_zero], eR, e₁]
  have hR₀ : ∀ z w : Fin (N + 1) × Fin (N + 1), z.1 = 0 → w.1 ≠ 0 →
      (rMat q (N + 1) : Matrix _ _ B) z w = 0 := fun z w hz hw => by
    refine (congrArg (algebraMap k B) ?_).trans (map_zero _)
    rw [glRMatrix_apply_eq, if_neg fun e : w = z => hw (e ▸ hz), glROff, hz,
      if_neg (Fin.not_lt_zero _), ite_self, add_zero]
  have hS₀ : ∀ z w : Fin (N + 1) × Fin (N + 1), w.1 = 0 → z.1 ≠ 0 →
      (rMat21 q (N + 1) : Matrix _ _ B) z w = 0 := fun z w hw hz => by
    refine (congrArg (algebraMap k B) ?_).trans (map_zero _)
    rw [glRMatrix_apply_eq, if_neg fun e : w.swap = z.swap => hz (by
      rw [← hw, ← Prod.swap_injective e]), zero_add]
    refine ite_eq_right_iff.2 fun e => if_neg ?_
    have : z.2 = 0 := by
      rw [← hw]
      exact (congrArg Prod.snd e).symm
    simp [this]
  have h₁ : ∀ (a b : Fin N × Fin N) z, z ∉ Set.range pairSucc →
      (rMat21 q (N + 1) * legOne A (N + 1) : Matrix _ _ B) (pairSucc a) z *
        (rMat q (N + 1) * legTwo (N + 1) A : Matrix _ _ B) z (pairSucc b) = 0 := fun a b z hz => by
    by_cases h : z.2 = 0
    · refine (congrArg (· * _) (mul_apply_eq_zero fun w => ?_)).trans (zero_mul _)
      refine or_iff_not_imp_left.2 fun hw => (kronecker_one_apply A _ z).trans (if_neg ?_)
      obtain ⟨c, rfl⟩ : w ∈ Set.range pairSucc := not_not.1 fun h => hw (hS a w h).1
      rw [h]
      exact Fin.succ_ne_zero _
    · refine (congrArg (_ * ·) (mul_apply_eq_zero fun w => ?_)).trans (mul_zero _)
      refine or_iff_not_imp_right.2 fun hw => hR₀ z w ((eq_zero_of_notMem_range hz).resolve_right h)
        fun h₀ => hw ((one_kronecker_apply A w _).trans (if_neg ?_))
      rw [h₀]
      exact (Fin.succ_ne_zero _).symm
  have h₂ : ∀ (a b : Fin N × Fin N) z, z ∉ Set.range pairSucc →
      (legTwo (N + 1) A * rMat21 q (N + 1) : Matrix _ _ B) (pairSucc a) z *
        (legOne A (N + 1) * rMat q (N + 1) : Matrix _ _ B) z (pairSucc b) = 0 := fun a b z hz => by
    by_cases h : z.1 = 0
    · refine (congrArg (· * _) (mul_apply_eq_zero fun w => ?_)).trans (zero_mul _)
      refine or_iff_not_imp_left.2 fun hw => hS₀ w z h fun h₀ =>
        hw ((one_kronecker_apply A _ w).trans (if_neg ?_))
      rw [h₀]
      exact Fin.succ_ne_zero _
    · refine (congrArg (_ * ·) (mul_apply_eq_zero fun w => ?_)).trans (mul_zero _)
      refine or_iff_not_imp_right.2 fun hw => (kronecker_one_apply A z w).trans (if_neg ?_)
      obtain ⟨c, rfl⟩ : w ∈ Set.range pairSucc := not_not.1 fun h => hw (hR b w h).2
      rw [(eq_zero_of_notMem_range hz).resolve_left h]
      exact (Fin.succ_ne_zero _).symm
  have key := congrArg (fun Z : Matrix _ _ B => Z.submatrix pairSucc pairSucc) hA
  rw [Matrix.mul_assoc (rMat21 q (N + 1) * legOne A (N + 1)),
    Matrix.mul_assoc (legTwo (N + 1) A * rMat21 q (N + 1)), submatrix_mul_of_forall hf h₁,
    submatrix_mul_of_forall hf h₂, z₁, z₂, z₃, z₄] at key
  rw [IsReflection]
  simpa only [Matrix.mul_assoc] using key

end Reflection

section Plane

variable (q N) in
/-- The quantum plane without its first coordinate. -/
def planeTail : PlaneAlgebra q (N + 1) →ₐ[k] PlaneAlgebra q N :=
  planeLift (Matrix.of fun _ => Fin.cons 0 (planeGen q N 0)) fun j l hjl => by
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hjl)
    induction j using Fin.cases with
    | zero => simp
    | succ j => exact isPlane_planeGen q j l (Fin.succ_lt_succ_iff.1 hjl)

/-- The first coordinate is removed. -/
@[simp]
theorem planeTail_gen_zero : planeTail q N (planeGen q (N + 1) 0 0) = 0 := by
  simp [planeTail]

/-- The other coordinates remain. -/
@[simp]
theorem planeTail_gen_succ (i : Fin N) :
    planeTail q N (planeGen q (N + 1) 0 i.succ) = planeGen q N 0 i := by
  simp [planeTail]

/-- The degree is kept. -/
theorem planeTail_mem_planeDeg {n : ℕ} {p : PlaneAlgebra q (N + 1)} (hp : p ∈ planeDeg q n) :
    planeTail q N p ∈ planeDeg q n := by
  refine planeDeg_induction q (P := fun n => (planeDeg q n).comap (planeTail q N).toLinearMap)
    ?_ (fun n j f hf => ?_) n hp
  · simpa using one_mem_planeDeg q
  · simp only [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul] at hf ⊢
    induction j using Fin.cases with
    | zero => simp
    | succ j => simpa using gen_mul_mem_planeDeg q j hf

/-- The inverse twisting operators are lower triangular. -/
theorem planePsiInv_eq_zero {e j : Fin N} (h : e < j) (p : PlaneAlgebra q N) :
    planePsiInv q N true e j p = 0 := by
  suffices ∀ j, e < j → planePsiInv q N true e j p = 0 from this j h
  refine plane_induction (p :=
    { carrier := {p | ∀ j, e < j → planePsiInv q N true e j p = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun hu hv j h => by rw [map_add, hu j h, hv j h, add_zero]
      smul_mem' := fun t _ hu j h => by rw [map_smul, hu j h, smul_zero] }) ?_ (fun l f hf => ?_) p
  · intro j h
    rw [planePsiInv_one, Matrix.one_apply_ne h.ne]
  · intro j h
    rw [planePsiInv_gen_mul, hf j h, mul_zero, smul_zero, zero_add, glROff]
    split_ifs with hjl
    · rw [hf l (h.trans hjl), mul_zero, smul_zero]
    · rw [zero_smul]

/-- The inverse twisting operators of the smaller plane. -/
theorem planeTail_planePsiInv (e j : Fin N) (p : PlaneAlgebra q (N + 1)) :
    planeTail q N (planePsiInv q (N + 1) true e.succ j.succ p) =
      planePsiInv q N true e j (planeTail q N p) := by
  revert j
  refine plane_induction (p :=
    { carrier := {p | ∀ j : Fin N, planeTail q N (planePsiInv q (N + 1) true e.succ j.succ p) =
        planePsiInv q N true e j (planeTail q N p)}
      zero_mem' := fun _ => by simp
      add_mem' := fun hu hv j => by rw [map_add, map_add, map_add, map_add, hu j, hv j]
      smul_mem' := fun t _ hu j => by rw [map_smul, map_smul, map_smul, map_smul, hu j] })
    ?_ (fun l f hf => ?_) p
  · intro j
    rw [planePsiInv_one, map_one, planePsiInv_one]
    by_cases h : e = j <;> simp [Matrix.one_apply, h]
  · intro j
    rw [planePsiInv_gen_mul]
    induction l using Fin.cases with
    | zero => simp [glROff]
    | succ l =>
      have hf' : ∀ j : Fin N, planeTail q N (planePsiInv q (N + 1) true e.succ j.succ f) =
        planePsiInv q N true e j (planeTail q N f) := hf
      simp only [map_add, map_smul, map_mul, planeTail_gen_succ, planePsiInv_gen_mul, hf']
      simp [glRDiag, glROff]

variable (A : Matrix (Fin (N + 1)) (Fin (N + 1)) B)

/-- The row of the model of the block. -/
theorem planeTail_modelRow (j : Fin N) {n : ℕ} {y : PlaneAlgebra q (N + 1) ⊗[k] B}
    (hy : y ∈ tensorDeg q (N + 1) B n) :
    LinearMap.rTensor B (planeTail q N).toLinearMap (modelRow false A 0 j.succ y) =
      modelRow false (A.submatrix Fin.succ Fin.succ) 0 j
        (LinearMap.rTensor B (planeTail q N).toLinearMap y) := by
  obtain ⟨y, rfl⟩ := hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul p x =>
    simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply, AlgHom.toLinearMap_apply]
    rw [modelRow_tmul false A _ p.2 x, modelRow_tmul false _ _ (planeTail_mem_planeDeg p.2) x]
    simp [Fin.sum_univ_succ, planePsiInv_eq_zero (Fin.succ_pos j), planeTail_planePsiInv]

/-- The powers of the row of the model of the block. -/
theorem planeTail_modelRow_pow (j : Fin N) (n : ℕ) :
    LinearMap.rTensor B (planeTail q N).toLinearMap
        ((modelRow false A 0 j.succ ^ n) (1 ⊗ₜ 1)) =
      (modelRow false (A.submatrix Fin.succ Fin.succ) 0 j ^ n) (1 ⊗ₜ 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, planeTail_modelRow A j (pow_mem_tensorDeg false A _ n), ih,
      pow_succ', Module.End.mul_apply]

/-- **The matrix of `ℓ`-th powers of the block.** -/
theorem modelRow_pow_submatrix {ℓ : ℕ} (hℓ : ℓ ≠ 0) {T : Matrix (Fin (N + 1)) (Fin (N + 1)) B}
    (h : ∀ j, (modelRow (q := q) false A 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q (N + 1) 0 i ^ ℓ) ⊗ₜ[k] T i j) (j : Fin N) :
    (modelRow (q := q) false (A.submatrix Fin.succ Fin.succ) 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] T.submatrix Fin.succ Fin.succ i j := by
  rw [← planeTail_modelRow_pow, h, map_sum, Fin.sum_univ_succ]
  simp [zero_pow hℓ]

end Plane

/-- **The corner blocks of a reflection matrix are invertible** if those of its matrix of `ℓ`-th
powers are invertible scalar matrices. -/
theorem hasCorners_of_modelRow_pow [IsStablyFiniteRing B] {ℓ : ℕ} (hq : IsPrimitiveRoot (q : k) ℓ)
    (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) {A : Matrix (Fin N) (Fin N) B} (hA : IsReflection q A)
    {T : Matrix (Fin N) (Fin N) k} (hT : HasCorners T)
    (h : ∀ j, (modelRow (q := q) false A 0 j ^ ℓ) (1 ⊗ₜ 1) =
      ∑ i, (planeGen q N 0 i ^ ℓ) ⊗ₜ[k] algebraMap k B (T i j)) : HasCorners A := by
  induction N with
  | zero => trivial
  | succ N ih =>
    refine ⟨?_, ih (isReflection_submatrix hA) hT.2
      (modelRow_pow_submatrix A hℓ.pos.ne' (T := T.map (algebraMap k B)) h)⟩
    obtain ⟨⟨U, rfl⟩, -⟩ := hT
    obtain ⟨F, hF⟩ := exists_left_inverse hq hℓ hℓ1 hA (T := U.val.map (algebraMap k B))
      (T' := (U⁻¹).val.map (algebraMap k B)) (fun a b x => Algebra.commutes _ x)
      (fun a b x => Algebra.commutes _ x)
      (by rw [← Matrix.map_mul, U.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← Matrix.map_mul, U.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]) h
    exact ⟨⟨A, F, mul_eq_one_comm.1 hF, hF⟩, rfl⟩

end FurtherTheory.QuiverAzumaya

end
