/-
Matrices with a wrong exchange relation exist over the zero ring alone.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.GlBraiding

/-!
# The place of the R-matrices in the exchange relation of a handle

The matrices `A`, `B` of the two loops of a handle satisfy `A_V R B_W = R B_W R₂₁ A_V R`.  With `R`
in place of `R₂₁` the relation does not agree with the fusion `A_(V ⊗ W) = R⁻¹ A_V R A_W`.

* `FurtherNotions.WrongRelation.HasWrongExchange.mul`: together they give a linear relation on the
  entries of `A`.
* `FurtherNotions.WrongRelation.HasWrongExchange.subsingleton`: for `GL₂` and `q² ≠ 1` such matrices
  exist over the zero ring alone.
-/

open CategoryTheory MonoidalCategory QuantumGroup ChainFactorization TensorProduct ShortProofs

noncomputable section

namespace FurtherNotions.WrongRelation

open FurtherNotions.ModuliAlgebra

/-- The relation that the exchange with `R` and the fusion imply, in a group. -/
theorem group_exchange {X : Type*} [Group X] {r₁₂ r₁₃ r₂₃ a₁ a₂ b : X}
    (hr : r₁₂ * r₁₃ * r₂₃ = r₂₃ * r₁₃ * r₁₂) (h₁ : a₁ * r₂₃ = r₂₃ * a₁) (h₂ : a₂ * r₁₃ = r₁₃ * a₂)
    (h₃ : r₁₂ * b = b * r₁₂) (h₁₃ : a₁ * r₁₃ * b = r₁₃ * b * r₁₃ * a₁ * r₁₃)
    (h₂₃ : a₂ * r₂₃ * b = r₂₃ * b * r₂₃ * a₂ * r₂₃)
    (h : r₁₂⁻¹ * a₁ * r₁₂ * a₂ * (r₁₃ * r₂₃) * b =
      r₁₃ * r₂₃ * b * (r₁₃ * r₂₃) * (r₁₂⁻¹ * a₁ * r₁₂ * a₂) * (r₁₃ * r₂₃)) :
    r₁₃ * a₁ * (r₁₃ * r₁₂ * r₂₃) = r₂₃ * r₁₃ * a₁ * (r₁₂ * r₁₃) := by
  have hr' : r₁₃ * r₂₃ * r₁₂⁻¹ = r₁₂⁻¹ * r₂₃ * r₁₃ := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, hr,
      mul_assoc]
  have h₃' : r₁₂⁻¹ * b = b * r₁₂⁻¹ := ((Commute.inv_left (show Commute r₁₂ b from h₃))).eq
  refine mul_left_cancel (a := r₁₃ * r₂₃ * b * r₁₂⁻¹) (mul_right_cancel (b := a₂ * r₂₃) ?_)
  calc _ = r₁₃ * r₂₃ * (r₁₂⁻¹ * b) * r₁₃ * a₁ * r₁₃ * r₁₂ * r₂₃ * a₂ * r₂₃ := by
        rw [h₃']; simp only [mul_assoc]
    _ = r₁₂⁻¹ * r₂₃ * (r₁₃ * b * r₁₃ * a₁ * r₁₃) * r₁₂ * r₂₃ * a₂ * r₂₃ := by
        rw [← mul_assoc _ r₁₂⁻¹ b, hr']; simp only [mul_assoc]
    _ = r₁₂⁻¹ * (r₂₃ * a₁) * r₁₃ * (b * r₁₂) * r₂₃ * a₂ * r₂₃ := by
        rw [← h₁₃]; simp only [mul_assoc]
    _ = r₁₂⁻¹ * a₁ * (r₂₃ * r₁₃ * r₁₂) * b * r₂₃ * a₂ * r₂₃ := by
        rw [← h₁, ← h₃]; simp only [mul_assoc]
    _ = r₁₂⁻¹ * a₁ * r₁₂ * r₁₃ * (r₂₃ * b * r₂₃ * a₂ * r₂₃) := by
        rw [← hr]; simp only [mul_assoc]
    _ = r₁₂⁻¹ * a₁ * r₁₂ * (r₁₃ * a₂) * r₂₃ * b := by rw [← h₂₃]; simp only [mul_assoc]
    _ = r₁₂⁻¹ * a₁ * r₁₂ * a₂ * (r₁₃ * r₂₃) * b := by rw [← h₂]; simp only [mul_assoc]
    _ = r₁₃ * r₂₃ * b * (r₁₃ * r₂₃ * r₁₂⁻¹) * a₁ * r₁₂ * (a₂ * r₁₃) * r₂₃ := by
        rw [h]; simp only [mul_assoc]
    _ = _ := by rw [hr', h₂]; simp only [mul_assoc]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q)
  (V : FreeLusztigRep G ℂ q) {A : Type*} [Ring A] [Algebra ℂ A]

section Legs

variable {V} (m : Module.End ℂ V.obj.V ⊗[ℂ] A)

/-- A matrix on the first or the second factor of the first two of three factors is the matrix on
the first or the second of the three. -/
theorem mat_p12_factor :
    Slot.mat A (Slot.p12 ℂ V.obj.V V.obj.V V.obj.V) (leftFactor V.obj.V m) =
        Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V) m ∧
      Slot.mat A (Slot.p12 ℂ V.obj.V V.obj.V V.obj.V) (rightFactor V.obj.V m) =
        Slot.mat A (Slot.s2 ℂ V.obj.V V.obj.V V.obj.V) m :=
  ⟨Slot.mat_mat _ _ m, Slot.mat_mat _ _ m⟩

/-- A matrix on the first or the second factor of the outer two of three factors is the matrix on
the first or the third of the three. -/
theorem mat_p13_factor :
    Slot.mat A (Slot.p13 ℂ V.obj.V V.obj.V V.obj.V) (leftFactor V.obj.V m) =
        Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V) m ∧
      Slot.mat A (Slot.p13 ℂ V.obj.V V.obj.V V.obj.V) (rightFactor V.obj.V m) =
        Slot.mat A (Slot.s3 ℂ V.obj.V V.obj.V V.obj.V) m := by
  rw [← Slot.p13_rTensor, ← Slot.p13_lTensor]
  exact ⟨Slot.mat_mat _ _ m, Slot.mat_mat _ _ m⟩

/-- A matrix on the first or the second factor of the last two of three factors is the matrix on the
second or the third of the three. -/
theorem mat_p23_factor :
    Slot.mat A (Slot.p23 ℂ V.obj.V V.obj.V V.obj.V) (leftFactor V.obj.V m) =
        Slot.mat A (Slot.s2 ℂ V.obj.V V.obj.V V.obj.V) m ∧
      Slot.mat A (Slot.p23 ℂ V.obj.V V.obj.V V.obj.V) (rightFactor V.obj.V m) =
        Slot.mat A (Slot.s3 ℂ V.obj.V V.obj.V V.obj.V) m := by
  rw [← Slot.p23_rTensor, ← Slot.p23_lTensor]
  exact ⟨Slot.mat_mat _ _ m, Slot.mat_mat _ _ m⟩

end Legs

/-- The R-matrix on the first two of three factors. -/
def r₁₂ : Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) :=
  Slot.p12 ℂ V.obj.V V.obj.V V.obj.V (rMatrix D V V)

/-- The R-matrix on the outer two of three factors. -/
def r₁₃ : Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) :=
  Slot.p13 ℂ V.obj.V V.obj.V V.obj.V (rMatrix D V V)

/-- The R-matrix on the last two of three factors. -/
def r₂₃ : Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) :=
  Slot.p23 ℂ V.obj.V V.obj.V V.obj.V (rMatrix D V V)

/-- Matrices `a` and `b` on `V`, with the fusion of `a`, that have on `V`, `V` and on `V ⊗ V`, `V`
the exchange relation of a handle with `R` in place of `R₂₁`. -/
structure HasWrongExchange (a b : (Module.End ℂ V.obj.V ⊗[ℂ] A)ˣ) : Prop where
  single : leftFactor V.obj.V a.1 * Slot.sc A (rMatrix D V V) * rightFactor V.obj.V b.1 =
    Slot.sc A (rMatrix D V V) * rightFactor V.obj.V b.1 * Slot.sc A (rMatrix D V V) *
      leftFactor V.obj.V a.1 * Slot.sc A (rMatrix D V V)
  double : Slot.mat A (Slot.p12 ℂ V.obj.V V.obj.V V.obj.V)
        (Slot.sc A (rMatrixInv D V V) * leftFactor V.obj.V a.1 * Slot.sc A (rMatrix D V V) *
          rightFactor V.obj.V a.1) *
      Slot.sc A (r₁₃ D V * r₂₃ D V) * Slot.mat A (Slot.s3 ℂ V.obj.V V.obj.V V.obj.V) b.1 =
    Slot.sc A (r₁₃ D V * r₂₃ D V) * Slot.mat A (Slot.s3 ℂ V.obj.V V.obj.V V.obj.V) b.1 *
      Slot.sc A (r₁₃ D V * r₂₃ D V) *
      Slot.mat A (Slot.p12 ℂ V.obj.V V.obj.V V.obj.V)
        (Slot.sc A (rMatrixInv D V V) * leftFactor V.obj.V a.1 * Slot.sc A (rMatrix D V V) *
          rightFactor V.obj.V a.1) *
      Slot.sc A (r₁₃ D V * r₂₃ D V)

variable {D V} in
/-- Together these relations imply a linear relation on the entries of one matrix. -/
theorem HasWrongExchange.mul {a b : (Module.End ℂ V.obj.V ⊗[ℂ] A)ˣ}
    (h : HasWrongExchange D V a b) :
    Slot.sc A (r₁₃ D V) * Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V) a.1 *
        Slot.sc A (r₁₃ D V * r₁₂ D V * r₂₃ D V) =
      Slot.sc A (r₂₃ D V * r₁₃ D V) * Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V) a.1 *
        Slot.sc A (r₁₂ D V * r₁₃ D V) := by
  let a₁ := Units.map (Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V)).toMonoidHom a
  let a₂ := Units.map (Slot.mat A (Slot.s2 ℂ V.obj.V V.obj.V V.obj.V)).toMonoidHom a
  let b₃ := Units.map (Slot.mat A (Slot.s3 ℂ V.obj.V V.obj.V V.obj.V)).toMonoidHom b
  let r := fun p : Module.End ℂ (V.obj.V ⊗[ℂ] V.obj.V) →ₐ[ℂ]
      Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) =>
    Units.map ((Slot.sc A).comp p).toMonoidHom (rFamily D V V)
  have key := group_exchange (r₁₂ := r (Slot.p12 ℂ _ _ _)) (r₁₃ := r (Slot.p13 ℂ _ _ _))
    (r₂₃ := r (Slot.p23 ℂ _ _ _)) (a₁ := a₁) (a₂ := a₂) (b := b₃) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact congrArg Units.val key
  · have hb := (isRMatrixFamily_rFamily D).braid_left (isRMatrixFamily_rFamily D) V V V
    have hb := congrArg (Slot.sc A) hb
    simp only [map_mul] at hb
    exact Units.ext hb
  · exact Units.ext (Slot.commute_sc_mat (fun e => (Slot.commute_s1_p23 e _).symm) a.1).symm
  · exact Units.ext (Slot.commute_sc_mat (fun e => (Slot.commute_s2_p13 e _).symm) a.1).symm
  · exact Units.ext (Slot.commute_sc_mat (fun e => (Slot.commute_s3_p12 e _).symm) b.1)
  · have h1 := congrArg (Slot.mat A (Slot.p13 ℂ V.obj.V V.obj.V V.obj.V)) h.single
    simp only [map_mul, Slot.mat_sc, mat_p13_factor] at h1
    exact Units.ext h1
  · have h1 := congrArg (Slot.mat A (Slot.p23 ℂ V.obj.V V.obj.V V.obj.V)) h.single
    simp only [map_mul, Slot.mat_sc, mat_p23_factor] at h1
    exact Units.ext h1
  · have h1 := h.double
    simp only [map_mul, Slot.mat_sc, mat_p12_factor] at h1
    exact Units.ext h1

/-- The entries of a matrix between two constant ones. -/
theorem entriesOf_sc_mul_mat_mul_sc {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
    [Module ℂ F] (x y : Module.End ℂ F) (p : Module.End ℂ E →ₐ[ℂ] Module.End ℂ F)
    (m : Module.End ℂ E ⊗[ℂ] A) (ξ : Module.Dual ℂ (Module.End ℂ F)) :
    entriesOf (Slot.sc A x * Slot.mat A p m * Slot.sc A y) ξ =
      entriesOf m (ξ ∘ₗ LinearMap.mulLeftRight ℂ (x, y) ∘ₗ p.toLinearMap) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | tmul e a =>
    simp [Slot.mat, entriesOf_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  | add m n hm hn => simp only [map_add, mul_add, add_mul, LinearMap.add_apply, hm, hn]

variable {D V} in
/-- The linear relation on the entries. -/
theorem HasWrongExchange.entriesOf_eq {a b : (Module.End ℂ V.obj.V ⊗[ℂ] A)ˣ}
    (h : HasWrongExchange D V a b)
    (ξ : Module.Dual ℂ (Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V))) :
    entriesOf a.1 (ξ ∘ₗ LinearMap.mulLeftRight ℂ (r₁₃ D V, r₁₃ D V * r₁₂ D V * r₂₃ D V) ∘ₗ
        (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V).toLinearMap) =
      entriesOf a.1 (ξ ∘ₗ LinearMap.mulLeftRight ℂ (r₂₃ D V * r₁₃ D V, r₁₂ D V * r₁₃ D V) ∘ₗ
        (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V).toLinearMap) := by
  rw [← entriesOf_sc_mul_mat_mul_sc, ← entriesOf_sc_mul_mat_mul_sc, h.mul]

section GLTwo

variable (q : ℂˣ)

/-- The products of three basis vectors. -/
def triple (i j k : Fin 2) :
    ((glVector 2 q).obj.V ⊗[ℂ] (glVector 2 q).obj.V) ⊗[ℂ] (glVector 2 q).obj.V :=
  (basisVec q i ⊗ₜ basisVec q j) ⊗ₜ basisVec q k

/-- The coefficient of a product of three basis vectors. -/
def coeff (i j k : Fin 2) :
    Module.Dual ℂ
      (((glVector 2 q).obj.V ⊗[ℂ] (glVector 2 q).obj.V) ⊗[ℂ] (glVector 2 q).obj.V) :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map
    (LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) (LinearMap.proj j : (Fin 2 → ℂ) →ₗ[ℂ] ℂ))
    (LinearMap.proj k : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)

/-- The coefficient of a product of three basis vectors is one on this product and zero on all
others. -/
theorem coeff_triple (i j k i' j' k' : Fin 2) : coeff q i j k (triple q i' j' k') =
    if i = i' ∧ j = j' ∧ k = k' then 1 else 0 := by
  have h : coeff q i j k (triple q i' j' k') =
    (Pi.single i' 1 : Fin 2 → ℂ) i * (Pi.single j' 1 : Fin 2 → ℂ) j *
      (Pi.single k' 1 : Fin 2 → ℂ) k := rfl
  rw [h]
  simp only [Pi.single_apply]
  split_ifs <;> simp_all

/-- The R-matrix on the first two factors of a product of three basis vectors. -/
theorem p12_triple (i j k : Fin 2) :
    r₁₂ (glData 2 q) (glVector 2 q) (triple q i j k) =
      (if i = j then (q : ℂ)⁻¹ else 1) • triple q i j k +
        (if i < j then (q : ℂ)⁻¹ - q else 0) • triple q j i k := by
  rw [r₁₂, triple, Slot.p12_tmul, rMatrix_glVector, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  rfl

/-- The R-matrix on the outer two factors of a product of three basis vectors. -/
theorem p13_triple (i j k : Fin 2) :
    r₁₃ (glData 2 q) (glVector 2 q) (triple q i j k) =
      (if i = k then (q : ℂ)⁻¹ else 1) • triple q i j k +
        (if i < k then (q : ℂ)⁻¹ - q else 0) • triple q k j i := by
  change Slot.exchangeLast ℂ _ _ _ (rMatrix (glData 2 q) (glVector 2 q) (glVector 2 q)
    (basisVec q i ⊗ₜ basisVec q k) ⊗ₜ basisVec q j) = _
  rw [rMatrix_glVector, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
    ← TensorProduct.smul_tmul', map_add, map_smul, map_smul]
  rfl

/-- The R-matrix on the last two factors of a product of three basis vectors. -/
theorem p23_triple (i j k : Fin 2) :
    r₂₃ (glData 2 q) (glVector 2 q) (triple q i j k) =
      (if j = k then (q : ℂ)⁻¹ else 1) • triple q i j k +
        (if j < k then (q : ℂ)⁻¹ - q else 0) • triple q i k j := by
  change (TensorProduct.assoc ℂ _ _ _).symm (basisVec q i ⊗ₜ
    rMatrix (glData 2 q) (glVector 2 q) (glVector 2 q) (basisVec q j ⊗ₜ basisVec q k)) = _
  rw [rMatrix_glVector, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
    map_add, map_smul, map_smul]
  rfl

/-- The entry of a matrix in the row `i` and the column `j`. -/
def entry (i j : Fin 2) : Module.Dual ℂ (Module.End ℂ (glVector 2 q).obj.V) :=
  (LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ LinearMap.applyₗ (basisVec q j)

/-- An endomorphism on the first factor of a product of three basis vectors, written with its
entries. -/
theorem s1_triple (m : Module.End ℂ (glVector 2 q).obj.V) (i j k : Fin 2) :
    Slot.s1 ℂ _ (glVector 2 q).obj.V (glVector 2 q).obj.V m (triple q i j k) =
      entry q 0 i m • triple q 0 j k + entry q 1 i m • triple q 1 j k := by
  have h : m (basisVec q i) = entry q 0 i m • basisVec q 0 + entry q 1 i m • basisVec q 1 := by
    funext l
    fin_cases l
    · simp [entry, basisVec]
    · simp [entry, basisVec]
  change (m (basisVec q i) ⊗ₜ basisVec q j) ⊗ₜ basisVec q k = _
  rw [h]
  simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul']
  rfl

/-- The entries of a product of two matrices of size two are given by the rule for products of
matrices. -/
theorem entriesOf_mul_entry (m n : Module.End ℂ (glVector 2 q).obj.V ⊗[ℂ] A) (i j : Fin 2) :
    entriesOf (m * n) (entry q i j) =
      entriesOf m (entry q i 0) * entriesOf n (entry q 0 j) +
        entriesOf m (entry q i 1) * entriesOf n (entry q 1 j) := by
  induction m using TensorProduct.induction_on with
  | zero => simp
  | add m m' hm hm' => simp only [add_mul, map_add, LinearMap.add_apply, hm, hm']; abel
  | tmul x u =>
    induction n using TensorProduct.induction_on with
    | zero => simp
    | add n n' hn hn' => simp only [mul_add, map_add, LinearMap.add_apply, hn, hn']; abel
    | tmul y v =>
      have h : entry q i j (x * y) =
          entry q i 0 x * entry q 0 j y + entry q i 1 x * entry q 1 j y := by
        have h : y (basisVec q j) =
            entry q 0 j y • basisVec q 0 + entry q 1 j y • basisVec q 1 := by
          funext l
          fin_cases l <;> simp [entry, basisVec]
        change (x (y (basisVec q j)) : Fin 2 → ℂ) i = _
        rw [h, map_add, map_smul, map_smul]
        simp [entry, mul_comm]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, entriesOf_tmul, h, add_smul,
        smul_mul_smul_comm]

/-- The two sides of the linear relation on `e₀ ⊗ e₀ ⊗ e₁`. -/
theorem coeff_relation (m : Module.End ℂ (glVector 2 q).obj.V) (i : Fin 2) :
    coeff q 0 i 0 (r₁₃ (glData 2 q) (glVector 2 q)
        (Slot.s1 ℂ _ (glVector 2 q).obj.V (glVector 2 q).obj.V m
          (r₁₃ (glData 2 q) (glVector 2 q) (r₁₂ (glData 2 q) (glVector 2 q)
            (r₂₃ (glData 2 q) (glVector 2 q) (triple q 0 0 1)))))) -
      coeff q 0 i 0 (r₂₃ (glData 2 q) (glVector 2 q) (r₁₃ (glData 2 q) (glVector 2 q)
        (Slot.s1 ℂ _ (glVector 2 q).obj.V (glVector 2 q).obj.V m
          (r₁₂ (glData 2 q) (glVector 2 q)
            (r₁₃ (glData 2 q) (glVector 2 q) (triple q 0 0 1)))))) =
      (if i = 0 then (q : ℂ)⁻¹ ^ 3 * ((q : ℂ) ^ 2 - 1) ^ 2 else
        (q : ℂ)⁻¹ ^ 3 * (q - 1) * ((q : ℂ) ^ 2 - 1)) * entry q 0 (if i = 0 then 1 else 0) m := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  simp -proj only [p12_triple, p13_triple, p23_triple, s1_triple, map_add, map_smul, coeff_triple]
  fin_cases i <;> simp -proj <;> field_simp <;> ring

/-- **For `GL₂` and `q² ≠ 1` such matrices exist over the zero ring alone.** -/
theorem HasWrongExchange.subsingleton (hq : (q : ℂ) ^ 2 ≠ 1)
    {a b : (Module.End ℂ (glVector 2 q).obj.V ⊗[ℂ] A)ˣ}
    (h : HasWrongExchange (glData 2 q) (glVector 2 q) a b) : Subsingleton A := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hq1 : (q : ℂ) ≠ 1 := fun h => hq (by rw [h, one_pow])
  have hrow (i : Fin 2) : entriesOf a.1 (entry q 0 (if i = 0 then 1 else 0)) = 0 := by
    let c : ℂ := if i = 0 then (q : ℂ)⁻¹ ^ 3 * ((q : ℂ) ^ 2 - 1) ^ 2 else
      (q : ℂ)⁻¹ ^ 3 * (q - 1) * ((q : ℂ) ^ 2 - 1)
    have hc : c ≠ 0 := by
      have := sub_ne_zero.2 hq
      have := sub_ne_zero.2 hq1
      by_cases hi : i = 0 <;> simp_all [c]
    have h1 : entriesOf a.1 (c • entry q 0 (if i = 0 then 1 else 0)) = 0 :=
      (congrArg (entriesOf a.1) (LinearMap.ext fun m => (coeff_relation q m i).symm)).trans
        ((map_sub _ _ _).trans (sub_eq_zero.2
          (h.entriesOf_eq (coeff q 0 i 0 ∘ₗ LinearMap.applyₗ (triple q 0 0 1)))))
    rw [map_smul] at h1
    exact (smul_eq_zero_iff_right hc).1 h1
  have h0 : entriesOf a.1 (entry q 0 0) = 0 := hrow 1
  have h1 : entriesOf a.1 (entry q 0 1) = 0 := hrow 0
  have h2 := entriesOf_mul_entry q a.1 a⁻¹.1 0 0
  rw [h0, h1, zero_mul, zero_mul, add_zero, Units.mul_inv, Algebra.TensorProduct.one_def,
    entriesOf_tmul] at h2
  refine subsingleton_of_zero_eq_one (Eq.trans h2.symm ?_)
  simp [entry]

end GLTwo

end FurtherNotions.WrongRelation
