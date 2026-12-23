import Canon.Lemmas.GeometricCanonicalBasis.BlockUnipotent
import Canon.Lemmas.GeometricCanonicalBasis.SplitSequence

/-!
# Minors of split exact sequences

Let `A` and `B` be the maps of a split exact sequence of free modules `R ^ w → R ^ n → R ^ t`, and
let the coordinates of `R ^ n` be divided in two blocks of the sizes `t` and `w`.

## Main results

* `exists_isSplitting_of_minor`: a matrix `A` whose minor on the block `w` is invertible has such a
  sequence, and the minor of `B` on the block `t` can be any invertible matrix.
* `IsSplitting.eq_of_minor`: this minor determines `B`.
* `IsSplitting.exists_isUnit_submatrix`: over a local ring both minors are invertible for some
  division.
* `IsSplitting.eq_add`, `IsSplitting.submatrix_eq`: a homomorphism between the middle terms of two
  such sequences, its two ends, and the corner that remains.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {R t w n : Type*} [CommRing R] [Fintype t] [Fintype w] [Fintype n] [DecidableEq t]
  [DecidableEq w] [DecidableEq n] {A : Matrix n w R} {B : Matrix t n R} {L : Matrix w n R}
  {C : Matrix n t R}

omit [DecidableEq t] [DecidableEq w] [DecidableEq n] in
/-- A product of matrices is a sum over the two parts of the middle index set. -/
theorem mul_eq_add_of_equiv {l m : Type*} (σ : t ⊕ w ≃ n) (M : Matrix l n R) (N : Matrix n m R) :
    M * N = M.submatrix id (σ ∘ .inl) * N.submatrix (σ ∘ .inl) id +
      M.submatrix id (σ ∘ .inr) * N.submatrix (σ ∘ .inr) id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.submatrix_apply, id]
  exact (σ.sum_comp _).symm.trans (Fintype.sum_sum_type _)

/-- A matrix with an invertible minor is the first map of a split exact sequence, whose second map
is determined by its part outside of this minor, any invertible matrix. -/
theorem exists_isSplitting_of_minor (σ : t ⊕ w ≃ n) {G : Matrix w w R} {H H' : Matrix t t R}
    (hA : G * A.submatrix (σ ∘ .inr) id = 1) (hH : H * H' = 1) :
    ∃ (B : Matrix t n R) (L : Matrix w n R) (C : Matrix n t R), IsSplitting A B L C ∧
      B.submatrix id (σ ∘ .inl) = H ∧ L.submatrix id (σ ∘ .inl) = 0 ∧
        C.submatrix (σ ∘ .inr) id = 0 := by
  let B : Matrix t n R :=
    (Matrix.fromCols H (-(H * A.submatrix (σ ∘ .inl) id * G))).submatrix id σ.symm
  let L : Matrix w n R := (Matrix.fromCols 0 G).submatrix id σ.symm
  let C : Matrix n t R := (Matrix.fromRows H' 0).submatrix σ.symm id
  have hB : B.submatrix id (σ ∘ .inl) = H := by ext; simp [B]
  have hB' : B.submatrix id (σ ∘ .inr) = -(H * A.submatrix (σ ∘ .inl) id * G) := by ext; simp [B]
  have hL : L.submatrix id (σ ∘ .inl) = 0 := by ext; simp [L]
  have hL' : L.submatrix id (σ ∘ .inr) = G := by ext; simp [L]
  have hC : C.submatrix (σ ∘ .inl) id = H' := by ext; simp [C]
  have hC' : C.submatrix (σ ∘ .inr) id = 0 := by ext; simp [C]
  refine ⟨B, L, C, isSplitting_of_mul_eq ?_ ?_ ?_ ?_ ?_, hB, hL, hC'⟩
  · rw [← Fintype.card_sum]
    exact (Fintype.card_congr σ).symm
  · rw [mul_eq_add_of_equiv σ, hL, hL', Matrix.zero_mul, zero_add, hA]
  · rw [mul_eq_add_of_equiv σ, hB, hC, hC', Matrix.mul_zero, add_zero, hH]
  · rw [mul_eq_add_of_equiv σ, hB, hB', Matrix.neg_mul, Matrix.mul_assoc _ G, hA, Matrix.mul_one,
      add_neg_cancel]
  · rw [mul_eq_add_of_equiv σ, hL, hC', Matrix.zero_mul, Matrix.mul_zero, add_zero]

/-- A matrix `x` between the middle terms of two split exact sequences that induces the matrices `z`
and `y` on the ends is determined by its remaining corner. -/
theorem IsSplitting.eq_add {t' w' n' : Type*} [Fintype t'] [Fintype w'] [Fintype n']
    [DecidableEq t'] [DecidableEq w'] [DecidableEq n'] {A' : Matrix n' w' R} {B' : Matrix t' n' R}
    {L' : Matrix w' n' R} {C' : Matrix n' t' R} (h : IsSplitting A B L C)
    (h' : IsSplitting A' B' L' C') {x : Matrix n' n R} {y : Matrix t' t R} {z : Matrix w' w R}
    (hA : x * A = A' * z) (hB : B' * x = y * B) :
    x = A' * z * L + C' * y * B + A' * (L' * x * C) * B := by
  have e : x = (A' * L' + C' * B') * x * (A * L + C * B) := by
    rw [h.add, h'.add, Matrix.one_mul, Matrix.mul_one]
  have h₁ : (A' * L' + C' * B') * x * (A * L) = A' * z * L := by
    rw [h'.add, Matrix.one_mul, ← Matrix.mul_assoc, hA]
  have h₂ : C' * B' * x * (C * B) = C' * y * B := by
    rw [Matrix.mul_assoc C', hB, ← Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc B, h.mul_section, Matrix.one_mul, ← Matrix.mul_assoc]
  conv_lhs => rw [e, Matrix.mul_add, h₁, Matrix.add_mul, Matrix.add_mul, h₂]
  simp only [Matrix.mul_assoc]
  abel

/-- The corner of `eq_add` can be read off from a minor. -/
theorem IsSplitting.submatrix_eq {t' w' n' : Type*} [Fintype t'] [Fintype w'] [Fintype n']
    [DecidableEq t'] [DecidableEq w'] [DecidableEq n'] {A' : Matrix n' w' R} {B' : Matrix t' n' R}
    {L' : Matrix w' n' R} {C' : Matrix n' t' R} (h : IsSplitting A B L C)
    (h' : IsSplitting A' B' L' C') {x : Matrix n' n R} {y : Matrix t' t R} {z : Matrix w' w R}
    (hA : x * A = A' * z) (hB : B' * x = y * B) {l m : Type*} {f : l → n'} {g : m → n}
    (hL : L.submatrix id g = 0) (hC : C'.submatrix f id = 0) :
    x.submatrix f g = A'.submatrix f id * (L' * x * C) * B.submatrix id g := by
  ext i j
  have h₁ : (A' * z * L) (f i) (g j) = 0 :=
    (Matrix.mul_apply).trans (Finset.sum_eq_zero fun a _ =>
      (congrArg _ (congrFun (congrFun hL a) j)).trans (mul_zero _))
  have h₂ : (C' * (y * B)) (f i) (g j) = 0 :=
    (Matrix.mul_apply).trans (Finset.sum_eq_zero fun a _ =>
      (congrArg (· * _) (congrFun (congrFun hC i) a)).trans (zero_mul _))
  refine (congrFun (congrFun (h.eq_add h' hA hB) (f i)) (g j)).trans ?_
  rw [Matrix.add_apply, Matrix.add_apply, h₁, Matrix.mul_assoc C', h₂, zero_add, zero_add]
  rfl

/-- The second map of a split exact sequence is determined by its part outside of the minor. -/
theorem IsSplitting.eq_of_minor (h : IsSplitting A B L C) {σ : t ⊕ w ≃ n}
    (hC : C.submatrix (σ ∘ .inr) id = 0) {B' : Matrix t n R} (hA : B' * A = 0)
    (hB : B'.submatrix id (σ ∘ .inl) = B.submatrix id (σ ∘ .inl)) : B' = B := by
  have e : B' * C = 1 := by
    rw [← h.mul_section, mul_eq_add_of_equiv σ, mul_eq_add_of_equiv σ B, hB, hC, Matrix.mul_zero,
      Matrix.mul_zero]
  rw [← Matrix.mul_one B', ← h.add, Matrix.mul_add, ← Matrix.mul_assoc, hA, Matrix.zero_mul,
    zero_add, ← Matrix.mul_assoc, e, Matrix.one_mul]

/-- Over a local ring the maps of a split exact sequence have complementary invertible minors. -/
theorem IsSplitting.exists_isUnit_submatrix [IsLocalRing R] (h : IsSplitting A B L C) :
    ∃ σ : t ⊕ w ≃ n, IsUnit (A.submatrix (σ ∘ .inr) id) ∧ IsUnit (B.submatrix id (σ ∘ .inl)) := by
  obtain ⟨b, hb, hb'⟩ := h.exists_basis (Pi.basisFun R t) (Pi.basisFun R w)
  obtain ⟨σ, hσ⟩ := exists_equiv_isUnit (Sum.elim (fun _ => 0) fun _ => 1) b
  let e : w ≃ {j : t ⊕ w // 1 ≤ Sum.elim (fun _ => 0) (fun _ => 1) j} :=
    { toFun := fun i => ⟨.inr i, le_rfl⟩
      invFun := fun | ⟨.inr i, _⟩ => i | ⟨.inl i, hi⟩ => absurd hi (Nat.not_succ_le_zero 0)
      left_inv := fun i => rfl
      right_inv := by
        rintro ⟨i | i, hi⟩
        exacts [absurd hi (Nat.not_succ_le_zero 0), rfl] }
  have hA : IsUnit (A.submatrix (σ ∘ .inr) id) := by
    have := (Matrix.isUnit_submatrix_equiv (e₁ := e) (e₂ := e)).2 (hσ 1)
    convert this using 1
    ext i j
    simp [e, hb']
  refine ⟨σ, hA, ?_⟩
  obtain ⟨G, hG⟩ := hA.exists_right_inv
  have h₁ : (C - A * G * C.submatrix (σ ∘ .inr) id).submatrix (σ ∘ .inr) id = 0 := by
    rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, sub_eq_zero]
    refine (Matrix.one_mul _).symm.trans (congrArg (· * _) hG.symm) |>.trans ?_
    rfl
  have h₂ : B * (C - A * G * C.submatrix (σ ∘ .inr) id) = 1 := by
    rw [Matrix.mul_sub, h.mul_section, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.mul_eq_zero,
      Matrix.zero_mul, Matrix.zero_mul, sub_zero]
  rw [mul_eq_add_of_equiv σ, h₁, Matrix.mul_zero, add_zero] at h₂
  exact IsUnit.of_mul_eq_one _ h₂

/-- An invertible matrix whose columns are in two blocks gives a split exact sequence. -/
theorem isSplitting_submatrix {J : Type*} [Fintype J] [DecidableEq J] (e : t ⊕ w ≃ J)
    {M : Matrix n J R} {M' : Matrix J n R} (h : M * M' = 1) (h' : M' * M = 1) :
    IsSplitting (M.submatrix id (e ∘ .inr)) (M'.submatrix (e ∘ .inl) id)
      (M'.submatrix (e ∘ .inr) id) (M.submatrix id (e ∘ .inl)) where
  retraction_mul := by
    refine (congrArg (fun N : Matrix J J R => N.submatrix (e ∘ .inr) (e ∘ .inr)) h').trans ?_
    exact Matrix.submatrix_one _ (e.injective.comp Sum.inr_injective)
  mul_section := by
    refine (congrArg (fun N : Matrix J J R => N.submatrix (e ∘ .inl) (e ∘ .inl)) h').trans ?_
    exact Matrix.submatrix_one _ (e.injective.comp Sum.inl_injective)
  add := by
    rw [add_comm, ← mul_eq_add_of_equiv, h]

end ComparisonTheorems.GeometricCanonicalBasis
