/-
The two-dimensional representations of `gl(1|1)` and the symmetrization map on the invariants
`E Nʲ - j Nʲ⁻¹ ψ⁺ ψ⁻`.
-/
import Canon.Lemmas.LieSuper.Duflo.ConvMulLeft
import Canon.Lemmas.LieSuper.Duflo.Gl11Invariants

/-!
# The symmetrization map of `gl(1|1)` in a two-dimensional representation

For `n ∈ k` the Lie superalgebra `gl(1|1)` acts on the space with an even basis vector `v` and
an odd basis vector `w` by `E = 1`, `N v = n v`, `N w = (n - 1) w`, `ψ⁺ v = 0`, `ψ⁺ w = v`,
`ψ⁻ v = w`, `ψ⁻ w = 0`.  In this representation the symmetrization of the invariant
`Pᵢ = e nⁱ - i nⁱ⁻¹ p q` sends `v` to `((nⁱ⁺¹ - (n - 1)ⁱ⁺¹) / (i + 1)) v`, the integral of `tⁱ`
from `n - 1` to `n`.

* `gl11Rep n`: the representation, an algebra map from `U(gl(1|1))` to the `2 × 2` matrices.
* `gl11Weight n i`: the scalar `(nⁱ⁺¹ - (n - 1)ⁱ⁺¹) / (i + 1)`.
* `gl11Rep_symmetrization_symE_mul`, `gl11Rep_symmetrization_gl11Inv`: the values.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping SuperSymmetricAlgebra

variable {k : Type*} [Field k]

/-- The matrix of an element of `gl(1|1)` in the two-dimensional representation with highest
weight `n`: `E ↦ 1`, `N ↦ diag (n, n - 1)`, `ψ⁺ ↦ E₁₂`, `ψ⁻ ↦ E₂₁`. -/
def gl11RepGen (n : k) : (Fin 4 → k) →ₗ[k] Matrix (Fin 2) (Fin 2) k where
  toFun x := !![x 0 + n * x 1, x 2; x 3, x 0 + (n - 1) * x 1]
  map_add' x y := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring
  map_smul' c x := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp <;> ring

/-- The matrix of an element of `gl(1|1)` in the two-dimensional representation. -/
theorem gl11RepGen_apply (n : k) (x : Fin 4 → k) :
    gl11RepGen n x = !![x 0 + n * x 1, x 2; x 3, x 0 + (n - 1) * x 1] :=
  rfl

/-- The matrices of the two-dimensional representation satisfy the relations of the universal
enveloping superalgebra of `gl(1|1)`. -/
theorem gl11RepGen_mul (n : k) (i j : ZMod 2) (x y : Fin 4 → k) (hx : x ∈ (gl11 k).part i)
    (hy : y ∈ (gl11 k).part j) :
    gl11RepGen n x * gl11RepGen n y =
      (-1 : k) ^ (i.val * j.val) • (gl11RepGen n y * gl11RepGen n x) +
        gl11RepGen n ((gl11 k).bracket x y) := by
  rcases ZMod.two_eq_zero_or_one i with rfl | rfl <;>
    rcases ZMod.two_eq_zero_or_one j with rfl | rfl
  · obtain ⟨hx2, hx3⟩ := mem_gl11_part_zero.1 hx
    obtain ⟨hy2, hy3⟩ := mem_gl11_part_zero.1 hy
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gl11RepGen_apply, gl11_bracket_apply, Matrix.mul_apply, Fin.sum_univ_two, hx2, hx3,
        hy2, hy3] <;> ring
  · obtain ⟨hx2, hx3⟩ := mem_gl11_part_zero.1 hx
    obtain ⟨hy0, hy1⟩ := mem_gl11_part_one.1 hy
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gl11RepGen_apply, gl11_bracket_apply, Matrix.mul_apply, Fin.sum_univ_two, hx2, hx3,
        hy0, hy1] <;> ring
  · obtain ⟨hx0, hx1⟩ := mem_gl11_part_one.1 hx
    obtain ⟨hy2, hy3⟩ := mem_gl11_part_zero.1 hy
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gl11RepGen_apply, gl11_bracket_apply, Matrix.mul_apply, Fin.sum_univ_two, hx0, hx1,
        hy2, hy3] <;> ring
  · obtain ⟨hx0, hx1⟩ := mem_gl11_part_one.1 hx
    obtain ⟨hy0, hy1⟩ := mem_gl11_part_one.1 hy
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [gl11RepGen_apply, gl11_bracket_apply, Matrix.mul_apply, Fin.sum_univ_two, hx0, hx1,
        hy0, hy1, ZMod.val_one] <;> ring

/-- The two-dimensional representation of `gl(1|1)` with highest weight `n`, as an algebra map
from the universal enveloping superalgebra to the `2 × 2` matrices. -/
noncomputable def gl11Rep (n : k) : UniversalEnveloping (gl11 k) →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  lift (g := gl11 k) (gl11RepGen n) (gl11RepGen_mul n)

/-- The two-dimensional representation on the image of `gl(1|1)`. -/
theorem gl11Rep_ι (n : k) (x : Fin 4 → k) :
    gl11Rep n (UniversalEnveloping.ι (gl11 k) x) = gl11RepGen n x :=
  lift_ι _ _ x

/-- The scalar `(nⁱ⁺¹ - (n - 1)ⁱ⁺¹) / (i + 1)`, the integral of `tⁱ` from `n - 1` to `n`. -/
def gl11Weight (n : k) (i : ℕ) : k :=
  (n ^ (i + 1) - (n - 1) ^ (i + 1)) / (i + 1)

/-- In `U(gl(1|1))` the image of the central element `E` commutes with the image of every
element of `gl(1|1)`. -/
theorem commute_ι_gl11E (x : Fin 4 → k) :
    Commute (UniversalEnveloping.ι (gl11 k) (gl11E k)) (UniversalEnveloping.ι (gl11 k) x) := by
  have key : ∀ (j : ZMod 2) (y : Fin 4 → k), y ∈ (gl11 k).part j →
      Commute (UniversalEnveloping.ι (gl11 k) (gl11E k)) (UniversalEnveloping.ι (gl11 k) y) := by
    intro j y hy
    have h := UniversalEnveloping.ι_mul_ι (gl11E_mem k) hy
    have hb : (gl11 k).bracket (gl11E k) y = 0 := by
      rw [gl11_bracket_apply]
      ext a
      fin_cases a <;> simp [gl11E]
    rw [hb, map_zero, add_zero, ZMod.val_zero, zero_mul, pow_zero, one_smul] at h
    exact h
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem (g := gl11 k) x
  rw [map_add]
  exact (key 0 a ha).add_right (key 1 b hb)

/-- The central element `E` acts as the identity in the two-dimensional representations. -/
theorem gl11Rep_ι_gl11E (n : k) :
    gl11Rep n (UniversalEnveloping.ι (gl11 k) (gl11E k)) = 1 := by
  rw [gl11Rep_ι, gl11RepGen_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [gl11E]

/-- The matrix of `N` multiplies the two basis vectors by `n` and `n - 1`. -/
theorem gl11RepGen_gl11N_mulVec (n a b : k) :
    (gl11RepGen n (gl11N k)).mulVec ![a, b] = ![n * a, (n - 1) * b] := by
  ext i
  fin_cases i <;> simp [gl11RepGen_apply, gl11N, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The matrix of `ψ⁺` sends the odd basis vector to the even one and kills the even one. -/
theorem gl11RepGen_gl11P_mulVec (n a b : k) :
    (gl11RepGen n (gl11P k)).mulVec ![a, b] = ![b, 0] := by
  ext i
  fin_cases i <;> simp [gl11RepGen_apply, gl11P, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The matrix of `ψ⁻` sends the even basis vector to the odd one and kills the odd one. -/
theorem gl11RepGen_gl11Q_mulVec (n a b : k) :
    (gl11RepGen n (gl11Q k)).mulVec ![a, b] = ![0, a] := by
  ext i
  fin_cases i <;> simp [gl11RepGen_apply, gl11Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The powers of the matrix of `N` on the highest weight vector. -/
theorem gl11RepGen_gl11N_pow_mulVec (n : k) (m : ℕ) :
    (gl11RepGen n (gl11N k) ^ m).mulVec ![1, 0] = ![n ^ m, 0] := by
  induction m with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, pow_zero]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, gl11RepGen_gl11N_mulVec, mul_zero, pow_succ']

variable [CharZero k]

/-- The symmetrization of `e u` is the image of `E` times the symmetrization of `u`. -/
theorem symmetrization_symE_mul (u : SuperSymmetricAlgebra (gl11 k)) :
    symmetrization (gl11 k) (symE k * u) =
      UniversalEnveloping.ι (gl11 k) (gl11E k) * symmetrization (gl11 k) u := by
  have hE : gl11E k ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part 0 :=
    gl11E_mem k
  have hf : ∀ m : ℕ,
      (((m + 1).factorial : k)⁻¹ •
        convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
          (UniversalEnveloping.ι (gl11 k) ∘ₗ linearPart (gl11 k)) (m + 1)) ∘ₗ
        LinearMap.mulLeft k (SuperSymmetricAlgebra.ι (gl11 k) (gl11E k)) =
      LinearMap.mulLeft k (UniversalEnveloping.ι (gl11 k) (gl11E k)) ∘ₗ
        ((m.factorial : k)⁻¹ •
          convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
            (UniversalEnveloping.ι (gl11 k) ∘ₗ linearPart (gl11 k)) m) := by
    intro m
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply]
    rw [convPow_linearPart_ι_mul_of_commute (bracket_eq_zero (gl11 k))
      (UniversalEnveloping.ι (gl11 k)) hE commute_ι_gl11E, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      mul_smul_comm, Nat.factorial_succ]
    congr 1
    have h1 : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
    have h2 : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    push_cast
    field_simp
  rw [symE, symmetrization, byDegree_ι_mul]
  rw [show (fun m : ℕ => (((m + 1).factorial : k)⁻¹ •
        convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
          (UniversalEnveloping.ι (gl11 k) ∘ₗ linearPart (gl11 k)) (m + 1)) ∘ₗ
        LinearMap.mulLeft k (SuperSymmetricAlgebra.ι (gl11 k) (gl11E k))) =
      fun m : ℕ => LinearMap.mulLeft k (UniversalEnveloping.ι (gl11 k) (gl11E k)) ∘ₗ
        ((m.factorial : k)⁻¹ •
          convPow (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl)
            (UniversalEnveloping.ι (gl11 k) ∘ₗ linearPart (gl11 k)) m) from funext hf,
    byDegree_comp_left, LinearMap.mulLeft_apply]

/-- In the two-dimensional representations of `gl(1|1)` the symmetrization of `e u` acts as the
symmetrization of `u`: the central element `E` acts as the identity. -/
theorem gl11Rep_symmetrization_symE_mul (n : k) (u : SuperSymmetricAlgebra (gl11 k)) :
    gl11Rep n (symmetrization (gl11 k) (symE k * u)) = gl11Rep n (symmetrization (gl11 k) u) := by
  rw [symmetrization_symE_mul, map_mul, gl11Rep_ι_gl11E, one_mul]

section Convolution

variable (n : k) (h : SuperSymmetricAlgebra (gl11 k) →ₗ[k] Matrix (Fin 2) (Fin 2) k)

/-- The convolution of `S(gl(1|1)) → gl(1|1) → M₂(k)` with `h` at `nᵃ`: the first map takes one
of the `a` factors. -/
theorem convolve_gl11RepGen_symN_pow (a : ℕ) :
    convolve _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) h (symN k ^ a) =
      a • (gl11RepGen n (gl11N k) * h (symN k ^ (a - 1))) := by
  have hN : gl11N k ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part 0 :=
    gl11N_mem k
  have hw : ∀ h' : SuperSymmetricAlgebra (gl11 k) →ₗ[k] Matrix (Fin 2) (Fin 2) k,
      convolve _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) h' 1 = 0 * h' 1 + 0 * h' 1 := by
    intro h'
    rw [convolve_one, LinearMap.comp_apply, linearPart_one, map_zero, zero_mul, add_zero]
  have key := convolve_linearPart_ι_pow_mul (bracket_eq_zero (gl11 k)) (gl11RepGen n) hN hw a h
  rw [mul_one, mul_one, zero_mul, add_zero, add_zero] at key
  exact key

/-- The convolution of `S(gl(1|1)) → gl(1|1) → M₂(k)` with `h` at `nᵃ p`. -/
theorem convolve_gl11RepGen_symN_pow_mul_symP (a : ℕ) :
    convolve _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) h (symN k ^ a * symP k) =
      a • (gl11RepGen n (gl11N k) * h (symN k ^ (a - 1) * symP k)) +
        gl11RepGen n (gl11P k) * h (symN k ^ a) := by
  have hN : gl11N k ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part 0 :=
    gl11N_mem k
  have hw : ∀ h' : SuperSymmetricAlgebra (gl11 k) →ₗ[k] Matrix (Fin 2) (Fin 2) k,
      convolve _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) h' (symP k) =
        gl11RepGen n (gl11P k) * h' 1 + 0 * h' 1 := by
    intro h'
    rw [symP, convolve_ι, LinearMap.comp_apply, LinearMap.comp_apply, linearPart_one,
      linearPart_ι, map_zero, zero_mul, zero_mul, add_zero]
  have key := convolve_linearPart_ι_pow_mul (bracket_eq_zero (gl11 k)) (gl11RepGen n) hN hw a h
  rw [mul_one, zero_mul, add_zero] at key
  exact key

/-- The convolution of `S(gl(1|1)) → gl(1|1) → M₂(k)` with `h` at `nᵃ q`. -/
theorem convolve_gl11RepGen_symN_pow_mul_symQ (a : ℕ) :
    convolve _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) h (symN k ^ a * symQ k) =
      a • (gl11RepGen n (gl11N k) * h (symN k ^ (a - 1) * symQ k)) +
        gl11RepGen n (gl11Q k) * h (symN k ^ a) := by
  have hN : gl11N k ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part 0 :=
    gl11N_mem k
  have hw : ∀ h' : SuperSymmetricAlgebra (gl11 k) →ₗ[k] Matrix (Fin 2) (Fin 2) k,
      convolve _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) h' (symQ k) =
        gl11RepGen n (gl11Q k) * h' 1 + 0 * h' 1 := by
    intro h'
    rw [symQ, convolve_ι, LinearMap.comp_apply, LinearMap.comp_apply, linearPart_one,
      linearPart_ι, map_zero, zero_mul, zero_mul, add_zero]
  have key := convolve_linearPart_ι_pow_mul (bracket_eq_zero (gl11 k)) (gl11RepGen n) hN hw a h
  rw [mul_one, zero_mul, add_zero] at key
  exact key

/-- The convolution of `S(gl(1|1)) → gl(1|1) → M₂(k)` with `h` at `nᵃ p q`. -/
theorem convolve_gl11RepGen_symN_pow_mul_symP_mul_symQ (a : ℕ) :
    convolve _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) h (symN k ^ a * (symP k * symQ k)) =
      a • (gl11RepGen n (gl11N k) * h (symN k ^ (a - 1) * (symP k * symQ k))) +
        (gl11RepGen n (gl11P k) * h (symN k ^ a * symQ k) -
          gl11RepGen n (gl11Q k) * h (symN k ^ a * symP k)) := by
  have hN : gl11N k ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part 0 :=
    gl11N_mem k
  have hP : gl11P k ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part 1 :=
    gl11P_mem k
  have hQ : gl11Q k ∈ (LieSuperalgebraB.abelian (gl11 k).part (gl11 k).isCompl).part 1 :=
    gl11Q_mem k
  have hw : ∀ h' : SuperSymmetricAlgebra (gl11 k) →ₗ[k] Matrix (Fin 2) (Fin 2) k,
      convolve _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) h' (symP k * symQ k) =
        gl11RepGen n (gl11P k) * h' (symQ k) + -gl11RepGen n (gl11Q k) * h' (symP k) := by
    intro h'
    rw [symP, symQ, convolve_ι_mul_ι _ _ hP hQ, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, linearPart_one, linearPart_ι, linearPart_ι,
      linearPart_ι_mul_ι, map_zero, zero_mul, zero_mul, add_zero, zero_add, ZMod.val_one,
      mul_one, pow_one, neg_one_smul, neg_mul]
  have key := convolve_linearPart_ι_pow_mul (bracket_eq_zero (gl11 k)) (gl11RepGen n) hN hw a h
  rw [neg_mul, ← sub_eq_add_neg] at key
  exact key

end Convolution


section Values

variable (n : k)

/-- The `a`-th convolution power of `S(gl(1|1)) → gl(1|1) → M₂(k)` at `nᵃ`, on the highest
weight vector. -/
theorem convPow_gl11RepGen_symN_pow_mulVec (a : ℕ) :
    (convPow _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) a (symN k ^ a)).mulVec ![1, 0] =
      ![(a.factorial : k) * n ^ a, 0] := by
  induction a with
  | zero =>
    rw [pow_zero, convPow_zero_one, Matrix.one_mulVec, Nat.factorial_zero, Nat.cast_one, pow_zero,
      mul_one]
  | succ a ih =>
    rw [convPow_succ, convolve_gl11RepGen_symN_pow, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul k, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ih,
      gl11RepGen_gl11N_mulVec, Nat.factorial_succ]
    ext i
    fin_cases i
    · simp
      ring
    · simp

/-- The `(a + 1)`-st convolution power of `S(gl(1|1)) → gl(1|1) → M₂(k)` at `nᵃ p` kills the
highest weight vector. -/
theorem convPow_gl11RepGen_symN_pow_mul_symP_mulVec (a : ℕ) :
    (convPow _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) (a + 1) (symN k ^ a * symP k)).mulVec
        ![1, 0] = ![0, 0] := by
  induction a with
  | zero =>
    rw [convPow_succ, convolve_gl11RepGen_symN_pow_mul_symP, zero_smul, zero_add,
      ← Matrix.mulVec_mulVec, convPow_gl11RepGen_symN_pow_mulVec, gl11RepGen_gl11P_mulVec]
  | succ a ih =>
    rw [convPow_succ, convolve_gl11RepGen_symN_pow_mul_symP, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul k, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ih, ← Matrix.mulVec_mulVec, convPow_gl11RepGen_symN_pow_mulVec, gl11RepGen_gl11N_mulVec,
      gl11RepGen_gl11P_mulVec]
    ext i
    fin_cases i <;> simp

/-- The `(a + 1)`-st convolution power of `S(gl(1|1)) → gl(1|1) → M₂(k)` at `nᵃ q`, on the
highest weight vector. -/
theorem convPow_gl11RepGen_symN_pow_mul_symQ_mulVec (a : ℕ) :
    (convPow _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) (a + 1) (symN k ^ a * symQ k)).mulVec
        ![1, 0] = ![0, (a.factorial : k) * (n ^ (a + 1) - (n - 1) ^ (a + 1))] := by
  induction a with
  | zero =>
    rw [convPow_succ, convolve_gl11RepGen_symN_pow_mul_symQ, zero_smul, zero_add,
      ← Matrix.mulVec_mulVec, convPow_gl11RepGen_symN_pow_mulVec, gl11RepGen_gl11Q_mulVec]
    ext i
    fin_cases i <;> simp
  | succ a ih =>
    rw [convPow_succ, convolve_gl11RepGen_symN_pow_mul_symQ, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul k, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ih, ← Matrix.mulVec_mulVec, convPow_gl11RepGen_symN_pow_mulVec, gl11RepGen_gl11N_mulVec,
      gl11RepGen_gl11Q_mulVec, Nat.factorial_succ]
    ext i
    fin_cases i
    · simp
    · simp
      ring

/-- The `(a + 2)`-nd convolution power of `S(gl(1|1)) → gl(1|1) → M₂(k)` at `nᵃ p q`, on the
highest weight vector. -/
theorem convPow_gl11RepGen_symN_pow_mul_symP_mul_symQ_mulVec (a : ℕ) :
    (convPow _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) (a + 2)
        (symN k ^ a * (symP k * symQ k))).mulVec ![1, 0] =
      ![(a.factorial : k) * ((a + 2) * n ^ (a + 1) - n ^ (a + 2) + (n - 1) ^ (a + 2)), 0] := by
  induction a with
  | zero =>
    rw [convPow_succ, convolve_gl11RepGen_symN_pow_mul_symP_mul_symQ, zero_smul, zero_add,
      Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      convPow_gl11RepGen_symN_pow_mul_symQ_mulVec, convPow_gl11RepGen_symN_pow_mul_symP_mulVec,
      gl11RepGen_gl11P_mulVec, gl11RepGen_gl11Q_mulVec]
    ext i
    fin_cases i
    · simp
      ring
    · simp
  | succ a ih =>
    rw [convPow_succ, convolve_gl11RepGen_symN_pow_mul_symP_mul_symQ, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul k, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      ih, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      convPow_gl11RepGen_symN_pow_mul_symQ_mulVec, convPow_gl11RepGen_symN_pow_mul_symP_mulVec,
      gl11RepGen_gl11N_mulVec, gl11RepGen_gl11P_mulVec, gl11RepGen_gl11Q_mulVec,
      Nat.factorial_succ]
    ext i
    fin_cases i
    · simp
      ring
    · simp

end Values


/-- The degree series of `nᵃ p q`: it is homogeneous of degree `a + 2`. -/
theorem degreeSeries_symN_pow_mul_symP_mul_symQ (a : ℕ) :
    degreeSeries _ (bracket_eq_zero (gl11 k)) (symN k ^ a * (symP k * symQ k)) =
      Polynomial.monomial (a + 2) (symN k ^ a * (symP k * symQ k)) := by
  rw [map_mul, symN, symP, symQ, degreeSeries_ι_pow, degreeSeries_ι_mul_ι,
    Polynomial.monomial_mul_monomial]

/-- The two-dimensional representation after `S(gl(1|1)) → gl(1|1) → U(gl(1|1))` is
`S(gl(1|1)) → gl(1|1) → M₂(k)`. -/
theorem gl11Rep_comp_ι_comp_linearPart (n : k) :
    (gl11Rep n).toLinearMap ∘ₗ (UniversalEnveloping.ι (gl11 k) ∘ₗ linearPart (gl11 k)) =
      gl11RepGen n ∘ₗ linearPart (gl11 k) :=
  LinearMap.ext fun _ => gl11Rep_ι n _

/-- In the two-dimensional representation the symmetrization of `nᵃ p q` is `1 / (a + 2)!` times
the `(a + 2)`-nd convolution power of `S(gl(1|1)) → gl(1|1) → M₂(k)`. -/
theorem gl11Rep_symmetrization_symN_pow_mul_symP_mul_symQ (n : k) (a : ℕ) :
    gl11Rep n (symmetrization (gl11 k) (symN k ^ a * (symP k * symQ k))) =
      (((a + 2).factorial : k)⁻¹) •
        convPow _ (gl11RepGen n ∘ₗ linearPart (gl11 k)) (a + 2)
          (symN k ^ a * (symP k * symQ k)) := by
  rw [symmetrization, byDegree_of_degreeSeries _ _ (degreeSeries_symN_pow_mul_symP_mul_symQ a),
    LinearMap.smul_apply, map_smul, algHom_convPow, gl11Rep_comp_ι_comp_linearPart]

/-- In the two-dimensional representation of `gl(1|1)` with highest weight `n`, the
symmetrization of the invariant `Pᵢ = e nⁱ - i nⁱ⁻¹ p q` multiplies the highest weight vector by
`(nⁱ⁺¹ - (n - 1)ⁱ⁺¹) / (i + 1)`. -/
theorem gl11Rep_symmetrization_gl11Inv (n : k) (i : ℕ) :
    (gl11Rep n (symmetrization (gl11 k) (gl11Inv k i))).mulVec ![1, 0] =
      gl11Weight n i • ![1, 0] := by
  rcases i with _ | a
  · rw [gl11Inv_zero, symE, symmetrization_ι, gl11Rep_ι_gl11E, Matrix.one_mulVec, gl11Weight]
    simp
  · rw [gl11Inv_succ, map_sub, map_smul, map_sub, map_smul, gl11Rep_symmetrization_symE_mul,
      gl11Rep_symmetrization_symN_pow_mul_symP_mul_symQ, symN,
      symmetrization_ι_pow (gl11N_mem k), map_pow, gl11Rep_ι, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, gl11RepGen_gl11N_pow_mulVec,
      ← symN, convPow_gl11RepGen_symN_pow_mul_symP_mul_symQ_mulVec, gl11Weight,
      Nat.factorial_succ, Nat.factorial_succ]
    have h1 : ((a : k) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have h2 : ((a : k) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + 1)
    have h3 : (a.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero a)
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp

end Duflo

end LieSuper
