import Canon.Lemmas.LieSuper.OctCross
import Canon.Lemmas.LieSuper.Classical
import Canon.Lemmas.LieSuper.FFour

/-!
# The exceptional Lie superalgebra `G(3)`

This file builds `G(3)` over a field as `LieSuperalgebraB.planeExtension`: its even part is
`sl(2) × G₂` and its odd part is `k² ⊗ V`, where `V = k⁷` is the space of imaginary octonions and
`G₂` is the Lie algebra of the skew-symmetric derivations of their cross product.

* `LieSuperalgebraB.octLeft u` is the matrix of `x ↦ u × x`; the identities of the cross product
  are `LieSuperalgebraB.octLeft_transpose`, `LieSuperalgebraB.octLeft_mulVec_comm` and
  `LieSuperalgebraB.octLeft_mul_add`.
* `LieSuperalgebraB.octDerivation_mem`: the matrices `D(s, t)` are derivations of the cross
  product; `LieSuperalgebraB.mul_octDerivation_sub`: `D` is equivariant;
  `LieSuperalgebraB.octDerivation_mulVec_add`: the cubic identity
  `D(t, u) s + D(s, u) t = -4 (⟨t, u⟩ s + ⟨s, u⟩ t - 2 ⟨s, t⟩ u)`.
* `LieSuperalgebraB.sum_octDerivation_single`: in characteristic zero every derivation `X` of the
  cross product is a combination of the `D(s, t)`, namely `Σ_p D(e_p, X e_p) = 12 X`.
* `LieSuperalgebraB.finrank_gTwoSubmodule`: in characteristic zero the derivations of the cross
  product have dimension `14`.
* `LieSuperalgebraB.gTwo` is the Lie algebra `G₂` and `LieSuperalgebraB.gThree` is the Lie
  superalgebra; in characteristic zero it is simple (`LieSuperalgebraB.gThree_isSimple`), and it is
  `G(3)` in the sense of `LieSuperalgebraB.IsGThree` (`LieSuperalgebraB.gThree_isGThree`).

The identities between the integer matrices of the cross product are in
`Canon.Lemmas.LieSuper.OctCross`.
-/

namespace LieSuperalgebraB

open Matrix

section OctMatrices

variable (F : Type*) [Field F]

/-- The matrix of the cross product with the `i`-th imaginary unit octonion, `x ↦ e_i × x`. -/
def octLMat (i : Fin 7) : Matrix (Fin 7) (Fin 7) F :=
  Matrix.of fun a b => (octL i a b : F)

/-- The matrix of the derivation `D(e_p, e_q)` on the imaginary octonions. -/
def octDMat (p q : Fin 7) : Matrix (Fin 7) (Fin 7) F :=
  Matrix.of fun a b => (octD p q a b : F)

/-- The entries of `octLMat`. -/
theorem octLMat_apply (i a b : Fin 7) : octLMat F i a b = (octL i a b : F) :=
  rfl

/-- The entries of `octDMat`. -/
theorem octDMat_apply (p q a b : Fin 7) : octDMat F p q a b = (octD p q a b : F) :=
  rfl

/-- The matrices `octLMat` are skew-symmetric. -/
theorem octLMat_transpose (i : Fin 7) : (octLMat F i)ᵀ = -octLMat F i := by
  ext a b
  rw [Matrix.transpose_apply, Matrix.neg_apply, octLMat_apply, octLMat_apply, octL_transpose,
    Int.cast_neg]

/-- `L_i L_j + L_j L_i = e_j e_iᵀ + e_i e_jᵀ - 2 δ_ij`. -/
theorem octLMat_mul_add (i j : Fin 7) :
    octLMat F i * octLMat F j + octLMat F j * octLMat F i =
      Matrix.single j i 1 + Matrix.single i j 1 -
        (if i = j then (2 : F) else 0) • (1 : Matrix (Fin 7) (Fin 7) F) := by
  ext a b
  have h := congrArg (Int.cast (R := F)) (octL_mul_add i j a b)
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, octLMat_apply,
    Matrix.single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  push_cast at h
  rw [h]
  simp only [ite_and, mul_ite, mul_one, mul_zero, @eq_comm _ j a, @eq_comm _ i a, @eq_comm _ i b,
    @eq_comm _ j b]
  congr 1
  split_ifs <;> rfl

/-- The matrices `octDMat` are derivations of the cross product. -/
theorem octDMat_mul_sub (p q i : Fin 7) :
    octDMat F p q * octLMat F i - octLMat F i * octDMat F p q =
      ∑ m, octDMat F p q m i • octLMat F m := by
  ext a b
  have h := congrArg (Int.cast (R := F)) (octD_mul_sub p q i a b)
  simp only [Matrix.sub_apply, Matrix.mul_apply, octLMat_apply, octDMat_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  push_cast at h
  exact h

end OctMatrices

section OctLeft

variable {F : Type*} [Field F]

/-- A double sum with one non-zero term. -/
theorem sum_sum_ite_eq {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [AddCommMonoid M] (x : ι) (y : κ) (f : ι → κ → M) :
    ∑ i, ∑ j, (if i = x then (if j = y then f i j else 0) else 0) = f x y := by
  rw [Finset.sum_eq_single x]
  · simp only [if_true]
    rw [Finset.sum_eq_single y, if_pos rfl]
    · intro b _ hb
      rw [if_neg hb]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The matrix of the cross product with an imaginary octonion `u`, `x ↦ u × x`. -/
def octLeft (u : Fin 7 → F) : Matrix (Fin 7) (Fin 7) F :=
  ∑ i, u i • octLMat F i

/-- `octLeft` is additive. -/
theorem octLeft_add (u v : Fin 7 → F) : octLeft (u + v) = octLeft u + octLeft v := by
  simp only [octLeft, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- `octLeft` is homogeneous. -/
theorem octLeft_smul (c : F) (u : Fin 7 → F) : octLeft (c • u) = c • octLeft u := by
  simp only [octLeft, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- `octLeft` of a linear combination. -/
theorem octLeft_sum {ι : Type*} (s : Finset ι) (c : ι → F) (u : ι → Fin 7 → F) :
    octLeft (∑ k ∈ s, c k • u k) = ∑ k ∈ s, c k • octLeft (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [octLeft]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, octLeft_add, octLeft_smul, ih]

/-- `octLeft` of a basis vector. -/
theorem octLeft_single (i : Fin 7) : octLeft (Pi.single i (1 : F)) = octLMat F i := by
  simp [octLeft, Pi.single_apply]

/-- The entries of `octLeft`. -/
theorem octLeft_apply (u : Fin 7 → F) (a b : Fin 7) :
    octLeft u a b = ∑ i, u i * (octL i a b : F) := by
  simp [octLeft, Matrix.sum_apply, octLMat_apply]

/-- The cross product is the action of the matrix `octLeft`. -/
theorem octCross_eq (u v : Fin 7 → F) : octCross u v = octLeft u *ᵥ v := by
  funext k
  simp only [octCross, Matrix.mulVec, dotProduct, octLeft_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [octL, octSign_eq_octSignBit]
  split_ifs <;> push_cast <;> ring

/-- The matrices `octLeft` are skew-symmetric. -/
theorem octLeft_transpose (u : Fin 7 → F) : (octLeft u)ᵀ = -octLeft u := by
  simp only [octLeft, Matrix.transpose_sum, Matrix.transpose_smul, octLMat_transpose, smul_neg,
    Finset.sum_neg_distrib]

/-- The cross product is antisymmetric. -/
theorem octLeft_mulVec_comm (u v : Fin 7 → F) : octLeft u *ᵥ v = -(octLeft v *ᵥ u) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, octLeft_apply, Finset.sum_mul, Pi.neg_apply,
    ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  rw [octL_antisymm i k b, Int.cast_neg]
  ring

/-- The product of two matrices `octLeft`. -/
theorem octLeft_mul (a b : Fin 7 → F) :
    octLeft a * octLeft b = ∑ i, ∑ j, (a i * b j) • (octLMat F i * octLMat F j) := by
  simp only [octLeft, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-- The double cross product: `L_a L_b + L_b L_a = b aᵀ + a bᵀ - 2 ⟨a, b⟩`. -/
theorem octLeft_mul_add (a b : Fin 7 → F) :
    octLeft a * octLeft b + octLeft b * octLeft a =
      Matrix.vecMulVec b a + Matrix.vecMulVec a b -
        (2 * a ⬝ᵥ b) • (1 : Matrix (Fin 7) (Fin 7) F) := by
  have h1 : octLeft a * octLeft b + octLeft b * octLeft a =
      ∑ i, ∑ j, (a i * b j) • (octLMat F i * octLMat F j + octLMat F j * octLMat F i) := by
    rw [octLeft_mul, octLeft_mul b a, Finset.sum_comm (f := fun i j => (b i * a j) • _)]
    simp only [smul_add, Finset.sum_add_distrib, mul_comm (b _) (a _)]
  rw [h1]
  ext x y
  simp only [octLMat_mul_add, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    dotProduct]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_and, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]
  rw [sum_sum_ite_eq]
  by_cases hxy : x = y
  · simp only [hxy, if_true, Finset.sum_ite_eq, Finset.mem_univ]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [hxy, if_false, Finset.sum_const_zero]
    ring

end OctLeft

section OctDerivation

variable {F : Type*} [Field F]

/-- The derivation `D(s, t)` in terms of the matrices of the cross product:
`D(s, t) = L_{s × t} + 3 L_s L_t + 3 ⟨s, t⟩ - 3 s tᵀ`. -/
theorem octDerivation_eq (s t : Fin 7 → F) :
    octDerivation s t = octLeft (octLeft s *ᵥ t) + (3 : F) • (octLeft s * octLeft t) +
      (3 * s ⬝ᵥ t) • (1 : Matrix (Fin 7) (Fin 7) F) - (3 : F) • Matrix.vecMulVec s t := by
  ext a b
  have key : (octLeft s *ᵥ (octLeft t).col b) a = (octLeft s * octLeft t) a b := by
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  simp only [octDerivation, Matrix.of_apply, octCross_eq, Matrix.mulVec_single_one, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Matrix.col_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.single_apply,
    key]
  ring

/-- `D(s, t)` applied to a vector:
`D(s, t) x = (s × t) × x + 3 s × (t × x) + 3 ⟨s, t⟩ x - 3 ⟨t, x⟩ s`. -/
theorem octDerivation_mulVec (s t x : Fin 7 → F) :
    octDerivation s t *ᵥ x = octLeft (octLeft s *ᵥ t) *ᵥ x +
      (3 : F) • (octLeft s *ᵥ (octLeft t *ᵥ x)) + (3 * s ⬝ᵥ t) • x - (3 * t ⬝ᵥ x) • s := by
  rw [octDerivation_eq, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec]
  simp [mul_smul]

/-- The matrices `D(s, t)` are skew-symmetric. -/
theorem octDerivation_transpose (s t : Fin 7 → F) :
    (octDerivation s t)ᵀ = -octDerivation s t := by
  have h := octLeft_mul_add s t
  rw [octDerivation_eq]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_mul, octLeft_transpose, Matrix.transpose_one, Matrix.transpose_vecMulVec,
    neg_mul_neg]
  linear_combination (norm := module) (3 : F) • h

/-- `D(s, t)` is antisymmetric in `s` and `t`. -/
theorem octDerivation_antisymm (s t : Fin 7 → F) : octDerivation s t = -octDerivation t s := by
  have h := octLeft_mul_add s t
  have hc := octLeft_mulVec_comm s t
  rw [octDerivation_eq, octDerivation_eq, hc, dotProduct_comm t s]
  have hn : octLeft (-(octLeft t *ᵥ s)) = -octLeft (octLeft t *ᵥ s) := by
    rw [← neg_one_smul F, octLeft_smul, neg_one_smul]
  rw [hn]
  linear_combination (norm := module) (3 : F) • h

end OctDerivation

section GTwo

variable {F : Type*} [Field F]

/-- A matrix is a derivation of the cross product exactly when its commutator with every
`octLeft u` is `octLeft` of the image of `u`. -/
theorem mem_gTwoSubmodule_iff {X : Matrix (Fin 7) (Fin 7) F} :
    X ∈ gTwoSubmodule F ↔
      Xᵀ = -X ∧ ∀ u, X * octLeft u - octLeft u * X = octLeft (X *ᵥ u) := by
  change (Xᵀ = -X ∧ ∀ u v, X *ᵥ octCross u v = octCross (X *ᵥ u) v + octCross u (X *ᵥ v)) ↔ _
  refine and_congr_right fun _ => forall_congr' fun u => ?_
  rw [Matrix.ext_iff_mulVec]
  refine forall_congr' fun v => ?_
  rw [octCross_eq, octCross_eq, octCross_eq, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, sub_eq_iff_eq_add]

/-- `octLeft` of the image of a basis vector. -/
theorem octLeft_mulVec_single (X : Matrix (Fin 7) (Fin 7) F) (i : Fin 7) :
    octLeft (X *ᵥ Pi.single i 1) = ∑ m, X m i • octLMat F m := by
  rw [Matrix.mulVec_single_one]
  rfl

/-- A skew-symmetric matrix whose commutator with each `octLMat i` is `Σ_m X_{m i} L_m` is a
derivation of the cross product. -/
theorem mem_gTwoSubmodule_of_octLMat {X : Matrix (Fin 7) (Fin 7) F} (hX : Xᵀ = -X)
    (h : ∀ i, X * octLMat F i - octLMat F i * X = ∑ m, X m i • octLMat F m) :
    X ∈ gTwoSubmodule F := by
  refine mem_gTwoSubmodule_iff.2 ⟨hX, fun u => ?_⟩
  have hu : u = ∑ i, u i • Pi.single i (1 : F) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : X * octLeft u - octLeft u * X =
      ∑ i, u i • (X * octLMat F i - octLMat F i * X) := by
    simp only [octLeft, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      Finset.sum_sub_distrib]
  rw [h1]
  conv_rhs => rw [hu, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul]
  rw [octLeft_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h, octLeft_mulVec_single]

/-- The commutator of a derivation of the cross product with `octLMat i`. -/
theorem mul_octLMat_sub {X : Matrix (Fin 7) (Fin 7) F} (hX : X ∈ gTwoSubmodule F) (i : Fin 7) :
    X * octLMat F i - octLMat F i * X = ∑ m, X m i • octLMat F m := by
  have h := (mem_gTwoSubmodule_iff.1 hX).2 (Pi.single i 1)
  rwa [octLeft_single, octLeft_mulVec_single] at h

/-- The derivations of the cross product are closed under the commutator. -/
theorem mul_sub_mem_gTwoSubmodule {X Y : Matrix (Fin 7) (Fin 7) F} (hX : X ∈ gTwoSubmodule F)
    (hY : Y ∈ gTwoSubmodule F) : X * Y - Y * X ∈ gTwoSubmodule F := by
  obtain ⟨hX1, hX2⟩ := mem_gTwoSubmodule_iff.1 hX
  obtain ⟨hY1, hY2⟩ := mem_gTwoSubmodule_iff.1 hY
  refine mem_gTwoSubmodule_iff.2 ⟨?_, fun u => ?_⟩
  · rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hX1, hY1]
    noncomm_ring
  · have e1 := hX2 u
    have e2 := hY2 u
    have e3 := hX2 (Y *ᵥ u)
    have e4 := hY2 (X *ᵥ u)
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hs : octLeft (X *ᵥ (Y *ᵥ u) - Y *ᵥ (X *ᵥ u)) =
        octLeft (X *ᵥ (Y *ᵥ u)) - octLeft (Y *ᵥ (X *ᵥ u)) := by
      rw [sub_eq_add_neg, octLeft_add, ← neg_one_smul F (Y *ᵥ (X *ᵥ u)), octLeft_smul, neg_one_smul,
        ← sub_eq_add_neg]
    rw [hs, ← e3, ← e4, ← e1, ← e2]
    noncomm_ring

end GTwo

section Pairing

variable {F : Type*} [Field F]

/-- `D(s, t)` as a bilinear map. -/
def octDer : (Fin 7 → F) →ₗ[F] (Fin 7 → F) →ₗ[F] Matrix (Fin 7) (Fin 7) F :=
  LinearMap.mk₂ F octDerivation
    (fun s s' t => by
      simp only [octDerivation_eq, octLeft_add, Matrix.add_mulVec, add_mul, add_dotProduct,
        Matrix.add_vecMulVec]
      module)
    (fun c s t => by
      simp only [octDerivation_eq, octLeft_smul, Matrix.smul_mulVec, smul_mul_assoc,
        smul_dotProduct, Matrix.smul_vecMulVec, smul_eq_mul]
      module)
    (fun s t t' => by
      simp only [octDerivation_eq, octLeft_add, Matrix.mulVec_add, mul_add, dotProduct_add,
        Matrix.vecMulVec_add]
      module)
    (fun c s t => by
      simp only [octDerivation_eq, octLeft_smul, Matrix.mulVec_smul, mul_smul_comm,
        dotProduct_smul, Matrix.vecMulVec_smul, smul_eq_mul]
      module)

/-- The formula for `octDer`. -/
theorem octDer_apply (s t : Fin 7 → F) : octDer s t = octDerivation s t :=
  rfl

/-- `D(e_p, e_q)` is the matrix `octDMat p q`. -/
theorem octDerivation_single (p q : Fin 7) :
    octDerivation (Pi.single p (1 : F)) (Pi.single q 1) = octDMat F p q := by
  rw [octDerivation_eq, octLeft_single, octLeft_single, Matrix.mulVec_single_one]
  ext a b
  simp only [octLeft_apply, Matrix.col_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
    octLMat_apply, octDMat_apply, octD, smul_eq_mul, single_dotProduct, Pi.single_apply, one_mul]
  push_cast
  congr 1
  · congr 1
    split_ifs <;> simp
  · split_ifs <;> simp

/-- The matrices `octDMat` are derivations of the cross product. -/
theorem octDMat_mem (p q : Fin 7) : octDMat F p q ∈ gTwoSubmodule F := by
  refine mem_gTwoSubmodule_of_octLMat ?_ (octDMat_mul_sub F p q)
  rw [← octDerivation_single, octDerivation_transpose]

/-- The expansion of `D(s, t)` on the matrices `D(e_p, e_q)`. -/
theorem octDerivation_eq_sum (s t : Fin 7 → F) :
    octDerivation s t = ∑ p, ∑ q, (s p * t q) • octDMat F p q := by
  have hs : s = ∑ p, s p • Pi.single p (1 : F) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  have ht : t = ∑ q, t q • Pi.single q (1 : F) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← octDer_apply]
  conv_lhs => rw [hs, ht]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, octDer_apply,
    octDerivation_single, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]

/-- The matrices `D(s, t)` are derivations of the cross product. -/
theorem octDerivation_mem (s t : Fin 7 → F) : octDerivation s t ∈ gTwoSubmodule F := by
  rw [octDerivation_eq_sum]
  exact Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ =>
    Submodule.smul_mem _ _ (octDMat_mem p q)

/-- `D` is equivariant under the derivations of the cross product. -/
theorem mul_octDerivation_sub {X : Matrix (Fin 7) (Fin 7) F} (hX : X ∈ gTwoSubmodule F)
    (s t : Fin 7 → F) :
    X * octDerivation s t - octDerivation s t * X =
      octDerivation (X *ᵥ s) t + octDerivation s (X *ᵥ t) := by
  obtain ⟨hX1, hX2⟩ := mem_gTwoSubmodule_iff.1 hX
  have e1 := hX2 s
  have e2 := hX2 t
  have e3 := hX2 (octLeft s *ᵥ t)
  have e4 : X *ᵥ (octLeft s *ᵥ t) = octLeft (X *ᵥ s) *ᵥ t + octLeft s *ᵥ (X *ᵥ t) := by
    rw [Matrix.mulVec_mulVec, sub_eq_iff_eq_add.1 e1, Matrix.add_mulVec, Matrix.mulVec_mulVec]
  have e5 : (X *ᵥ s) ⬝ᵥ t + s ⬝ᵥ (X *ᵥ t) = 0 := by
    rw [mulVec_dotProduct_of_transpose hX1, neg_add_cancel]
  have e6 : t ᵥ* X = -(X *ᵥ t) := by
    rw [← Matrix.mulVec_transpose, hX1, Matrix.neg_mulVec]
  have e7 : (3 * (X *ᵥ s) ⬝ᵥ t) • (1 : Matrix (Fin 7) (Fin 7) F) +
      (3 * s ⬝ᵥ (X *ᵥ t)) • (1 : Matrix (Fin 7) (Fin 7) F) = 0 := by
    rw [← add_smul, ← mul_add, e5, mul_zero, zero_smul]
  have e8 : octLeft (octLeft (X *ᵥ s) *ᵥ t) + octLeft (octLeft s *ᵥ (X *ᵥ t)) =
      X * octLeft (octLeft s *ᵥ t) - octLeft (octLeft s *ᵥ t) * X := by
    rw [e3, e4, octLeft_add]
  rw [octDerivation_eq, octDerivation_eq, octDerivation_eq]
  simp only [mul_sub, mul_add, sub_mul, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, e6, Matrix.vecMulVec_neg]
  have e9 : X * (octLeft s * octLeft t) - octLeft s * octLeft t * X =
      octLeft (X *ᵥ s) * octLeft t + octLeft s * octLeft (X *ᵥ t) := by
    rw [← e1, ← e2]
    noncomm_ring
  linear_combination (norm := module) (-1 : F) • e7 - e8 + (3 : F) • e9

/-- The cubic identity of the derivations `D(s, t)`:
`D(t, u) s + D(s, u) t = -4 (⟨t, u⟩ s + ⟨s, u⟩ t - 2 ⟨s, t⟩ u)`. -/
theorem octDerivation_mulVec_add (s t u : Fin 7 → F) :
    octDerivation t u *ᵥ s + octDerivation s u *ᵥ t =
      (-4 : F) • ((t ⬝ᵥ u) • s + (s ⬝ᵥ u) • t - (2 * s ⬝ᵥ t) • u) := by
  have h := congrArg (fun M : Matrix (Fin 7) (Fin 7) F => M *ᵥ u) (octLeft_mul_add s t)
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul] at h
  rw [octDerivation_mulVec, octDerivation_mulVec, octLeft_mulVec_comm (octLeft t *ᵥ u) s,
    octLeft_mulVec_comm (octLeft s *ᵥ u) t, octLeft_mulVec_comm u s, octLeft_mulVec_comm u t,
    Matrix.mulVec_neg, Matrix.mulVec_neg, dotProduct_comm u s, dotProduct_comm u t]
  linear_combination (norm := module) (-4 : F) • h

end Pairing

section Generation

variable (F : Type*) [Field F]

/-- The defect `X L_p - L_p X - Σ_m X_{m p} L_m` of a matrix `X` from being a derivation of the
cross product, as a linear map in `X`. -/
def octDefect (p : Fin 7) : Matrix (Fin 7) (Fin 7) F →ₗ[F] Matrix (Fin 7) (Fin 7) F :=
  LinearMap.mulRight F (octLMat F p) - LinearMap.mulLeft F (octLMat F p) -
    ∑ m, (Matrix.entryLinearMap F F m p).smulRight (octLMat F m)

variable {F}

/-- The formula for `octDefect`. -/
theorem octDefect_apply (p : Fin 7) (X : Matrix (Fin 7) (Fin 7) F) :
    octDefect F p X = X * octLMat F p - octLMat F p * X - ∑ m, X m p • octLMat F m := by
  simp [octDefect, LinearMap.sum_apply]

/-- The entries of `octDefect` on a matrix unit. -/
theorem octDefect_single_apply (p r s m b : Fin 7) :
    octDefect F p (Matrix.single r s 1) m b =
      (((if m = r then octL p s b else 0) - (if b = s then octL p m r else 0) -
        (if s = p then octL r m b else 0) : ℤ) : F) := by
  rw [octDefect_apply]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.single_apply, octLMat_apply, smul_eq_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, ite_and]
  push_cast
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  congr 1
  · congr 1
    · by_cases hrm : r = m
      · simp [hrm]
      · simp [hrm, Ne.symm hrm]
    · by_cases hsb : s = b
      · simp [hsb]
      · simp [hsb, Ne.symm hsb]

/-- The identity behind `Σ_p D(e_p, X e_p) = 12 X`: for every matrix `X`,
`2 (Σ_{p,q} X_{q p} D(e_p, e_q) - 12 X) = -3 Σ_p L_p R_p(X) + Σ_p R_p(X)ᵀ L_p`, where `R_p(X)`
is the defect `octDefect`. -/
theorem sum_smul_octDMat_sub (X : Matrix (Fin 7) (Fin 7) F) :
    (2 : F) • (∑ p, ∑ q, X q p • octDMat F p q - (12 : F) • X) =
      (-3 : F) • ∑ p, octLMat F p * octDefect F p X +
        ∑ p, (octDefect F p X)ᵀ * octLMat F p := by
  let f : Matrix (Fin 7) (Fin 7) F →ₗ[F] Matrix (Fin 7) (Fin 7) F :=
    (2 : F) • (∑ p, ∑ q, (Matrix.entryLinearMap F F q p).smulRight (octDMat F p q) -
      (12 : F) • LinearMap.id)
  let g : Matrix (Fin 7) (Fin 7) F →ₗ[F] Matrix (Fin 7) (Fin 7) F :=
    (-3 : F) • ∑ p, (LinearMap.mulLeft F (octLMat F p)).comp (octDefect F p) +
      ∑ p, (LinearMap.mulRight F (octLMat F p)).comp
        ((Matrix.transposeLinearEquiv (Fin 7) (Fin 7) F F).toLinearMap.comp (octDefect F p))
  have hfg : f = g := by
    refine Matrix.ext_linearMap F fun r s => LinearMap.ext_ring ?_
    ext a b
    have h := congrArg (Int.cast (R := F)) (octD_generation r s a b)
    have htr : ∀ M : Matrix (Fin 7) (Fin 7) F,
        (Matrix.transposeLinearEquiv (Fin 7) (Fin 7) F F) M = Mᵀ := fun _ => rfl
    have e1 : (if r = a ∧ s = b then (1 : F) else 0) =
        if a = r then (if b = s then (1 : F) else 0) else 0 := by
      rcases eq_or_ne a r with rfl | h1 <;> rcases eq_or_ne b s with rfl | h2
      · simp
      · simp [h2, h2.symm]
      · simp [h1, h1.symm]
      · simp [h1, h1.symm]
    simp only [f, g, LinearMap.comp_apply, Matrix.singleLinearMap_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      Matrix.entryLinearMap_apply, LinearMap.id_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearEquiv.coe_coe, htr,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.transpose_apply, octDefect_single_apply, octLMat_apply, octDMat_apply, smul_eq_mul,
      Matrix.single_apply, e1]
    simp only [ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast at h ⊢
    simp only [mul_ite, mul_one, mul_zero]
    exact h
  have h := congrArg (fun φ : Matrix (Fin 7) (Fin 7) F →ₗ[F] Matrix (Fin 7) (Fin 7) F => φ X) hfg
  simpa [f, g, LinearMap.sum_apply] using h

/-- Every derivation `X` of the cross product is a combination of the matrices `D(e_p, e_q)`:
`Σ_{p,q} X_{q p} D(e_p, e_q) = 12 X`. -/
theorem sum_smul_octDMat_of_mem [CharZero F] {X : Matrix (Fin 7) (Fin 7) F}
    (hX : X ∈ gTwoSubmodule F) : ∑ p, ∑ q, X q p • octDMat F p q = (12 : F) • X := by
  have h := sum_smul_octDMat_sub X
  have hd : ∀ p, octDefect F p X = 0 := fun p => by
    rw [octDefect_apply, mul_octLMat_sub hX, sub_self]
  simp only [hd, mul_zero, Matrix.transpose_zero, zero_mul, Finset.sum_const_zero, smul_zero,
    add_zero] at h
  exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left two_ne_zero)

/-- Every derivation of the cross product is a combination of the derivations `D(s, t)`:
`Σ_p D(e_p, X e_p) = 12 X`. -/
theorem sum_octDerivation_single [CharZero F] {X : Matrix (Fin 7) (Fin 7) F}
    (hX : X ∈ gTwoSubmodule F) :
    ∑ p, octDerivation (Pi.single p 1) (X *ᵥ Pi.single p 1) = (12 : F) • X := by
  rw [← sum_smul_octDMat_of_mem hX]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [octDerivation_eq_sum, Finset.sum_eq_single p]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Matrix.mulVec_single_one, Pi.single_eq_same, one_mul, Matrix.col_apply]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

end Generation

/-! ### The dimension of the derivations of the cross product -/

section Dimension

variable (F : Type*) [Field F]

/-- The `k`-th matrix of the basis of the derivations of the cross product. -/
def gTwoBasis (k : Fin 14) : Matrix (Fin 7) (Fin 7) F :=
  Matrix.of fun a b => (gTwoBasisZ k a b : F)

/-- The entries of `gTwoBasis`. -/
theorem gTwoBasis_apply (k : Fin 14) (a b : Fin 7) : gTwoBasis F k a b = (gTwoBasisZ k a b : F) :=
  rfl

/-- The matrices `gTwoBasis` are derivations of the cross product. -/
theorem gTwoBasis_mem (k : Fin 14) : gTwoBasis F k ∈ gTwoSubmodule F := by
  refine mem_gTwoSubmodule_of_octLMat ?_ fun i => ?_
  · ext a b
    rw [Matrix.transpose_apply, Matrix.neg_apply, gTwoBasis_apply, gTwoBasis_apply,
      gTwoBasisZ_transpose, Int.cast_neg]
  · ext a b
    have h := congrArg (Int.cast (R := F)) (gTwoBasisZ_mul_sub k i a b)
    simp only [Matrix.sub_apply, Matrix.mul_apply, octLMat_apply, gTwoBasis_apply,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast at h
    exact h

/-- Each `D(e_p, e_q)` is the combination of the matrices `gTwoBasis` given by its
coordinates. -/
theorem octDMat_eq_sum_gTwoBasis (p q : Fin 7) :
    octDMat F p q = ∑ k, octDMat F p q (gTwoRow k).1.1 (gTwoRow k).1.2 • gTwoBasis F k := by
  ext a b
  have h := congrArg (Int.cast (R := F)) (octD_eq_sum_gTwoBasisZ p q a b)
  simp only [octDMat_apply, gTwoBasis_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast at h
  exact h

variable {F}

/-- Every derivation of the cross product is the combination of the matrices `gTwoBasis` given
by its coordinates. -/
theorem eq_sum_gTwoBasis [CharZero F] {X : Matrix (Fin 7) (Fin 7) F} (hX : X ∈ gTwoSubmodule F) :
    X = ∑ k, X (gTwoRow k).1.1 (gTwoRow k).1.2 • gTwoBasis F k := by
  have h12 := sum_smul_octDMat_of_mem hX
  have hk : ∀ k, (12 : F) * X (gTwoRow k).1.1 (gTwoRow k).1.2 =
      ∑ p, ∑ q, X q p * octDMat F p q (gTwoRow k).1.1 (gTwoRow k).1.2 := by
    intro k
    have h := congrFun (congrFun h12 (gTwoRow k).1.1) (gTwoRow k).1.2
    simpa [Matrix.sum_apply] using h.symm
  have h : (12 : F) • X = (12 : F) • ∑ k, X (gTwoRow k).1.1 (gTwoRow k).1.2 • gTwoBasis F k := by
    rw [Finset.smul_sum]
    simp only [smul_smul, hk, Finset.sum_smul]
    rw [← h12]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_lhs => rw [octDMat_eq_sum_gTwoBasis F p q, Finset.smul_sum]
    simp only [smul_smul]
  exact smul_right_injective _ (by norm_num : (12 : F) ≠ 0) h

variable (F)

/-- The coordinates of the derivations of the cross product. -/
def gTwoEquiv [CharZero F] : gTwoSubmodule F ≃ₗ[F] (Fin 14 → F) where
  toFun X := fun k => (X : Matrix (Fin 7) (Fin 7) F) (gTwoRow k).1.1 (gTwoRow k).1.2
  invFun c := ⟨∑ k, c k • gTwoBasis F k,
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (gTwoBasis_mem F k)⟩
  left_inv X := Subtype.ext (eq_sum_gTwoBasis X.2).symm
  right_inv c := by
    funext j
    simp [Matrix.sum_apply, gTwoBasis_apply, gTwoBasisZ_coord]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The derivations of the cross product have dimension `14`. -/
theorem finrank_gTwoSubmodule [CharZero F] : Module.finrank F (gTwoSubmodule F) = 14 := by
  rw [(gTwoEquiv F).finrank_eq]
  simp

end Dimension

/-! ### The Lie superalgebra `G(3)` -/

section GThree

open Matrix LieAlgebra.SpecialLinear

attribute [local instance] LieRing.ofAssociativeRing

variable (F : Type*) [Field F]

/-- The Lie algebra `G₂` over a field, as the Lie algebra of the skew-symmetric derivations of
the cross product of the imaginary octonions. -/
def gTwo : LieSubalgebra F (Matrix (Fin 7) (Fin 7) F) :=
  { gTwoSubmodule F with
    lie_mem' := fun {X Y} hX hY => by
      rw [Ring.lie_def]
      exact mul_sub_mem_gTwoSubmodule hX hY }

variable {F} in
/-- The matrices of `gTwo` are the derivations of the cross product. -/
theorem coe_mem_gTwoSubmodule (X : gTwo F) : (X : Matrix (Fin 7) (Fin 7) F) ∈ gTwoSubmodule F :=
  X.2

/-- The seven-dimensional representation of `G₂`. -/
def gTwoAct : gTwo F →ₗ[F] (Fin 7 → F) →ₗ[F] (Fin 7 → F) where
  toFun X := Matrix.toLin' (X : Matrix (Fin 7) (Fin 7) F)
  map_add' X Y := by simp
  map_smul' c X := by simp

/-- The formula for `gTwoAct`. -/
theorem gTwoAct_apply (X : gTwo F) (v : Fin 7 → F) :
    gTwoAct F X v = (X : Matrix (Fin 7) (Fin 7) F) *ᵥ v :=
  rfl

/-- The pairing `D` of two vectors with values in `G₂`. -/
def gTwoPair : (Fin 7 → F) →ₗ[F] (Fin 7 → F) →ₗ[F] gTwo F :=
  LinearMap.mk₂ F (fun s t => ⟨octDerivation s t, octDerivation_mem s t⟩)
    (fun s s' t => Subtype.ext (by
      change octDer (s + s') t = octDer s t + octDer s' t
      rw [map_add, LinearMap.add_apply]))
    (fun c s t => Subtype.ext (by
      change octDer (c • s) t = c • octDer s t
      rw [map_smul, LinearMap.smul_apply]))
    (fun s t t' => Subtype.ext (by
      change octDer s (t + t') = octDer s t + octDer s t'
      rw [map_add]))
    (fun c s t => Subtype.ext (by
      change octDer s (c • t) = c • octDer s t
      rw [map_smul]))

variable {F}

/-- `gTwoAct` is a representation of the Lie algebra `G₂`. -/
theorem gTwoAct_lie (X Y : gTwo F) (v : Fin 7 → F) :
    gTwoAct F ⁅X, Y⁆ v = gTwoAct F X (gTwoAct F Y v) - gTwoAct F Y (gTwoAct F X v) := by
  simp only [gTwoAct_apply, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.sub_mulVec,
    Matrix.mulVec_mulVec]

/-- The dot product is invariant under `G₂`. -/
theorem dotProduct_gTwoAct (X : gTwo F) (s t : Fin 7 → F) :
    gTwoAct F X s ⬝ᵥ t + s ⬝ᵥ gTwoAct F X t = 0 := by
  rw [gTwoAct_apply, gTwoAct_apply,
    mulVec_dotProduct_of_transpose (coe_mem_gTwoSubmodule X).1, neg_add_cancel]

/-- `gTwoPair` is antisymmetric. -/
theorem gTwoPair_antisymm (s t : Fin 7 → F) : gTwoPair F s t = -gTwoPair F t s :=
  Subtype.ext (octDerivation_antisymm s t)

/-- `gTwoPair` is equivariant. -/
theorem lie_gTwoPair (X : gTwo F) (s t : Fin 7 → F) :
    ⁅X, gTwoPair F s t⁆ = gTwoPair F (gTwoAct F X s) t + gTwoPair F s (gTwoAct F X t) :=
  Subtype.ext (mul_octDerivation_sub (coe_mem_gTwoSubmodule X) s t)

/-- The cubic identity of `gTwoPair`. -/
theorem gTwoAct_gTwoPair_add (s t u : Fin 7 → F) :
    gTwoAct F (gTwoPair F t u) s + gTwoAct F (gTwoPair F s u) t =
      (-4 : F) • (dotProductBilin F F t u • s + dotProductBilin F F s u • t -
        (2 * dotProductBilin F F s t) • u) :=
  octDerivation_mulVec_add s t u

/-- The seven-dimensional representation of `G₂` is faithful. -/
theorem gTwoAct_faithful (X : gTwo F) (h : ∀ v, gTwoAct F X v = 0) : X = 0 := by
  refine Subtype.ext ?_
  ext a b
  have hb := congrFun (h (Pi.single b 1)) a
  rwa [gTwoAct_apply, Matrix.mulVec_single_one, Matrix.col_apply] at hb

/-- Every element of `G₂` is a combination of the pairings `D(s, t)`. -/
theorem sum_gTwoPair_single [CharZero F] (X : gTwo F) :
    ∑ p, gTwoPair F (Pi.single p 1) (gTwoAct F X (Pi.single p 1)) = (12 : F) • X := by
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  exact sum_octDerivation_single (coe_mem_gTwoSubmodule X)

variable (F)

/-- The Lie superalgebra `G(3)` over a field: the even part is `sl(2) × G₂`, the odd part is
`k² ⊗ k⁷` for the seven-dimensional representation of `G₂` on the imaginary octonions, and the
bracket of two odd elements is made of the dot product and the pairing `gTwoPair`, with the
constant `c = -4`. -/
def gThree : LieSuperalgebraB F
    ((sl (Fin 2) F × gTwo F) × ((Fin 7 → F) × (Fin 7 → F))) :=
  planeExtension (ρ := gTwoAct F) (B := dotProductBilin F F) (Φ := gTwoPair F) (c := -4)
    gTwoAct_lie (fun s t => dotProduct_comm s t) dotProduct_gTwoAct gTwoPair_antisymm
    lie_gTwoPair gTwoAct_gTwoPair_add

/-- The even part of `gThree` is `sl(2) × G₂`. -/
theorem gThree_evenPartIs : (gThree F).EvenPartIs (sl (Fin 2) F × gTwo F) :=
  planeExtension_evenPartIs _ _ _ _ _ _

/-- The odd part of `gThree` has dimension `14`. -/
theorem finrank_gThree_part_one : Module.finrank F ((gThree F).part 1) = 14 := by
  refine (finrank_planeExtension_part_one _ _ _ _ _ _).trans ?_
  simp

/-- The Lie algebra `gTwo` has dimension `14` in characteristic zero. -/
theorem finrank_gTwo [CharZero F] : Module.finrank F (gTwo F) = 14 :=
  finrank_gTwoSubmodule F

/-- The Lie algebra `gTwo` is finite-dimensional. -/
instance finite_gTwo : Module.Finite F (gTwo F) :=
  inferInstanceAs (Module.Finite F (gTwoSubmodule F))

/-- The Lie superalgebra `gThree` is simple in characteristic zero. -/
theorem gThree_isSimple [CharZero F] : (gThree F).IsSimple := by
  refine planeExtension_isSimple _ _ _ _ _ _ two_ne_zero (by norm_num) (fun v hv => ?_)
    gTwoAct_faithful fun J _ hJ => ?_
  · funext i
    have h := hv (Pi.single i 1)
    simpa using h
  · refine eq_top_iff.2 fun X _ => ?_
    have h12 : (12 : F) • X ∈ J := by
      rw [← sum_gTwoPair_single]
      exact J.sum_mem fun p _ => hJ _ _
    have h := J.smul_mem (12 : F)⁻¹ h12
    rwa [inv_smul_smul₀ (by norm_num : (12 : F) ≠ 0)] at h

/-- The Lie superalgebra `gThree` is `G(3)`: it is the subquotient by zero of
`sl(2) × G₂ × (k² ⊗ k⁷)` under the bracket made of the seven-dimensional representation and the
pairing of two vectors. -/
theorem gThree_isGThree : (gThree F).IsGThree :=
  planeExtension_isSubquotientOf (gTwo F) id octDerivation (fun _ _ => rfl)
    (fun _ _ => rfl) _ _ _ _ _ _

end GThree

end LieSuperalgebraB
