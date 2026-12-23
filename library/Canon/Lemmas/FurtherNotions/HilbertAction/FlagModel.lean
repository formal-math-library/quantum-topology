/-
Operators that make rows of boxes longer one box at a time.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FlagWords
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The operators that add boxes, on row lengths

A state is a family of row lengths.  Rows are made longer one box at a time, and the rows of the last
boxes are marked.  The coefficient of a new box is a product over the rows that are not marked, so no
factor has a zero in its denominator, whether or not the row lengths decrease.

## Main definitions

* `FurtherNotions.HilbertAction.FlagModel q t ι`: the weights of the rows and of a new box.
* `FurtherNotions.HilbertAction.FlagModel.system`: the operators, with the relations of `FlagSystem`.
-/

open Finset

noncomputable section

namespace FurtherNotions.HilbertAction

/-- The parameters of the model: a function `b` of the weight of a new box and the weights `τ i` of
the first boxes of the rows, such that no two boxes of different rows have one weight. -/
structure FlagModel {K : Type*} [Field K] (q t : K) (ι : Type*) where
  /-- The part of the coefficient of a new box that depends on its weight alone. -/
  b : K → K
  /-- The weights of the first boxes of the rows. -/
  τ : ι → K
  q_ne_zero : q ≠ 0
  t_ne_one : t ≠ 1
  τ_ne_zero : ∀ i, τ i ≠ 0
  separated : ∀ {i j : ι} (k l : ℕ), i ≠ j → τ i * q ^ k ≠ τ j * q ^ l

namespace FlagModel

variable {K ι : Type*} [Field K] {q t : K}

/-- The identity of rational functions behind `T_mul_φ₂`. -/
theorem two_boxes_identity (t : K) {x y a b : K} (h₁ : x - y ≠ 0) (h₂ : a - b ≠ 0) (h₃ : x - a ≠ 0)
    (h₄ : x - b ≠ 0) (h₅ : y - a ≠ 0) (h₆ : y - b ≠ 0) :
    (t - 1) * x / (y - x) * (x / (x - b) * ((x - t * y) / (x - y)) *
        (y / (y - a) * ((y - t * b) / (y - b)))) +
      (x - t * y) / (x - y) * (y / (y - b) * ((y - t * x) / (y - x)) *
        (x / (x - a) * ((x - t * b) / (x - b)))) =
    (t - 1) * b / (a - b) * (x / (x - b) * ((x - t * y) / (x - y)) *
        (y / (y - a) * ((y - t * b) / (y - b)))) +
      (a - t * b) / (a - b) * (x / (x - a) * ((x - t * y) / (x - y)) *
        (y / (y - b) * ((y - t * a) / (y - a)))) := by
  have h : y - x ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 h₁).symm
  field_simp
  ring

section Modules

variable (K ι)

/-- The free module on the row lengths. -/
abbrev V₀ : Type _ := (ι → ℕ) →₀ K

/-- The free module on the row lengths with one marked row. -/
abbrev V₁ : Type _ := ((ι → ℕ) × ι) →₀ K

/-- The free module on the row lengths with two marked rows. -/
abbrev V₂ : Type _ := ((ι → ℕ) × {p : ι × ι // p.1 ≠ p.2}) →₀ K

variable {K ι}

/-- The basis vector of row lengths. -/
def ket0 (c : ι → ℕ) : V₀ K ι := Finsupp.single c 1

/-- The basis vector of row lengths with a marked row. -/
def ket1 (c : ι → ℕ) (j : ι) : V₁ K ι := Finsupp.single (c, j) 1

variable {M : Type*} [AddCommGroup M] [Module K M]

/-- The linear map with given values on the basis. -/
def lift1 (F : (ι → ℕ) → ι → M) : V₁ K ι →ₗ[K] M := Finsupp.linearCombination K fun x => F x.1 x.2

/-- The linear map with given values on the basis. -/
def lift2 (F : (ι → ℕ) → ι → ι → M) : V₂ K ι →ₗ[K] M :=
  Finsupp.linearCombination K fun x => F x.1 x.2.1.1 x.2.1.2

theorem lift1_ket1 (F : (ι → ℕ) → ι → M) (c : ι → ℕ) (j : ι) :
    lift1 F (ket1 c j : V₁ K ι) = F c j := by
  simp [lift1, ket1]

theorem hom_ext1 {f g : V₁ K ι →ₗ[K] M} (h : ∀ c j, f (ket1 c j) = g (ket1 c j)) : f = g :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (h x.1 x.2)

/-- Diagonal operators with inverse eigenvalues are inverse. -/
theorem lift1_comp_lift1 {f g : (ι → ℕ) → ι → K} (h : ∀ c j, f c j * g c j = 1) :
    (lift1 (fun c j => f c j • ket1 c j) : V₁ K ι →ₗ[K] V₁ K ι) ∘ₗ
      lift1 (fun c j => g c j • ket1 c j) = LinearMap.id :=
  hom_ext1 fun c j => by
    rw [LinearMap.comp_apply, lift1_ket1, map_smul, lift1_ket1, smul_smul, mul_comm, h, one_smul,
      LinearMap.id_apply]

variable [DecidableEq ι]

/-- The basis vector of row lengths with two marked rows, and zero when they are the same. -/
def ket2 (c : ι → ℕ) (i j : ι) : V₂ K ι :=
  if h : i ≠ j then Finsupp.single (c, ⟨(i, j), h⟩) 1 else 0

theorem ket2_self (c : ι → ℕ) (i : ι) : (ket2 c i i : V₂ K ι) = 0 := by
  simp [ket2]

theorem lift2_ket2 (F : (ι → ℕ) → ι → ι → M) (c : ι → ℕ) {i j : ι} (h : i ≠ j) :
    lift2 F (ket2 c i j : V₂ K ι) = F c i j := by
  simp [lift2, ket2, h]

theorem hom_ext2 {f g : V₂ K ι →ₗ[K] M} (h : ∀ c i j, i ≠ j → f (ket2 c i j) = g (ket2 c i j)) :
    f = g :=
  Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by
    simpa [ket2, x.2.2] using h x.1 x.2.1.1 x.2.1.2 x.2.2)

/-- Diagonal operators with inverse eigenvalues are inverse. -/
theorem lift2_comp_lift2 {f g : (ι → ℕ) → ι → ι → K} (h : ∀ c i j, f c i j * g c i j = 1) :
    (lift2 (fun c i j => f c i j • ket2 c i j) : V₂ K ι →ₗ[K] V₂ K ι) ∘ₗ
      lift2 (fun c i j => g c i j • ket2 c i j) = LinearMap.id :=
  hom_ext2 fun c i j hij => by
    rw [LinearMap.comp_apply, lift2_ket2 _ _ hij, map_smul, lift2_ket2 _ _ hij, smul_smul, mul_comm,
      h, one_smul, LinearMap.id_apply]

end Modules

variable (K ι) in
/-- Forgetting the mark. -/
def d : V₁ K ι →ₗ[K] V₀ K ι := lift1 fun c _ => ket0 c

variable (K ι) in
/-- Forgetting the mark of the box before the last. -/
def d' : V₂ K ι →ₗ[K] V₁ K ι := lift2 fun c i _ => ket1 c i

theorem d_ket1 (c : ι → ℕ) (j : ι) : d K ι (ket1 c j) = ket0 c := lift1_ket1 _ _ _

theorem d'_ket2 [DecidableEq ι] (c : ι → ℕ) {i j : ι} (h : i ≠ j) :
    d' K ι (ket2 c i j) = ket1 c i := lift2_ket2 _ _ h

variable (R : FlagModel q t ι)

/-- The weight of the next box of the row `i`. -/
def s (c : ι → ℕ) (i : ι) : K := R.τ i * q ^ c i

theorem s_ne_zero (c : ι → ℕ) (i : ι) : R.s c i ≠ 0 :=
  mul_ne_zero (R.τ_ne_zero i) (pow_ne_zero _ R.q_ne_zero)

theorem s_sub_ne_zero (c : ι → ℕ) {i j : ι} (h : i ≠ j) : R.s c i - R.s c j ≠ 0 :=
  sub_ne_zero.2 (R.separated _ _ h)

/-- The factor of the row `l` in the coefficient of a new box in the row `i`. -/
def r (c : ι → ℕ) (i l : ι) : K := (R.s c i - t * R.s c l) / (R.s c i - R.s c l)

/-- Multiplication by the weight of the last box. -/
def z : Module.End K (V₁ K ι) := lift1 fun c j => (R.s c j / q) • ket1 c j

/-- Division by the weight of the last box. -/
def zInv : Module.End K (V₁ K ι) := lift1 fun c j => (q / R.s c j) • ket1 c j

/-- The weight of the last box, as an invertible operator. -/
def zUnit : (Module.End K (V₁ K ι))ˣ :=
  ⟨R.z, R.zInv, lift1_comp_lift1 fun c j => by field_simp [R.q_ne_zero, R.s_ne_zero c j],
    lift1_comp_lift1 fun c j => by field_simp [R.q_ne_zero, R.s_ne_zero c j]⟩

theorem coe_zUnit : (R.zUnit : Module.End K (V₁ K ι)) = R.z := rfl

theorem coe_zUnit_inv : (↑R.zUnit⁻¹ : Module.End K (V₁ K ι)) = R.zInv := rfl

theorem z_ket1 (c : ι → ℕ) (j : ι) : R.z (ket1 c j) = (R.s c j / q) • ket1 c j :=
  lift1_ket1 _ _ _

theorem zInv_ket1 (c : ι → ℕ) (j : ι) : R.zInv (ket1 c j) = (q / R.s c j) • ket1 c j :=
  lift1_ket1 _ _ _

variable [DecidableEq ι]

theorem s_add_self (c : ι → ℕ) (i : ι) : R.s (c + Pi.single i 1) i = q * R.s c i := by
  simp [s, pow_succ]
  ring

theorem s_add_of_ne (c : ι → ℕ) {i l : ι} (h : l ≠ i) : R.s (c + Pi.single i 1) l = R.s c l := by
  simp [s, h]

/-- Multiplication by the weight of the last box. -/
def z₁ : Module.End K (V₂ K ι) := lift2 fun c i j => (R.s c i / q) • ket2 c i j

/-- Multiplication by the weight of the box before the last. -/
def z₂ : Module.End K (V₂ K ι) := lift2 fun c i j => (R.s c j / q) • ket2 c i j

/-- The operator of the Hecke algebra on the two marks. -/
def T : Module.End K (V₂ K ι) :=
  lift2 fun c i j => ((t - 1) * R.s c j / (R.s c i - R.s c j)) • ket2 c i j + R.r c i j • ket2 c j i

theorem z₁_ket2 (c : ι → ℕ) (i j : ι) : R.z₁ (ket2 c i j) = (R.s c i / q) • ket2 c i j := by
  by_cases h : i = j
  · simp [h, ket2_self]
  · exact lift2_ket2 _ _ h

theorem z₂_ket2 (c : ι → ℕ) (i j : ι) : R.z₂ (ket2 c i j) = (R.s c j / q) • ket2 c i j := by
  by_cases h : i = j
  · simp [h, ket2_self]
  · exact lift2_ket2 _ _ h

theorem T_ket2 (c : ι → ℕ) (i j : ι) : R.T (ket2 c i j) =
    ((t - 1) * R.s c j / (R.s c i - R.s c j)) • ket2 c i j + R.r c i j • ket2 c j i := by
  by_cases h : i = j
  · simp [h, ket2_self]
  · exact lift2_ket2 _ _ h

/-- The square of `T`. -/
theorem T_mul_T : R.T * R.T = (1 - t) • R.T + t • 1 := by
  refine hom_ext2 fun c i j h => ?_
  have h₁ := R.s_sub_ne_zero c h
  have h₂ := R.s_sub_ne_zero c h.symm
  simp only [Module.End.mul_apply, T_ket2, map_add, map_smul, smul_add, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, smul_smul, r]
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

theorem d_comp_T : d K ι ∘ₗ d' K ι ∘ₗ R.T = d K ι ∘ₗ d' K ι := by
  refine hom_ext2 fun c i j h => ?_
  have h₁ := R.s_sub_ne_zero c h
  simp only [LinearMap.comp_apply, T_ket2, map_add, map_smul, r, d'_ket2 c h, d'_ket2 c h.symm,
    d_ket1]
  match_scalars
  field_simp
  ring

theorem T_z₁_T : R.T * R.z₁ * R.T = t • R.z₂ := by
  refine hom_ext2 fun c i j h => ?_
  have h₁ := R.s_sub_ne_zero c h
  have h₂ := R.s_sub_ne_zero c h.symm
  have hq := R.q_ne_zero
  simp only [Module.End.mul_apply, T_ket2, z₁_ket2, z₂_ket2, map_add, map_smul, smul_add,
    LinearMap.smul_apply, smul_smul, r]
  match_scalars
  · field_simp
    ring
  · field_simp
    ring

theorem z₁_mul_z₂ : R.z₁ * R.z₂ = R.z₂ * R.z₁ := by
  refine hom_ext2 fun c i j _ => ?_
  simp only [Module.End.mul_apply, z₁_ket2, z₂_ket2, map_smul]
  exact smul_comm _ _ _

theorem z_comp_d' : R.z ∘ₗ d' K ι = d' K ι ∘ₗ R.z₁ := by
  refine hom_ext2 fun c i j h => ?_
  simp only [LinearMap.comp_apply, d'_ket2 c h, z_ket1, z₁_ket2, map_smul]

variable [Fintype ι]

/-- The coefficient of a new box in the row `i`, without the factors of the rows in `B`. -/
def u (c : ι → ℕ) (B : Finset ι) (i : ι) : K :=
  R.b (R.s c i) * ∏ l ∈ (insert i B)ᶜ, R.r c i l

theorem u_eq_mul (c : ι → ℕ) (B : Finset ι) (i k : ι) :
    R.u c B i = (if k ∈ insert i B then 1 else R.r c i k) * R.u c (insert k B) i := by
  split_ifs with h
  · rw [one_mul, u, u, insert_comm i k B, insert_eq_of_mem h]
  rw [u, u, mul_left_comm]
  congr 1
  have : (insert i B)ᶜ = insert k (insert i (insert k B))ᶜ := by
    ext l
    by_cases hl : l = k
    · subst hl
      simpa using h
    · simp [hl]
  rw [this, prod_insert (by simp)]

theorem u_congr (c : ι → ℕ) {B B' : Finset ι} {i : ι} (h : insert i B = insert i B') :
    R.u c B i = R.u c B' i := by
  rw [u, u, h]

theorem u_eq_of_eq_insert (c : ι → ℕ) {S B : Finset ι} {i : ι} (h : S = insert i B) :
    R.u c B i = R.u c S i :=
  R.u_congr c (by rw [h, insert_idem])

theorem u_eq_of_eq_insert_insert (c : ι → ℕ) {S B : Finset ι} {i k : ι}
    (h : S = insert k (insert i B)) (hk : k ∉ insert i B) :
    R.u c B i = R.r c i k * R.u c S i := by
  rw [u_eq_mul R c B i k, if_neg hk]
  exact congrArg _ (R.u_congr c (by rw [h, insert_comm i k, insert_comm i k, insert_idem]))

/-- New boxes in rows that do not count do not change the coefficient. -/
theorem u_add (c : ι → ℕ) {B : Finset ι} {i k : ι} (hk : k ∈ B) (hi : i ≠ k) :
    R.u (c + Pi.single k 1) B i = R.u c B i := by
  rw [u, u, s_add_of_ne R c hi]
  congr 1
  refine prod_congr rfl fun l hl => ?_
  have hl : l ≠ k := by
    rintro rfl
    simp [hk] at hl
  rw [r, r, s_add_of_ne R c hi, s_add_of_ne R c hl]

/-- The coefficient of a new box in the row `i` after one in the row `j`, without the factors of the
rows in `B`. -/
def a (c : ι → ℕ) (B : Finset ι) (j i : ι) : K :=
  (if i = j then (1 - t)⁻¹ else R.s c i / (R.s c i - R.s c j)) * R.u c B i

theorem a_add (c : ι → ℕ) {B : Finset ι} {i j k : ι} (hi : i ∈ B) (hj : j ≠ i) (hk : k ≠ i) :
    R.a (c + Pi.single i 1) B j k = R.a c B j k := by
  rw [a, a, u_add R c hi hk, s_add_of_ne R c hj, s_add_of_ne R c hk]

/-- Adding a box and marking its row. -/
def e : V₀ K ι →ₗ[K] V₁ K ι :=
  Finsupp.linearCombination K fun c => ∑ i, R.u c ∅ i • ket1 (c + Pi.single i 1) i

/-- Adding a second box and marking its row. -/
def e' : V₁ K ι →ₗ[K] V₂ K ι :=
  lift1 fun c j => ∑ i, (t * R.u c {j} i) • ket2 (c + Pi.single i 1) i j

/-- Adding a box, with the factor of a pair of consecutive boxes. -/
def φ : Module.End K (V₁ K ι) :=
  lift1 fun c j => ∑ i, R.a c {j} j i • ket1 (c + Pi.single i 1) i

/-- Adding a box in the place of the box before the last, and exchanging the marks. -/
def φ₂ : Module.End K (V₂ K ι) :=
  lift2 fun c j₁ j₂ => ∑ i, (t * R.a c {j₁, j₂} j₂ i) • ket2 (c + Pi.single i 1) i j₁

theorem e_ket0 (c : ι → ℕ) :
    R.e (ket0 c) = ∑ i, R.u c ∅ i • ket1 (c + Pi.single i 1) i := by
  simp [e, ket0]

theorem e'_ket1 (c : ι → ℕ) (j : ι) :
    R.e' (ket1 c j) = ∑ i, (t * R.u c {j} i) • ket2 (c + Pi.single i 1) i j :=
  lift1_ket1 _ _ _

theorem φ_ket1 (c : ι → ℕ) (j : ι) :
    R.φ (ket1 c j) = ∑ i, R.a c {j} j i • ket1 (c + Pi.single i 1) i :=
  lift1_ket1 _ _ _

theorem φ₂_ket2 (c : ι → ℕ) {i j : ι} (h : i ≠ j) :
    R.φ₂ (ket2 c i j) = ∑ k, (t * R.a c {i, j} j k) • ket2 (c + Pi.single k 1) k i :=
  lift2_ket2 _ _ h

/-- `T` symmetrises the sums over two new boxes. -/
theorem T_sum (c : ι → ℕ) (G : ι → ι → K) :
    R.T (∑ i, ∑ k, G i k • ket2 (c + Pi.single i 1 + Pi.single k 1) k i) =
      ∑ i, ∑ k, ((t - 1) * R.s c i / (R.s c k - R.s c i) * G i k + R.r c i k * G k i) •
        ket2 (c + Pi.single i 1 + Pi.single k 1) k i := by
  have h : ∀ i k, R.T (ket2 (c + Pi.single i 1 + Pi.single k 1) k i) =
      ((t - 1) * R.s c i / (R.s c k - R.s c i)) •
          ket2 (c + Pi.single i 1 + Pi.single k 1) k i +
        R.r c k i • ket2 (c + Pi.single k 1 + Pi.single i 1) i k := fun i k => by
    by_cases hik : i = k
    · simp [hik, ket2_self]
    have hk : R.s (c + Pi.single i 1 + Pi.single k 1) k = q * R.s c k := by
      rw [s_add_self, s_add_of_ne R c (Ne.symm hik)]
    have hi : R.s (c + Pi.single i 1 + Pi.single k 1) i = q * R.s c i := by
      rw [s_add_of_ne R _ hik, s_add_self]
    rw [T_ket2, r, r, hk, hi, add_right_comm c (Pi.single k 1)]
    have hs := R.s_sub_ne_zero c (Ne.symm hik)
    have hq := R.q_ne_zero
    congr 2
    · rw [← mul_sub, mul_left_comm, mul_div_mul_left _ _ hq]
    · rw [← mul_sub, mul_left_comm, ← mul_sub, mul_div_mul_left _ _ hq]
  simp only [map_sum, map_smul, h, smul_add, sum_add_distrib, add_smul, smul_smul]
  congr 1
  · simp only [mul_comm]
  · rw [sum_comm]
    simp only [mul_comm]

/-- Sums over two new boxes agree when their coefficients at different rows do. -/
theorem sum_ket2_congr (c : ι → ℕ) {G G' : ι → ι → K} (h : ∀ i k, i ≠ k → G i k = G' i k) :
    ∑ i, ∑ k, G i k • (ket2 (c + Pi.single i 1 + Pi.single k 1) k i : V₂ K ι) =
      ∑ i, ∑ k, G' i k • ket2 (c + Pi.single i 1 + Pi.single k 1) k i :=
  sum_congr rfl fun i _ => sum_congr rfl fun k _ => by
    by_cases hik : i = k
    · simp [hik, ket2_self]
    · rw [h i k hik]

theorem e'_comp_z : R.e' ∘ₗ R.z = R.z₂ ∘ₗ R.e' := by
  refine hom_ext1 fun c j => ?_
  simp only [LinearMap.comp_apply, z_ket1, e'_ket1, map_sum, map_smul, z₂_ket2, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : j = i
  · simp [h, ket2_self]
  · rw [s_add_of_ne R c h, smul_comm]

theorem φ₂_mul_z₁ : R.φ₂ * R.z₁ = R.z₂ * R.φ₂ := by
  refine hom_ext2 fun c i j h => ?_
  simp only [Module.End.mul_apply, z₁_ket2, φ₂_ket2 R c h, map_sum, map_smul, z₂_ket2, smul_sum]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : i = k
  · simp [h, ket2_self]
  · rw [s_add_of_ne R c h, smul_comm]

theorem e'_e_ket0 (c : ι → ℕ) : R.e' (R.e (ket0 c)) = ∑ i, ∑ k, (R.u c ∅ i * (t * R.u c {i} k)) •
    ket2 (c + Pi.single i 1 + Pi.single k 1) k i := by
  simp only [e_ket0, e'_ket1, map_sum, map_smul, smul_sum, smul_smul]
  refine sum_ket2_congr c fun i k h => ?_
  rw [u_add R c (mem_singleton_self i) (Ne.symm h)]

theorem e'_φ_ket1 (c : ι → ℕ) (j : ι) : R.e' (R.φ (ket1 c j)) =
    ∑ i, ∑ k, (R.a c {j} j i * (t * R.u c {i} k)) •
      ket2 (c + Pi.single i 1 + Pi.single k 1) k i := by
  simp only [φ_ket1, e'_ket1, map_sum, map_smul, smul_sum, smul_smul]
  refine sum_ket2_congr c fun i k h => ?_
  rw [u_add R c (mem_singleton_self i) (Ne.symm h)]

theorem φ₂_e'_ket1 (c : ι → ℕ) (j : ι) : R.φ₂ (R.e' (ket1 c j)) =
    ∑ i, ∑ k, (if i = j then 0 else t * R.u c {j} i * (t * R.a c {i, j} j k)) •
      ket2 (c + Pi.single i 1 + Pi.single k 1) k i := by
  simp only [e'_ket1, map_sum, map_smul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = j
  · simp [h, ket2_self]
  · rw [φ₂_ket2 R _ h, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · simp [hk, ket2_self]
    · rw [if_neg h, a_add R c (mem_insert_self i _) (Ne.symm h) hk, smul_smul]

/-- The coefficient of new boxes in the rows `i` and `k` in the square of `φ₂`. -/
def m (c : ι → ℕ) (j₁ j₂ i k : ι) : K :=
  if i = j₁ then 0 else t * R.a c {j₁, j₂} j₂ i * (t * R.a c {i, j₁} j₁ k)

theorem φ₂_φ₂_ket2 (c : ι → ℕ) {j₁ j₂ : ι} (hj : j₁ ≠ j₂) : R.φ₂ (R.φ₂ (ket2 c j₁ j₂)) =
    ∑ i, ∑ k, R.m c j₁ j₂ i k • ket2 (c + Pi.single i 1 + Pi.single k 1) k i := by
  simp only [φ₂_ket2 R c hj, map_sum, map_smul, m]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i = j₁
  · simp [h, ket2_self]
  · rw [φ₂_ket2 R _ h, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · simp [hk, ket2_self]
    · rw [if_neg h, a_add R c (mem_insert_self i _) (Ne.symm h) hk, smul_smul]

theorem T_comp_e'_comp_e : R.T ∘ₗ R.e' ∘ₗ R.e = R.e' ∘ₗ R.e := by
  refine Finsupp.lhom_ext' fun c => LinearMap.ext_ring ?_
  change R.T (R.e' (R.e (ket0 c))) = R.e' (R.e (ket0 c))
  rw [e'_e_ket0, T_sum]
  refine sum_ket2_congr c fun i k h => ?_
  have h₁ := R.s_sub_ne_zero c h
  have h₂ := R.s_sub_ne_zero c h.symm
  rw [R.u_eq_mul c ∅ i k, R.u_eq_mul c ∅ k i]
  simp [h, h.symm, r]
  field_simp
  ring

theorem φ_comp_d' : t • R.φ ∘ₗ d' K ι = d' K ι ∘ₗ R.φ₂ ∘ₗ R.T := by
  refine hom_ext2 fun c i j h => ?_
  have h₁ := R.s_sub_ne_zero c h
  have h₂ := R.s_sub_ne_zero c h.symm
  have ht := sub_ne_zero.2 R.t_ne_one.symm
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, d'_ket2 c h, φ_ket1, T_ket2, map_add,
    map_smul, φ₂_ket2 R c h, φ₂_ket2 R c h.symm, map_sum, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rcases eq_or_ne k i with rfl | hi
  · rw [ket2_self, map_zero, smul_zero, smul_zero, zero_add, d'_ket2 _ h, smul_smul, smul_smul]
    congr 1
    rw [a, a, if_pos rfl, R.u_eq_mul c {k} k j, if_neg (by simp [h.symm])]
    ring
  rcases eq_or_ne k j with rfl | hj
  · rw [ket2_self, map_zero, smul_zero, smul_zero, add_zero, d'_ket2 _ h.symm, smul_smul, smul_smul]
    congr 1
    rw [a, a, if_pos rfl, if_neg hi, R.u_congr c (B := {i, k}) (B' := {i})
      (by ext; simp; tauto)]
    field_simp
    ring
  · have h₃ := R.s_sub_ne_zero c hi
    have h₄ := R.s_sub_ne_zero c hj
    rw [d'_ket2 _ hi, d'_ket2 _ hj, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    rw [a, a, a, if_neg hi, if_neg hj, R.u_eq_mul c {i} k j,
      if_neg (by simp [h.symm, hj.symm]), pair_comm i j, r, r]
    field_simp
    ring

theorem e'_comp_φ : t • R.e' ∘ₗ R.φ = R.T ∘ₗ R.φ₂ ∘ₗ R.e' := by
  refine hom_ext1 fun c j => ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply]
  rw [e'_φ_ket1, φ₂_e'_ket1, T_sum]
  simp only [smul_sum, smul_smul]
  refine sum_ket2_congr c fun i k h => ?_
  have h₁ := R.s_sub_ne_zero c h
  have h₂ := R.s_sub_ne_zero c h.symm
  have ht := sub_ne_zero.2 R.t_ne_one.symm
  rcases eq_or_ne i j with rfl | hi
  · rw [if_pos rfl, if_neg h.symm, a, a, if_pos rfl, R.u_eq_mul c {i} i k,
      if_neg (by simp [h.symm])]
    ring
  rcases eq_or_ne k j with rfl | hk
  · rw [if_pos rfl, if_neg hi, a, a, if_pos rfl, if_neg hi, R.u_congr c (B := {i, k}) (B' := {i})
      (by ext; simp; tauto)]
    field_simp
    ring
  · have h₃ := R.s_sub_ne_zero c hi
    have h₄ := R.s_sub_ne_zero c hk
    rw [if_neg hi, if_neg hk, a, a, a, if_neg hi, if_neg hk, R.u_eq_mul c {j} i k,
      R.u_eq_mul c {i} k j, R.u_eq_mul c {j} k i, if_neg (by simp [h.symm, hk]),
      if_neg (by simp [hi.symm, hk.symm]), if_neg (by simp [h, hi]), pair_comm i j, r, r, r]
    field_simp
    ring

theorem m_first (c : ι → ℕ) {j₁ j₂ k : ι} (hj : j₁ ≠ j₂) (h : j₁ ≠ k) :
    (t - 1) * R.s c j₁ / (R.s c k - R.s c j₁) * R.m c j₁ j₂ j₁ k + R.r c j₁ k * R.m c j₁ j₂ k j₁ =
      (t - 1) * R.s c j₂ / (R.s c j₁ - R.s c j₂) * R.m c j₁ j₂ j₁ k +
        R.r c j₁ j₂ * R.m c j₂ j₁ j₁ k := by
  have h₁ := R.s_sub_ne_zero c h
  have ht := sub_ne_zero.2 R.t_ne_one.symm
  rcases eq_or_ne k j₂ with rfl | hk₂
  · simp only [m, a, if_true, if_neg h, if_neg h.symm, r]
    rw [R.u_eq_of_eq_insert c (S := {j₁, k}) (B := {j₁, k}) (i := k) (by ext; simp),
      R.u_eq_of_eq_insert c (S := {j₁, k}) (B := {k, j₁}) (i := j₁) (by ext; simp; tauto)]
    field_simp
    ring
  · simp only [m, a, if_true, if_neg h.symm, if_neg hk₂, if_neg hj]
    rw [R.u_eq_of_eq_insert_insert c (S := {j₁, k, j₂}) (k := j₂) (B := {k, j₁}) (i := j₁)
        (by ext; simp; tauto) (by simp [hj.symm, hk₂.symm]),
      R.u_eq_of_eq_insert_insert c (S := {j₁, k, j₂}) (k := k) (B := {j₂, j₁}) (i := j₁)
        (by ext; simp; tauto) (by simp [h.symm, hk₂])]
    ring

theorem m_second (c : ι → ℕ) {j₁ i k : ι} (hi₁ : i ≠ j₁) (h : i ≠ k) :
    (t - 1) * R.s c i / (R.s c k - R.s c i) * R.m c j₁ i i k +
        R.r c i k * R.m c j₁ i k i =
      (t - 1) * R.s c i / (R.s c j₁ - R.s c i) * R.m c j₁ i i k +
        R.r c j₁ i * R.m c i j₁ i k := by
  have h₁ := R.s_sub_ne_zero c h
  have h₂ := R.s_sub_ne_zero c hi₁
  have h₄ := R.s_sub_ne_zero c h.symm
  have h₅ := R.s_sub_ne_zero c hi₁.symm
  have ht := sub_ne_zero.2 R.t_ne_one.symm
  rcases eq_or_ne k j₁ with rfl | hk₁
  · simp [m]
  · have h₃ := R.s_sub_ne_zero c hk₁
    simp only [m, a, if_true, if_neg hi₁, if_neg hk₁, if_neg h.symm]
    rw [R.u_eq_of_eq_insert_insert c (S := {i, k, j₁}) (k := k) (B := {j₁, i}) (i := i)
        (by ext; simp; tauto) (by simp [h.symm, hk₁]),
      R.u_eq_of_eq_insert c (S := {i, k, j₁}) (B := {i, j₁}) (i := k) (by ext; simp; tauto),
      R.u_eq_of_eq_insert c (S := {i, k, j₁}) (B := {j₁, i}) (i := k) (by ext; simp; tauto),
      R.u_eq_of_eq_insert c (S := {i, k, j₁}) (B := {k, j₁}) (i := i) (by ext; simp)]
    simp only [r]
    field_simp
    ring

theorem m_third (c : ι → ℕ) {i k j₂ : ι} (hi₂ : i ≠ j₂) (hj : k ≠ j₂) (h : i ≠ k) :
    (t - 1) * R.s c i / (R.s c k - R.s c i) * R.m c k j₂ i k +
        R.r c i k * R.m c k j₂ k i =
      (t - 1) * R.s c j₂ / (R.s c k - R.s c j₂) * R.m c k j₂ i k +
        R.r c k j₂ * R.m c j₂ k i k := by
  have h₁ := R.s_sub_ne_zero c h
  have h₂ := R.s_sub_ne_zero c hi₂
  have h₃ := R.s_sub_ne_zero c hj
  have h₄ := R.s_sub_ne_zero c h.symm
  have ht := sub_ne_zero.2 R.t_ne_one.symm
  simp only [m, a, if_true, if_neg h, if_neg hi₂, if_neg hj]
  rw [R.u_eq_of_eq_insert c (S := {i, k, j₂}) (B := {k, j₂}) (i := i) (by ext; simp),
    R.u_eq_of_eq_insert_insert c (S := {i, k, j₂}) (k := j₂) (B := {i, k}) (i := k)
      (by ext; simp; tauto) (by simp [hi₂.symm, hj.symm]),
    R.u_eq_of_eq_insert c (S := {i, k, j₂}) (B := {j₂, k}) (i := i) (by ext; simp; tauto),
    R.u_eq_of_eq_insert c (S := {i, k, j₂}) (B := {i, j₂}) (i := k) (by ext; simp; tauto)]
  simp only [r]
  field_simp
  ring

theorem m_fourth (c : ι → ℕ) {i k j₁ : ι} (hi₁ : i ≠ j₁) (hk₁ : k ≠ j₁) (h : i ≠ k) :
    (t - 1) * R.s c i / (R.s c k - R.s c i) * R.m c j₁ k i k +
        R.r c i k * R.m c j₁ k k i =
      (t - 1) * R.s c k / (R.s c j₁ - R.s c k) * R.m c j₁ k i k +
        R.r c j₁ k * R.m c k j₁ i k := by
  have h₁ := R.s_sub_ne_zero c h
  have h₂ := R.s_sub_ne_zero c hi₁
  have h₃ := R.s_sub_ne_zero c hk₁
  have h₄ := R.s_sub_ne_zero c h.symm
  have h₅ := R.s_sub_ne_zero c hk₁.symm
  have ht := sub_ne_zero.2 R.t_ne_one.symm
  simp only [m, a, if_true, if_neg h, if_neg hi₁, if_neg hk₁]
  rw [R.u_eq_of_eq_insert c (S := {i, k, j₁}) (B := {j₁, k}) (i := i) (by ext; simp; tauto),
    R.u_eq_of_eq_insert c (S := {i, k, j₁}) (B := {i, j₁}) (i := k) (by ext; simp; tauto),
    R.u_eq_of_eq_insert_insert c (S := {i, k, j₁}) (k := i) (B := {j₁, k}) (i := k)
      (by ext; simp; tauto) (by simp [h, hi₁]),
    R.u_eq_of_eq_insert c (S := {i, k, j₁}) (B := {k, j₁}) (i := i) (by ext; simp),
    R.u_eq_of_eq_insert_insert c (S := {i, k, j₁}) (k := j₁) (B := {i, k}) (i := k)
      (by ext; simp; tauto) (by simp [hi₁.symm, hk₁.symm])]
  simp only [r]
  field_simp
  ring

theorem m_fifth (c : ι → ℕ) {i k j₁ j₂ : ι} (hj : j₁ ≠ j₂) (hi₁ : i ≠ j₁) (hi₂ : i ≠ j₂)
    (hk₁ : k ≠ j₁) (hk₂ : k ≠ j₂) (h : i ≠ k) :
    (t - 1) * R.s c i / (R.s c k - R.s c i) * R.m c j₁ j₂ i k +
        R.r c i k * R.m c j₁ j₂ k i =
      (t - 1) * R.s c j₂ / (R.s c j₁ - R.s c j₂) * R.m c j₁ j₂ i k +
        R.r c j₁ j₂ * R.m c j₂ j₁ i k := by
  simp only [m, a, if_neg hi₁, if_neg hi₂, if_neg hk₁, if_neg hk₂]
  rw [R.u_eq_of_eq_insert_insert c (S := {i, k, j₁, j₂}) (k := k) (B := {j₁, j₂}) (i := i)
      (by ext; simp; tauto) (by simp [h.symm, hk₁, hk₂]),
    R.u_eq_of_eq_insert_insert c (S := {i, k, j₁, j₂}) (k := j₂) (B := {i, j₁}) (i := k)
      (by ext; simp; tauto) (by simp [hi₂.symm, hj.symm, hk₂.symm]),
    R.u_eq_of_eq_insert_insert c (S := {i, k, j₁, j₂}) (k := i) (B := {j₁, j₂}) (i := k)
      (by ext; simp) (by simp [h, hi₁, hi₂]),
    R.u_eq_of_eq_insert_insert c (S := {i, k, j₁, j₂}) (k := j₂) (B := {k, j₁}) (i := i)
      (by ext; simp; tauto) (by simp [hi₂.symm, hj.symm, hk₂.symm]),
    R.u_eq_of_eq_insert_insert c (S := {i, k, j₁, j₂}) (k := k) (B := {j₂, j₁}) (i := i)
      (by ext; simp; tauto) (by simp [h.symm, hk₁, hk₂]),
    R.u_eq_of_eq_insert_insert c (S := {i, k, j₁, j₂}) (k := j₁) (B := {i, j₂}) (i := k)
      (by ext; simp; tauto) (by simp [hi₁.symm, hj, hk₁.symm])]
  simp only [r]
  linear_combination t ^ 2 * R.u c {i, k, j₁, j₂} i * R.u c {i, k, j₁, j₂} k *
    two_boxes_identity t (R.s_sub_ne_zero c h) (R.s_sub_ne_zero c hj) (R.s_sub_ne_zero c hi₁)
      (R.s_sub_ne_zero c hi₂) (R.s_sub_ne_zero c hk₁) (R.s_sub_ne_zero c hk₂)

theorem T_mul_φ₂ : R.T * (R.φ₂ * R.φ₂) = R.φ₂ * R.φ₂ * R.T := by
  refine hom_ext2 fun c j₁ j₂ hj => ?_
  simp only [Module.End.mul_apply, T_ket2, map_add, map_smul]
  rw [φ₂_φ₂_ket2 R c hj, φ₂_φ₂_ket2 R c hj.symm, T_sum]
  simp only [smul_sum, smul_smul, ← sum_add_distrib, ← add_smul]
  refine sum_ket2_congr c fun i k h => ?_
  rcases eq_or_ne i j₁ with rfl | hi₁
  · exact R.m_first c hj h
  rcases eq_or_ne i j₂ with rfl | hi₂
  · exact R.m_second c hi₁ h
  rcases eq_or_ne k j₁ with rfl | hk₁
  · exact R.m_third c hi₂ hj h
  rcases eq_or_ne k j₂ with rfl | hk₂
  · exact R.m_fourth c hi₁ hk₁ h
  · exact R.m_fifth c hj hi₁ hi₂ hk₁ hk₂ h

theorem e_comp_d : R.e ∘ₗ d K ι = R.φ - (q * t) • (↑R.zUnit⁻¹ * R.φ * R.zUnit) := by
  refine hom_ext1 fun c j => ?_
  have hq := R.q_ne_zero
  have ht := sub_ne_zero.2 R.t_ne_one.symm
  simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    d_ket1, e_ket0, coe_zUnit, coe_zUnit_inv, z_ket1, φ_ket1, map_sum, map_smul, zInv_ket1, smul_sum,
    ← sum_sub_distrib, smul_smul, ← sub_smul]
  refine sum_congr rfl fun i _ => ?_
  have hi := R.s_ne_zero c i
  congr 1
  rw [s_add_self, R.u_eq_mul c ∅ i j, a]
  by_cases h : i = j
  · subst h
    simp
    field_simp
  · have h₁ := R.s_sub_ne_zero c h
    simp [h, Ne.symm h, r]
    field_simp

theorem d'_comp_e' : d' K ι ∘ₗ R.e' = t • R.φ - (q * t) • (↑R.zUnit⁻¹ * R.φ * R.zUnit) := by
  refine hom_ext1 fun c j => ?_
  have hq := R.q_ne_zero
  have ht := sub_ne_zero.2 R.t_ne_one.symm
  simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    e'_ket1, coe_zUnit, coe_zUnit_inv, z_ket1, φ_ket1, map_sum, map_smul, zInv_ket1, smul_sum,
    ← sum_sub_distrib, smul_smul, ← sub_smul]
  refine sum_congr rfl fun i _ => ?_
  have hi := R.s_ne_zero c i
  by_cases h : i = j
  · subst h
    rw [ket2_self, map_zero, smul_zero, eq_comm, s_add_self]
    refine (congrArg (· • _) ?_).trans (zero_smul K _)
    field_simp
    ring
  · have h₁ := R.s_sub_ne_zero c h
    rw [d'_ket2 _ h, s_add_self]
    congr 1
    simp [h, a]
    field_simp

/-- **The operators on row lengths** satisfy the relations of the operators that add boxes. -/
def system : FlagSystem q t (V₀ K ι) (V₁ K ι) (V₂ K ι) where
  e := R.e
  d := d K ι
  e' := R.e'
  d' := d' K ι
  z := R.zUnit
  z₁ := ⟨R.z₁, lift2 fun c i j => (q / R.s c i) • ket2 c i j,
    lift2_comp_lift2 fun c i _ => by field_simp [R.q_ne_zero, R.s_ne_zero c i],
    lift2_comp_lift2 fun c i _ => by field_simp [R.q_ne_zero, R.s_ne_zero c i]⟩
  z₂ := ⟨R.z₂, lift2 fun c i j => (q / R.s c j) • ket2 c i j,
    lift2_comp_lift2 fun c _ j => by field_simp [R.q_ne_zero, R.s_ne_zero c j],
    lift2_comp_lift2 fun c _ j => by field_simp [R.q_ne_zero, R.s_ne_zero c j]⟩
  φ := R.φ
  φ₂ := R.φ₂
  T := R.T
  T_mul_T := R.T_mul_T
  d_d'_T := R.d_comp_T
  T_e'_e := R.T_comp_e'_comp_e
  T_z₁_T := R.T_z₁_T
  z₁_z₂ := Units.ext R.z₁_mul_z₂
  e'_z := R.e'_comp_z
  z_d' := R.z_comp_d'
  φ_d' := R.φ_comp_d'
  e'_φ := R.e'_comp_φ
  φ₂_z₁ := R.φ₂_mul_z₁
  T_φ₂_φ₂ := R.T_mul_φ₂
  e_d := R.e_comp_d
  d'_e' := R.d'_comp_e'

end FlagModel

end FurtherNotions.HilbertAction

end
