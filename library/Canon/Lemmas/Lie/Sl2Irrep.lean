import Canon.Lemmas.Lie.Sl2Chevalley
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The simple modules of `sl₂`

For a field `K` and a natural number `n`, the module `V(n)` of dimension `n + 1` of the Lie
algebra `sl₂` of `2 × 2` matrices of trace zero: the space `Kⁿ⁺¹` of vectors
`v = (v₀, …, vₙ)` on which the Chevalley generators act by

* `(h v)ᵢ = (n - 2 i) vᵢ`,
* `(e v)ᵢ = (n - i) vᵢ₊₁` (and `(e v)ₙ = 0`),
* `(f v)ᵢ = i vᵢ₋₁` (and `(f v)₀ = 0`).

In characteristic zero this is the simple module of highest weight `n`; the coordinates are
those in the basis `f ^ i v₀ / i!` of a highest weight vector `v₀`.

## Main definitions

* `LieAlgebra.Sl2Chevalley.Irrep K n`: the module `V(n)`, with its structure of a module of
  `sl₂`.
* `LieAlgebra.Sl2Chevalley.Irrep.e_lie_apply`, `f_lie_apply`, `h_lie_apply`: the action of the
  Chevalley generators.
* `LieAlgebra.Sl2Chevalley.Irrep.top`: the first basis vector, a highest weight vector.
* `LieAlgebra.Sl2Chevalley.Irrep.definingEquiv`: the defining module `K²` is the module `V(1)`.
-/

namespace LieAlgebra

namespace Sl2Chevalley

open SpecialLinear

variable (K : Type*) [Field K] (n : ℕ)

/-- The operator of `h` on `Kⁿ⁺¹`: `(h v)ᵢ = (n - 2 i) vᵢ`. -/
def irrepH : Module.End K (Fin (n + 1) → K) where
  toFun v i := ((n : K) - 2 * (i : ℕ)) * v i
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- The operator of `e` on `Kⁿ⁺¹`: `(e v)ᵢ = (n - i) vᵢ₊₁`. -/
def irrepE : Module.End K (Fin (n + 1) → K) where
  toFun v i := if hi : (i : ℕ) + 1 < n + 1 then ((n : K) - (i : ℕ)) * v ⟨i + 1, hi⟩ else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs
    · ring
    · rw [add_zero]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · rw [mul_zero]

/-- The operator of `f` on `Kⁿ⁺¹`: `(f v)ᵢ = i vᵢ₋₁`. -/
def irrepF : Module.End K (Fin (n + 1) → K) where
  toFun v i := if hi : 0 < (i : ℕ) then ((i : ℕ) : K) * v ⟨i - 1, by omega⟩ else 0
  map_add' v w := by
    funext i
    simp only [Pi.add_apply]
    split_ifs
    · ring
    · rw [add_zero]
  map_smul' c v := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · ring
    · rw [mul_zero]

/-- The operator `h` of `V(n)` multiplies the coordinate `i` by `n - 2 i`. -/
theorem irrepH_apply (v : Fin (n + 1) → K) (i : Fin (n + 1)) :
    irrepH K n v i = ((n : K) - 2 * (i : ℕ)) * v i :=
  rfl

/-- The operator `e` of `V(n)` sends the coordinate `i + 1`, multiplied by `n - i`, to the
coordinate `i`. -/
theorem irrepE_apply (v : Fin (n + 1) → K) (i : Fin (n + 1)) :
    irrepE K n v i =
      if hi : (i : ℕ) + 1 < n + 1 then ((n : K) - (i : ℕ)) * v ⟨i + 1, hi⟩ else 0 :=
  rfl

/-- The operator `f` of `V(n)` sends the coordinate `i - 1`, multiplied by `i`, to the coordinate
`i`. -/
theorem irrepF_apply (v : Fin (n + 1) → K) (i : Fin (n + 1)) :
    irrepF K n v i = if hi : 0 < (i : ℕ) then ((i : ℕ) : K) * v ⟨i - 1, by omega⟩ else 0 :=
  rfl

/-- `[h, e] = 2 e` on `Kⁿ⁺¹`. -/
theorem irrepH_mul_irrepE :
    irrepH K n * irrepE K n - irrepE K n * irrepH K n = (2 : K) • irrepE K n := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, irrepH_apply, irrepE_apply]
  split_ifs with hi
  · push_cast
    ring
  · ring

/-- `[h, f] = -2 f` on `Kⁿ⁺¹`. -/
theorem irrepH_mul_irrepF :
    irrepH K n * irrepF K n - irrepF K n * irrepH K n = -((2 : K) • irrepF K n) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.neg_apply, LinearMap.neg_apply, smul_eq_mul, irrepH_apply, irrepF_apply]
  split_ifs with hi
  · have h1 : (((i : ℕ) - 1 : ℕ) : K) = ((i : ℕ) : K) - 1 := by
      rw [Nat.cast_sub hi, Nat.cast_one]
    rw [h1]
    ring
  · ring

/-- `[e, f] = h` on `Kⁿ⁺¹`. -/
theorem irrepE_mul_irrepF :
    irrepE K n * irrepF K n - irrepF K n * irrepE K n = irrepH K n := by
  refine LinearMap.ext fun v => funext fun i => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Pi.sub_apply, irrepH_apply,
    irrepE_apply, irrepF_apply]
  have key1 : (if hi : (i : ℕ) + 1 < n + 1 then ((n : K) - (i : ℕ)) *
      (if hj : 0 < (i : ℕ) + 1 then (((i : ℕ) + 1 : ℕ) : K) *
        v ⟨(i : ℕ) + 1 - 1, by omega⟩ else 0) else 0) =
      ((n : K) - (i : ℕ)) * (((i : ℕ) : K) + 1) * v i := by
    by_cases hi : (i : ℕ) + 1 < n + 1
    · rw [dif_pos hi, dif_pos (Nat.succ_pos _)]
      have h2 : (⟨(i : ℕ) + 1 - 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp)
      rw [h2]
      push_cast
      ring
    · rw [dif_neg hi]
      have h3 : (i : ℕ) = n := by omega
      rw [h3, sub_self, zero_mul, zero_mul]
  have key2 : (if hi : 0 < (i : ℕ) then ((i : ℕ) : K) *
      (if hj : (i : ℕ) - 1 + 1 < n + 1 then ((n : K) - (((i : ℕ) - 1 : ℕ) : K)) *
        v ⟨(i : ℕ) - 1 + 1, hj⟩ else 0) else 0) =
      ((i : ℕ) : K) * ((n : K) - (i : ℕ) + 1) * v i := by
    by_cases hi : 0 < (i : ℕ)
    · have hj : (i : ℕ) - 1 + 1 < n + 1 := by omega
      rw [dif_pos hi, dif_pos hj]
      have h2 : (⟨(i : ℕ) - 1 + 1, hj⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
      rw [h2, Nat.cast_sub hi, Nat.cast_one]
      ring
    · rw [dif_neg hi]
      have h3 : (i : ℕ) = 0 := by omega
      rw [h3, Nat.cast_zero, zero_mul, zero_mul]
  rw [key1, key2]
  ring

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The entries of the bracket of two elements of `sl₂`. -/
theorem lie_val (z w : sl (Fin 2) K) :
    (⁅z, w⁆).val 0 0 = z.val 0 1 * w.val 1 0 - w.val 0 1 * z.val 1 0 ∧
      (⁅z, w⁆).val 0 1 = 2 * (z.val 0 0 * w.val 0 1 - z.val 0 1 * w.val 0 0) ∧
      (⁅z, w⁆).val 1 0 = 2 * (z.val 1 0 * w.val 0 0 - z.val 0 0 * w.val 1 0) := by
  have hz := val_one_one K z
  have hw := val_one_one K w
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hz, hw] <;> ring

/-- The representation of `sl₂` on `Kⁿ⁺¹`: the matrix with entries `a, b, c, -a` acts as
`a h + b e + c f`. -/
def irrepHom : sl (Fin 2) K →ₗ⁅K⁆ Module.End K (Fin (n + 1) → K) where
  toFun z := z.val 0 0 • irrepH K n + z.val 0 1 • irrepE K n + z.val 1 0 • irrepF K n
  map_add' z w := by
    have h : ∀ i j, (z + w).val i j = z.val i j + w.val i j := fun i j => rfl
    rw [h, h, h]
    module
  map_smul' c z := by
    have h : ∀ i j, (c • z).val i j = c * z.val i j := fun i j => rfl
    rw [h, h, h, RingHom.id_apply]
    module
  map_lie' {z w} := by
    obtain ⟨h00, h01, h10⟩ := lie_val K z w
    have hHE : irrepH K n * irrepE K n = irrepE K n * irrepH K n + (2 : K) • irrepE K n :=
      eq_add_of_sub_eq' (irrepH_mul_irrepE K n)
    have hHF : irrepH K n * irrepF K n = irrepF K n * irrepH K n - (2 : K) • irrepF K n := by
      have h := irrepH_mul_irrepF K n
      rw [sub_eq_iff_eq_add] at h
      rw [h]
      abel
    have hEF : irrepE K n * irrepF K n = irrepF K n * irrepE K n + irrepH K n :=
      eq_add_of_sub_eq' (irrepE_mul_irrepF K n)
    rw [h00, h01, h10, Ring.lie_def]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hHE, hHF, hEF]
    module

/-- The module `V(n)` of `sl₂`: the space `Kⁿ⁺¹`, on which the matrix with entries
`a, b, c, -a` acts as `a h + b e + c f`. -/
def Irrep (K : Type*) [Field K] (n : ℕ) : Type _ := Fin (n + 1) → K

namespace Irrep

/-- The module `V(n)` is an abelian group, as the space `Kⁿ⁺¹`. -/
instance : AddCommGroup (Irrep K n) := inferInstanceAs (AddCommGroup (Fin (n + 1) → K))

/-- The module `V(n)` is a vector space over `K`, as the space `Kⁿ⁺¹`. -/
instance : Module K (Irrep K n) := inferInstanceAs (Module K (Fin (n + 1) → K))

/-- The module `V(n)` is finite dimensional. -/
instance : FiniteDimensional K (Irrep K n) :=
  inferInstanceAs (FiniteDimensional K (Fin (n + 1) → K))

/-- The action of `sl₂` on `V(n)` through the homomorphism `irrepHom`. -/
instance : LieRingModule (sl (Fin 2) K) (Irrep K n) :=
  LieRingModule.compLieHom (Fin (n + 1) → K) (irrepHom K n)

/-- The action of `sl₂` on `V(n)` is linear over `K`. -/
instance : LieModule K (sl (Fin 2) K) (Irrep K n) :=
  LieModule.compLieHom (Fin (n + 1) → K) (irrepHom K n)

variable {K n}

/-- The first basis vector of `V(n)`, a highest weight vector. -/
def top : Irrep K n := (Pi.single 0 1 : Fin (n + 1) → K)

/-- The coordinates of the first basis vector. -/
theorem top_apply (i : Fin (n + 1)) : (top : Irrep K n) i = if i = 0 then 1 else 0 :=
  Pi.single_apply 0 (1 : K) i

/-- Scalars act on `V(n)` coordinate by coordinate. -/
theorem smul_apply (a : K) (v : Irrep K n) (i : Fin (n + 1)) : (a • v) i = a * v i :=
  rfl

/-- The module `V(n)` has dimension `n + 1`. -/
theorem finrank_eq : Module.finrank K (Irrep K n) = n + 1 :=
  Module.finrank_fin_fun K

/-- On `V(n)`, `(h v)ᵢ = (n - 2 i) vᵢ`. -/
theorem h_lie_apply (v : Irrep K n) (i : Fin (n + 1)) :
    (⁅h K, v⁆ : Irrep K n) i = ((n : K) - 2 * (i : ℕ)) * v i := by
  show (irrepHom K n (h K) v) i = _
  have h1 : irrepHom K n (h K) = irrepH K n := by
    show (h K).val 0 0 • irrepH K n + (h K).val 0 1 • irrepE K n + (h K).val 1 0 • irrepF K n = _
    simp [h, val_singleSubSingle]
  rw [h1]
  rfl

/-- On `V(n)`, `(e v)ᵢ = (n - i) vᵢ₊₁`, and `(e v)ₙ = 0`. -/
theorem e_lie_apply (v : Irrep K n) (i : Fin (n + 1)) :
    (⁅e K, v⁆ : Irrep K n) i =
      if hi : (i : ℕ) + 1 < n + 1 then ((n : K) - (i : ℕ)) * v ⟨i + 1, hi⟩ else 0 := by
  show (irrepHom K n (e K) v) i = _
  have h1 : irrepHom K n (e K) = irrepE K n := by
    show (e K).val 0 0 • irrepH K n + (e K).val 0 1 • irrepE K n + (e K).val 1 0 • irrepF K n = _
    simp [e, val_single]
  rw [h1]
  rfl

/-- On `V(n)`, `(f v)ᵢ = i vᵢ₋₁`, and `(f v)₀ = 0`. -/
theorem f_lie_apply (v : Irrep K n) (i : Fin (n + 1)) :
    (⁅f K, v⁆ : Irrep K n) i =
      if hi : 0 < (i : ℕ) then ((i : ℕ) : K) * v ⟨i - 1, by omega⟩ else 0 := by
  show (irrepHom K n (f K) v) i = _
  have h1 : irrepHom K n (f K) = irrepF K n := by
    show (f K).val 0 0 • irrepH K n + (f K).val 0 1 • irrepE K n + (f K).val 1 0 • irrepF K n = _
    simp [f, val_single]
  rw [h1]
  rfl

variable (K)

/-- The defining module `K²` of `sl₂`, seen as `V(1)`. -/
def ofDefining (v : Fin 2 → K) : Irrep K 1 := v

/-- The module `V(1)` is the defining module `K²` of `sl₂`: the two actions of `sl₂` on a
vector of `K²` agree. -/
theorem lie_ofDefining (z : sl (Fin 2) K) (v : Fin 2 → K) :
    ⁅z, ofDefining K v⁆ = ofDefining K ⁅z, v⁆ := by
  have hz : ⁅z, ofDefining K v⁆ =
      z.val 1 0 • ⁅f K, ofDefining K v⁆ + z.val 0 1 • ⁅e K, ofDefining K v⁆ +
        z.val 0 0 • ⁅h K, ofDefining K v⁆ := by
    conv_lhs => rw [decomp K z]
    rw [add_lie, add_lie, smul_lie, smul_lie, smul_lie]
  have hz' : ⁅z, v⁆ =
      z.val 1 0 • ⁅f K, v⁆ + z.val 0 1 • ⁅e K, v⁆ + z.val 0 0 • ⁅h K, v⁆ := by
    conv_lhs => rw [decomp K z]
    rw [add_lie, add_lie, smul_lie, smul_lie, smul_lie]
  rw [hz, hz', Sl2Chevalley.e_lie_apply, Sl2Chevalley.f_lie_apply, Sl2Chevalley.h_lie_apply]
  funext i
  fin_cases i
  · show z.val 1 0 * (⁅f K, ofDefining K v⁆ : Irrep K 1) 0 +
      z.val 0 1 * (⁅e K, ofDefining K v⁆ : Irrep K 1) 0 +
      z.val 0 0 * (⁅h K, ofDefining K v⁆ : Irrep K 1) 0 = _
    rw [f_lie_apply, e_lie_apply, h_lie_apply]
    simp [ofDefining]
  · show z.val 1 0 * (⁅f K, ofDefining K v⁆ : Irrep K 1) 1 +
      z.val 0 1 * (⁅e K, ofDefining K v⁆ : Irrep K 1) 1 +
      z.val 0 0 * (⁅h K, ofDefining K v⁆ : Irrep K 1) 1 = _
    rw [f_lie_apply, e_lie_apply, h_lie_apply]
    simp [ofDefining]
    ring

/-- The defining module `K²` of `sl₂` is the module `V(1)`. -/
def definingEquiv : (Fin 2 → K) ≃ₗ⁅K,sl (Fin 2) K⁆ Irrep K 1 where
  toFun := ofDefining K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {z v} := (lie_ofDefining K z v).symm
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl

end Irrep

end Sl2Chevalley

end LieAlgebra
