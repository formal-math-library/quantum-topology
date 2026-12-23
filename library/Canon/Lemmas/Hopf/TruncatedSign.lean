/-
A weak quasi-Hopf algebra whose coproduct does not preserve the unit: the algebra `k × M₂(k)`
with the fusion rules of the group of order two, truncated on the two-dimensional
representation.
-/
import Canon.Lemmas.Hopf.TensorLegs
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis

/-!
# The truncated algebra `k × M₂(k)`

The algebra `H = k × M₂(k)` has two simple modules: the line `V₀`, on which `(a, m)` acts by
`a`, and the plane `V₁`, on which it acts by `m`. Write `e₀ = (1, 0)`, `ι m = (0, m)` and
`p = ι E₁₁`. The coproduct

`Δ(a, m) = a (e₀ ⊗ e₀ + p ⊗ p) + e₀ ⊗ ι m + ι m ⊗ e₀`

is multiplicative and counital for `ε(a, m) = a`, but `Δ(1) ≠ 1 ⊗ 1`: on `V₁ ⊗ V₁` the unit
acts by the projection `p ⊗ p` onto a line, a copy of `V₀`. So `V₁ ⊗ V₁ = V₀` in the truncated
tensor product, as for the group of order two, although `V₁` has dimension two.

The element `φ` (`Hopf.Truncated.assoc c`), equal to `(id ⊗ Δ)(Δ 1) = (Δ ⊗ id)(Δ 1)` outside the
block of three matrices and to `c ∑ⱼ E_{j1} ⊗ E₁₁ ⊗ E_{1j}` there, satisfies
`φ (Δ ⊗ id)(Δ x) = (id ⊗ Δ)(Δ x) φ` and `(id ⊗ ε ⊗ id)(φ) = Δ(1)`; for `c² = 1` the element `ϕ`
(`Hopf.Truncated.assocInv c`) with `c ∑ⱼ E_{1j} ⊗ E₁₁ ⊗ E_{j1}` on that block is a quasi-inverse:
`φ ϕ = (id ⊗ Δ)(Δ 1)`, `ϕ φ = (Δ ⊗ id)(Δ 1)`, `φ ϕ φ = φ`, `ϕ φ ϕ = ϕ`.

The transposition `S(a, m) = (a, mᵀ)` with `α = (1, E₁₁)` and `β = (1, c E₁₁)` satisfies the four
laws of an antipode (`Hopf.Truncated.antipode_alpha`, `antipode_beta`, `antipode_assoc`,
`antipode_assocInv`). Neither `α` nor `β` is invertible.
-/

open TensorProduct Matrix

namespace Hopf

namespace Truncated

universe u

/-- The algebra `k × M₂(k)`, as a type of its own. -/
def Alg (k : Type u) : Type u := k × Matrix (Fin 2) (Fin 2) k

variable {k : Type u} [CommRing k]

/-- The ring structure of `Alg k`, that of the product `k × M₂(k)`. -/
instance : Ring (Alg k) := inferInstanceAs (Ring (k × Matrix (Fin 2) (Fin 2) k))

/-- The `k`-algebra structure of `Alg k`, that of the product `k × M₂(k)`. -/
instance : Algebra k (Alg k) := inferInstanceAs (Algebra k (k × Matrix (Fin 2) (Fin 2) k))

omit [CommRing k] in
/-- Two elements of `k × M₂(k)` with the same components are equal. -/
theorem Alg.ext {x y : Alg k} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := Prod.ext h1 h2

/-- The first component of a product. -/
@[simp] theorem Alg.mul_fst (x y : Alg k) : (x * y).1 = x.1 * y.1 := rfl

/-- The second component of a product. -/
@[simp] theorem Alg.mul_snd (x y : Alg k) : (x * y).2 = x.2 * y.2 := rfl

/-- The first component of a sum. -/
@[simp] theorem Alg.add_fst (x y : Alg k) : (x + y).1 = x.1 + y.1 := rfl

/-- The second component of a sum. -/
@[simp] theorem Alg.add_snd (x y : Alg k) : (x + y).2 = x.2 + y.2 := rfl

/-- The first component of a scalar multiple. -/
@[simp] theorem Alg.smul_fst (c : k) (x : Alg k) : (c • x).1 = c * x.1 := rfl

/-- The second component of a scalar multiple. -/
@[simp] theorem Alg.smul_snd (c : k) (x : Alg k) : (c • x).2 = c • x.2 := rfl

/-- The first component of the unit. -/
@[simp] theorem Alg.one_fst : (1 : Alg k).1 = 1 := rfl

/-- The second component of the unit. -/
@[simp] theorem Alg.one_snd : (1 : Alg k).2 = 1 := rfl

/-- The first component of zero. -/
@[simp] theorem Alg.zero_fst : (0 : Alg k).1 = 0 := rfl

/-- The second component of zero. -/
@[simp] theorem Alg.zero_snd : (0 : Alg k).2 = 0 := rfl

/-- The idempotent `e₀ = (1, 0)`. -/
def e₀ : Alg k := ((1 : k), (0 : Matrix (Fin 2) (Fin 2) k))

/-- The inclusion `m ↦ (0, m)` of the matrix block, a linear map. -/
def ι : Matrix (Fin 2) (Fin 2) k →ₗ[k] Alg k := LinearMap.inr k k (Matrix (Fin 2) (Fin 2) k)

/-- The first component of `e₀`. -/
@[simp] theorem e₀_fst : (e₀ : Alg k).1 = 1 := rfl

/-- The second component of `e₀`. -/
@[simp] theorem e₀_snd : (e₀ : Alg k).2 = 0 := rfl

/-- The first component of `ι m`. -/
@[simp] theorem ι_fst (m : Matrix (Fin 2) (Fin 2) k) : (ι m).1 = 0 := rfl

/-- The second component of `ι m`. -/
@[simp] theorem ι_snd (m : Matrix (Fin 2) (Fin 2) k) : (ι m).2 = m := rfl

/-- `e₀` is idempotent. -/
@[simp] theorem e₀_mul_e₀ : (e₀ : Alg k) * e₀ = e₀ := by
  apply Alg.ext <;> simp

/-- `e₀` annihilates the matrix block from the left. -/
@[simp] theorem e₀_mul_ι (m : Matrix (Fin 2) (Fin 2) k) : (e₀ : Alg k) * ι m = 0 := by
  apply Alg.ext <;> simp

/-- `e₀` annihilates the matrix block from the right. -/
@[simp] theorem ι_mul_e₀ (m : Matrix (Fin 2) (Fin 2) k) : ι m * (e₀ : Alg k) = 0 := by
  apply Alg.ext <;> simp

/-- The inclusion of the matrix block is multiplicative. -/
@[simp] theorem ι_mul_ι (m n : Matrix (Fin 2) (Fin 2) k) : ι m * ι n = ι (m * n) := by
  apply Alg.ext <;> simp

/-- The unit is `e₀ + ι 1`. -/
theorem one_eq : (1 : Alg k) = e₀ + ι 1 := by
  apply Alg.ext <;> simp

/-- Every element is `a e₀ + ι m`. -/
theorem eq_smul_add (x : Alg k) : x = x.1 • e₀ + ι x.2 := by
  apply Alg.ext <;> simp

/-- The element `p = (0, E₁₁)`. -/
def p : Alg k := ι (single 0 0 1)

/-- The first component of `p`. -/
@[simp] theorem p_fst : (p : Alg k).1 = 0 := rfl

/-- The second component of `p`. -/
@[simp] theorem p_snd : (p : Alg k).2 = single 0 0 1 := rfl

/-- `p` is idempotent. -/
@[simp] theorem p_mul_p : (p : Alg k) * p = p := by
  simp [p]

/-- `e₀ p = 0`. -/
@[simp] theorem e₀_mul_p : (e₀ : Alg k) * p = 0 := by simp [p]

/-- `p e₀ = 0`. -/
@[simp] theorem p_mul_e₀ : (p : Alg k) * e₀ = 0 := by simp [p]

/-- The product of `p` with a matrix. -/
@[simp] theorem p_mul_ι (m : Matrix (Fin 2) (Fin 2) k) :
    (p : Alg k) * ι m = ι (single 0 0 1 * m) := by simp [p]

/-- The product of a matrix with `p`. -/
@[simp] theorem ι_mul_p (m : Matrix (Fin 2) (Fin 2) k) :
    ι m * (p : Alg k) = ι (m * single 0 0 1) := by simp [p]

/-- The truncated coproduct. -/
def comul : Alg k →ₗ[k] Alg k ⊗[k] Alg k :=
  (LinearMap.fst k k _).smulRight ((e₀ : Alg k) ⊗ₜ[k] e₀ + p ⊗ₜ[k] p) +
    (TensorProduct.mk k (Alg k) (Alg k) e₀) ∘ₗ ι ∘ₗ LinearMap.snd k k _ +
    (TensorProduct.mk k (Alg k) (Alg k)).flip e₀ ∘ₗ ι ∘ₗ LinearMap.snd k k _

/-- The formula for the truncated coproduct. -/
theorem comul_apply (x : Alg k) :
    comul x = x.1 • ((e₀ : Alg k) ⊗ₜ[k] e₀ + p ⊗ₜ[k] p) + e₀ ⊗ₜ[k] ι x.2 + ι x.2 ⊗ₜ[k] e₀ :=
  rfl

/-- `Δ e₀ = e₀ ⊗ e₀ + p ⊗ p`. -/
@[simp] theorem comul_e₀ : comul (e₀ : Alg k) = (e₀ : Alg k) ⊗ₜ[k] e₀ + p ⊗ₜ[k] p := by
  simp [comul_apply]

/-- `Δ (ι m) = e₀ ⊗ ι m + ι m ⊗ e₀`. -/
@[simp] theorem comul_ι (m : Matrix (Fin 2) (Fin 2) k) :
    comul (ι m) = (e₀ : Alg k) ⊗ₜ[k] ι m + ι m ⊗ₜ[k] e₀ := by
  simp [comul_apply]

/-- `Δ p = e₀ ⊗ p + p ⊗ e₀`. -/
theorem comul_p : comul (p : Alg k) = (e₀ : Alg k) ⊗ₜ[k] p + p ⊗ₜ[k] e₀ := comul_ι _

/-- The truncated coproduct is multiplicative. -/
theorem comul_mul (x y : Alg k) : comul (x * y) = comul x * comul y := by
  rw [eq_smul_add x, eq_smul_add y]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, map_add, map_smul, e₀_mul_e₀,
    e₀_mul_ι, ι_mul_e₀, ι_mul_ι, comul_e₀, comul_ι, Algebra.TensorProduct.tmul_mul_tmul,
    smul_zero, add_zero, zero_add, tmul_zero, zero_tmul, smul_add, smul_smul, p_mul_p, e₀_mul_p,
    p_mul_e₀]

/-- The value of the truncated coproduct at the unit. -/
theorem comul_one : comul (1 : Alg k) =
    (e₀ : Alg k) ⊗ₜ[k] e₀ + p ⊗ₜ[k] p + e₀ ⊗ₜ[k] ι 1 + ι 1 ⊗ₜ[k] e₀ := by
  rw [one_eq, map_add, comul_e₀, comul_ι]
  abel

/-- The counit `(c, m) ↦ c`. -/
def counit : Alg k →ₗ[k] k := LinearMap.fst k k _

/-- The value of the counit. -/
@[simp] theorem counit_apply (x : Alg k) : counit x = x.1 := rfl

/-- The left counit law `(ε ⊗ id)(Δ x) = x`. -/
theorem counit_comul (x : Alg k) :
    TensorProduct.lid k (Alg k) (counit.rTensor (Alg k) (comul x)) = x := by
  apply Alg.ext <;> simp [comul_apply]

/-- The right counit law `(id ⊗ ε)(Δ x) = x`. -/
theorem comul_counit (x : Alg k) :
    TensorProduct.rid k (Alg k) (counit.lTensor (Alg k) (comul x)) = x := by
  apply Alg.ext <;> simp [comul_apply]

/-- The truncated coproduct does not preserve the unit. -/
theorem comul_one_ne [Nontrivial k] : comul (1 : Alg k) ≠ 1 := by
  intro h
  let f : Alg k →ₗ[k] k := Matrix.entryLinearMap k k 1 1 ∘ₗ LinearMap.snd k k _
  have hf : ∀ x : Alg k, f x = x.2 1 1 := fun _ => rfl
  have h2 := congrArg (TensorProduct.lift ((LinearMap.mul k k).compl₁₂ f f)) h
  rw [comul_one, Algebra.TensorProduct.one_def] at h2
  simp [hf] at h2

/-- The associator `φ`, with a scalar `c` on the block of three matrices. -/
def assoc (c : k) : (Alg k ⊗[k] Alg k) ⊗[k] Alg k :=
  ((e₀ : Alg k) ⊗ₜ[k] e₀) ⊗ₜ[k] e₀ + ((e₀ : Alg k) ⊗ₜ[k] e₀) ⊗ₜ[k] ι 1 +
    ((e₀ : Alg k) ⊗ₜ[k] ι 1) ⊗ₜ[k] e₀ + (ι 1 ⊗ₜ[k] (e₀ : Alg k)) ⊗ₜ[k] e₀ +
    ((e₀ : Alg k) ⊗ₜ[k] p) ⊗ₜ[k] p + (p ⊗ₜ[k] (e₀ : Alg k)) ⊗ₜ[k] p +
    (p ⊗ₜ[k] p) ⊗ₜ[k] (e₀ : Alg k) +
    c • ∑ j : Fin 2, (ι (single j 0 1) ⊗ₜ[k] (p : Alg k)) ⊗ₜ[k] ι (single 0 j 1)

/-- The quasi-inverse `ϕ` of the associator, with a scalar `c` on the block of three
matrices. -/
def assocInv (c : k) : (Alg k ⊗[k] Alg k) ⊗[k] Alg k :=
  ((e₀ : Alg k) ⊗ₜ[k] e₀) ⊗ₜ[k] e₀ + ((e₀ : Alg k) ⊗ₜ[k] e₀) ⊗ₜ[k] ι 1 +
    ((e₀ : Alg k) ⊗ₜ[k] ι 1) ⊗ₜ[k] e₀ + (ι 1 ⊗ₜ[k] (e₀ : Alg k)) ⊗ₜ[k] e₀ +
    ((e₀ : Alg k) ⊗ₜ[k] p) ⊗ₜ[k] p + (p ⊗ₜ[k] (e₀ : Alg k)) ⊗ₜ[k] p +
    (p ⊗ₜ[k] p) ⊗ₜ[k] (e₀ : Alg k) +
    c • ∑ j : Fin 2, (ι (single 0 j 1) ⊗ₜ[k] (p : Alg k)) ⊗ₜ[k] ι (single j 0 1)

/-- The antipode map `(c, m) ↦ (c, mᵀ)`. -/
def antipode : Alg k →ₗ[k] Alg k :=
  LinearMap.prodMap LinearMap.id (transposeLinearEquiv (Fin 2) (Fin 2) k k).toLinearMap

/-- The first component of `S x`. -/
@[simp] theorem antipode_fst (x : Alg k) : (antipode x).1 = x.1 := rfl

/-- The second component of `S x`. -/
@[simp] theorem antipode_snd (x : Alg k) : (antipode x).2 = x.2ᵀ := rfl

/-- `S e₀ = e₀`. -/
@[simp] theorem antipode_e₀ : antipode (e₀ : Alg k) = e₀ := by
  apply Alg.ext <;> simp

/-- `S (ι m) = ι mᵀ`. -/
@[simp] theorem antipode_ι (m : Matrix (Fin 2) (Fin 2) k) : antipode (ι m) = ι mᵀ := by
  apply Alg.ext <;> simp

/-- `S p = p`. -/
@[simp] theorem antipode_p : antipode (p : Alg k) = p := by
  simp [p]

/-- The antipode map reverses products. -/
theorem antipode_mul (x y : Alg k) : antipode (x * y) = antipode y * antipode x := by
  apply Alg.ext <;> simp [mul_comm]

/-- The antipode map is an involution. -/
theorem antipode_antipode (x : Alg k) : antipode (antipode x) = x := by
  apply Alg.ext <;> simp

/-- The antipode map is bijective. -/
theorem antipode_bijective : Function.Bijective (antipode : Alg k →ₗ[k] Alg k) :=
  Function.Involutive.bijective antipode_antipode

/-- The element `α = (1, E₁₁)`. -/
def α : Alg k := e₀ + p

/-- The element `β = (1, c E₁₁)`. -/
def β (c : k) : Alg k := e₀ + c • p

/-- The first law of an antipode: `∑ S(x₁) α x₂ = ε(x) α`. -/
theorem antipode_alpha (x : Alg k) :
    mulInsertTwo antipode α LinearMap.id (comul x) = counit x • α := by
  apply Alg.ext <;> simp [comul_apply, α]

/-- The second law of an antipode: `∑ x₁ β S(x₂) = ε(x) β`. -/
theorem antipode_beta (c : k) (x : Alg k) :
    mulInsertTwo LinearMap.id (β c) antipode (comul x) = counit x • β c := by
  apply Alg.ext <;> simp [comul_apply, β]

/-- The value of `∑ φ¹ β S(φ²) α φ³` for the associator with scalar `c` and `β = (1, b E₁₁)`:
it is `(1, c b)`. -/
theorem mulInsertThree_assoc (c b : k) :
    mulInsertThree LinearMap.id (β b) antipode α LinearMap.id (assoc c) = e₀ + (c * b) • ι 1 := by
  apply Alg.ext
  · simp [assoc, α, β, Fin.sum_univ_two]
  · simp only [assoc, α, β, Fin.sum_univ_two]
    ext i j
    simp
    fin_cases i <;> fin_cases j <;> simp

/-- The value of `∑ S(ϕ¹) α ϕ² β S(ϕ³)` for the quasi-inverse with scalar `c` and
`β = (1, b E₁₁)`: it is `(1, c b)`. -/
theorem mulInsertThree_assocInv (c b : k) :
    mulInsertThree antipode α LinearMap.id (β b) antipode (assocInv c) =
      e₀ + (c * b) • ι 1 := by
  apply Alg.ext
  · simp [assocInv, α, β, Fin.sum_univ_two]
  · simp only [assocInv, α, β, Fin.sum_univ_two]
    ext i j
    simp
    fin_cases i <;> fin_cases j <;> simp

/-- The third law of an antipode: `∑ φ¹ β S(φ²) α φ³ = 1`, when `c² = 1`. -/
theorem antipode_assoc {c : k} (hc : c * c = 1) :
    mulInsertThree LinearMap.id (β c) antipode α LinearMap.id (assoc c) = 1 := by
  rw [mulInsertThree_assoc, hc, one_smul, ← one_eq]

/-- The fourth law of an antipode: `∑ S(ϕ¹) α ϕ² β S(ϕ³) = 1`, when `c² = 1`. -/
theorem antipode_assocInv {c : k} (hc : c * c = 1) :
    mulInsertThree antipode α LinearMap.id (β c) antipode (assocInv c) = 1 := by
  rw [mulInsertThree_assocInv, hc, one_smul, ← one_eq]

/-- The counit as an algebra map. -/
def counitAlgHom : Alg k →ₐ[k] k := AlgHom.fst k k (Matrix (Fin 2) (Fin 2) k)

/-- The counit is the linear map of `counitAlgHom`. -/
theorem counitAlgHom_toLinearMap : (counitAlgHom : Alg k →ₐ[k] k).toLinearMap = counit := rfl

/-- The element `α` is not invertible. -/
theorem not_isUnit_α [Nontrivial k] : ¬ IsUnit (α : Alg k) := by
  rintro ⟨u, hu⟩
  have h := congrArg (fun x : Alg k => x.2 1 1) u.mul_inv
  rw [hu] at h
  simp [α, Matrix.mul_apply] at h

/-- `(Δ ⊗ id)(Δ x)`. -/
def comulLeft : Alg k →ₗ[k] (Alg k ⊗[k] Alg k) ⊗[k] Alg k :=
  comul.rTensor (Alg k) ∘ₗ comul

/-- `(id ⊗ Δ)(Δ x)`, bracketed to the left. -/
def comulRight : Alg k →ₗ[k] (Alg k ⊗[k] Alg k) ⊗[k] Alg k :=
  (TensorProduct.assoc k (Alg k) (Alg k) (Alg k)).symm.toLinearMap ∘ₗ comul.lTensor (Alg k) ∘ₗ
    comul

/-- `(Δ ⊗ id)(Δ e₀)`. -/
theorem comulLeft_e₀ : comulLeft (e₀ : Alg k) =
    ((e₀ : Alg k) ⊗ₜ[k] e₀) ⊗ₜ[k] e₀ + (p ⊗ₜ[k] p) ⊗ₜ[k] (e₀ : Alg k) +
      (((e₀ : Alg k) ⊗ₜ[k] p) ⊗ₜ[k] p + (p ⊗ₜ[k] (e₀ : Alg k)) ⊗ₜ[k] p) := by
  simp [comulLeft, comul_p, add_tmul]

/-- `(Δ ⊗ id)(Δ (ι m))`. -/
theorem comulLeft_ι (m : Matrix (Fin 2) (Fin 2) k) : comulLeft (ι m) =
    ((e₀ : Alg k) ⊗ₜ[k] e₀) ⊗ₜ[k] ι m + (p ⊗ₜ[k] p) ⊗ₜ[k] ι m +
      (((e₀ : Alg k) ⊗ₜ[k] ι m) ⊗ₜ[k] e₀ + (ι m ⊗ₜ[k] (e₀ : Alg k)) ⊗ₜ[k] e₀) := by
  simp [comulLeft, add_tmul]

/-- `(id ⊗ Δ)(Δ e₀)`. -/
theorem comulRight_e₀ : comulRight (e₀ : Alg k) =
    ((e₀ : Alg k) ⊗ₜ[k] e₀) ⊗ₜ[k] e₀ + ((e₀ : Alg k) ⊗ₜ[k] p) ⊗ₜ[k] p +
      ((p ⊗ₜ[k] (e₀ : Alg k)) ⊗ₜ[k] p + (p ⊗ₜ[k] p) ⊗ₜ[k] (e₀ : Alg k)) := by
  simp [comulRight, comul_p, tmul_add]

/-- `(id ⊗ Δ)(Δ (ι m))`. -/
theorem comulRight_ι (m : Matrix (Fin 2) (Fin 2) k) : comulRight (ι m) =
    ((e₀ : Alg k) ⊗ₜ[k] e₀) ⊗ₜ[k] ι m + ((e₀ : Alg k) ⊗ₜ[k] ι m) ⊗ₜ[k] e₀ +
      ((ι m ⊗ₜ[k] (e₀ : Alg k)) ⊗ₜ[k] e₀ + (ι m ⊗ₜ[k] p) ⊗ₜ[k] p) := by
  simp [comulRight, tmul_add]

/-- The product of a matrix unit of the first row with a matrix. -/
theorem single_zero_mul (j : Fin 2) (m : Matrix (Fin 2) (Fin 2) k) :
    single 0 j (1 : k) * m =
      m j 0 • (single 0 0 1 : Matrix (Fin 2) (Fin 2) k) + m j 1 • single 0 1 1 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp

/-- The product of a matrix with a matrix unit of the first column. -/
theorem mul_single_zero (j : Fin 2) (m : Matrix (Fin 2) (Fin 2) k) :
    m * single j 0 (1 : k) =
      m 0 j • (single 0 0 1 : Matrix (Fin 2) (Fin 2) k) + m 1 j • single 1 0 1 := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp

/-- Quasi-coassociativity: `φ (Δ ⊗ id)(Δ x) = (id ⊗ Δ)(Δ x) φ`. -/
theorem assoc_mul_comulLeft (c : k) (x : Alg k) :
    assoc c * comulLeft x = comulRight x * assoc c := by
  rw [eq_smul_add x]
  simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, comulLeft_e₀,
    comulLeft_ι, comulRight_e₀, comulRight_ι, assoc, Fin.sum_univ_two, smul_add,
    Algebra.TensorProduct.tmul_mul_tmul, e₀_mul_e₀, e₀_mul_ι, ι_mul_e₀, ι_mul_ι, p_mul_p,
    e₀_mul_p, p_mul_e₀, p_mul_ι, ι_mul_p, tmul_zero, zero_tmul, smul_zero, add_zero, zero_add,
    one_mul, mul_one]
  simp only [single_mul_single_same, mul_one]
  rw [single_zero_mul 0 x.2, single_zero_mul 1 x.2, mul_single_zero 0 x.2, mul_single_zero 1 x.2]
  simp only [map_add, map_smul, tmul_add, add_tmul, tmul_smul, smul_tmul', smul_add, smul_smul]
  abel

/-- The unit matrix is `E₁₁ + E₂₂`. -/
theorem one_eq_single :
    (1 : Matrix (Fin 2) (Fin 2) k) = single 0 0 1 + single 1 1 1 := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp

/-- `φ ϕ = (id ⊗ Δ)(Δ 1)`, when `c² = 1`. -/
theorem assoc_mul_assocInv {c : k} (hc : c * c = 1) :
    assoc c * assocInv c = comulRight (1 : Alg k) := by
  rw [one_eq, map_add, comulRight_e₀, comulRight_ι]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, assoc, assocInv, Fin.sum_univ_two,
    smul_add, Algebra.TensorProduct.tmul_mul_tmul, e₀_mul_e₀, e₀_mul_ι, ι_mul_e₀, ι_mul_ι,
    p_mul_p, e₀_mul_p, p_mul_e₀, p_mul_ι, ι_mul_p, tmul_zero, zero_tmul, smul_zero, add_zero,
    zero_add, one_mul, mul_one, smul_smul, hc, one_smul]
  simp (disch := decide) only [single_mul_single_same, single_mul_single_of_ne, mul_one,
    map_zero, tmul_zero, add_zero, zero_add, p, one_eq_single, map_add, add_tmul,
    tmul_add]
  abel

/-- `ϕ φ = (Δ ⊗ id)(Δ 1)`, when `c² = 1`. -/
theorem assocInv_mul_assoc {c : k} (hc : c * c = 1) :
    assocInv c * assoc c = comulLeft (1 : Alg k) := by
  rw [one_eq, map_add, comulLeft_e₀, comulLeft_ι]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, assoc, assocInv, Fin.sum_univ_two,
    smul_add, Algebra.TensorProduct.tmul_mul_tmul, e₀_mul_e₀, e₀_mul_ι, ι_mul_e₀, ι_mul_ι,
    p_mul_p, e₀_mul_p, p_mul_e₀, p_mul_ι, ι_mul_p, tmul_zero, zero_tmul, smul_zero, add_zero,
    zero_add, one_mul, mul_one, smul_smul, hc, one_smul]
  simp (disch := decide) only [single_mul_single_same, single_mul_single_of_ne, mul_one,
    map_zero, zero_tmul, add_zero, zero_add, p, one_eq_single, map_add, add_tmul,
    tmul_add]
  abel

/-- `φ ϕ φ = φ`, when `c² = 1`. -/
theorem assoc_mul_assocInv_mul_assoc {c : k} (hc : c * c = 1) :
    assoc c * assocInv c * assoc c = assoc c := by
  rw [assoc_mul_assocInv hc, one_eq, map_add, comulRight_e₀, comulRight_ι]
  simp only [mul_add, add_mul, mul_smul_comm, assoc, Fin.sum_univ_two,
    smul_add, Algebra.TensorProduct.tmul_mul_tmul, e₀_mul_e₀, e₀_mul_ι, ι_mul_e₀, ι_mul_ι,
    p_mul_p, e₀_mul_p, p_mul_e₀, p_mul_ι, ι_mul_p, tmul_zero, zero_tmul, add_zero,
    zero_add, one_mul, mul_one]
  simp (disch := decide) only [single_mul_single_same, mul_one,
    p, one_eq_single, map_add, add_tmul,
    tmul_add]

/-- `ϕ φ ϕ = ϕ`, when `c² = 1`. -/
theorem assocInv_mul_assoc_mul_assocInv {c : k} (hc : c * c = 1) :
    assocInv c * assoc c * assocInv c = assocInv c := by
  rw [assocInv_mul_assoc hc, one_eq, map_add, comulLeft_e₀, comulLeft_ι]
  simp only [mul_add, add_mul, mul_smul_comm, assocInv, Fin.sum_univ_two,
    smul_add, Algebra.TensorProduct.tmul_mul_tmul, e₀_mul_e₀, e₀_mul_ι, ι_mul_e₀, ι_mul_ι,
    p_mul_p, e₀_mul_p, p_mul_e₀, p_mul_ι, ι_mul_p, tmul_zero, zero_tmul, add_zero,
    zero_add, one_mul, mul_one]
  simp (disch := decide) only [single_mul_single_same, mul_one,
    p, one_eq_single, map_add, add_tmul,
    tmul_add]

/-- `(id ⊗ ε ⊗ id)(φ) = Δ 1`. -/
theorem counit_mid_assoc (c : k) :
    TensorProduct.map (TensorProduct.rid k (Alg k) ∘ₗ counit.lTensor (Alg k)) LinearMap.id
      (assoc c) = comul (1 : Alg k) := by
  rw [comul_one]
  simp [assoc, Fin.sum_univ_two]
  abel

end Truncated

end Hopf
