import Canon.Hecke.MarkovTrace
import Canon.Lemmas.Hecke.Generators
import Canon.Lemmas.Hecke.Tower
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Conjugate-linear anti-automorphisms of the complex Hecke algebras

For a real number `q`, the complex Hecke algebra `HeckeAlgebraB ℂ (q - 1) q n` has a unique
conjugate-linear, product-reversing map `HeckeAlgebraB.conjAnti` that fixes every generator.  It is
obtained from the universal property, applied to the opposite algebra with scalars acting through
complex conjugation.  The file proves that it is additive, conjugate-linear, product-reversing,
involutive, compatible with the tower maps, and that it fixes the idempotent generators; the
induced map on the inductive limit of the tower is `HeckeAlgebraB.limitConjAnti`.

More generally, for a complex parameter `q ≠ -1` that is real or of modulus one, the map
`HeckeAlgebraB.starAnti` is the conjugate-linear, product-reversing map fixing every idempotent
generator `e_i = (q - g_i) / (1 + q)`; it sends the generator `g_i` to
`conj q - (1 + conj q) e_i`, which is `g_i` for real `q` and the inverse of `g_i` for `q` of
modulus one.  It has the same properties and induces `HeckeAlgebraB.limitStarAnti` on the
limit.
-/

namespace HeckeAlgebraB

open MulOpposite

/-- The algebra map underlying the conjugate-linear anti-automorphism: the map into the
opposite algebra, with scalars acting through complex conjugation, that sends every generator
to itself. -/
noncomputable def conjAntiHom (q : ℝ) (n : ℕ) :
    letI : Algebra ℂ (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n)ᵐᵒᵖ :=
      Algebra.compHom _ (starRingEnd ℂ)
    HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n →ₐ[ℂ] (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n)ᵐᵒᵖ :=
  letI : Algebra ℂ (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n)ᵐᵒᵖ :=
    Algebra.compHom _ (starRingEnd ℂ)
  lift ((q : ℂ) - 1) (q : ℂ) (fun i => op (T ((q : ℂ) - 1) (q : ℂ) i))
    (fun i => by
      change op (T ((q : ℂ) - 1) (q : ℂ) i) * op (T ((q : ℂ) - 1) (q : ℂ) i) =
        op ((starRingEnd ℂ ((q : ℂ) - 1)) • T ((q : ℂ) - 1) (q : ℂ) i) +
          op (algebraMap ℂ _ (starRingEnd ℂ (q : ℂ)))
      rw [← op_mul, ← op_add, T_mul_self]
      simp [Complex.conj_ofReal])
    (fun i j h => by
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← mul_assoc, ← mul_assoc, T_braid _ _ i j h])
    (fun i j h => by
      rw [← op_mul, ← op_mul, T_comm _ _ i j h])

/-- The conjugate-linear anti-automorphism of the Hecke algebra with a real parameter that
fixes every generator. -/
noncomputable def conjAnti (q : ℝ) (n : ℕ) (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) :
    HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n :=
  unop (conjAntiHom q n x)

variable (q : ℝ) {n : ℕ}

/-- The anti-automorphism fixes every generator. -/
theorem conjAnti_T (i : Fin (n - 1)) :
    conjAnti q n (T ((q : ℂ) - 1) (q : ℂ) i) = T ((q : ℂ) - 1) (q : ℂ) i := by
  unfold conjAnti conjAntiHom
  rw [lift_T]
  rfl

/-- The anti-automorphism reverses products. -/
theorem conjAnti_mul (x y : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) :
    conjAnti q n (x * y) = conjAnti q n y * conjAnti q n x := by
  unfold conjAnti
  rw [map_mul, unop_mul]

/-- The anti-automorphism is additive. -/
theorem conjAnti_add (x y : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) :
    conjAnti q n (x + y) = conjAnti q n x + conjAnti q n y := by
  unfold conjAnti
  rw [map_add, unop_add]

/-- The anti-automorphism fixes the unit. -/
theorem conjAnti_one : conjAnti q n (1 : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) = 1 := by
  unfold conjAnti
  rw [map_one, unop_one]

/-- The anti-automorphism conjugates scalars. -/
theorem conjAnti_algebraMap (c : ℂ) :
    conjAnti q n (algebraMap ℂ (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) c) =
      algebraMap ℂ _ (starRingEnd ℂ c) := by
  unfold conjAnti
  let : Algebra ℂ (HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n)ᵐᵒᵖ :=
    Algebra.compHom _ (starRingEnd ℂ)
  rw [AlgHom.commutes]
  rfl

/-- The anti-automorphism is conjugate-linear. -/
theorem conjAnti_smul (c : ℂ) (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) :
    conjAnti q n (c • x) = starRingEnd ℂ c • conjAnti q n x := by
  rw [Algebra.smul_def, conjAnti_mul, conjAnti_algebraMap, ← Algebra.commutes, ← Algebra.smul_def]

/-- The anti-automorphism is an involution. -/
theorem conjAnti_conjAnti (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) :
    conjAnti q n (conjAnti q n x) = x := by
  induction x using Induced.induction_left with
  | h1 => rw [conjAnti_one, conjAnti_one]
  | hadd x y hx hy => rw [conjAnti_add, conjAnti_add, hx, hy]
  | hsmul r x hx => rw [conjAnti_smul, conjAnti_smul, hx, Complex.conj_conj]
  | hmul i x hx => rw [conjAnti_mul, conjAnti_mul, hx, conjAnti_T, conjAnti_T]

/-- The anti-automorphism commutes with the tower maps. -/
theorem conjAnti_incl {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) m) :
    conjAnti q n (incl ((q : ℂ) - 1) (q : ℂ) h x) =
      incl ((q : ℂ) - 1) (q : ℂ) h (conjAnti q m x) := by
  induction x using Induced.induction_left with
  | h1 => rw [map_one, conjAnti_one, conjAnti_one, map_one]
  | hadd x y hx hy => rw [map_add, conjAnti_add, conjAnti_add, hx, hy, map_add]
  | hsmul r x hx => rw [map_smul, conjAnti_smul, conjAnti_smul, hx, map_smul]
  | hmul i x hx =>
    rw [map_mul, conjAnti_mul, conjAnti_mul, hx, incl_T, conjAnti_T, conjAnti_T, map_mul, incl_T]

/-- The anti-automorphism fixes the idempotent generators. -/
theorem conjAnti_idem (i : Fin (n - 1)) : conjAnti q n (idem (q : ℂ) i) = idem (q : ℂ) i := by
  have h : starRingEnd ℂ ((1 + (q : ℂ))⁻¹) = (1 + (q : ℂ))⁻¹ := by
    rw [map_inv₀, map_add, map_one, Complex.conj_ofReal]
  have hsub : ∀ x y : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n,
      conjAnti q n (x - y) = conjAnti q n x - conjAnti q n y := by
    intro x y
    have := conjAnti_add q (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  rw [idem, conjAnti_smul, hsub, conjAnti_smul, conjAnti_one, conjAnti_T, h, Complex.conj_ofReal]

section LimitMap

variable {a b : ℂ} (σ : ∀ n, HeckeAlgebraB ℂ a b n → HeckeAlgebraB ℂ a b n)
  (hσ : ∀ {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebraB ℂ a b m),
    σ n (incl a b h x) = incl a b h (σ m x))

/-- The map on the inductive limit of the tower induced by a family of maps on its stages that
commutes with the tower maps. -/
noncomputable def limitMap : Limit ℂ a b → Limit ℂ a b :=
  DirectLimit.map (fun _ _ h => incl a b h) (fun _ _ h => incl a b h) σ
    (fun _ _ h x => (hσ h x).symm)

/-- The induced map on the limit restricts to the given maps on the stages. -/
theorem limitMap_toLimit (n : ℕ) (x : HeckeAlgebraB ℂ a b n) :
    limitMap σ hσ (toLimit a b n x) = toLimit a b n (σ n x) :=
  rfl

/-- The induced map on the limit is conjugate-linear when the maps on the stages are. -/
theorem limitMap_smul (hsmul : ∀ n (c : ℂ) x, σ n (c • x) = starRingEnd ℂ c • σ n x) (c : ℂ)
    (u : Limit ℂ a b) : limitMap σ hσ (c • u) = starRingEnd ℂ c • limitMap σ hσ u := by
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq a b u
  rw [← map_smul, limitMap_toLimit, limitMap_toLimit, hsmul, map_smul]

/-- The induced map on the limit reverses products when the maps on the stages do. -/
theorem limitMap_mul (hmul : ∀ n x y, σ n (x * y) = σ n y * σ n x) (u v : Limit ℂ a b) :
    limitMap σ hσ (u * v) = limitMap σ hσ v * limitMap σ hσ u := by
  obtain ⟨n, x, y, rfl, rfl⟩ := exists_toLimit_eq₂ a b u v
  rw [← map_mul, limitMap_toLimit, limitMap_toLimit, limitMap_toLimit, hmul, map_mul]

/-- The induced map on the limit is an involution when the maps on the stages are. -/
theorem limitMap_limitMap (hinv : ∀ n x, σ n (σ n x) = x) (u : Limit ℂ a b) :
    limitMap σ hσ (limitMap σ hσ u) = u := by
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq a b u
  rw [limitMap_toLimit, limitMap_toLimit, hinv]

end LimitMap

/-- The conjugate-linear anti-automorphism of the inductive limit of the complex Hecke algebras
with a real parameter induced by the maps `HeckeAlgebraB.conjAnti` on the stages of the tower. -/
noncomputable def limitConjAnti (q : ℝ) :
    Limit ℂ ((q : ℂ) - 1) (q : ℂ) → Limit ℂ ((q : ℂ) - 1) (q : ℂ) :=
  limitMap (conjAnti q) (conjAnti_incl q)

/-- The anti-automorphism of the limit restricts to the anti-automorphisms of the stages. -/
theorem limitConjAnti_toLimit (n : ℕ) (x : HeckeAlgebraB ℂ ((q : ℂ) - 1) (q : ℂ) n) :
    limitConjAnti q (toLimit ((q : ℂ) - 1) (q : ℂ) n x) =
      toLimit ((q : ℂ) - 1) (q : ℂ) n (conjAnti q n x) :=
  rfl

/-- The anti-automorphism of the limit is conjugate-linear. -/
theorem limitConjAnti_smul (c : ℂ) (a : Limit ℂ ((q : ℂ) - 1) (q : ℂ)) :
    limitConjAnti q (c • a) = starRingEnd ℂ c • limitConjAnti q a :=
  limitMap_smul _ _ (fun _ => conjAnti_smul q) c a

/-- The anti-automorphism of the limit reverses products. -/
theorem limitConjAnti_mul (a b : Limit ℂ ((q : ℂ) - 1) (q : ℂ)) :
    limitConjAnti q (a * b) = limitConjAnti q b * limitConjAnti q a :=
  limitMap_mul _ _ (fun _ => conjAnti_mul q) a b

/-- The anti-automorphism of the limit is an involution. -/
theorem limitConjAnti_limitConjAnti (a : Limit ℂ ((q : ℂ) - 1) (q : ℂ)) :
    limitConjAnti q (limitConjAnti q a) = a :=
  limitMap_limitMap _ _ (fun _ => conjAnti_conjAnti q) a

open scoped ComplexConjugate

section General

variable (q : ℂ)

/-- The coefficient of `1` in the image of a generator under the general star operation. -/
noncomputable def starA : ℂ := (conj q - q) / (1 + q)

/-- The coefficient of the generator in its image under the general star operation. -/
noncomputable def starB : ℂ := (1 + conj q) / (1 + q)

/-- The image of a generator under the general star operation: the element
`conj q - (1 + conj q) e_i`, written in terms of the generator. -/
noncomputable def starGen {n : ℕ} (i : Fin (n - 1)) : HeckeAlgebraB ℂ (q - 1) q n :=
  starA q • (1 : HeckeAlgebraB ℂ (q - 1) q n) + starB q • T (q - 1) q i

set_option backward.isDefEq.respectTransparency false in
/-- The images of the generators satisfy the quadratic relation with conjugated parameters. -/
theorem starGen_mul_self (hq : 1 + q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    starGen q i * starGen q i =
      (conj q - 1) • starGen q i + algebraMap ℂ (HeckeAlgebraB ℂ (q - 1) q n) (conj q) := by
  simp only [starGen, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    T_mul_self, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  match_scalars
  · simp only [starA, starB]
    field_simp
    ring
  · simp only [starA, starB]
    field_simp
    ring

set_option backward.isDefEq.respectTransparency false in
/-- The defect of the braid relation for the images of two neighbouring generators. -/
theorem starGen_braid_sub {n : ℕ} (i j : Fin (n - 1)) (h : j.val = Nat.succ i.val) :
    starGen q i * starGen q j * starGen q i - starGen q j * starGen q i * starGen q j =
      (starA q * starB q * (starA q + starB q * (q - 1))) • (T (q - 1) q i - T (q - 1) q j) := by
  simp only [starGen, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    T_mul_self, T_braid (q - 1) q i j h, Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  match_scalars <;> ring

/-- The images of two neighbouring generators satisfy the braid relation when `q` is real or of
modulus one. -/
theorem starGen_braid (hq : 1 + q ≠ 0) (hβ : conj q = q ∨ q * conj q = 1) {n : ℕ}
    (i j : Fin (n - 1)) (h : j.val = Nat.succ i.val) :
    starGen q i * starGen q j * starGen q i = starGen q j * starGen q i * starGen q j := by
  rw [← sub_eq_zero, starGen_braid_sub q i j h]
  have h0 : starA q * starB q * (starA q + starB q * (q - 1)) = 0 := by
    have e : starA q + starB q * (q - 1) = (q * conj q - 1) / (1 + q) := by
      simp only [starA, starB]
      field_simp
      ring
    rcases hβ with hβ | hβ
    · simp [starA, hβ]
    · rw [e, hβ]
      simp
  rw [h0, zero_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The images of two distant generators commute. -/
theorem starGen_comm {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    starGen q i * starGen q j = starGen q j * starGen q i := by
  simp only [starGen, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    T_comm (q - 1) q i j h]
  module

set_option backward.isDefEq.respectTransparency false in
/-- The image of a generator in terms of its idempotent: `conj q - (1 + conj q) e_i`. -/
theorem starGen_eq (hq : 1 + q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    starGen q i = conj q • (1 : HeckeAlgebraB ℂ (q - 1) q n) - (1 + conj q) • idem q i := by
  rw [starGen, idem]
  match_scalars
  · simp only [starA]
    field_simp
    ring
  · simp only [starB]
    field_simp

set_option backward.isDefEq.respectTransparency false in
/-- For `q` of modulus one the image of a generator is its inverse. -/
theorem starGen_mul_T (hq : 1 + q ≠ 0) (h1 : q * conj q = 1) {n : ℕ} (i : Fin (n - 1)) :
    starGen q i * T (q - 1) q i = 1 := by
  have e1 : starA q + starB q * (q - 1) = 0 := by
    have e : starA q + starB q * (q - 1) = (q * conj q - 1) / (1 + q) := by
      simp only [starA, starB]
      field_simp
      ring
    rw [e, h1, sub_self, zero_div]
  have e2 : starB q * q = 1 := by
    have e : starB q * q = (q + q * conj q) / (1 + q) := by
      simp only [starB]
      field_simp
    rw [e, h1, add_comm, div_self hq]
  rw [starGen, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, T_mul_self,
    Algebra.algebraMap_eq_smul_one, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, e1,
    zero_smul, zero_add, e2, one_smul]

/-- The algebra map underlying the general star operation: the map into the opposite algebra,
with scalars acting through complex conjugation, that sends the generator `g_i` to
`conj q - (1 + conj q) e_i`. -/
noncomputable def starAntiHom (hq : 1 + q ≠ 0) (hβ : conj q = q ∨ q * conj q = 1) (n : ℕ) :
    letI : Algebra ℂ (HeckeAlgebraB ℂ (q - 1) q n)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
    HeckeAlgebraB ℂ (q - 1) q n →ₐ[ℂ] (HeckeAlgebraB ℂ (q - 1) q n)ᵐᵒᵖ :=
  letI : Algebra ℂ (HeckeAlgebraB ℂ (q - 1) q n)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  lift (q - 1) q (fun i => op (starGen q i))
    (fun i => by
      change op (starGen q i) * op (starGen q i) =
        op ((starRingEnd ℂ (q - 1)) • starGen q i) + op (algebraMap ℂ _ (starRingEnd ℂ q))
      rw [← op_mul, ← op_add, starGen_mul_self q hq, map_sub, map_one])
    (fun i j h => by
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← mul_assoc, ← mul_assoc,
        starGen_braid q hq hβ i j h])
    (fun i j h => by
      rw [← op_mul, ← op_mul, starGen_comm q i j h])

/-- The general star operation on the complex Hecke algebra with parameter `q` real or of
modulus one, `q ≠ -1`: the conjugate-linear anti-automorphism fixing every idempotent
generator. -/
noncomputable def starAnti (hq : 1 + q ≠ 0) (hβ : conj q = q ∨ q * conj q = 1) (n : ℕ)
    (x : HeckeAlgebraB ℂ (q - 1) q n) : HeckeAlgebraB ℂ (q - 1) q n :=
  unop (starAntiHom q hq hβ n x)

variable {q} (hq : 1 + q ≠ 0) (hβ : conj q = q ∨ q * conj q = 1) {n : ℕ}

/-- The value of the general star operation on a generator. -/
theorem starAnti_T (i : Fin (n - 1)) : starAnti q hq hβ n (T (q - 1) q i) = starGen q i := by
  unfold starAnti starAntiHom
  rw [lift_T]
  rfl

/-- The general star operation reverses products. -/
theorem starAnti_mul (x y : HeckeAlgebraB ℂ (q - 1) q n) :
    starAnti q hq hβ n (x * y) = starAnti q hq hβ n y * starAnti q hq hβ n x := by
  unfold starAnti
  rw [map_mul, unop_mul]

/-- The general star operation is additive. -/
theorem starAnti_add (x y : HeckeAlgebraB ℂ (q - 1) q n) :
    starAnti q hq hβ n (x + y) = starAnti q hq hβ n x + starAnti q hq hβ n y := by
  unfold starAnti
  rw [map_add, unop_add]

/-- The general star operation fixes the unit. -/
theorem starAnti_one : starAnti q hq hβ n (1 : HeckeAlgebraB ℂ (q - 1) q n) = 1 := by
  unfold starAnti
  rw [map_one, unop_one]

/-- The general star operation conjugates scalars. -/
theorem starAnti_algebraMap (c : ℂ) :
    starAnti q hq hβ n (algebraMap ℂ (HeckeAlgebraB ℂ (q - 1) q n) c) =
      algebraMap ℂ _ (starRingEnd ℂ c) := by
  unfold starAnti
  let : Algebra ℂ (HeckeAlgebraB ℂ (q - 1) q n)ᵐᵒᵖ := Algebra.compHom _ (starRingEnd ℂ)
  rw [AlgHom.commutes]
  rfl

/-- The general star operation is conjugate-linear. -/
theorem starAnti_smul (c : ℂ) (x : HeckeAlgebraB ℂ (q - 1) q n) :
    starAnti q hq hβ n (c • x) = starRingEnd ℂ c • starAnti q hq hβ n x := by
  rw [Algebra.smul_def, starAnti_mul, starAnti_algebraMap, ← Algebra.commutes,
    ← Algebra.smul_def]

/-- The general star operation is compatible with subtraction. -/
theorem starAnti_sub (x y : HeckeAlgebraB ℂ (q - 1) q n) :
    starAnti q hq hβ n (x - y) = starAnti q hq hβ n x - starAnti q hq hβ n y := by
  unfold starAnti
  rw [map_sub, unop_sub]

include hq in
/-- The conjugate of `1 + q` is not zero. -/
theorem one_add_conj_ne_zero : 1 + conj q ≠ 0 := by
  intro h
  apply hq
  have := congrArg (starRingEnd ℂ) h
  simpa using this

set_option backward.isDefEq.respectTransparency false in
/-- The general star operation fixes every idempotent generator. -/
theorem starAnti_idem (i : Fin (n - 1)) : starAnti q hq hβ n (idem q i) = idem q i := by
  have hq' := one_add_conj_ne_zero hq
  rw [idem, starAnti_smul, starAnti_sub, starAnti_smul, starAnti_one, starAnti_T, starGen,
    map_inv₀, map_add, map_one]
  match_scalars
  · simp only [starA]
    field_simp
    ring
  · simp only [starB]
    field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The general star operation is an involution. -/
theorem starAnti_starAnti (x : HeckeAlgebraB ℂ (q - 1) q n) :
    starAnti q hq hβ n (starAnti q hq hβ n x) = x := by
  have hq' := one_add_conj_ne_zero hq
  induction x using Induced.induction_left with
  | h1 => rw [starAnti_one, starAnti_one]
  | hadd x y hx hy => rw [starAnti_add, starAnti_add, hx, hy]
  | hsmul r x hx => rw [starAnti_smul, starAnti_smul, hx, Complex.conj_conj]
  | hmul i x hx =>
    rw [starAnti_mul, starAnti_mul, hx]
    congr 1
    rw [starAnti_T, starGen, starAnti_add, starAnti_smul, starAnti_smul, starAnti_one, starAnti_T,
      starGen]
    simp only [starA, starB, map_div₀, map_add, map_sub, map_one, Complex.conj_conj]
    match_scalars
    · field_simp
      ring
    · field_simp

/-- The general star operation commutes with the tower maps. -/
theorem starAnti_incl {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebraB ℂ (q - 1) q m) :
    starAnti q hq hβ n (incl (q - 1) q h x) = incl (q - 1) q h (starAnti q hq hβ m x) := by
  induction x using Induced.induction_left with
  | h1 => rw [map_one, starAnti_one, starAnti_one, map_one]
  | hadd x y hx hy => rw [map_add, starAnti_add, starAnti_add, hx, hy, map_add]
  | hsmul r x hx => rw [map_smul, starAnti_smul, starAnti_smul, hx, map_smul]
  | hmul i x hx =>
    rw [map_mul, starAnti_mul, starAnti_mul, hx, incl_T, starAnti_T, starAnti_T, map_mul]
    congr 1
    rw [starGen, starGen, map_add, map_smul, map_smul, map_one, incl_T]

end General

/-- The general star operation on the inductive limit of the tower, induced by the maps
`HeckeAlgebraB.starAnti` on its stages. -/
noncomputable def limitStarAnti (q : ℂ) (hq : 1 + q ≠ 0) (hβ : conj q = q ∨ q * conj q = 1) :
    Limit ℂ (q - 1) q → Limit ℂ (q - 1) q :=
  limitMap (starAnti q hq hβ) (starAnti_incl hq hβ)

/-- The general star operation of the limit restricts to the ones of the stages. -/
theorem limitStarAnti_toLimit (q : ℂ) (hq : 1 + q ≠ 0) (hβ : conj q = q ∨ q * conj q = 1)
    (n : ℕ) (x : HeckeAlgebraB ℂ (q - 1) q n) :
    limitStarAnti q hq hβ (toLimit (q - 1) q n x) = toLimit (q - 1) q n (starAnti q hq hβ n x) :=
  rfl

end HeckeAlgebraB
