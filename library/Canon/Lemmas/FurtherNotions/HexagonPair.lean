import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Canon.Algebra.Lie.UniversalEnveloping.HopfAlgebra
import Canon.Export.FiniteType.HexagonPair

/-!
# Hexagon pairs of enveloping algebras

Written out for sums of pure tensors, the hexagon axioms are two equations between sums. For an
enveloping algebra and a symmetric invariant tensor `t` the R-matrix `exp (ħ t / 2)` forms a hexagon
pair: to second order in `ħ` with the associator `1 + ħ ^ 2 / 24 [t₁₂, t₂₃]`, and to every order
with the associator `1` if the Lie algebra is commutative. The Lie algebras of matrices have such
tensors.

* `FurtherNotions.HexagonPair.isHexagonPair_iff_sum`: the axioms in components.
* `FurtherNotions.HexagonPair.exists_isHexagonPair_enveloping`: enveloping algebras to second order.
* `FurtherNotions.HexagonPair.isHexagonPair_exp_enveloping`: commutative Lie algebras.
* `FurtherNotions.HexagonPair.lie_matrixTensor`: the tensor of the matrices is invariant.
-/

open scoped TensorProduct
open Algebra.TensorProduct

namespace FurtherNotions.HexagonPair

section Slots

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

variable (k A) in
/-- The first two slots of three. -/
abbrev slots12 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A := includeLeft

variable (k A) in
/-- The first and the last slot of three. -/
abbrev slots13 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map (includeLeft : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A)

variable (k A) in
/-- The last two slots of three. -/
abbrev slots23 : A ⊗[k] A →ₐ[k] (A ⊗[k] A) ⊗[k] A :=
  Algebra.TensorProduct.map (includeRight : A →ₐ[k] A ⊗[k] A) (AlgHom.id k A)

/-- The first exchange on the first two slots. -/
theorem swapFirst_slots12 (u : A ⊗[k] A) : Hopf.swapFirst k A (slots12 k A u) =
    slots12 k A (Algebra.TensorProduct.comm k A A u) := by
  refine DFunLike.congr_fun (Algebra.TensorProduct.ext' (g := (Hopf.swapFirst k A).comp
    (slots12 k A)) (h := (slots12 k A).comp (Algebra.TensorProduct.comm k A A).toAlgHom)
    fun a b => ?_) u
  simp

/-- The first exchange takes the first and last slots to the last two. -/
theorem swapFirst_slots13 (u : A ⊗[k] A) :
    Hopf.swapFirst k A (slots13 k A u) = slots23 k A u := by
  refine DFunLike.congr_fun (Algebra.TensorProduct.ext' (g := (Hopf.swapFirst k A).comp
    (slots13 k A)) (h := slots23 k A) fun a b => ?_) u
  simp

/-- The first exchange takes the last two slots to the first and last. -/
theorem swapFirst_slots23 (u : A ⊗[k] A) :
    Hopf.swapFirst k A (slots23 k A u) = slots13 k A u := by
  rw [← swapFirst_slots13, Hopf.swapFirst_swapFirst]

/-- The last exchange takes the first two slots to the first and last. -/
theorem swapLast_slots12 (u : A ⊗[k] A) :
    Hopf.swapLast k A (slots12 k A u) = slots13 k A u := by
  refine DFunLike.congr_fun (Algebra.TensorProduct.ext' (g := (Hopf.swapLast k A).comp
    (slots12 k A)) (h := slots13 k A) fun a b => ?_) u
  simp

/-- The last exchange takes the first and last slots to the first two. -/
theorem swapLast_slots13 (u : A ⊗[k] A) :
    Hopf.swapLast k A (slots13 k A u) = slots12 k A u := by
  rw [← swapLast_slots12, Hopf.swapLast_swapLast]

/-- The last exchange on the last two slots. -/
theorem swapLast_slots23 (u : A ⊗[k] A) : Hopf.swapLast k A (slots23 k A u) =
    slots23 k A (Algebra.TensorProduct.comm k A A u) := by
  refine DFunLike.congr_fun (Algebra.TensorProduct.ext' (g := (Hopf.swapLast k A).comp
    (slots23 k A)) (h := (slots23 k A).comp (Algebra.TensorProduct.comm k A A).toAlgHom)
    fun a b => ?_) u
  simp

end Slots

section Sums

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- **The hexagon axioms in components.** For `R = ∑ a ⊗ b`, `Φ = ∑ X ⊗ Y ⊗ Z` and
`Φ⁻¹ = ∑ X' ⊗ Y' ⊗ Z'` they are equations between sums of pure tensors. -/
theorem isHexagonPair_iff_sum {Δ : A →ₐ[k] A ⊗[k] A} {ι κ κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype κ'] (a b : ι → A) (X Y Z : κ → A) (X' Y' Z' : κ' → A) {Φ : ((A ⊗[k] A) ⊗[k] A)ˣ}
    (hΦ : Φ.val = ∑ j, (X j ⊗ₜ Y j) ⊗ₜ Z j) (hΦ' : Φ⁻¹.val = ∑ l, (X' l ⊗ₜ Y' l) ⊗ₜ Z' l) :
    Export.IsHexagonPair Δ (∑ i, a i ⊗ₜ b i) Φ ↔
      (∑ i, Δ (a i) ⊗ₜ[k] b i = ∑ j', ∑ i', ∑ l, ∑ i, ∑ j,
        ((Y j * a i * X' l * X j') ⊗ₜ[k] (Z j * Z' l * a i' * Y j')) ⊗ₜ[k]
          (X j * b i * Y' l * b i' * Z j')) ∧
      ∑ i, (Algebra.TensorProduct.assoc k k k A A A).symm (a i ⊗ₜ[k] Δ (b i)) =
        ∑ l', ∑ i', ∑ j, ∑ i, ∑ l,
          ((Z' l * a i * Y j * a i' * X' l') ⊗ₜ[k] (X' l * X j * b i' * Y' l')) ⊗ₜ[k]
            (Y' l * b i * Z j * Z' l') := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩
  · have h₁ := h.hexagon_fst
    simpa only [hΦ, hΦ', map_sum, map_tmul, Hopf.swapFirst_tmul, Hopf.swapLast_tmul,
      includeLeft_apply, includeRight_apply, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul,
      AlgHom.id_apply, mul_one] using h₁
  · have h₂ := h.hexagon_snd
    simpa only [hΦ, hΦ', map_sum, map_tmul, Hopf.swapFirst_tmul, Hopf.swapLast_tmul,
      includeLeft_apply, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul, AlgHom.id_apply, mul_one,
      Hopf.comulLast_tmul] using h₂
  · simpa only [hΦ, hΦ', map_sum, map_tmul, Hopf.swapFirst_tmul, Hopf.swapLast_tmul,
      includeLeft_apply, includeRight_apply, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul,
      AlgHom.id_apply, mul_one] using h.1
  · simpa only [hΦ, hΦ', map_sum, map_tmul, Hopf.swapFirst_tmul, Hopf.swapLast_tmul,
      includeLeft_apply, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul, AlgHom.id_apply, mul_one,
      Hopf.comulLast_tmul] using h.2

end Sums

section Truncated

variable {k : Type*} [CommRing k] {T : Type*} [Ring T] [Algebra k T]

/-- Products of expressions of degree two in a scalar of cube zero. -/
theorem quadratic_mul {s : k} (hs : s ^ 3 = 0) (x₁ x₂ y₁ y₂ : T) :
    (1 + s • x₁ + s ^ 2 • x₂) * (1 + s • y₁ + s ^ 2 • y₂) =
      1 + s • (x₁ + y₁) + s ^ 2 • (x₂ + x₁ * y₁ + y₂) := by
  have h4 : (s ^ 2) ^ 2 = 0 := by rw [← pow_mul, pow_succ, hs, zero_mul]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
    ← pow_succ, ← pow_succ', ← sq, hs, h4, zero_smul, add_zero]
  abel

/-- The product of five such expressions that occurs in the hexagon axioms. -/
theorem quadratic_prod {s : k} (hs : s ^ 3 = 0) (p q r b c : T) :
    (1 + s ^ 2 • p) * (1 + s • (12 * b) + s ^ 2 • (72 * b ^ 2)) * (1 + s ^ 2 • q) *
        (1 + s • (12 * c) + s ^ 2 • (72 * c ^ 2)) * (1 + s ^ 2 • r) =
      1 + s • (12 * (b + c)) +
        s ^ 2 • (p + q + r + 72 * b ^ 2 + 72 * c ^ 2 + 144 * (b * c)) := by
  have h : ∀ x : T, 1 + s ^ 2 • x = 1 + s • 0 + s ^ 2 • x := fun x => by rw [smul_zero, add_zero]
  rw [h p, h q, h r]
  simp only [quadratic_mul hs]
  congr 2
  · congr 1
    noncomm_ring
  · noncomm_ring

end Truncated

section Quadratic

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- **Hexagon pairs to second order.** If the slots of a symmetric `t` satisfy the infinitesimal
braid relations, its exponential to second order forms a hexagon pair with the associator
`1 + 24 s ^ 2 [t₁₂, t₂₃]`. -/
theorem exists_isHexagonPair_quadratic {s : k} (hs : s ^ 3 = 0) {Δ : A →ₐ[k] A ⊗[k] A}
    {t : A ⊗[k] A} (ht : Algebra.TensorProduct.comm k A A t = t)
    (h₁ : Algebra.TensorProduct.map Δ (AlgHom.id k A) t = slots13 k A t + slots23 k A t)
    (h₂ : Hopf.comulLast A Δ t = slots13 k A t + slots12 k A t)
    (h₃ : Commute (slots12 k A t) (slots13 k A t + slots23 k A t))
    (h₄ : Commute (slots23 k A t) (slots13 k A t + slots12 k A t)) :
    ∃ Φ : ((A ⊗[k] A) ⊗[k] A)ˣ, Φ.val = 1 + s ^ 2 • (24 * (slots12 k A t * slots23 k A t -
        slots23 k A t * slots12 k A t)) ∧
      Export.IsHexagonPair Δ (1 + s • (12 * t) + s ^ 2 • (72 * t ^ 2)) Φ := by
  have hinv : ∀ x : (A ⊗[k] A) ⊗[k] A, (1 + s ^ 2 • x) * (1 + s ^ 2 • -x) = 1 := fun x => by
    have h := quadratic_mul hs 0 x 0 (-x)
    simpa only [smul_zero, add_zero, mul_zero, add_neg_cancel] using h
  obtain ⟨Φ, hΦ, hΦ'⟩ : ∃ Φ : ((A ⊗[k] A) ⊗[k] A)ˣ, Φ.val = 1 + s ^ 2 • (24 * (slots12 k A t *
      slots23 k A t - slots23 k A t * slots12 k A t)) ∧ Φ⁻¹.val = 1 + s ^ 2 • -(24 *
        (slots12 k A t * slots23 k A t - slots23 k A t * slots12 k A t)) :=
    ⟨⟨_, _, hinv _, by simpa only [neg_neg] using hinv (-(24 * (slots12 k A t * slots23 k A t -
      slots23 k A t * slots12 k A t)))⟩, rfl, rfl⟩
  refine ⟨Φ, hΦ, ?_⟩
  have e1 := swapFirst_slots12 t
  have e2 := swapFirst_slots13 t
  have e3 := swapFirst_slots23 t
  have e4 := swapLast_slots12 t
  have e5 := swapLast_slots13 t
  have e6 := swapLast_slots23 t
  rw [ht] at e1 e6
  have h₅ := h₃.eq
  have h₆ := h₄.eq
  constructor
  · simp only [hΦ, hΦ', map_add, map_mul, map_smul, map_one, map_neg, map_sub, map_pow, map_ofNat,
      h₁, e1, e3, e4, e5, e6]
    generalize slots12 k A t = a at *
    generalize slots13 k A t = b at *
    generalize slots23 k A t = c at *
    rw [quadratic_prod hs]
    congr 2
    linear_combination (norm := noncomm_ring) 24 * h₅ + 48 * h₆
  · simp only [hΦ, hΦ', map_add, map_mul, map_smul, map_one, map_neg, map_sub, map_pow, map_ofNat,
      h₂, e1, e2, e3, e4, e6]
    generalize slots12 k A t = a at *
    generalize slots13 k A t = b at *
    generalize slots23 k A t = c at *
    rw [quadratic_prod hs]
    congr 2
    linear_combination (norm := noncomm_ring) 48 * h₅ + 24 * h₆

end Quadratic

section Exponential

open Finset
open scoped Nat

variable {k : Type*} [CommRing k] [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k A]

/-- The exponential series of commuting elements modulo a power of the scalar. -/
theorem exp_add {T : Type*} [Ring T] [Algebra k T] {n : ℕ} {s : k} (hs : s ^ n = 0) {a b : T}
    (hab : Commute a b) : ∑ i ∈ range n, algebraMap ℚ k (i ! : ℚ)⁻¹ • (s • (a + b)) ^ i =
      (∑ i ∈ range n, algebraMap ℚ k (i ! : ℚ)⁻¹ • (s • a) ^ i) *
        ∑ i ∈ range n, algebraMap ℚ k (i ! : ℚ)⁻¹ • (s • b) ^ i := by
  let := Module.compHom T (algebraMap ℚ k)
  have h : ∀ x : T, (s • x) ^ n = 0 := fun x => by rw [smul_pow, hs, zero_smul]
  have h1 := IsNilpotent.exp_add_of_commute ((hab.smul_left s).smul_right s) ⟨n, h a⟩ ⟨n, h b⟩
  rwa [← smul_add, IsNilpotent.exp_eq_sum (h _), IsNilpotent.exp_eq_sum (h _),
    IsNilpotent.exp_eq_sum (h _)] at h1

/-- **Exponentials as hexagon pairs.** If the slots of `t` commute, the exponential of `t` forms a
hexagon pair with the associator `1`. -/
theorem isHexagonPair_exp {n : ℕ} {s : k} (hs : s ^ n = 0) {Δ : A →ₐ[k] A ⊗[k] A} {t : A ⊗[k] A}
    (h₁ : Algebra.TensorProduct.map Δ (AlgHom.id k A) t = slots13 k A t + slots23 k A t)
    (h₂ : Hopf.comulLast A Δ t = slots13 k A t + slots12 k A t)
    (h₃ : Commute (slots13 k A t) (slots23 k A t)) (h₄ : Commute (slots13 k A t) (slots12 k A t)) :
    Export.IsHexagonPair Δ (∑ i ∈ range n, algebraMap ℚ k (i ! : ℚ)⁻¹ • (s • t) ^ i) 1 := by
  constructor
  · simp only [inv_one, Units.val_one, map_one, one_mul, mul_one, map_sum, map_smul, map_pow, h₁]
    exact exp_add hs h₃
  · simp only [inv_one, Units.val_one, map_one, one_mul, mul_one, map_sum, map_smul, map_pow, h₂]
    exact exp_add hs h₄

end Exponential

section Enveloping

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]

variable (K L) in
/-- The tensor square of a Lie algebra in that of its enveloping algebra. -/
noncomputable def tensorMap :
    L ⊗[K] L →ₗ[K] UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L :=
  TensorProduct.map (ι K : L →ₗ⁅K⁆ _).toLinearMap (ι K : L →ₗ⁅K⁆ _).toLinearMap

/-- The map on pure tensors. -/
theorem tensorMap_tmul (x y : L) : tensorMap K L (x ⊗ₜ y) = ι K x ⊗ₜ ι K y := rfl

/-- The coproduct in the first slot. -/
theorem comul_tensorMap (τ : L ⊗[K] L) : Algebra.TensorProduct.map (hopfAlgebra.comul K L)
    (AlgHom.id K _) (tensorMap K L τ) =
      slots13 K _ (tensorMap K L τ) + slots23 K _ (tensorMap K L τ) := by
  induction τ with
  | zero => simp only [map_zero, add_zero]
  | tmul x y =>
    rw [tensorMap_tmul, map_tmul, map_tmul, map_tmul, hopfAlgebra.comul_ι, TensorProduct.add_tmul]
    rfl
  | add τ τ' h h' =>
    simp only [map_add, h, h']
    abel

/-- The coproduct in the second slot. -/
theorem comulLast_tensorMap (τ : L ⊗[K] L) :
    Hopf.comulLast _ (hopfAlgebra.comul K L) (tensorMap K L τ) =
      slots13 K _ (tensorMap K L τ) + slots12 K _ (tensorMap K L τ) := by
  induction τ with
  | zero => simp only [map_zero, add_zero]
  | tmul x y =>
    rw [tensorMap_tmul, Hopf.comulLast_tmul, hopfAlgebra.comul_ι, TensorProduct.tmul_add, map_add,
      map_tmul, add_comm]
    rfl
  | add τ τ' h h' =>
    simp only [map_add, h, h']
    abel

/-- An invariant tensor commutes with the coproduct. -/
theorem commute_comul {τ : L ⊗[K] L} (hτ : ∀ z : L, ⁅z, τ⁆ = 0) (z : L) :
    Commute (tensorMap K L τ) (hopfAlgebra.comul K L (ι K z)) := by
  have h : ∀ τ : L ⊗[K] L, tensorMap K L ⁅z, τ⁆ = hopfAlgebra.comul K L (ι K z) * tensorMap K L τ -
      tensorMap K L τ * hopfAlgebra.comul K L (ι K z) := fun τ => by
    induction τ with
    | zero => simp
    | tmul x y =>
      rw [TensorProduct.LieModule.lie_tmul_right, map_add, tensorMap_tmul, tensorMap_tmul,
        tensorMap_tmul, hopfAlgebra.comul_ι, LieHom.map_lie, LieHom.map_lie, Ring.lie_def,
        Ring.lie_def]
      simp only [add_mul, mul_add, tmul_mul_tmul, one_mul, mul_one, TensorProduct.sub_tmul,
        TensorProduct.tmul_sub]
      abel
    | add τ τ' h h' =>
      rw [lie_add, map_add, map_add, h, h', mul_add, add_mul]
      abel
  exact (sub_eq_zero.1 ((h τ).symm.trans (by rw [hτ, map_zero]))).symm

/-- The first of the infinitesimal braid relations. -/
theorem commute_slots12 {τ : L ⊗[K] L} (hτ : ∀ z : L, ⁅z, τ⁆ = 0) :
    Commute (slots12 K _ (tensorMap K L τ))
      (slots13 K _ (tensorMap K L τ) + slots23 K _ (tensorMap K L τ)) := by
  rw [← comul_tensorMap]
  have h : ∀ u : L ⊗[K] L, Commute (slots12 K _ (tensorMap K L τ))
      (Algebra.TensorProduct.map (hopfAlgebra.comul K L) (AlgHom.id K _) (tensorMap K L u)) := by
    intro u
    induction u with
    | zero => rw [map_zero, map_zero]; exact Commute.zero_right _
    | tmul x y =>
      rw [tensorMap_tmul, map_tmul, includeLeft_apply, Commute, SemiconjBy, tmul_mul_tmul,
        tmul_mul_tmul, (commute_comul hτ x).eq, one_mul, mul_one]
    | add u u' h h' => rw [map_add, map_add]; exact h.add_right h'
  exact h τ

/-- The second of the infinitesimal braid relations. -/
theorem commute_slots23 {τ : L ⊗[K] L} (hτ : ∀ z : L, ⁅z, τ⁆ = 0) :
    Commute (slots23 K _ (tensorMap K L τ))
      (slots13 K _ (tensorMap K L τ) + slots12 K _ (tensorMap K L τ)) := by
  rw [← comulLast_tensorMap]
  have h1 : ∀ u, slots23 K (UniversalEnvelopingAlgebra K L) u =
      (Algebra.TensorProduct.assoc K K K _ _ _).symm (1 ⊗ₜ u) := fun u => by
    induction u with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | tmul a b => rfl
    | add u u' h h' => rw [map_add, TensorProduct.tmul_add, map_add, h, h']
  have h : ∀ u : L ⊗[K] L, Commute (slots23 K _ (tensorMap K L τ))
      (Hopf.comulLast _ (hopfAlgebra.comul K L) (tensorMap K L u)) := by
    intro u
    induction u with
    | zero => rw [map_zero, map_zero]; exact Commute.zero_right _
    | tmul x y =>
      rw [tensorMap_tmul, Hopf.comulLast_tmul, h1]
      refine Commute.map (?_ : Commute (1 ⊗ₜ[K] tensorMap K L τ)
        (ι K x ⊗ₜ[K] hopfAlgebra.comul K L (ι K y))) _
      rw [Commute, SemiconjBy, tmul_mul_tmul, tmul_mul_tmul, (commute_comul hτ y).eq, one_mul,
        mul_one]
    | add u u' h h' => rw [map_add, map_add]; exact h.add_right h'
  exact h τ

/-- Exchanging the slots. -/
theorem comm_tensorMap (τ : L ⊗[K] L) : Algebra.TensorProduct.comm K _ _ (tensorMap K L τ) =
    tensorMap K L (TensorProduct.comm K L L τ) := by
  induction τ with
  | zero => simp only [map_zero]
  | tmul x y => rfl
  | add τ τ' h h' => simp only [map_add, h, h']

/-- **The R-matrix `exp (ħ t / 2)` of an enveloping algebra to second order.** For a symmetric
invariant tensor `t` it forms a hexagon pair, modulo `ħ ^ 3`, with the associator
`1 + ħ ^ 2 / 24 [t₁₂, t₂₃]`. -/
theorem exists_isHexagonPair_enveloping [Algebra ℚ K] {ħ : K} (hħ : ħ ^ 3 = 0) {τ : L ⊗[K] L}
    (hs : TensorProduct.comm K L L τ = τ) (hτ : ∀ z : L, ⁅z, τ⁆ = 0) :
    let t := tensorMap K L τ
    ∃ Φ : ((UniversalEnvelopingAlgebra K L ⊗[K] UniversalEnvelopingAlgebra K L) ⊗[K]
        UniversalEnvelopingAlgebra K L)ˣ,
      Φ.val = 1 + (algebraMap ℚ K 24⁻¹ * ħ ^ 2) •
        (slots12 K _ t * slots23 K _ t - slots23 K _ t * slots12 K _ t) ∧
      Export.IsHexagonPair (hopfAlgebra.comul K L) (1 + (algebraMap ℚ K 2⁻¹ * ħ) • t +
        (algebraMap ℚ K 8⁻¹ * ħ ^ 2) • t ^ 2) Φ := by
  intro t
  obtain ⟨Φ, h₁, h₂⟩ := exists_isHexagonPair_quadratic (s := algebraMap ℚ K 24⁻¹ * ħ)
    (by rw [mul_pow, hħ, mul_zero]) ((comm_tensorMap τ).trans (congrArg _ hs)) (comul_tensorMap τ)
    (comulLast_tensorMap τ) (commute_slots12 hτ) (commute_slots23 hτ)
  have e : ∀ {B : Type _} [Ring B] [Algebra K B] (n : ℕ) (r : K) (x : B),
      r • ((n : B) * x) = (n * r) • x := fun n r x => by
    rw [← nsmul_eq_mul, smul_comm, ← Nat.cast_smul_eq_nsmul K, smul_smul]
  have e12 := e (B := _) 12 (algebraMap ℚ K 24⁻¹ * ħ) t
  have e72 := e 72 ((algebraMap ℚ K 24⁻¹ * ħ) ^ 2) (t ^ 2)
  have e24 := e 24 ((algebraMap ℚ K 24⁻¹ * ħ) ^ 2)
    (slots12 K _ t * slots23 K _ t - slots23 K _ t * slots12 K _ t)
  have c12 : (12 : ℕ) * (algebraMap ℚ K 24⁻¹ * ħ) = algebraMap ℚ K 2⁻¹ * ħ := by
    rw [← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_mul]
    norm_num
  have c72 : (72 : ℕ) * (algebraMap ℚ K 24⁻¹ * ħ) ^ 2 = algebraMap ℚ K 8⁻¹ * ħ ^ 2 := by
    rw [mul_pow, ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_pow, ← map_mul]
    norm_num
  have c24 : (24 : ℕ) * (algebraMap ℚ K 24⁻¹ * ħ) ^ 2 = algebraMap ℚ K 24⁻¹ * ħ ^ 2 := by
    rw [mul_pow, ← mul_assoc, ← map_natCast (algebraMap ℚ K), ← map_pow, ← map_mul]
    norm_num
  rw [c12] at e12
  rw [c72] at e72
  rw [c24] at e24
  refine ⟨Φ, h₁.trans (congrArg _ e24), ?_⟩
  rw [← e12, ← e72]
  exact h₂

/-- **The R-matrix `exp (ħ t / 2)` of a commutative Lie algebra**, modulo a power of `ħ`: with the
associator `1` it forms a hexagon pair. -/
theorem isHexagonPair_exp_enveloping [Algebra ℚ K] [IsLieAbelian L] {n : ℕ} {ħ : K} (hħ : ħ ^ n = 0)
    (τ : L ⊗[K] L) : Export.IsHexagonPair (hopfAlgebra.comul K L)
      (∑ i ∈ Finset.range n, algebraMap ℚ K (i.factorial : ℚ)⁻¹ •
        ((algebraMap ℚ K 2⁻¹ * ħ) • tensorMap K L τ) ^ i) 1 := by
  have hc : ∀ x y : L, ι K x * ι K y = ι K y * ι K x := fun x y => by
    rw [← sub_eq_zero, ← Ring.lie_def, ← LieHom.map_lie, trivial_lie_zero, map_zero]
  have h₁ : ∀ u v : L ⊗[K] L, Commute (slots13 K _ (tensorMap K L u))
      (slots23 K _ (tensorMap K L v)) := by
    intro u v
    induction u with
    | zero => rw [map_zero, map_zero]; exact Commute.zero_left _
    | tmul x y =>
      induction v with
      | zero => rw [map_zero, map_zero]; exact Commute.zero_right _
      | tmul x' y' =>
        simp only [tensorMap_tmul, map_tmul, includeLeft_apply, includeRight_apply, AlgHom.id_apply,
          Commute, SemiconjBy, tmul_mul_tmul, one_mul, mul_one, hc y y']
      | add v v' h h' => rw [map_add, map_add]; exact h.add_right h'
    | add u u' h h' => rw [map_add, map_add]; exact h.add_left h'
  have h₂ : ∀ u v : L ⊗[K] L, Commute (slots13 K _ (tensorMap K L u))
      (slots12 K _ (tensorMap K L v)) := by
    intro u v
    induction u with
    | zero => rw [map_zero, map_zero]; exact Commute.zero_left _
    | tmul x y =>
      induction v with
      | zero => rw [map_zero, map_zero]; exact Commute.zero_right _
      | tmul x' y' =>
        simp only [tensorMap_tmul, map_tmul, includeLeft_apply, AlgHom.id_apply, Commute,
          SemiconjBy, tmul_mul_tmul, one_mul, mul_one, hc x x']
      | add v v' h h' => rw [map_add, map_add]; exact h.add_right h'
    | add u u' h h' => rw [map_add, map_add]; exact h.add_left h'
  exact isHexagonPair_exp (by rw [mul_pow, hħ, mul_zero]) (comul_tensorMap τ)
    (comulLast_tensorMap τ) (h₁ τ τ) (h₂ τ τ)

/-- The invariant tensor of the Lie algebra of matrices. -/
def matrixTensor (K : Type*) [CommRing K] (n : ℕ) :
    Matrix (Fin n) (Fin n) K ⊗[K] Matrix (Fin n) (Fin n) K :=
  ∑ i, ∑ j, Matrix.single i j 1 ⊗ₜ Matrix.single j i 1

/-- The tensor of the matrices is symmetric. -/
theorem comm_matrixTensor (n : ℕ) :
    TensorProduct.comm K _ _ (matrixTensor K n) = matrixTensor K n := by
  simp only [matrixTensor, map_sum, TensorProduct.comm_tmul]
  exact Finset.sum_comm

/-- **The tensor of the matrices is invariant.** -/
theorem lie_matrixTensor (n : ℕ) (z : Matrix (Fin n) (Fin n) K) : ⁅z, matrixTensor K n⁆ = 0 := by
  have h₁ : ∀ (a b i j : Fin n) (c d : K), Matrix.single a b c * Matrix.single i j d =
      if b = i then Matrix.single a j (c * d) else 0 := fun a b i j c d => by
    split_ifs with h
    · rw [h, Matrix.single_mul_single_same]
    · exact Matrix.single_mul_single_of_ne _ _ _ _ h _
  induction z using Matrix.induction_on' with
  | h_zero => rw [zero_lie]
  | h_add p q hp hq => rw [add_lie, hp, hq, add_zero]
  | h_std_basis a b c =>
    rw [← mul_one c, ← smul_eq_mul, ← Matrix.smul_single, smul_lie]
    refine (congrArg _ ?_).trans (smul_zero c)
    simp only [matrixTensor, lie_sum, TensorProduct.LieModule.lie_tmul_right, Ring.lie_def, h₁,
      mul_one, TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.ite_tmul,
      TensorProduct.tmul_ite, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h₂ : ∀ (a : Fin n) (f : Fin n → Fin n → Matrix (Fin n) (Fin n) K ⊗[K]
        Matrix (Fin n) (Fin n) K), (∑ x, ∑ y, if a = x then f x y else 0) = ∑ y, f a y :=
      fun a f => by
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [eq_comm (b := a), h₂, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    abel

end Enveloping

end FurtherNotions.HexagonPair
