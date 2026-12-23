import Canon.Lemmas.Lie.Hopf.Antipode
import Mathlib.Algebra.Algebra.Rat

/-!
# Primitive elements of the universal enveloping algebra

Over a commutative `ℚ`-algebra `k`, an element `x` of the universal enveloping algebra `U(g)`
with `Δ x = x ⊗ 1 + 1 ⊗ x` is the image of an element of `g`.  The proof does not use the
Poincaré–Birkhoff–Witt theorem; it compares two ways of counting factors.

Let `Fₙ` be the span of the products of at most `n` elements of `g`.  For `u` in `Fₙ` and `a`
in `Fₘ` the element `∑ u₁ a u₂`, where `∑ u₁ ⊗ u₂` is the coproduct of `u`, is `2ⁿ u a` up to
an element of `Fₙ₊ₘ₋₁`: for a product `u = x₁ ⋯ xₙ` it is the sum, over the `2ⁿ` ways of
distributing the `xᵢ` to the left and to the right of `a`, of a rearrangement of `u a`, and
rearranging a product changes it by shorter products.  With `a = 1`, a primitive element `x` of
`Fₙ` gives `2 x = 2ⁿ x` up to `Fₙ₋₁`, so `x` lies in `Fₙ₋₁` when `n ≥ 2`; hence `x` lies in
`F₁`, that is `x = c + y` with `c` a scalar and `y` in `g`, and `c = 0` because `x` is
primitive.

## Main definitions

* `UniversalEnvelopingAlgebra.wordFiltration`: the filtration `Fₙ`.
* `UniversalEnvelopingAlgebra.mulPair`: the multiplication `a ⊗ b ↦ a * b` of the tensor square.
* `UniversalEnvelopingAlgebra.insertMid`: the element `∑ u₁ a u₂`.

## Main statements

* `UniversalEnvelopingAlgebra.mul_ι_sub_mem_wordFiltration`: the commutator with an element of
  `g` preserves `Fₙ`.
* `UniversalEnvelopingAlgebra.mem_range_ι_of_comul_eq`: primitive elements lie in `g`.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

/-- The filtration of `U(g)` by the number of factors: the span of the products of at most `n`
elements of `g`. -/
noncomputable def wordFiltration (n : ℕ) : Submodule k (UniversalEnvelopingAlgebra k g) :=
  (1 ⊔ LinearMap.range (ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap) ^ n

/-- The step `0` of the filtration consists of the scalars. -/
theorem wordFiltration_zero : wordFiltration k g 0 = 1 := pow_zero _

/-- The step `n + 1` is the product of the step `n` and the step `1`. -/
theorem wordFiltration_succ (n : ℕ) :
    wordFiltration k g (n + 1) = wordFiltration k g n * wordFiltration k g 1 := by
  rw [wordFiltration, wordFiltration, wordFiltration, pow_one, pow_succ]

/-- The step `n + 1` is the product of the step `1` and the step `n`. -/
theorem wordFiltration_succ' (n : ℕ) :
    wordFiltration k g (n + 1) = wordFiltration k g 1 * wordFiltration k g n := by
  rw [wordFiltration, wordFiltration, wordFiltration, pow_one, pow_succ']

/-- The step `m + n` is the product of the steps `m` and `n`. -/
theorem wordFiltration_add (m n : ℕ) :
    wordFiltration k g (m + n) = wordFiltration k g m * wordFiltration k g n := by
  rw [wordFiltration, wordFiltration, wordFiltration, pow_add]

variable {k g}

/-- The filtration is multiplicative. -/
theorem mul_mem_wordFiltration {m n : ℕ} {a b : UniversalEnvelopingAlgebra k g}
    (ha : a ∈ wordFiltration k g m) (hb : b ∈ wordFiltration k g n) :
    a * b ∈ wordFiltration k g (m + n) := by
  rw [wordFiltration_add]
  exact Submodule.mul_mem_mul ha hb

variable (k g)

/-- The scalars lie in every step of the filtration. -/
theorem algebraMap_mem_wordFiltration (c : k) (n : ℕ) :
    algebraMap k (UniversalEnvelopingAlgebra k g) c ∈ wordFiltration k g n := by
  induction n with
  | zero =>
    rw [wordFiltration_zero]
    exact Submodule.algebraMap_mem c
  | succ n ih =>
    have h1 : algebraMap k (UniversalEnvelopingAlgebra k g) 1 ∈ wordFiltration k g 1 := by
      rw [wordFiltration, pow_one]
      exact Submodule.mem_sup_left (Submodule.algebraMap_mem 1)
    have := mul_mem_wordFiltration ih h1
    rwa [map_one, mul_one] at this

/-- The elements of `g` lie in the step `1` of the filtration. -/
theorem ι_mem_wordFiltration (y : g) : ι k y ∈ wordFiltration k g 1 := by
  rw [wordFiltration, pow_one]
  exact Submodule.mem_sup_right ⟨y, rfl⟩

/-- The filtration is increasing. -/
theorem wordFiltration_mono {m n : ℕ} (h : m ≤ n) :
    wordFiltration k g m ≤ wordFiltration k g n := by
  intro a ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have := mul_mem_wordFiltration ha (algebraMap_mem_wordFiltration k g 1 d)
  rwa [map_one, mul_one] at this

/-- The filtration is exhaustive. -/
theorem exists_mem_wordFiltration (a : UniversalEnvelopingAlgebra k g) :
    ∃ n, a ∈ wordFiltration k g n := by
  induction a using induction_on with
  | algebraMap c => exact ⟨0, algebraMap_mem_wordFiltration k g c 0⟩
  | ι y => exact ⟨1, ι_mem_wordFiltration k g y⟩
  | mul a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨m + n, mul_mem_wordFiltration hm hn⟩
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨max m n, (wordFiltration k g _).add_mem
      (wordFiltration_mono k g (le_max_left m n) hm)
      (wordFiltration_mono k g (le_max_right m n) hn)⟩

/-- An element of the first step of the filtration is a scalar plus an element of `g`. -/
theorem exists_eq_add_of_mem_wordFiltration_one {a : UniversalEnvelopingAlgebra k g}
    (ha : a ∈ wordFiltration k g 1) :
    ∃ (c : k) (y : g), a = algebraMap k _ c + ι k y := by
  rw [wordFiltration, pow_one] at ha
  obtain ⟨p, hp, q, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hp
  exact ⟨c, y, rfl⟩

/-- The commutator with an element of `g` preserves each step of the filtration. -/
theorem mul_ι_sub_mem_wordFiltration (y : g) {n : ℕ} {a : UniversalEnvelopingAlgebra k g}
    (ha : a ∈ wordFiltration k g n) : a * ι k y - ι k y * a ∈ wordFiltration k g n := by
  induction n generalizing a with
  | zero =>
    rw [wordFiltration_zero] at ha
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp ha
    rw [Algebra.commutes, sub_self]
    exact Submodule.zero_mem _
  | succ n ih =>
    rw [wordFiltration_succ] at ha
    refine Submodule.mul_induction_on ha (fun p hp q hq => ?_) (fun a b ha hb => ?_)
    · obtain ⟨c, z, rfl⟩ := exists_eq_add_of_mem_wordFiltration_one k g hq
      have h0 : (algebraMap k _ c + ι k z) * ι k y - ι k y * (algebraMap k _ c + ι k z) =
          ι k ⁅z, y⁆ := by
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, add_mul, mul_add,
          Algebra.commutes c (ι k y)]
        abel
      have h1 : p * (algebraMap k _ c + ι k z) * ι k y - ι k y * (p * (algebraMap k _ c + ι k z)) =
          p * ι k ⁅z, y⁆ + (p * ι k y - ι k y * p) * (algebraMap k _ c + ι k z) := by
        rw [← h0]
        noncomm_ring
      rw [h1]
      exact (wordFiltration k g (n + 1)).add_mem
        (mul_mem_wordFiltration hp (ι_mem_wordFiltration k g _))
        (mul_mem_wordFiltration (ih hp)
          ((wordFiltration k g 1).add_mem (algebraMap_mem_wordFiltration k g c 1)
            (ι_mem_wordFiltration k g z)))
    · have : (a + b) * ι k y - ι k y * (a + b) =
          (a * ι k y - ι k y * a) + (b * ι k y - ι k y * b) := by
        noncomm_ring
      rw [this]
      exact (wordFiltration k g (n + 1)).add_mem ha hb

/-! ### Inserting an element between the two factors of a coproduct -/

/-- The multiplication `a ⊗ b ↦ a * b` of the tensor square of `U(g)`. -/
noncomputable def mulPair :
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₗ[k] UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin k 2 (UniversalEnvelopingAlgebra k g))

/-- The multiplication on a pure tensor. -/
@[simp]
theorem mulPair_tprod (t : Fin 2 → UniversalEnvelopingAlgebra k g) :
    mulPair k g (PiTensorProduct.tprod k t) = t 0 * t 1 := by
  simp [mulPair, MultilinearMap.mkPiAlgebraFin_apply, List.ofFn_succ]

/-- The multiplication sends `x ⊗ 1` to `x`. -/
theorem mulPair_single_zero (x : UniversalEnvelopingAlgebra k g) :
    mulPair k g (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 x) = x := by
  rw [PiTensorProduct.singleAlgHom_apply, mulPair_tprod]
  simp

/-- The multiplication sends `1 ⊗ x` to `x`. -/
theorem mulPair_single_one (x : UniversalEnvelopingAlgebra k g) :
    mulPair k g (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 x) = x := by
  rw [PiTensorProduct.singleAlgHom_apply, mulPair_tprod]
  simp

/-- `∑ (z c) d = z (∑ c d)`. -/
theorem mulPair_single_zero_mul (z : UniversalEnvelopingAlgebra k g)
    (T : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulPair k g (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 z * T) = z * mulPair k g T := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [PiTensorProduct.singleAlgHom_apply, mul_smul_comm, PiTensorProduct.tprod_mul_tprod,
      map_smul, map_smul, mulPair_tprod, mulPair_tprod, mul_smul_comm]
    simp [mul_assoc]
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]

/-- `∑ (c a) (z d) = ∑ (c (a z)) d`. -/
theorem mulPair_single_one_mul_mul_single_zero (z a : UniversalEnvelopingAlgebra k g)
    (T : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :
    mulPair k g (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 z * T *
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 a) =
    mulPair k g (T * PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 (a * z)) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r t =>
    rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.singleAlgHom_apply, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      PiTensorProduct.tprod_mul_tprod, PiTensorProduct.tprod_mul_tprod,
      PiTensorProduct.tprod_mul_tprod, map_smul, map_smul, mulPair_tprod, mulPair_tprod]
    simp [mul_assoc]
  | add x y hx hy => rw [mul_add, add_mul, map_add, hx, hy, add_mul, map_add]

/-- The element `∑ u₁ * a * u₂`, for the coproduct `∑ u₁ ⊗ u₂` of `u`. -/
noncomputable def insertMid (a u : UniversalEnvelopingAlgebra k g) :
    UniversalEnvelopingAlgebra k g :=
  mulPair k g (comul k g u * PiTensorProduct.singleAlgHom (R := k)
    (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 a)

/-- `insertMid` is additive in the element whose coproduct is taken. -/
theorem insertMid_add (a u v : UniversalEnvelopingAlgebra k g) :
    insertMid k g a (u + v) = insertMid k g a u + insertMid k g a v := by
  rw [insertMid, insertMid, insertMid, map_add, add_mul, map_add]

/-- For a scalar `c` the element `∑ c₁ a c₂` is `c • a`. -/
theorem insertMid_algebraMap (a : UniversalEnvelopingAlgebra k g) (c : k) :
    insertMid k g a (algebraMap k _ c) = c • a := by
  rw [insertMid, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    map_smul, mulPair_single_zero]

/-- `insertMid` commutes with the multiplication of `u` by a scalar. -/
theorem insertMid_algebraMap_mul (a u : UniversalEnvelopingAlgebra k g) (c : k) :
    insertMid k g a (algebraMap k _ c * u) = c • insertMid k g a u := by
  rw [insertMid, insertMid, map_mul (comul k g), AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, smul_mul_assoc, map_smul]

/-- For `y` in `g`: `∑ (y u)₁ a (y u)₂ = y (∑ u₁ a u₂) + ∑ u₁ (a y) u₂`. -/
theorem insertMid_ι_mul (a u : UniversalEnvelopingAlgebra k g) (y : g) :
    insertMid k g a (ι k y * u) = ι k y * insertMid k g a u + insertMid k g (a * ι k y) u := by
  rw [insertMid, insertMid, insertMid, map_mul (comul k g), comul_apply_ι, legι_apply,
    legι_apply, add_mul,
    add_mul, map_add, mul_assoc, mulPair_single_zero_mul,
    mulPair_single_one_mul_mul_single_zero]

/-- The steps of the filtration shifted by one, with `⊥` in front. -/
private noncomputable def lowerFiltration : ℕ → Submodule k (UniversalEnvelopingAlgebra k g)
  | 0 => ⊥
  | n + 1 => wordFiltration k g n

private theorem lowerFiltration_le (n : ℕ) : lowerFiltration k g n ≤ wordFiltration k g n := by
  cases n with
  | zero => exact bot_le
  | succ n => exact wordFiltration_mono k g (Nat.le_succ n)

private theorem ι_mul_mem_of_mem_lowerFiltration (y : g) {n : ℕ}
    {r : UniversalEnvelopingAlgebra k g} (hr : r ∈ lowerFiltration k g n) :
    ι k y * r ∈ wordFiltration k g n := by
  cases n with
  | zero =>
    rw [(Submodule.mem_bot k).mp hr, mul_zero]
    exact Submodule.zero_mem _
  | succ n =>
    rw [add_comm]
    exact mul_mem_wordFiltration (ι_mem_wordFiltration k g y) hr

/-- Inserting `a` between the factors of the coproduct of a product `u` of `n` elements of `g`
gives `2 ^ n • (u * a)` up to shorter products. -/
private theorem insertMid_sub_mem (n : ℕ) : ∀ u : UniversalEnvelopingAlgebra k g,
    u ∈ wordFiltration k g n → ∀ (m : ℕ) (a : UniversalEnvelopingAlgebra k g),
    a ∈ wordFiltration k g m →
    insertMid k g a u - (2 : k) ^ n • (u * a) ∈ lowerFiltration k g (n + m) := by
  induction n with
  | zero =>
    intro u hu m a _
    rw [wordFiltration_zero] at hu
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hu
    rw [insertMid_algebraMap, pow_zero, one_smul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, sub_self]
    exact Submodule.zero_mem _
  | succ n ih =>
    intro u hu m a ha
    have hidx : n + 1 + m = (n + m) + 1 := by omega
    rw [hidx]
    change _ ∈ wordFiltration k g (n + m)
    rw [wordFiltration_succ'] at hu
    revert a
    refine Submodule.mul_induction_on hu (fun v hv u' hu' a ha => ?_)
      (fun u₁ u₂ h₁ h₂ a ha => ?_)
    · obtain ⟨c, y, rfl⟩ := exists_eq_add_of_mem_wordFiltration_one k g hv
      have hr := ih u' hu' m a ha
      have hr' := ih u' hu' (m + 1) _ (mul_mem_wordFiltration ha (ι_mem_wordFiltration k g y))
      rw [← add_assoc] at hr'
      have hua : u' * a ∈ wordFiltration k g (n + m) := mul_mem_wordFiltration hu' ha
      have key : insertMid k g a ((algebraMap k _ c + ι k y) * u') -
            (2 : k) ^ (n + 1) • ((algebraMap k _ c + ι k y) * u' * a) =
          c • (insertMid k g a u' - (2 : k) ^ n • (u' * a)) - (2 : k) ^ n • c • (u' * a) +
            ι k y * (insertMid k g a u' - (2 : k) ^ n • (u' * a)) +
            (insertMid k g (a * ι k y) u' - (2 : k) ^ n • (u' * (a * ι k y))) +
            (2 : k) ^ n • (u' * a * ι k y - ι k y * (u' * a)) := by
        rw [add_mul, insertMid_add, insertMid_algebraMap_mul, insertMid_ι_mul, add_mul,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, mul_sub,
          mul_smul_comm, pow_succ, mul_assoc, mul_assoc]
        module
      rw [key]
      refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.sub_mem _ ?_ ?_) ?_) ?_) ?_
      · exact Submodule.smul_mem _ _ (lowerFiltration_le k g _ hr)
      · exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hua)
      · exact ι_mul_mem_of_mem_lowerFiltration k g y hr
      · exact hr'
      · exact Submodule.smul_mem _ _ (mul_ι_sub_mem_wordFiltration k g y hua)
    · have key : insertMid k g a (u₁ + u₂) - (2 : k) ^ (n + 1) • ((u₁ + u₂) * a) =
          (insertMid k g a u₁ - (2 : k) ^ (n + 1) • (u₁ * a)) +
            (insertMid k g a u₂ - (2 : k) ^ (n + 1) • (u₂ * a)) := by
        rw [insertMid_add, add_mul, smul_add]
        abel
      rw [key]
      exact Submodule.add_mem _ (h₁ a ha) (h₂ a ha)

/-! ### Primitive elements -/

variable [Algebra ℚ k]

/-- Over a commutative `ℚ`-algebra the primitive elements of `U(g)` are the elements of `g`: if
`Δ x = x ⊗ 1 + 1 ⊗ x`, then `x` is the image of an element of `g`. -/
theorem mem_range_ι_of_comul_eq {x : UniversalEnvelopingAlgebra k g}
    (h : comul k g x =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 x +
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 x) :
    ∃ y : g, ι k y = x := by
  have h2 : insertMid k g 1 x = x + x := by
    rw [insertMid, map_one, mul_one, h, map_add, mulPair_single_zero, mulPair_single_one]
  have step : ∀ n, x ∈ wordFiltration k g (n + 2) → x ∈ wordFiltration k g (n + 1) := by
    intro n hn
    have h3 := insertMid_sub_mem k g (n + 2) x hn 0 1
      (by rw [wordFiltration_zero]; exact Submodule.one_le.mp le_rfl)
    rw [h2, mul_one] at h3
    change x + x - (2 : k) ^ (n + 2) • x ∈ wordFiltration k g (n + 1) at h3
    have h4 : x + x - (2 : k) ^ (n + 2) • x = algebraMap ℚ k (2 - 2 ^ (n + 2)) • x := by
      rw [map_sub, map_pow, map_ofNat, sub_smul, two_smul]
    have h5 : (2 : ℚ) < 2 ^ (n + 2) :=
      calc (2 : ℚ) = 2 ^ 1 := (pow_one 2).symm
        _ < 2 ^ (n + 2) := pow_lt_pow_right₀ (by norm_num) (by omega)
    have hne : (2 - 2 ^ (n + 2) : ℚ) ≠ 0 := (sub_neg.mpr h5).ne
    have h6 := Submodule.smul_mem _ (algebraMap ℚ k (2 - 2 ^ (n + 2))⁻¹) h3
    rwa [h4, smul_smul, ← map_mul, inv_mul_cancel₀ hne, map_one, one_smul] at h6
  have down : ∀ n, x ∈ wordFiltration k g (n + 1) → x ∈ wordFiltration k g 1 := by
    intro n
    induction n with
    | zero => exact id
    | succ n ih => exact fun hn => ih (step n hn)
  obtain ⟨N, hN⟩ := exists_mem_wordFiltration k g x
  obtain ⟨c, y, rfl⟩ := exists_eq_add_of_mem_wordFiltration_one k g
    (down N (wordFiltration_mono k g (Nat.le_succ N) hN))
  have h7 := congrArg (fun T => counit k g (mulPair k g T)) h
  simp only [map_add, AlgHom.commutes, comul_apply_ι, legι_apply, mulPair_single_zero,
    mulPair_single_one, counit_apply_ι, add_zero] at h7
  rw [Algebra.algebraMap_eq_smul_one, map_smul,
    ← map_one (PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0), mulPair_single_zero, map_smul,
    map_one, smul_eq_mul, mul_one, left_eq_add] at h7
  exact ⟨y, by rw [h7, map_zero, zero_add]⟩

end UniversalEnvelopingAlgebra
