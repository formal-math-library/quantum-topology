import Canon.QuantumGroup.SmallSlTwo
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The theorem of Poincaré, Birkhoff and Witt for the small quantum group of `sl₂`

The monomials `F ^ a K ^ b E ^ c` with exponents below `ℓ` span the algebra `u_ζ(sl₂)` and are
linearly independent, whenever `ζ ^ (2 ℓ) = 1`.  For the independence the algebra acts on the vector
space with a basis `v a b c` as it should act on the monomials.

## Main results

* `Published2.SmallSlTwoPBW.linearIndependent_monomials`
* `Published2.SmallSlTwoPBW.span_monomials`
-/

universe u

namespace Published2.SmallSlTwoPBW

open QuantumGroup QuantumGroup.SmallSlTwo Finset

variable {k : Type u} [Field k]

section Commutator

variable {A : Type*} [Ring A] [Algebra k A]

/-- If `e x = w x e`, then `e ^ n x = w ^ n x e ^ n`. -/
theorem pow_mul_of_mul_eq_smul {e x : A} {w : k} (h : e * x = w • (x * e)) (n : ℕ) :
    e ^ n * x = w ^ n • (x * e ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ, ← pow_succ']

variable {e f x y : A} {w c : k}

/-- If `e f - f e = c (x - y)`, `e x = w x e` and `e y = w⁻¹ y e`, then `e ^ (n + 1) f` is
`f e ^ (n + 1)` plus a combination of `x e ^ n` and `y e ^ n`. -/
theorem pow_succ_mul_eq (hef : e * f - f * e = c • (x - y)) (hx : e * x = w • (x * e))
    (hy : e * y = w⁻¹ • (y * e)) (n : ℕ) :
    e ^ (n + 1) * f = f * e ^ (n + 1) +
      (c * ∑ m ∈ range (n + 1), w ^ m) • (x * e ^ n) -
      (c * ∑ m ∈ range (n + 1), w⁻¹ ^ m) • (y * e ^ n) := by
  have h1 : e * f = f * e + c • x - c • y := by
    rw [add_sub_assoc, ← smul_sub, ← hef, add_sub_cancel]
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ e (n + 1), mul_assoc, h1, mul_sub, mul_add, ← mul_assoc, ih, mul_smul_comm,
      mul_smul_comm, pow_mul_of_mul_eq_smul hx, pow_mul_of_mul_eq_smul hy]
    simp only [sub_mul, add_mul, smul_mul_assoc, mul_assoc, ← pow_succ,
      sum_range_succ _ (n + 1), mul_add, add_smul, smul_smul]
    abel

end Commutator

variable (ζ : kˣ) (ℓ : ℕ)

/-- If `ζ ^ (2 ℓ) = 1`, then `(ζ - ζ⁻¹)⁻¹` times the sum of the first `ℓ` powers of `ζ ^ (-2)`
vanishes. -/
theorem inv_mul_geom_sum {w : k} (hw : w ^ ℓ = 1) (h : w = 1 → (ζ : k) ^ 2 = 1) :
    ((ζ : k) - (ζ : k)⁻¹)⁻¹ * ∑ m ∈ range ℓ, w ^ m = 0 := by
  by_cases h1 : w = 1
  · have e : (ζ : k) - (ζ : k)⁻¹ = 0 := by
      rw [sub_eq_zero]
      exact eq_inv_of_mul_eq_one_left (by rw [← sq]; exact h h1)
    rw [e, inv_zero, zero_mul]
  · have e := mul_geom_sum w ℓ
    rw [hw, sub_self, mul_eq_zero] at e
    rw [e.resolve_left (sub_ne_zero.2 h1), mul_zero]

/-- The basis vector of exponents `a`, `b` and `c`, where `b` counts modulo `ℓ`; it is zero unless
`a` and `c` lie below `ℓ`. -/
noncomputable def vec (a b c : ℕ) : Fin ℓ × Fin ℓ × Fin ℓ →₀ k :=
  if h : a < ℓ ∧ c < ℓ then
    Finsupp.single (⟨a, h.1⟩, ⟨b % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt h.1)⟩, ⟨c, h.2⟩) 1
  else 0

variable {ℓ}

/-- The vector for exponents in range. -/
theorem vec_of_lt {a c : ℕ} (b : ℕ) (h : a < ℓ ∧ c < ℓ) : vec (k := k) ℓ a b c =
    Finsupp.single (⟨a, h.1⟩, ⟨b % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt h.1)⟩, ⟨c, h.2⟩) 1 :=
  dif_pos h

/-- The vector for exponents out of range. -/
theorem vec_of_not {a c : ℕ} (b : ℕ) (h : ¬ (a < ℓ ∧ c < ℓ)) : vec (k := k) ℓ a b c = 0 :=
  dif_neg h

/-- The second exponent counts modulo `ℓ`. -/
theorem vec_congr (a c : ℕ) {b b' : ℕ} (h : b ≡ b' [MOD ℓ]) :
    vec (k := k) ℓ a b c = vec ℓ a b' c := by
  have e : b % ℓ = b' % ℓ := h
  simp only [vec, e]

/-- The basis vectors are the vectors of exponents in range. -/
theorem single_eq_vec (i : Fin ℓ × Fin ℓ × Fin ℓ) :
    Finsupp.single i (1 : k) = vec ℓ i.1 i.2.1 i.2.2 := by
  rw [vec_of_lt _ ⟨i.1.2, i.2.2.2⟩]
  exact congrArg (fun b ↦ Finsupp.single (i.1, b, i.2.2) 1) (Fin.ext (Nat.mod_eq_of_lt i.2.1.2).symm)

/-- Two linear maps are equal if they agree on the vectors. -/
theorem hom_ext {S T : Module.End k (Fin ℓ × Fin ℓ × Fin ℓ →₀ k)}
    (h : ∀ a b c, S (vec ℓ a b c) = T (vec ℓ a b c)) : S = T :=
  Finsupp.basisSingleOne.ext fun i ↦ by
    simp only [Finsupp.coe_basisSingleOne, single_eq_vec, h]

variable (k ℓ) in
/-- Multiplication by `F` raises the first exponent. -/
noncomputable def opF : Module.End k (Fin ℓ × Fin ℓ × Fin ℓ →₀ k) :=
  Finsupp.linearCombination k fun i ↦ vec ℓ (i.1 + 1) i.2.1 i.2.2

/-- The action of `F` on a vector. -/
theorem opF_vec (a b c : ℕ) : opF k ℓ (vec ℓ a b c) = vec ℓ (a + 1) b c := by
  by_cases h : a < ℓ ∧ c < ℓ
  · rw [vec_of_lt b h, opF, Finsupp.linearCombination_single, one_smul]
    exact vec_congr _ _ (Nat.mod_modEq b ℓ)
  · rw [vec_of_not b h, map_zero, vec_of_not b (by omega)]

variable (ℓ) in
/-- Multiplication by `K` raises the second exponent and multiplies by the power of `w` of the
first one. -/
noncomputable def opK (w : k) : Module.End k (Fin ℓ × Fin ℓ × Fin ℓ →₀ k) :=
  Finsupp.linearCombination k fun i ↦ w ^ (i.1 : ℕ) • vec ℓ i.1 (i.2.1 + 1) i.2.2

/-- The action of `K` on a vector. -/
theorem opK_vec (w : k) (a b c : ℕ) :
    opK ℓ w (vec ℓ a b c) = w ^ a • vec ℓ a (b + 1) c := by
  by_cases h : a < ℓ ∧ c < ℓ
  · rw [vec_of_lt b h, opK, Finsupp.linearCombination_single, one_smul]
    exact congrArg _ (vec_congr _ _ ((Nat.mod_modEq b ℓ).add_right 1))
  · rw [vec_of_not b h, map_zero, vec_of_not _ h, smul_zero]

variable (ℓ) in
/-- Multiplication by `E`: it is moved past the power of `F`, and raises the third exponent. -/
noncomputable def opE (w d : k) : Module.End k (Fin ℓ × Fin ℓ × Fin ℓ →₀ k) :=
  Finsupp.linearCombination k fun i ↦
    w ^ (i.2.1 : ℕ) • vec ℓ i.1 i.2.1 (i.2.2 + 1) +
      (d * ∑ m ∈ range i.1, w ^ m) • vec ℓ (i.1 - 1) (i.2.1 + 1) i.2.2 -
      (d * ∑ m ∈ range i.1, w⁻¹ ^ m) • vec ℓ (i.1 - 1) (i.2.1 + (ℓ - 1)) i.2.2

/-- The action of `E` on a vector. -/
theorem opE_vec {w d : k} (hw : w ^ ℓ = 1) (hd : d * ∑ m ∈ range ℓ, w ^ m = 0)
    (hd' : d * ∑ m ∈ range ℓ, w⁻¹ ^ m = 0) (a b c : ℕ) :
    opE ℓ w d (vec ℓ a b c) = w ^ b • vec ℓ a b (c + 1) +
      (d * ∑ m ∈ range a, w ^ m) • vec ℓ (a - 1) (b + 1) c -
      (d * ∑ m ∈ range a, w⁻¹ ^ m) • vec ℓ (a - 1) (b + (ℓ - 1)) c := by
  by_cases h : a < ℓ ∧ c < ℓ
  · rw [vec_of_lt b h, opE, Finsupp.linearCombination_single, one_smul]
    have e := Nat.mod_modEq b ℓ
    rw [vec_congr a (c + 1) e.symm, vec_congr (a - 1) c (e.add_right 1).symm,
      vec_congr (a - 1) c (e.add_right (ℓ - 1)).symm, pow_eq_pow_mod b hw]
  · rw [vec_of_not b h, map_zero, vec_of_not b (by omega), smul_zero, zero_add]
    by_cases ha : a = ℓ
    · rw [ha, hd, hd', zero_smul, zero_smul, sub_zero]
    · rw [vec_of_not _ (by omega), vec_of_not _ (by omega), smul_zero, smul_zero, sub_zero]

/-- Powers of the action of `F`. -/
theorem opF_pow_vec (n a b c : ℕ) : (opF k ℓ ^ n) (vec ℓ a b c) = vec ℓ (a + n) b c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, opF_vec, add_assoc]

/-- Powers of the action of `K`. -/
theorem opK_pow_vec (w : k) (n a b c : ℕ) :
    (opK ℓ w ^ n) (vec ℓ a b c) = (w ^ a) ^ n • vec ℓ a (b + n) c := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, opK_vec, smul_smul,
      ← pow_succ, add_assoc]

/-- The action of `F` is nilpotent. -/
theorem opF_pow : opF k ℓ ^ ℓ = 0 :=
  hom_ext fun a b c ↦ by
    rw [opF_pow_vec, vec_of_not b (by omega), LinearMap.zero_apply]

/-- The action of `K` has order `ℓ`. -/
theorem opK_pow {w : k} (hw : w ^ ℓ = 1) : opK ℓ w ^ ℓ = 1 :=
  hom_ext fun a b c ↦ by
    rw [opK_pow_vec, ← pow_mul, mul_comm, pow_mul, hw, one_pow, one_smul, Module.End.one_apply]
    exact vec_congr a c (Nat.add_mod_right b ℓ)

/-- The actions of `K` and `F` commute up to `w`. -/
theorem opK_mul_opF (w : k) : opK ℓ w * opF k ℓ = w • (opF k ℓ * opK ℓ w) :=
  hom_ext fun a b c ↦ by
    rw [Module.End.mul_apply, opF_vec, opK_vec, LinearMap.smul_apply, Module.End.mul_apply, opK_vec,
      map_smul, opF_vec, smul_smul, ← pow_succ']

section E

variable {w d : k} (hw : w ^ ℓ = 1) (hd : d * ∑ m ∈ range ℓ, w ^ m = 0)
  (hd' : d * ∑ m ∈ range ℓ, w⁻¹ ^ m = 0)

include hw hd hd'

/-- The actions of `E` and `K` commute up to `w`. -/
theorem opE_mul_opK : opE ℓ w d * opK ℓ w = w • (opK ℓ w * opE ℓ w d) :=
  hom_ext fun a b c ↦ by
    rw [Module.End.mul_apply, opK_vec, map_smul, opE_vec hw hd hd', LinearMap.smul_apply,
      Module.End.mul_apply, opE_vec hw hd hd', map_sub, map_add, map_smul, map_smul, map_smul,
      opK_vec, opK_vec, opK_vec]
    rcases a with _ | a
    · simp [smul_smul, pow_succ']
    · simp only [Nat.add_sub_cancel, add_right_comm b 1 (ℓ - 1)]
      module

/-- The commutator of the actions of `E` and `F`. -/
theorem opE_mul_opF_sub (hℓ : 0 < ℓ) :
    opE ℓ w d * opF k ℓ - opF k ℓ * opE ℓ w d = d • (opK ℓ w - opK ℓ w ^ (ℓ - 1)) :=
  hom_ext fun a b c ↦ by
    have hinv : (w ^ a) ^ (ℓ - 1) = w⁻¹ ^ a := by
      rw [inv_pow]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← pow_succ, Nat.sub_add_cancel hℓ, ← pow_mul, mul_comm, pow_mul, hw, one_pow]
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, opF_vec,
      opE_vec hw hd hd', opE_vec hw hd hd', map_sub, map_add, map_smul, map_smul, map_smul,
      opF_vec, opF_vec, opF_vec, LinearMap.smul_apply, LinearMap.sub_apply, opK_vec, opK_pow_vec,
      hinv, sum_range_succ, sum_range_succ, Nat.add_sub_cancel]
    rcases a with _ | a
    · simp only [range_zero, sum_empty, pow_zero]
      module
    · simp only [Nat.add_sub_cancel]
      module

/-- The action of powers of `E` on vectors without `F` and `K`. -/
theorem opE_pow_vec (n c : ℕ) : (opE ℓ w d ^ n) (vec ℓ 0 0 c) = vec ℓ 0 0 (c + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, opE_vec hw hd hd']
    simp [add_assoc]

/-- The monomials in the actions produce all vectors from one of them. -/
theorem monomial_vec (a b c : ℕ) :
    (opF k ℓ ^ a * opK ℓ w ^ b * opE ℓ w d ^ c) (vec ℓ 0 0 0) = vec ℓ a b c := by
  rw [Module.End.mul_apply, Module.End.mul_apply, opE_pow_vec hw hd hd', opK_pow_vec, map_smul,
    opF_pow_vec]
  simp

/-- The action of `E` is nilpotent: its power `ℓ` commutes with the other actions and kills the
vector from which they produce all others. -/
theorem opE_pow (hℓ : 0 < ℓ) : opE ℓ w d ^ ℓ = 0 := by
  have hw0 : w ≠ 0 := fun h ↦ by simp [h, hℓ.ne'] at hw
  have hinv : w ^ (ℓ - 1) = w⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← pow_succ, Nat.sub_add_cancel hℓ, hw])
  have hK := opE_mul_opK hw hd hd'
  have hy := QOscillator.mul_pow_of_mul_eq_smul (x := opK ℓ w) (y := opE ℓ w d) hK (ℓ - 1)
  rw [hinv] at hy
  have hF := pow_succ_mul_eq (opE_mul_opF_sub hw hd hd' hℓ) hK hy (ℓ - 1)
  rw [Nat.sub_add_cancel hℓ, hd, hd', zero_smul, zero_smul, add_zero] at hF
  replace hF := hF.trans (sub_zero (opF k ℓ * opE ℓ w d ^ ℓ))
  have hK' := pow_mul_of_mul_eq_smul (e := opE ℓ w d) (x := opK ℓ w) hK ℓ
  rw [hw, one_smul] at hK'
  refine hom_ext fun a b c ↦ ?_
  have hcomm : Commute (opE ℓ w d ^ ℓ) (opF k ℓ ^ a * opK ℓ w ^ b * opE ℓ w d ^ c) :=
    ((Commute.pow_right hF a).mul_right (Commute.pow_right hK' b)).mul_right
      ((Commute.refl _).pow_pow ℓ c)
  rw [← monomial_vec hw hd hd', ← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply,
    opE_pow_vec hw hd hd', vec_of_not _ (by omega), map_zero, LinearMap.zero_apply]

end E

variable (ℓ) in
/-- The monomials `F ^ a K ^ b E ^ c` with exponents below `ℓ` are linearly independent in
`u_ζ(sl₂)`. -/
theorem linearIndependent_monomials (h : (ζ : k) ^ (2 * ℓ) = 1) :
    LinearIndependent k fun i : Fin ℓ × Fin ℓ × Fin ℓ ↦
      F ζ ℓ ^ (i.1 : ℕ) * K ζ ℓ ^ (i.2.1 : ℕ) * E ζ ℓ ^ (i.2.2 : ℕ) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact linearIndependent_empty_type
  let w : k := ((ζ : k) ^ 2)⁻¹
  let d : k := ((ζ : k) - (ζ : k)⁻¹)⁻¹
  have hw : w ^ ℓ = 1 := by rw [inv_pow, ← pow_mul, h, inv_one]
  have hd : d * ∑ m ∈ range ℓ, w ^ m = 0 := inv_mul_geom_sum ζ ℓ hw inv_eq_one.1
  have hd' : d * ∑ m ∈ range ℓ, w⁻¹ ^ m = 0 :=
    inv_mul_geom_sum ζ ℓ (by rw [inv_pow, hw, inv_one]) fun e ↦ inv_eq_one.1 (inv_eq_one.1 e)
  have hζ : (ζ : k) ^ 2 ≠ 0 := pow_ne_zero _ ζ.ne_zero
  let ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k (Fin ℓ × Fin ℓ × Fin ℓ →₀ k) :=
    SmallSlTwo.lift (opE ℓ w d) (opF k ℓ) (opK ℓ w) (opK_pow hw) (opE_pow hw hd hd' hℓ) opF_pow
      (by rw [opE_mul_opK hw hd hd', smul_smul, mul_inv_cancel₀ hζ, one_smul]) (opK_mul_opF w)
      (opE_mul_opF_sub hw hd hd' hℓ)
  refine LinearIndependent.of_comp
    ((LinearMap.applyₗ (vec (k := k) ℓ 0 0 0)).comp ρ.toLinearMap) ?_
  convert Finsupp.basisSingleOne.linearIndependent (R := k) (ι := Fin ℓ × Fin ℓ × Fin ℓ) using 1
  funext i
  change ρ (F ζ ℓ ^ (i.1 : ℕ) * K ζ ℓ ^ (i.2.1 : ℕ) * E ζ ℓ ^ (i.2.2 : ℕ)) (vec ℓ 0 0 0) = _
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, lift_E, lift_F, lift_K, monomial_vec hw hd hd',
    ← single_eq_vec, Finsupp.coe_basisSingleOne]

variable (ℓ) in
/-- The monomials `F ^ a K ^ b E ^ c` with exponents below `ℓ` span `u_ζ(sl₂)`. -/
theorem span_monomials :
    Submodule.span k (Set.range fun i : Fin ℓ × Fin ℓ × Fin ℓ ↦
      F ζ ℓ ^ (i.1 : ℕ) * K ζ ℓ ^ (i.2.1 : ℕ) * E ζ ℓ ^ (i.2.2 : ℕ)) = ⊤ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · refine eq_top_iff.2 fun x _ ↦ ?_
    rw [← one_mul x, ← pow_zero (E ζ 0), E_pow, zero_mul]
    exact Submodule.zero_mem _
  set S := Submodule.span k (Set.range fun i : Fin ℓ × Fin ℓ × Fin ℓ ↦
      F ζ ℓ ^ (i.1 : ℕ) * K ζ ℓ ^ (i.2.1 : ℕ) * E ζ ℓ ^ (i.2.2 : ℕ))
  have hmem : ∀ a b c : ℕ, F ζ ℓ ^ a * K ζ ℓ ^ b * E ζ ℓ ^ c ∈ S := fun a b c ↦ by
    by_cases h : a < ℓ ∧ c < ℓ
    · rw [pow_eq_pow_mod b (K_pow ζ ℓ)]
      exact Submodule.subset_span ⟨(⟨a, h.1⟩, ⟨b % ℓ, Nat.mod_lt _ hℓ⟩, ⟨c, h.2⟩), rfl⟩
    · rcases not_and_or.1 h with h | h
      · rw [pow_eq_zero_of_le (not_lt.1 h) (F_pow ζ ℓ), zero_mul, zero_mul]
        exact S.zero_mem
      · rw [pow_eq_zero_of_le (not_lt.1 h) (E_pow ζ ℓ), mul_zero]
        exact S.zero_mem
  -- a left multiplication that keeps the monomials in the span keeps the span
  have hmul : ∀ g : SmallSlTwo ζ ℓ, (∀ a b c : ℕ, g * (F ζ ℓ ^ a * K ζ ℓ ^ b * E ζ ℓ ^ c) ∈ S) →
      ∀ x ∈ S, g * x ∈ S := fun g hg x hx ↦ by
    have e : S ≤ S.comap (LinearMap.mulLeft k g) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hg _ _ _)
    exact e hx
  have hF : ∀ x ∈ S, F ζ ℓ * x ∈ S := hmul _ fun a b c ↦ by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ']
    exact hmem _ _ _
  have hK : ∀ x ∈ S, K ζ ℓ * x ∈ S := hmul _ fun a b c ↦ by
    rw [← mul_assoc, ← mul_assoc, QOscillator.mul_pow_of_mul_eq_smul (K_mul_F ζ ℓ), smul_mul_assoc,
      smul_mul_assoc, mul_assoc (F ζ ℓ ^ a), ← pow_succ']
    exact S.smul_mem _ (hmem _ _ _)
  have hK' : ∀ n, ∀ x ∈ S, K ζ ℓ ^ n * x ∈ S := fun n x hx ↦ by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', mul_assoc]; exact hK _ ih
  have hE : ∀ x ∈ S, E ζ ℓ * x ∈ S := hmul _ fun a b c ↦ by
    induction a with
    | zero =>
      have h : E ζ ℓ * K ζ ℓ = ((ζ : k) ^ 2)⁻¹ • (K ζ ℓ * E ζ ℓ) := by
        rw [K_mul_E, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ζ.ne_zero), one_smul]
      rw [pow_zero, one_mul, ← mul_assoc, QOscillator.mul_pow_of_mul_eq_smul h, smul_mul_assoc,
        mul_assoc, ← pow_succ', ← one_mul (K ζ ℓ ^ b), ← pow_zero (F ζ ℓ)]
      exact S.smul_mem _ (hmem _ _ _)
    | succ a ih =>
      have h : E ζ ℓ * F ζ ℓ = F ζ ℓ * E ζ ℓ +
          ((ζ : k) - (ζ : k)⁻¹)⁻¹ • (K ζ ℓ - K ζ ℓ ^ (ℓ - 1)) := by
        rw [← E_mul_F_sub, add_sub_cancel]
      rw [pow_succ', mul_assoc, mul_assoc, ← mul_assoc (E ζ ℓ), h, add_mul, mul_assoc,
        smul_mul_assoc, sub_mul, ← mul_assoc (F ζ ℓ ^ a)]
      exact S.add_mem (hF _ ih) (S.smul_mem _ (S.sub_mem (hK _ (hmem _ _ _)) (hK' _ _ (hmem _ _ _))))
  have hall : ∀ y : FreeAlgebra k (Fin 3), ∀ x ∈ S, mk ζ ℓ y * x ∈ S := fun y ↦ by
    induction y using FreeAlgebra.induction with
    | grade0 r =>
      intro x hx
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact S.smul_mem r hx
    | grade1 i =>
      fin_cases i
      exacts [hE, hF, hK]
    | mul y z hy hz =>
      intro x hx
      rw [map_mul, mul_assoc]
      exact hy _ (hz _ hx)
    | add y z hy hz =>
      intro x hx
      rw [map_add, add_mul]
      exact S.add_mem (hy _ hx) (hz _ hx)
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨y, rfl⟩ : ∃ y, mk ζ ℓ y = x := RingQuot.mkAlgHom_surjective k (rel ζ ℓ) x
  simpa using hall y _ (hmem 0 0 0)

end Published2.SmallSlTwoPBW
