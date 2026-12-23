/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LineProduct

/-!
# The index of the Bott element of a complex line

The Bott idempotent of the projective line is the projection `ξ ξ*` to the line through `ξ`.  Its
quantisation in degree `N` is a combination of an explicit idempotent `u v`, with image the
polynomials of degree `N - 1`, and its complement, the latter with coefficient `1 / (N + 2)`.
Hence the index of the Bott element is minus the character `χ^(N+1)`, a unit, and multiplication
by the Bott element is injective on the classes of constant idempotents.

## Main results

* `KTheory.Bergman.bottMatrix`: the Bott idempotent.
* `KTheory.lineIndex_bottMatrix_sub`: its index.
* `KTheory.lineIndex_bott_mul`: the index of the products with constant idempotents.
* `KTheory.k0Product_character_leftInverse`, `KTheory.k0Product_character_injective`:
  multiplication by a character has an inverse.
-/

open Filter Matrix Topology
open scoped Matrix.Norms.Operator ComplexConjugate

namespace KTheory

variable {G : Type*} [Group G] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The diagonal representation by the powers of a character with the exponents `w`. -/
noncomputable def powersRep (χ : G →* Circle) (w : κ → ℕ) : G →* Matrix κ κ ℂ where
  toFun g := diagonal fun i => (χ g : ℂ) ^ w i
  map_one' := by simp
  map_mul' g h := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => by simp [mul_pow])

/-- The values of a representation by powers. -/
@[simp]
theorem powersRep_apply (χ : G →* Circle) (w : κ → ℕ) (g : G) :
    powersRep χ w g = diagonal fun i => (χ g : ℂ) ^ w i := rfl

/-- A representation by powers of a continuous character is continuous. -/
theorem continuous_powersRep [TopologicalSpace G] {χ : G →* Circle} (hχ : Continuous χ)
    (w : κ → ℕ) : Continuous (powersRep χ w) :=
  Continuous.matrix_diagonal (continuous_pi fun i =>
    (continuous_subtype_val.comp hχ).pow (w i))

/-- The class of the representation by powers of a character. -/
noncomputable def powersClass [TopologicalSpace G] {χ : G →* Circle} (hχ : Continuous χ)
    (w : κ → ℕ) : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) :=
  idemClass _ (powersRep χ w) (continuous_powersRep hχ w) 1 IsIdempotentElem.one intertwines_one

namespace Bergman

/-- The functions on the sphere that are invariant under the phases. -/
noncomputable def phaseInvariant : Subalgebra ℂ C(Sphere, ℂ) where
  carrier := {f | ∀ (ξ ξ' : Sphere) (c : ℂ), ξ'.1 = c • ξ.1 → f ξ' = f ξ}
  mul_mem' {a b} ha hb ξ ξ' c h := by simp [ha ξ ξ' c h, hb ξ ξ' c h]
  add_mem' {a b} ha hb ξ ξ' c h := by simp [ha ξ ξ' c h, hb ξ ξ' c h]
  algebraMap_mem' r ξ ξ' c h := rfl

/-- The rotations through a character, on the functions invariant under the phases. -/
noncomputable def rotateAction (χ : G →* Circle) :
    G →* (phaseInvariant →ₐ[ℂ] phaseInvariant) where
  toFun g :=
    { toFun := fun a => ⟨a.1.comp (rotate (χ g)⁻¹), fun ξ ξ' c h => a.2 _ _ c (funext fun i => by
        have h' := congrFun h i
        fin_cases i <;> simp_all [rotate]; ring)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  map_one' := AlgHom.ext fun a => Subtype.ext (ContinuousMap.ext fun ξ => congrArg a.1
    (Subtype.ext (funext fun i => by fin_cases i <;> simp [rotate])))
  map_mul' g h := AlgHom.ext fun a => Subtype.ext (ContinuousMap.ext fun ξ => congrArg a.1
    (Subtype.ext (funext fun i => by
      fin_cases i <;> simp [rotate]
      ring)))

/-- The functions invariant under the phases with the rotations form line data over `ℂ`. -/
theorem lineData_phaseInvariant (χ : G →* Circle) :
    LineData (rotateAction χ) (1 : G →* (ℂ →ₐ[ℂ] ℂ)) χ phaseInvariant.val where
  continuous_action _ := continuous_id
  phase a := a.2
  equivariant _ _ _ := rfl

/-- The Bott idempotent, the projection to the line through a point of the sphere. -/
noncomputable def bottMatrix : Matrix (Fin 2) (Fin 2) phaseInvariant :=
  Matrix.of fun i j => ⟨⟨fun ξ => ξ.1 i * conj (ξ.1 j),
    ((continuous_apply i).comp continuous_subtype_val).mul
      (Complex.continuous_conj.comp ((continuous_apply j).comp continuous_subtype_val))⟩, by
    intro ξ ξ' c h
    have hc : c * conj c = 1 := by
      have h1 := ξ.2
      have h2 := ξ'.2
      rw [h] at h2
      simp only [sq, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← mul_add] at h1 h2
      rw [h1, mul_one] at h2
      rw [Complex.mul_conj', ← Complex.ofReal_pow, h2, Complex.ofReal_one]
    simp only [ContinuousMap.coe_mk, h, Pi.smul_apply, smul_eq_mul, map_mul]
    linear_combination (ξ.1 i * conj (ξ.1 j)) * hc⟩

/-- The values of the Bott idempotent. -/
@[simp]
theorem bottMatrix_apply (i j : Fin 2) (ξ : Sphere) :
    (bottMatrix i j).1 ξ = ξ.1 i * conj (ξ.1 j) := rfl

/-- The Bott idempotent is idempotent. -/
theorem isIdempotentElem_bottMatrix : IsIdempotentElem bottMatrix := by
  refine Matrix.ext fun i j => Subtype.ext (ContinuousMap.ext fun ξ => ?_)
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : ((sq ξ.1 : ℝ) : ℂ) = 1 := by rw [ξ.2, Complex.ofReal_one]
  simp only [sq] at h1
  push_cast [← Complex.mul_conj'] at h1
  simp only [AddMemClass.coe_add, MulMemClass.coe_mul, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, bottMatrix_apply]
  linear_combination (ξ.1 i * conj (ξ.1 j)) * h1

/-- The Bott idempotent is invariant for the weights `0` and `1`. -/
theorem intertwines_bottMatrix (χ : G →* Circle) :
    Intertwines (rotateAction χ) (powersRep χ fun i : Fin 2 => (i : ℕ))
      (powersRep χ fun i : Fin 2 => (i : ℕ)) bottMatrix := fun g => by
  refine Matrix.ext fun i j => Subtype.ext (ContinuousMap.ext fun ξ => ?_)
  have hz : ((χ g : ℂ)) ≠ 0 := Circle.coe_ne_zero _
  have hinv : conj (((χ g)⁻¹ : Circle) : ℂ) = (χ g : ℂ) := by
    rw [Circle.coe_inv_eq_conj, Complex.conj_conj]
  have hc : ∀ m : Fin 2,
      (rotate (χ g)⁻¹ ξ).1 m = (((χ g)⁻¹ : Circle) : ℂ) ^ (m : ℕ) * ξ.1 m := fun m => by
    fin_cases m <;> simp [rotate]
  have hone : (χ g : ℂ) * (((χ g)⁻¹ : Circle) : ℂ) = 1 := by
    rw [Circle.coe_inv, mul_inv_cancel₀ hz]
  have hpow : ∀ n : ℕ, (χ g : ℂ) ^ n * (((χ g)⁻¹ : Circle) : ℂ) ^ n = 1 := fun n => by
    rw [← mul_pow, hone, one_pow]
  simp only [powersRep_apply, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul,
    Matrix.mul_diagonal, Matrix.map_apply, MulMemClass.coe_mul, ContinuousMap.mul_apply,
    bottMatrix_apply]
  change (χ g : ℂ) ^ (i : ℕ) * ((rotate (χ g)⁻¹ ξ).1 i * conj ((rotate (χ g)⁻¹ ξ).1 j)) =
    ξ.1 i * conj (ξ.1 j) * (χ g : ℂ) ^ (j : ℕ)
  rw [hc, hc, map_mul, map_pow, hinv]
  linear_combination (ξ.1 i * conj (ξ.1 j) * (χ g : ℂ) ^ (j : ℕ)) * hpow (i : ℕ)

/-- The image part of the factorisation: the multiplication by the two coordinates. -/
noncomputable def bottInclusion (N : ℕ) : Matrix (Fin (N + 1) × Fin 2) (Fin N) ℂ :=
  Matrix.of fun p h => if (p.1 : ℕ) = h + (1 - p.2) then 1 else 0

/-- The retraction of the factorisation: the derivatives, divided by `N + 1`. -/
noncomputable def bottRetraction (N : ℕ) : Matrix (Fin N) (Fin (N + 1) × Fin 2) ℂ :=
  Matrix.of fun h q => if (q.1 : ℕ) = h + (1 - q.2) then
    ((if q.2 = 0 then (q.1 : ℕ) else N - q.1 : ℕ) : ℂ) / (N + 1) else 0

/-- The retraction is a left inverse of the inclusion. -/
theorem bottRetraction_mul_bottInclusion (N : ℕ) : bottRetraction N * bottInclusion N = 1 := by
  ext h h'
  have hh := h.2
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two,
    Finset.sum_eq_single (⟨h + 1, by omega⟩ : Fin (N + 1)) ?_ (by simp),
    Finset.sum_eq_single (⟨h, by omega⟩ : Fin (N + 1)) ?_ (by simp)]
  · simp only [bottRetraction, bottInclusion, Matrix.of_apply, Matrix.one_apply,
      Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, add_zero, if_true, Fin.ext_iff,
      one_ne_zero, if_false]
    rcases eq_or_ne (h : ℕ) h' with e | e
    · rw [if_pos (by omega), if_pos e, mul_one, mul_one, ← add_div,
        Nat.cast_sub hh.le]
      have : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
      field_simp
      push_cast
      ring
    · rw [if_neg (by omega), if_neg e, mul_zero, mul_zero, add_zero]
  · intro k _ hk
    simp only [bottRetraction, Matrix.of_apply, Fin.val_one, Nat.sub_self, add_zero]
    rw [if_neg (fun e => hk (Fin.ext e)), zero_mul]
  · intro k _ hk
    simp only [bottRetraction, Matrix.of_apply, Fin.val_zero, Nat.sub_zero]
    rw [if_neg (fun e => hk (Fin.ext e)), zero_mul]

/-- The idempotent of the factorisation is idempotent. -/
theorem isIdempotentElem_bottInclusion_mul (N : ℕ) :
    IsIdempotentElem (bottInclusion N * bottRetraction N) := by
  rw [IsIdempotentElem, Matrix.mul_assoc, ← Matrix.mul_assoc (bottRetraction N),
    bottRetraction_mul_bottInclusion, Matrix.one_mul]

/-- The integral that gives an entry of the quantised Bott idempotent. -/
theorem quantize_bottMatrix (N : ℕ) (i j : Fin 2) (k l : Fin (N + 1)) :
    quantize N (bottMatrix i j).1 k l = monomialCoeff N k *
      ∫ η, ((gauss η / sq η : ℝ) : ℂ) *
        (η 0 ^ ((l : ℕ) + (1 - i)) * η 1 ^ (N - l + i) *
          conj (η 0 ^ ((k : ℕ) + (1 - j)) * η 1 ^ (N - k + j))) := by
  rw [quantize, Matrix.of_apply, coeff_apply, smul_eq_mul]
  refine congrArg _ (MeasureTheory.integral_congr_ae ?_)
  filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton
    (μ := MeasureTheory.volume) (0 : Fin 2 → ℂ))] with η hη
  have hs : Real.sqrt (sq η) ≠ 0 := (Real.sqrt_pos.2 (sq_pos hη)).ne'
  have hs' : (Real.sqrt (sq η) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
  have hsq : (sq η : ℂ) = (Real.sqrt (sq η) : ℂ) * (Real.sqrt (sq η) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sq_nonneg η)]
  have hcoord : ∀ m : Fin 2, η 0 ^ (1 - (m : ℕ)) * η 1 ^ (m : ℕ) = η m := fun m => by
    fin_cases m <;> simp
  simp only [integrand, ContinuousMap.mul_apply, bottMatrix_apply, eval_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    coe_proj hη, monomial_smul, Pi.smul_apply, Complex.real_smul, pow_add, map_mul, map_pow,
    Complex.conj_ofReal]
  rw [show (η 0 ^ (l : ℕ) * η 0 ^ (1 - (i : ℕ))) * (η 1 ^ (N - l) * η 1 ^ (i : ℕ)) =
      monomial N l η * η i by rw [← hcoord i, monomial]; ring,
    show (conj (η 0) ^ (k : ℕ) * conj (η 0) ^ (1 - (j : ℕ))) *
        (conj (η 1) ^ (N - k) * conj (η 1) ^ (j : ℕ)) =
      conj (monomial N k η) * conj (η j) by
      rw [← hcoord j]; simp only [monomial, map_mul, map_pow]; ring]
  push_cast
  rw [hsq, inv_pow]
  field_simp

/-- The quantised Bott idempotent is the combination of the idempotent of the factorisation and
of its complement. -/
theorem quantize_bottMatrix_eq (N : ℕ) (k l : Fin (N + 1)) (i j : Fin 2) :
    quantize N (bottMatrix i j).1 k l =
      (((N : ℂ) + 1) * (bottInclusion N * bottRetraction N) (k, i) (l, j) +
        (1 : Matrix (Fin (N + 1) × Fin 2) (Fin (N + 1) × Fin 2) ℂ) (k, i) (l, j)) / ((N : ℂ) + 2) := by
  rw [quantize_bottMatrix]
  have hk := k.2
  have hl := l.2
  have hi := i.2
  have hj := j.2
  by_cases h : (l : ℕ) + (1 - i) = k + (1 - j)
  · -- the diagonal integral
    have h' : N - (l : ℕ) + i = N - k + j := by omega
    have hint : ∀ η : Fin 2 → ℂ, ((gauss η / sq η : ℝ) : ℂ) *
        (η 0 ^ ((l : ℕ) + (1 - i)) * η 1 ^ (N - l + i) *
          conj (η 0 ^ ((k : ℕ) + (1 - j)) * η 1 ^ (N - k + j))) =
        ((gauss η * ((‖η 0‖ ^ 2) ^ ((l : ℕ) + (1 - i)) * (‖η 1‖ ^ 2) ^ (N - l + i) / sq η) :
          ℝ) : ℂ) := fun η => by
      rw [← h, ← h', Complex.mul_conj']
      simp only [norm_mul, norm_pow]
      push_cast
      ring
    simp only [hint]
    rw [integral_complex_ofReal, integral_monomial_div_sq _ _ (by omega), monomialCoeff]
    have hN : (((l : ℕ) + (1 - i) : ℕ) : ℝ) + ((N - l + i : ℕ) : ℝ) + 1 = (N : ℝ) + 2 := by
      rw [← Nat.cast_add, show (l : ℕ) + (1 - i) + (N - l + i) = N + 1 by omega]
      push_cast
      ring
    rw [hN]
    have hsum : (bottInclusion N * bottRetraction N) (k, i) (l, j) =
        if (1 - (i : ℕ) ≤ k ∧ (k : ℕ) - (1 - i) < N) then
          ((if j = 0 then (l : ℕ) else N - l : ℕ) : ℂ) / (N + 1) else 0 := by
      rw [Matrix.mul_apply]
      split_ifs with hc hj0
      · rw [Finset.sum_eq_single (⟨(k : ℕ) - (1 - i), hc.2⟩ : Fin N) ?_ (by simp)]
        · simp only [bottInclusion, bottRetraction, Matrix.of_apply]
          rw [if_pos (by omega), if_pos (by omega), if_pos hj0, one_mul]
        · intro x _ hx
          simp only [bottInclusion, Matrix.of_apply]
          rw [if_neg fun e => hx (Fin.ext (by simp only; omega)), zero_mul]
      · rw [Finset.sum_eq_single (⟨(k : ℕ) - (1 - i), hc.2⟩ : Fin N) ?_ (by simp)]
        · simp only [bottInclusion, bottRetraction, Matrix.of_apply]
          rw [if_pos (by omega), if_pos (by omega), if_neg hj0, one_mul]
        · intro x _ hx
          simp only [bottInclusion, Matrix.of_apply]
          rw [if_neg fun e => hx (Fin.ext (by simp only; omega)), zero_mul]
      · refine Finset.sum_eq_zero fun x _ => ?_
        simp only [bottInclusion, Matrix.of_apply]
        rw [if_neg (by have := x.2; omega), zero_mul]
    rw [hsum]
    have e₁ : ((k : ℕ).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have e₂ : ((N - (k : ℕ)).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have e₃ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have e₄ : (N : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero N
    have e₅ : (N : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Nat.sub_zero, Nat.sub_self,
        add_zero, if_true, one_ne_zero, if_false, zero_le, true_and] at h h' hsum ⊢
    · obtain rfl : l = k := Fin.ext (by omega)
      rw [Matrix.one_apply_eq, Nat.factorial_succ]
      split_ifs with hc
      · push_cast; field_simp
      · have : (l : ℕ) = 0 := by omega
        simp only [this, Nat.sub_zero] at e₂ ⊢
        push_cast; field_simp; ring
    · rw [show (l : ℕ) + 1 = k by omega, Matrix.one_apply_ne (by simp)]
      rw [if_pos ⟨by omega, by omega⟩, show N - (l : ℕ) = N - k + 1 by omega,
        Nat.factorial_succ]
      push_cast
      field_simp
      ring
    · rw [show (l : ℕ) = k + 1 by omega, Matrix.one_apply_ne (by simp), if_pos (by omega),
        Nat.factorial_succ, show N - ((k : ℕ) + 1) + 1 = N - k by omega]
      push_cast
      field_simp
      ring
    · obtain rfl : l = k := Fin.ext (by omega)
      rw [Matrix.one_apply_eq, Nat.factorial_succ]
      split_ifs with hc
      · push_cast; field_simp
      · have : N - (l : ℕ) = 0 := by omega
        simp only [this] at e₂ ⊢
        push_cast; field_simp; ring
  · rw [integral_monomial_eq_zero (fun η => gauss η / sq η) ?_ _ _ _ _ (Or.inl h), mul_zero,
      Matrix.one_apply_ne ?_, add_zero, Matrix.mul_apply, Finset.sum_eq_zero, mul_zero, zero_div]
    · intro x _
      simp only [bottInclusion, bottRetraction, Matrix.of_apply]
      by_cases hk' : (k : ℕ) = x + (1 - i)
      · rw [if_neg (show ¬((l : ℕ) = x + (1 - j)) by omega), mul_zero]
      · rw [if_neg hk', zero_mul]
    · simp only [ne_eq, Prod.mk.injEq, Fin.ext_iff]
      omega
    · intro z η hz
      simp [gauss, sq, hz]

end Bergman

open Bergman

/-- The idempotent near a number less than one tenth is zero. -/
theorem spectralIdempotent_eq_zero_of_small {t : ℝ} (h0 : 0 ≤ t) (h : t ≤ 1 / 10) :
    IsAlmostIdempotent (t : ℂ) ∧ spectralIdempotent (t : ℂ) = 0 := by
  have hn : ‖(t : ℂ) * t - t‖ ≤ 1 / 10 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  have hr : 4 * ‖(t : ℂ) * t - t‖ < 1 := by linarith
  have hq : IsAlmostIdempotent (t : ℂ) := isAlmostIdempotent_of_norm_pow_lt one_ne_zero (by simpa)
  refine ⟨hq, (IsIdempotentElem.iff_eq_zero_or_one.1 hq.isIdempotentElem).resolve_right fun he => ?_⟩
  have h1 := norm_spectralIdempotent_sub_le hr
  rw [he] at h1
  have h2 : ‖(1 : ℂ) - t‖ = 1 - t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have h3 : ‖(t : ℂ) - (1 / 2 : ℂ) • 1‖ ≤ 1 / 2 := by
    rw [smul_eq_mul, mul_one, show (t : ℂ) - 1 / 2 = ((t - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have h4 : 4 * ‖(t : ℂ) * t - t‖ / (1 - 4 * ‖(t : ℂ) * t - t‖) ≤ 2 / 3 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h5 := mul_le_mul h3 h4 (div_nonneg (by positivity) (by linarith)) (by norm_num)
  linarith

/-- The two complementary parts of an idempotent matrix as a map of algebras. -/
noncomputable def pairHom {P : Matrix κ κ ℂ} (hP : IsIdempotentElem P) :
    ℂ × ℂ →ₐ[ℂ] Matrix κ κ ℂ where
  toFun a := a.1 • P + a.2 • (1 - P)
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm,
      hP.eq, hP.one_sub.eq, mul_sub, sub_mul, mul_one, one_mul, sub_self, smul_zero, add_zero,
      zero_add]
  map_zero' := by simp
  map_add' a b := by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, ← smul_add]

/-- The map of the two parts is continuous. -/
theorem continuous_pairHom {P : Matrix κ κ ℂ} (hP : IsIdempotentElem P) :
    Continuous (pairHom hP) :=
  LinearMap.continuous_of_finiteDimensional (pairHom hP).toLinearMap

variable [TopologicalSpace G]

/-- Representations by powers with the same exponents up to renaming have one class. -/
theorem powersClass_comp {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {χ : G →* Circle}
    (hχ : Continuous χ) (w : κ → ℕ) (a : κ' ≃ κ) :
    powersClass hχ (fun i => w (a i)) = powersClass hχ w := by
  refine (idemClass_congr _ _ IsIdempotentElem.one IsIdempotentElem.one intertwines_one
    intertwines_one ?_).symm
  have hrep : ∀ g, powersRep χ (fun i => w (a i)) g = (powersRep χ w g).submatrix a a :=
    fun g => by simp [submatrix_diagonal_equiv, Function.comp_def]
  rw [funext hrep, ← Matrix.submatrix_one_equiv (α := ℂ) a]
  exact idemEquiv_submatrix a IsIdempotentElem.one intertwines_one

/-- The class of a sum of representations by powers. -/
theorem powersClass_sumElim {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {χ : G →* Circle}
    (hχ : Continuous χ) (w : κ → ℕ) (w' : κ' → ℕ) :
    powersClass hχ (Sum.elim w w') = powersClass hχ w + powersClass hχ w' := by
  refine Eq.trans ?_ (idemClass_fromBlocks (continuous_powersRep hχ w) (continuous_powersRep hχ w')
    IsIdempotentElem.one IsIdempotentElem.one intertwines_one intertwines_one)
  refine idemClass_congr _ _ _ _ _ _ ?_
  have hrep : ∀ g, powersRep χ (Sum.elim w w') g = blockRep (powersRep χ w) (powersRep χ w') g :=
    fun g => by
      simp only [blockRep_apply, powersRep_apply, fromBlocks_diagonal]
      exact congrArg diagonal (funext fun i => by cases i <;> rfl)
  rw [funext hrep, fromBlocks_one]
  exact IdemEquiv.refl IsIdempotentElem.one intertwines_one

/-- The class of the quantised Bott idempotent in large degree. -/
theorem eventually_quantizedClass_bottMatrix {χ : G →* Circle} (hχ : Continuous χ) :
    ∀ᶠ M in atTop, quantizedClass (lineData_phaseInvariant χ) hχ (2 * M)
        (continuous_powersRep hχ fun i : Fin 2 => (i : ℕ)) (intertwines_bottMatrix χ) =
      powersClass hχ fun h : Fin (2 * M) => (h : ℕ) + 1 := by
  filter_upwards [eventually_ge_atTop 4] with M hM
  set N := 2 * M
  set P := bottInclusion N * bottRetraction N
  have hP : IsIdempotentElem P := isIdempotentElem_bottInclusion_mul N
  set t : ℝ := 1 / ((N : ℝ) + 2)
  have ht : t ≤ 1 / 10 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (8 : ℝ) ≤ N := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num]
      exact_mod_cast (by omega : 8 ≤ N)
    linarith
  obtain ⟨hta, hts⟩ := spectralIdempotent_eq_zero_of_small (t := t) (by positivity) ht
  have hone : IsAlmostIdempotent (1 : ℂ) := IsAlmostIdempotent.of_isIdempotentElem IsIdempotentElem.one
  have hpair := hone.prod hta
  have hq : quantMatrix phaseInvariant.val N bottMatrix = pairHom hP ((1 : ℂ), (t : ℂ)) := by
    ext ⟨k, i⟩ ⟨l, j⟩
    change quantize N (bottMatrix i j).1 k l = _
    rw [quantize_bottMatrix_eq]
    have : (N : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
    simp only [pairHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, one_smul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, t, P]
    push_cast
    field_simp
    ring
  have hqa : IsAlmostIdempotent (quantMatrix phaseInvariant.val N bottMatrix) := by
    rw [hq]; exact hpair.map _ (continuous_pairHom hP)
  have hsp : spectralIdempotent (quantMatrix phaseInvariant.val N bottMatrix) = P := by
    rw [hq, ← map_spectralIdempotent hpair _ (continuous_pairHom hP)]
    have hfst := map_spectralIdempotent hpair (AlgHom.fst ℂ ℂ ℂ) continuous_fst
    have hsnd := map_spectralIdempotent hpair (AlgHom.snd ℂ ℂ ℂ) continuous_snd
    rw [show spectralIdempotent ((1 : ℂ), (t : ℂ)) = ((1 : ℂ), (0 : ℂ)) from
      Prod.ext (hfst.trans (spectralIdempotent_of_isIdempotentElem IsIdempotentElem.one))
        (hsnd.trans hts)]
    simp [pairHom]
  unfold quantizedClass powersClass
  rw [dif_pos hqa]
  refine idemClass_congr _ _ _ _ _ _ ?_
  rw [hsp]
  have hid : ∀ g : G, ⇑((1 : G →* (ℂ →ₐ[ℂ] ℂ)) g) = id := fun _ => rfl
  refine ⟨bottRetraction N, bottInclusion N, rfl, bottRetraction_mul_bottInclusion N,
    fun g => ?_, fun g => ?_⟩
  · ext h ⟨l, j⟩
    have hj := j.2
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id, hid, powersRep_apply,
      tensorRep_apply, weightRep_apply, diagonal_kronecker_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, bottRetraction, Matrix.of_apply]
    by_cases h1 : (l : ℕ) = h + (1 - j)
    · rw [if_pos h1, ← pow_add, show (l : ℕ) + j = h + 1 by omega]; ring
    · rw [if_neg h1]; simp
  · ext ⟨k, i⟩ h
    have hi := i.2
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id, hid, powersRep_apply,
      tensorRep_apply, weightRep_apply, diagonal_kronecker_diagonal, Matrix.diagonal_mul,
      Matrix.mul_diagonal, bottInclusion, Matrix.of_apply]
    split_ifs with h1
    · rw [← pow_add, show (k : ℕ) + i = h + 1 by omega]; ring
    · simp

/-- The class of the quantised trivial line with the weight one. -/
theorem quantizedClass_weightOne {χ : G →* Circle} (hχ : Continuous χ) (N : ℕ) :
    quantizedClass (lineData_phaseInvariant χ) hχ N
        (continuous_powersRep hχ fun _ : Fin 1 => 1)
        (intertwines_one (σ := rotateAction χ) (ρ := ⇑(powersRep χ fun _ : Fin 1 => 1))) =
      powersClass hχ (fun h : Fin N => (h : ℕ) + 1) + powersClass hχ fun _ : Fin 1 => N + 1 := by
  have hq : IsIdempotentElem
      (quantMatrix phaseInvariant.val N (1 : Matrix (Fin 1) (Fin 1) phaseInvariant)) := by
    rw [quantMatrix_one]; exact IsIdempotentElem.one
  unfold quantizedClass
  rw [dif_pos (IsAlmostIdempotent.of_isIdempotentElem hq), ← powersClass_sumElim]
  have h1 : powersClass hχ (Sum.elim (fun h : Fin N => (h : ℕ) + 1) fun _ : Fin 1 => N + 1) =
      powersClass hχ fun p : Fin (N + 1) × Fin 1 => (p.1 : ℕ) + 1 := by
    rw [← powersClass_comp hχ (fun p : Fin (N + 1) × Fin 1 => (p.1 : ℕ) + 1)
      (finSumFinEquiv.trans (Equiv.prodUnique (Fin (N + 1)) (Fin 1)).symm)]
    congr 1
    funext x
    rcases x with x | x <;> simp [finSumFinEquiv]
  rw [h1]
  refine idemClass_congr _ _ _ _ _ _ ?_
  have hrep : ∀ g, tensorRep (weightRep χ N) (powersRep χ fun _ : Fin 1 => 1) g =
      powersRep χ (fun p : Fin (N + 1) × Fin 1 => (p.1 : ℕ) + 1) g := fun g => by
    simp only [tensorRep_apply, weightRep_apply, powersRep_apply, diagonal_kronecker_diagonal]
    exact congrArg diagonal (funext fun p => (pow_add _ _ _).symm)
  rw [funext hrep, spectralIdempotent_of_isIdempotentElem hq, quantMatrix_one]
  exact IdemEquiv.refl IsIdempotentElem.one intertwines_one

/-- The Bott element has as index minus a power of the character. -/
theorem lineIndex_bottMatrix_sub {χ : G →* Circle} (hχ : Continuous χ) :
    lineIndex (lineData_phaseInvariant χ) hχ
        (idemClass (rotateAction χ) (powersRep χ fun i : Fin 2 => (i : ℕ))
          (continuous_powersRep hχ _) bottMatrix isIdempotentElem_bottMatrix
          (intertwines_bottMatrix χ) -
        idemClass (rotateAction χ) (powersRep χ fun _ : Fin 1 => 1) (continuous_powersRep hχ _) 1
          IsIdempotentElem.one intertwines_one) =
      ((fun M => -powersClass hχ fun _ : Fin 1 => 2 * M + 1 :
          ℕ → equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
        Filter.Germ atTop (equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)))) := by
  rw [map_sub, lineIndex_idemClass, lineIndex_idemClass, ← Filter.Germ.coe_sub]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [eventually_quantizedClass_bottMatrix hχ] with M hM
  rw [Pi.sub_apply, hM, quantizedClass_weightOne]
  abel

section Products

variable {R S : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] [Ring S] [Algebra ℂ S]
  {s : G →* (S →ₐ[ℂ] S)} {σ : G →* (R →ₐ[ℂ] R)} {χ : G →* Circle}
  {ψ : S →ₐ[ℂ] C(Bergman.Sphere, R)}

omit [TopologicalSpace G] [CompleteSpace R] in
/-- The scalars and the identity form a commuting pair. -/
theorem isCommutingPair_scalars (σ : G →* (R →ₐ[ℂ] R)) :
    IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) σ σ (Algebra.ofId ℂ R) (AlgHom.id ℂ R) where
  commute a b := Algebra.commutes a b
  equivariant_left g a := ((σ g).commutes a).symm
  equivariant_right _ _ := rfl

/-- The index of the product of the Bott element with a constant idempotent is minus the
product of a power of the character with the class of the idempotent. -/
theorem lineIndex_bott_mul (D : LineData s σ χ ψ) (hχ : Continuous χ) {π : G →* Matrix κ κ ℂ}
    (hπ : Continuous π) {d : Matrix κ κ R} (hd : IsIdempotentElem d)
    (hdq : Intertwines σ π π d) {F : Matrix (Fin 2 × κ) (Fin 2 × κ) S} (hF : IsIdempotentElem F)
    (hFq : Intertwines s (tensorRep (powersRep χ fun i : Fin 2 => (i : ℕ)) π)
      (tensorRep (powersRep χ fun i : Fin 2 => (i : ℕ)) π) F)
    (hψF : ∀ p q ξ, ψ (F p q) ξ =
      algebraMap ℂ R (ξ.1 p.1 * conj (ξ.1 q.1)) * d p.2 q.2)
    {E : Matrix (Fin 1 × κ) (Fin 1 × κ) S} (hE : IsIdempotentElem E)
    (hEq : Intertwines s (tensorRep (powersRep χ fun _ : Fin 1 => 1) π)
      (tensorRep (powersRep χ fun _ : Fin 1 => 1) π) E)
    (hψE : ∀ p q ξ, ψ (E p q) ξ = d p.2 q.2) :
    lineIndex D hχ (idemClass s (tensorRep (powersRep χ fun i : Fin 2 => (i : ℕ)) π)
          (continuous_tensorRep (continuous_powersRep hχ _) hπ) F hF hFq -
        idemClass s (tensorRep (powersRep χ fun _ : Fin 1 => 1) π)
          (continuous_tensorRep (continuous_powersRep hχ _) hπ) E hE hEq) =
      ((fun M => -k0Product (isCommutingPair_scalars σ) (powersClass hχ fun _ : Fin 1 => 2 * M + 1)
          (idemClass σ π hπ d hd hdq) : ℕ → equivariantK0 σ) :
        Filter.Germ atTop (equivariantK0 σ)) := by
  rw [map_sub, lineIndex_idemClass, lineIndex_idemClass, ← Filter.Germ.coe_sub]
  refine Filter.Germ.coe_eq.2 ?_
  filter_upwards [eventually_quantizedClass_bottMatrix hχ,
    eventually_quantizedClass_eq_k0Product D (lineData_phaseInvariant χ) hχ
      (isCommutingPair_scalars σ) (continuous_algebraMap ℂ R)
      (continuous_powersRep hχ fun i : Fin 2 => (i : ℕ)) isIdempotentElem_bottMatrix
      (intertwines_bottMatrix χ) hπ hd hdq hFq hψF,
    eventually_quantizedClass_eq_k0Product D (lineData_phaseInvariant χ) hχ
      (isCommutingPair_scalars σ) (continuous_algebraMap ℂ R)
      (continuous_powersRep hχ fun _ : Fin 1 => 1) IsIdempotentElem.one
      (intertwines_one (σ := rotateAction χ)) hπ hd hdq hEq (fun p q ξ => by
        rw [hψE, Subsingleton.elim p.1 q.1, Matrix.one_apply_eq]
        simp)] with M hM hMF hME
  rw [Pi.sub_apply, hMF, hME, hM, quantizedClass_weightOne, map_add, AddMonoidHom.add_apply]
  abel

omit [CompleteSpace R] in
/-- Multiplication by a power of the inverse character undoes that by a power of the character. -/
theorem k0Product_character_leftInverse (hχ : Continuous χ) (hχ' : Continuous (χ⁻¹ : G →* Circle))
    (n : ℕ) :
    Function.LeftInverse
      (k0Product (isCommutingPair_scalars σ) (powersClass hχ' fun _ : Fin 1 => n))
      (k0Product (isCommutingPair_scalars σ) (powersClass hχ fun _ : Fin 1 => n)) := fun x => by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (k0Product (isCommutingPair_scalars σ) (powersClass hχ' fun _ : Fin 1 => n)).comp
      (k0Product (isCommutingPair_scalars σ) (powersClass hχ fun _ : Fin 1 => n)))
    (ψ := AddMonoidHom.id (equivariantK0 σ)) fun P => ?_) x
  have hP : Intertwines σ P.rep P.rep P.matrix := P.equivariant
  rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
    show equivariantK0.of P = idemClass σ P.rep P.continuous_rep P.matrix P.isIdempotentElem hP from
      (idemClass_matrix P).symm, powersClass, powersClass, k0Product_idemClass, k0Product_idemClass]
  refine (idemClass_congr _ _ _ _ _ _ ?_).symm
  set a : Fin 1 × Fin 1 × Fin P.rank ≃ Fin P.rank :=
    (Equiv.uniqueProd (Fin 1 × Fin P.rank) (Fin 1)).trans (Equiv.uniqueProd (Fin P.rank) (Fin 1))
  have hrep : ∀ g, tensorRep (powersRep (χ⁻¹) fun _ : Fin 1 => n)
      (tensorRep (powersRep χ fun _ : Fin 1 => n) P.rep) g = (P.rep g).submatrix a a := by
    intro g
    ext ⟨i, i', x⟩ ⟨j, j', y⟩
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i' j'
    simp [a, Circle.coe_ne_zero]
  have hmat : tensorMatrix (Algebra.ofId ℂ R) (AlgHom.id ℂ R) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (tensorMatrix (Algebra.ofId ℂ R) (AlgHom.id ℂ R) (1 : Matrix (Fin 1) (Fin 1) ℂ) P.matrix) =
      P.matrix.submatrix a a := by
    ext ⟨i, i', x⟩ ⟨j, j', y⟩
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i' j'
    simp [a]
  rw [hmat, funext hrep]
  exact idemEquiv_submatrix a P.isIdempotentElem P.equivariant

omit [CompleteSpace R] in
/-- Multiplication by a power of a character is injective. -/
theorem k0Product_character_injective (hχ : Continuous χ) (n : ℕ) :
    Function.Injective
      (k0Product (isCommutingPair_scalars σ) (powersClass hχ fun _ : Fin 1 => n)) :=
  (k0Product_character_leftInverse hχ hχ.inv n).injective

end Products

end KTheory
