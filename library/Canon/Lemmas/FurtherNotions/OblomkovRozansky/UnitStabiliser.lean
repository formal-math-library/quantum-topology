/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.OblomkovRozansky.Shift
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FixedPointFibre
import Canon.OblomkovRozansky.KoszulMatrices

/-!
# Twists of the unit that are the unit

The diagonal matrices, the same in all copies, and `T_sc` fix the point `X = 0`, `g = 1`, `Y = 0` of
`𝒳_2`.  The differential of the unit vanishes there.  So the trace of such an element on the unit,
with signs, is an invariant of the homotopy class.  It is the product of the factors `1 - w⁻¹` for
the weights `w` of the generators.  Thus a twist of the unit by a character, perhaps with the other
parity, is the unit only if the parity is the same and the character is trivial on these elements.

## Main results

* `FurtherNotions.OblomkovRozansky.trace_sign_rep`: the trace on a Koszul matrix factorization.
* `FurtherNotions.OblomkovRozansky.even_and_eq_one_of_unit_iso`: the twists of the unit.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky FurtherTheory

namespace FurtherNotions.OblomkovRozansky

section Trace

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι] {a b : ι → S.Point → ℂ}
  {χ : ι → StrongGroup G n ℓ → ℂˣ} {X : MixedFactorization S F}

/-- The trace of an element of the tori with signs. -/
theorem trace_sign_rep (P : KoszulPresentation a b (weightAction χ) X) (s : StrongGroup G n ℓ) :
    LinearMap.trace ℂ X.carrier (X.sign ∘ₗ X.rep (strongIncl G n ℓ s)) =
      ∏ k, (1 - (χ k s : ℂ)⁻¹) := by
  obtain ⟨e, -, he, hs, -⟩ := P.exists_basis ∅
  have h (A : Finset ι) : (X.sign ∘ₗ X.rep (strongIncl G n ℓ s)) (e A) =
      (∏ k ∈ A, -(χ k s : ℂ)⁻¹) • e A := by
    rw [LinearMap.comp_apply, he, map_smul, hs, smul_smul, Finset.prod_neg]
    simp [strongProj_strongIncl, mul_comm]
  rw [LinearMap.trace_eq_matrix_trace ℂ e, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one, sub_eq_add_neg]
  rw [Finset.prod_one_add, Finset.powerset_univ]

omit [Fintype ι] [LinearOrder ι] in
/-- At a point where the differentials vanish, isomorphic classes have the same traces of the
elements that fix the point. -/
theorem trace_eq_of_iso {X Y : MixedFactorization S F}
    (i : (Quotient.functor (homotopic (S := S) (F := F))).obj X ≅
      (Quotient.functor homotopic).obj Y) {z : S.Point} (hX : X.diff ∅ z = 0)
    (hY : Y.diff ∅ z = 0) {s : StrongGroup G n ℓ} (hs : strongIncl G n ℓ s • z = z) :
    LinearMap.trace ℂ X.carrier (X.sign ∘ₗ X.rep (strongIncl G n ℓ s)) =
      LinearMap.trace ℂ Y.carrier (Y.sign ∘ₗ Y.rep (strongIncl G n ℓ s)) := by
  obtain ⟨φ, h₁, h₂⟩ := exists_equiv_of_iso i hX hY
  rw [← LinearMap.trace_conj' _ φ]
  congr 1
  refine LinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := φ.surjective v
  simp [LinearEquiv.conj_apply, h₁, h₂ s hs]

end Trace

variable {n : ℕ}

/-- The point `X = 0`, `g = 1`, `Y = 0` of `𝒳_2`. -/
def configurationOrigin (n : ℕ) : (configurationSpace n 2).Point :=
  ConfigPoint.mk 0 (fun _ => 1) (fun _ => 0) fun _ _ _ _ => rfl

/-- A diagonal matrix, the same in `G` and in both copies of the Borel subgroup, and the two
scalings. -/
def stabiliserElement (c : Fin n → ℂˣ) (t : ℂˣ × ℂˣ) : StrongGroup (GL (Fin n) ℂ) n 2 :=
  (borelDiag c, fun _ => c, t)

theorem stabiliserElement_smul (c : Fin n → ℂˣ) (t : ℂˣ × ℂˣ) :
    strongIncl (GL (Fin n) ℂ) n 2 (stabiliserElement c t) • configurationOrigin n =
      configurationOrigin n := by
  refine ConfigPoint.ext ((smul_X _ _).trans ?_) (funext fun k => (smul_g _ _ k).trans ?_)
    (funext fun k => (smul_Y _ _ k).trans ?_)
  · change _ • (_ * (0 : Matrix (Fin n) (Fin n) ℂ) * _) = 0
    simp
  · change (borelDiag c : GL (Fin n) ℂ) * 1 * (borelDiag c : GL (Fin n) ℂ)⁻¹ = 1
    simp
  · change _ • (_ * (0 : Matrix (Fin n) (Fin n) ℂ) * _) = 0
    simp

/-- The weight of a generator of the unit at such an element. -/
theorem unitWeight_stabiliserElement (k : Root n 2) (c : Fin n → ℂˣ) (t : ℂˣ × ℂˣ) :
    unitWeight k (stabiliserElement c t) =
      if k.copy = 0 then t.1 ^ 2 * t.2 * (c k.row / c k.col)
      else t.2⁻¹ * (c k.row / c k.col)⁻¹ := by
  unfold unitWeight stabiliserElement
  split_ifs <;> simp [div_eq_mul_inv, mul_assoc]

/-- The quotients of the entries of some diagonal matrices avoid finitely many values. -/
theorem exists_mul_div_ne_one (s : Finset ℂˣ) :
    ∃ d : Fin n → ℂˣ, ∀ i j, i < j → ∀ y ∈ s, y * (d i / d j) ≠ 1 := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, ∀ y ∈ insert 1 s, ‖(y : ℂ)‖ < N :=
    ⟨∑ y ∈ insert 1 s, ‖(y : ℂ)‖ + 1, fun y hy => (Finset.single_le_sum
      (f := fun y : ℂˣ => ‖(y : ℂ)‖) (fun _ _ => norm_nonneg _) hy).trans_lt (lt_add_one _)⟩
  have h1 : 1 < N := by simpa using hN 1 (Finset.mem_insert_self 1 s)
  have h0 : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (one_pos.trans h1).ne'
  refine ⟨fun i => Units.mk0 (N : ℂ) h0 ^ (i : ℕ), fun i j hij y hy e => ?_⟩
  rw [mul_div_assoc', div_eq_one] at e
  have e' := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) e
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_pos.trans h1)] at e'
  have h := mul_lt_mul_of_pos_right (hN y (Finset.mem_insert_of_mem hy))
    (pow_pos (one_pos.trans h1) (i : ℕ))
  rw [e', ← pow_succ'] at h
  exact absurd (pow_lt_pow_iff_right₀ h1 |>.1 h) (by have := Fin.lt_def.1 hij; omega)

/-- Some diagonal matrices `d` have the property that no generator of the unit is invariant under
`d`, or under the product of `d` with a given element. -/
theorem exists_unitWeight_ne_one (c : Fin n → ℂˣ) (t : ℂˣ × ℂˣ) : ∃ d : Fin n → ℂˣ, ∀ k : Root n 2,
    unitWeight k (stabiliserElement d 1) ≠ 1 ∧ unitWeight k (stabiliserElement (c * d) t) ≠ 1 := by
  classical
  let x (k : Root n 2) : ℂˣ := unitWeight k (stabiliserElement c t)
  obtain ⟨d, hd⟩ := exists_mul_div_ne_one (n := n)
    (insert 1 (Finset.univ.image x ∪ Finset.univ.image fun k => (x k)⁻¹))
  refine ⟨d, fun k => ?_⟩
  have h₁ := hd _ _ k.row_lt_col 1 (Finset.mem_insert_self _ _)
  have h₂ := hd _ _ k.row_lt_col (x k) (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  have h₃ := hd _ _ k.row_lt_col (x k)⁻¹ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
  simp only [x, unitWeight_stabiliserElement] at h₂ h₃ ⊢
  split_ifs at h₂ h₃ ⊢
  · refine ⟨by simpa using h₁, fun e => h₂ (Eq.trans ?_ e)⟩
    rw [Pi.mul_apply, Pi.mul_apply, mul_div_mul_comm, ← mul_assoc]
  · refine ⟨fun e => h₁ (Eq.trans ?_ (inv_eq_one.2 e)), fun e => h₃ (Eq.trans ?_ (inv_eq_one.2 e))⟩
    · simp
    · simp only [Pi.mul_apply, mul_div_mul_comm, mul_inv_rev, inv_inv, mul_right_comm]

/-- The differential of the unit vanishes at the origin. -/
theorem diff_unit_configurationOrigin :
    (unitMatrixFactorization n).diff ∅ (configurationOrigin n) = 0 := by
  obtain ⟨β, P, -⟩ := hasUnitMatrix_unitMatrixFactorization n
  obtain ⟨d, hd⟩ := exists_unitWeight_ne_one (n := n) 1 1
  have h := P.column_eq_zero (stabiliserElement_smul d 1)
  exact P.diff_eq_zero (fun k => (h k).1 (hd k).1) fun k => (h k).2 fun e =>
    (hd k).1 ((one_mul _).symm.trans e)

/-- Its trace on the unit, with signs, is not zero if no generator is invariant. -/
theorem trace_unit_ne_zero {c : Fin n → ℂˣ} {t : ℂˣ × ℂˣ}
    (h : ∀ k : Root n 2, unitWeight k (stabiliserElement c t) ≠ 1) :
    LinearMap.trace ℂ (unitMatrixFactorization n).carrier ((unitMatrixFactorization n).sign ∘ₗ
      (unitMatrixFactorization n).rep (strongIncl _ n 2 (stabiliserElement c t))) ≠ 0 := by
  obtain ⟨β, P, -⟩ := hasUnitMatrix_unitMatrixFactorization n
  rw [trace_sign_rep P]
  exact Finset.prod_ne_zero_iff.2 fun k _ => sub_ne_zero.2 fun e =>
    h k (Units.ext (inv_eq_one.1 e.symm))

/-- If a twist of the unit by a character, with the parity shifted `p` times, is isomorphic to the
unit, then `p` is even and the character is trivial on the diagonal matrices, the same in all
copies, and on `T_sc`. -/
theorem even_and_eq_one_of_unit_iso {ψ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    {hψ : (fun h => (ψ h : ℂ)) ∈
      equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2} {p : ℕ}
    (i : (homotopyClass n).obj ((shiftParity p).obj
        ((characterTwist ψ hψ).obj (unitMatrixFactorization n))) ≅
      (homotopyClass n).obj (unitMatrixFactorization n)) :
    Even p ∧ ∀ c t, ψ (strongIncl _ n 2 (stabiliserElement c t)) = 1 := by
  let U := unitMatrixFactorization n
  have key (c t) (h : ∀ k, unitWeight k (stabiliserElement c t) ≠ 1) :
      (-1 : ℂ) ^ p * ψ (strongIncl _ n 2 (stabiliserElement c t)) = 1 := by
    let g := strongIncl (GL (Fin n) ℂ) n 2 (stabiliserElement c t)
    have e : LinearMap.trace ℂ U.carrier (((-1 : ℂ) ^ p • U.sign) ∘ₗ ((ψ g : ℂ) • U.rep g)) =
        LinearMap.trace ℂ U.carrier (U.sign ∘ₗ U.rep g) :=
      trace_eq_of_iso (X := (shiftParity p).obj ((characterTwist ψ hψ).obj U)) i
        diff_unit_configurationOrigin diff_unit_configurationOrigin (stabiliserElement_smul c t)
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, map_smul, smul_eq_mul] at e
    exact mul_right_cancel₀ (trace_unit_ne_zero h) (e.trans (one_mul _).symm)
  have h (c : Fin n → ℂˣ) (t : ℂˣ × ℂˣ) : ψ (strongIncl _ n 2 (stabiliserElement c t)) = 1 := by
    obtain ⟨d, hd⟩ := exists_unitWeight_ne_one c t
    have h₁ := key d 1 fun k => (hd k).1
    have h₂ := key (c * d) t fun k => (hd k).2
    have e : stabiliserElement (c * d) t = stabiliserElement c t * stabiliserElement d 1 :=
      Prod.ext (congrArg Subtype.val (map_mul borelDiag c d)) (Prod.ext rfl (mul_one t).symm)
    rw [e, map_mul, map_mul, Units.val_mul, mul_left_comm, h₁, mul_one] at h₂
    exact Units.ext h₂
  refine ⟨?_, h⟩
  obtain ⟨d, hd⟩ := exists_unitWeight_ne_one (n := n) 1 1
  have h₁ := key d 1 fun k => (hd k).1
  rw [h, Units.val_one, mul_one] at h₁
  exact neg_one_pow_eq_one_iff_even (by norm_num) |>.1 h₁

end FurtherNotions.OblomkovRozansky
