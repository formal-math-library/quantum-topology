/-
The largest rate for necks of genus two which are joined in another way.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NeckForm
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetLaw
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.NetRate
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.RateSet

/-!
# The largest rate of joined necks

Necks of genus two are cut and their ends are joined in another way.  If a rate other than zero
contributes to all old necks together, then it contributes to all new ones.

## Main definitions

* `FurtherProofs.PropertyP.ratePart ρ`: a polynomial whose value is the part for the rate `ρ`.

## Main results

* `FurtherProofs.PropertyP.HasNetSigns.neckForm_ne_zero`
* `FurtherProofs.PropertyP.SurfaceNeck.HasRate.number_eq_zero`: numbers which are zero for at
  least four copies of the surface in every neck.
-/

open scoped Manifold ContDiff Quaternion
open Finset Function Polynomial TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Root

variable {A : Type*} [CommRing A] [Algebra ℂ A] {x : A} {c ρ : ℂ} {R : ℚ}

/-- Polynomials which agree at zero and at the fourth roots of `c`. -/
theorem aeval_eq_of_pow_five (hc : c ≠ 0) (hx : x ^ 5 = c • x) {P Q : ℂ[X]}
    (h : ∀ z, z ^ 5 = c * z → P.eval z = Q.eval z) : aeval x P = aeval x Q := by
  have h1 : (X * (X ^ 4 - C c)).Separable :=
    separable_X.mul (separable_X_pow_sub_C _ (by norm_num) hc) ⟨C c⁻¹ * X ^ 3, -C c⁻¹, by
      have h3 : C c⁻¹ * C c = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
      linear_combination h3⟩
  have h2 : X * (X ^ 4 - C c) ∣ P - Q := by
    by_cases h0 : P - Q = 0
    · rw [h0]
      exact dvd_zero _
    refine (IsAlgClosed.dvd_iff_roots_le_roots h1.ne_zero h0).2
      ((Multiset.le_iff_subset (nodup_roots h1)).2 fun z hz => ?_)
    rw [mem_roots h1.ne_zero, IsRoot.def] at hz
    rw [mem_roots h0, IsRoot.def, eval_sub, sub_eq_zero]
    refine h z ?_
    simp only [eval_mul, eval_X, eval_sub, eval_pow, eval_C] at hz
    linear_combination hz
  obtain ⟨q, hq⟩ := h2
  rw [← sub_eq_zero, ← map_sub, hq, map_mul, map_mul, map_sub, map_pow, aeval_X, aeval_C,
    mul_sub, mul_comm x (algebraMap ℂ A c), ← Algebra.smul_def, ← pow_succ', hx, sub_self, zero_mul]

/-- The part of the sum of powers for one rate. -/
def ratePart (ρ : ℂ) : ℂ[X] := ∑ r : ZMod 4, C (ρ⁻¹ ^ r.val) * X ^ (r.val + 1)

variable (hρ : ρ ∈ rateSet R) (hρ0 : ρ ≠ 0)
include hρ hρ0

theorem ne_zero_of_mem_rateSet : R ≠ 0 := by
  rintro rfl
  rcases mem_rateSet.1 hρ with h | h
  · exact hρ0 h
  · simp at h
    exact hρ0 h

theorem aeval_basis_eq_zero (hc : c ^ 2 = (R : ℂ) ^ 2) (hx : x ^ 5 = c • x) (h : c ≠ ρ ^ 4) :
    aeval x (Lagrange.basis (rateSet R) id ρ) = 0 := by
  have hR := ne_zero_of_mem_rateSet hρ hρ0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff, Rat.cast_eq_zero] at hc
    exact hR hc
  rw [← map_zero (aeval (R := ℂ) x)]
  refine aeval_eq_of_pow_five hc0 hx fun z hz => ?_
  rw [eval_zero]
  have h1 : z ∈ rateSet R := mem_rateSet.2 (or_iff_not_imp_left.2 fun hz0 => by
    have h2 : z ^ 4 = c := mul_right_cancel₀ hz0 (by rw [← hz]; ring)
    rw [← hc, ← h2]
    ring)
  refine Lagrange.eval_basis_of_ne (v := id) ?_ h1
  rintro rfl
  refine h (mul_right_cancel₀ hρ0 ?_)
  rw [← hz]
  ring

theorem aeval_ratePart (hx : x ^ 5 = ρ ^ 4 • x) :
    aeval x (ratePart ρ) = (4 * ρ) • aeval x (Lagrange.basis (rateSet R) id ρ) ∧
      aeval x (Lagrange.basis (rateSet R) id ρ) ^ 2 =
        aeval x (Lagrange.basis (rateSet R) id ρ) := by
  have h4 : ρ ^ 4 ≠ 0 := pow_ne_zero _ hρ0
  have h1 : ∀ z, z ^ 5 = ρ ^ 4 * z → z ≠ ρ → z ∈ rateSet R := fun z hz hzρ =>
    mem_rateSet.2 (or_iff_not_imp_left.2 fun hz0 => by
      have h2 : z ^ 4 = ρ ^ 4 := mul_right_cancel₀ hz0 (by rw [← hz]; ring)
      rw [← (mem_rateSet.1 hρ).resolve_left hρ0]
      linear_combination (z ^ 4 + ρ ^ 4) * h2)
  have h2 : eval ρ (Lagrange.basis (rateSet R) id ρ) = 1 :=
    Lagrange.eval_basis_self (v := id) (Function.injective_id.injOn) hρ
  have h3 : ∀ z, z ^ 5 = ρ ^ 4 * z → z ≠ ρ → eval z (Lagrange.basis (rateSet R) id ρ) = 0 :=
    fun z hz hzρ => Lagrange.eval_basis_of_ne (v := id) hzρ.symm (h1 z hz hzρ)
  rw [← map_smul, ← map_pow]
  refine ⟨aeval_eq_of_pow_five h4 hx fun z hz => ?_, aeval_eq_of_pow_five h4 hx fun z hz => ?_⟩
  · have h5 : eval z (ratePart ρ) = z * ∑ i ∈ Finset.range 4, (z / ρ) ^ i := by
      have h6 : eval z (ratePart ρ) = ∑ r : ZMod 4, z * (z / ρ) ^ r.val := by
        rw [ratePart, eval_finsetSum]
        refine sum_congr rfl fun r _ => ?_
        rw [eval_mul, eval_C, eval_pow, eval_X, div_eq_mul_inv, mul_pow]
        ring
      rw [h6, ← mul_sum]
      exact congrArg (z * ·) (Fin.sum_univ_eq_sum_range (fun i => (z / ρ) ^ i) 4)
    rw [h5, eval_smul, smul_eq_mul]
    by_cases hzρ : z = ρ
    · subst hzρ
      rw [h2, div_self hρ0]
      simp
      ring
    · rw [h3 z hz hzρ, mul_zero]
      have h7 := mul_geom_sum (z / ρ) 4
      have h8 : z / ρ - 1 ≠ 0 := sub_ne_zero.2 fun h => hzρ ((div_eq_one_iff_eq hρ0).1 h)
      refine mul_left_cancel₀ h8 ?_
      rw [mul_left_comm, h7, mul_zero, div_pow, mul_sub, mul_one, sub_eq_zero, mul_div_assoc',
        div_eq_iff h4, ← pow_succ', hz, mul_comm]
  · rw [eval_pow]
    by_cases hzρ : z = ρ
    · rw [hzρ, h2, one_pow]
    · rw [h3 z hz hzρ, zero_pow two_ne_zero]

/-- Products of these parts, as products of projections. -/
theorem prod_aeval_ratePart {T J : Type*} [Fintype T] [Fintype J] {f : T → J} (hf : Surjective f)
    {y : J → A} (hy : ∀ j, y j ^ 5 = ρ ^ 4 • y j) : ∏ k, aeval (y (f k)) (ratePart ρ) =
      (4 * ρ) ^ Fintype.card T • ∏ j, aeval (y j) (Lagrange.basis (rateSet R) id ρ) := by
  classical
  simp only [(aeval_ratePart hρ hρ0 (hy _)).1]
  rw [prod_smul, prod_const, card_univ, prod_comp
    (fun j => aeval (y j) (Lagrange.basis (rateSet R) id ρ)) f, image_univ_of_surjective hf]
  refine congrArg _ (prod_congr rfl fun j _ => IsIdempotentElem.pow_eq ?_ ?_)
  · exact (sq _).symm.trans (aeval_ratePart hρ hρ0 (hy j)).2
  · obtain ⟨k, hk⟩ := hf j
    exact card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ k, hk⟩)

omit hρ hρ0 in
/-- Four further factors. -/
theorem prod_pow_add_single {T J : Type*} [Fintype T] [DecidableEq T] {f : T → J} {y : J → A}
    {k : T} (hy : y (f k) ^ 5 = c • y (f k)) (m : T → ℕ) :
    ∏ l, y (f l) ^ ((m + Pi.single k 4 : T → ℕ) l + 1) = c • ∏ l, y (f l) ^ (m l + 1) := by
  rw [← mul_prod_erase univ _ (mem_univ k), ← mul_prod_erase univ _ (mem_univ k), ← smul_mul_assoc]
  congr 1
  · rw [Pi.add_apply, Pi.single_eq_same, add_assoc, pow_add, hy, mul_smul_comm, pow_succ]
  · refine prod_congr rfl fun l hl => ?_
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_erase hl), add_zero]

end Root

theorem prod_ratePart {T U : Type*} [Fintype T] [DecidableEq T] (f : T → U) (ρ : ℂ) :
    ∏ k, aeval (MvPolynomial.X (f k) : MvPolynomial U ℂ) (ratePart ρ) =
      ∑ r : T → ZMod 4, MvPolynomial.C (ρ⁻¹ ^ ∑ k, (r k).val) *
        ∏ k, MvPolynomial.X (f k) ^ ((r k).val + 1) := by
  simp only [ratePart, map_sum]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun r _ => ?_
  rw [← prod_pow_eq_pow_sum, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  simp [MvPolynomial.algebraMap_eq]

section Forms

/-- The relation for one variable, in the quotient ring. -/
theorem mk_X_pow_five {T : Type*} {χ : MvPolynomial T ℂ →ₗ[ℂ] ℂ} {c : ℂ} {j : T}
    (h : MvPolynomial.X j ^ 5 - MvPolynomial.C c * MvPolynomial.X j ∈ formIdeal χ) :
    (Ideal.Quotient.mkₐ ℂ (formIdeal χ) (MvPolynomial.X j)) ^ 5 =
      c • Ideal.Quotient.mkₐ ℂ (formIdeal χ) (MvPolynomial.X j) := by
  rw [← map_pow, ← map_smul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq,
    MvPolynomial.smul_eq_C_mul]
  exact h

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {A B C' : Type*} [Fintype A]
  [Fintype B] [Fintype C'] {S : NetSigns I A B C'} {π : I × Bool → J} {R : ℚ} {ρ p q t : ℂ}
  {φ : MvPolynomial J ℂ →ₗ[ℂ] ℂ} {ψ : MvPolynomial I ℂ →ₗ[ℂ] ℂ}

/-- **The largest rate contributes to the new necks**, if it contributes to all old ones. -/
theorem NetSigns.form_ne_zero (hπ : Surjective π) (hρ : ρ ∈ rateSet R) (hρ0 : ρ ≠ 0)
    (hq : q ≠ 0) (ht : t ≠ 0)
    (hφ : ∀ m : I × Bool → ℕ, φ (∏ k, MvPolynomial.X (π k) ^ (m k + 1)) =
      p * t ^ (∑ k, m k) * S.number (m + 1))
    (hψ : ∀ m : I → ℕ, ψ (∏ i, MvPolynomial.X i ^ (m i + 1)) =
      q * t ^ (∑ i, m i) * S.loopNumber (m + 1))
    (hφR : ∀ j, ∃ c : ℚ, |c| = R ∧
      MvPolynomial.X j ^ 5 - MvPolynomial.C (c : ℂ) * MvPolynomial.X j ∈ formIdeal φ)
    (hψR : ∀ i, ∃ c : ℚ, |c| = R ∧
      MvPolynomial.X i ^ 5 - MvPolynomial.C (c : ℂ) * MvPolynomial.X i ∈ formIdeal ψ)
    (h : φ (∏ j, aeval (MvPolynomial.X j) (Lagrange.basis (rateSet R) id ρ)) ≠ 0) :
    ψ (∏ i, aeval (MvPolynomial.X i) (Lagrange.basis (rateSet R) id ρ)) ≠ 0 := by
  classical
  have hR := ne_zero_of_mem_rateSet hρ hρ0
  have hsq : ∀ {c : ℚ}, |c| = R → (c : ℂ) ^ 2 = (R : ℂ) ^ 2 := fun {c} hc => by
    have h1 : c ^ 2 = R ^ 2 := by rw [← hc, sq_abs]
    exact_mod_cast congrArg (fun x : ℚ => (x : ℂ)) h1
  let μ := Ideal.Quotient.mkₐ ℂ (formIdeal φ)
  let ν := Ideal.Quotient.mkₐ ℂ (formIdeal ψ)
  have hμ : ∀ j, μ (MvPolynomial.X j) ^ 5 = ρ ^ 4 • μ (MvPolynomial.X j) := fun j => by
    obtain ⟨c, hc, hcj⟩ := hφR j
    have h1 := mk_X_pow_five hcj
    rw [← show (c : ℂ) = ρ ^ 4 from ?_]
    · exact h1
    by_contra h2
    have h3 := aeval_basis_eq_zero hρ hρ0 (hsq hc) h1 h2
    refine h ((eq_of_mk_eq (p' := 0) ?_).trans (map_zero φ))
    rw [map_zero]
    show μ _ = 0
    rw [map_prod]
    refine prod_eq_zero (mem_univ j) ?_
    rw [← h3, ← aeval_algHom_apply]
  have h1 : φ (∏ k, aeval (MvPolynomial.X (π k)) (ratePart ρ)) ≠ 0 := by
    have h2 : φ (∏ k, aeval (MvPolynomial.X (π k)) (ratePart ρ)) =
        φ ((4 * ρ) ^ Fintype.card (I × Bool) •
          ∏ j, aeval (MvPolynomial.X j) (Lagrange.basis (rateSet R) id ρ)) := by
      refine eq_of_mk_eq ?_
      show μ _ = μ _
      rw [map_smul, map_prod, map_prod]
      simp only [← aeval_algHom_apply]
      exact prod_aeval_ratePart hρ hρ0 hπ hμ
    rw [h2, map_smul]
    exact smul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) hρ0)) h
  have h2 : φ (∏ k, aeval (MvPolynomial.X (π k)) (ratePart ρ)) =
      p * ∑ r : I × Bool → ZMod 4, (t / ρ) ^ (∑ k, (r k).val) *
        S.number (1 + fun k => (r k).val) := by
    rw [prod_ratePart, map_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, hφ fun k => (r k).val, smul_eq_mul, div_eq_mul_inv,
      mul_pow, add_comm 1]
    ring
  -- the constants for the old necks
  have hw : ρ ^ 4 / t ^ 4 * (t / ρ) ^ 4 = 1 := by field_simp
  have hp : p ≠ 0 := left_ne_zero_of_mul (h2 ▸ h1)
  have hX : ∀ k m, (S.number (m + 1 + Pi.single k 4) : ℂ) = ρ ^ 4 / t ^ 4 * S.number (m + 1) :=
    fun k m => by
      have h3 : φ (∏ l, MvPolynomial.X (π l) ^ ((m + Pi.single k 4 : I × Bool → ℕ) l + 1)) =
          φ (ρ ^ 4 • ∏ l, MvPolynomial.X (π l) ^ (m l + 1)) := by
        refine eq_of_mk_eq ?_
        show μ _ = μ _
        simp only [map_smul, map_prod, map_pow]
        exact prod_pow_add_single (y := fun j => μ (MvPolynomial.X j)) (hμ _) m
      rw [map_smul, hφ, hφ, smul_eq_mul, add_right_comm] at h3
      simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true, pow_add] at h3
      have h4 : p * t ^ (∑ k, m k) ≠ 0 := mul_ne_zero hp (pow_ne_zero _ ht)
      refine mul_left_cancel₀ (mul_ne_zero h4 (pow_ne_zero 4 ht)) ?_
      linear_combination h3 - p * t ^ (∑ k, m k) * S.number (m + 1) *
        mul_div_cancel₀ (ρ ^ 4) (pow_ne_zero 4 ht)
  have h3 := NetSigns.sum_loopNumber_ne_zero_of_number hw hX
    (right_ne_zero_of_mul (h2 ▸ h1))
  -- the sums over the new necks
  have h4 : ψ (∏ i, aeval (MvPolynomial.X i) (ratePart ρ)) =
      q * ∑ r : I → ZMod 4, (t / ρ) ^ (∑ i, (r i).val) * S.loopNumber (1 + fun i => (r i).val) := by
    refine (congrArg ψ (prod_ratePart id ρ)).trans ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← MvPolynomial.smul_eq_C_mul, map_smul]
    refine (congrArg _ (hψ fun i => (r i).val)).trans ?_
    rw [smul_eq_mul, div_eq_mul_inv, mul_pow, add_comm 1]
    ring
  have h5 : ψ (∏ i, aeval (MvPolynomial.X i) (ratePart ρ)) ≠ 0 := h4 ▸ mul_ne_zero hq h3
  have hν : ∀ i, ν (MvPolynomial.X i) ^ 5 = ρ ^ 4 • ν (MvPolynomial.X i) := fun i => by
    obtain ⟨c, hc, hci⟩ := hψR i
    have h6 := mk_X_pow_five hci
    obtain ⟨r, -, hr⟩ := exists_ne_zero_of_sum_ne_zero h3
    have h7 : ψ (∏ l, MvPolynomial.X l ^ (((fun j => (r j).val) + Pi.single i 4 : I → ℕ) l + 1)) =
        ψ ((c : ℂ) • ∏ l, MvPolynomial.X l ^ ((r l).val + 1)) := by
      refine eq_of_mk_eq ?_
      show ν _ = ν _
      simp only [map_smul, map_prod, map_pow]
      exact prod_pow_add_single (f := id) (y := fun j => ν (MvPolynomial.X j)) h6 _
    rw [map_smul, hψ, hψ fun j => (r j).val, add_right_comm,
      NetSigns.loopNumber_eq_mul hw hX (right_ne_zero_of_mul (h2 ▸ h1))] at h7
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, if_true, pow_add,
      smul_eq_mul] at h7
    rw [← show (c : ℂ) = ρ ^ 4 from ?_]
    · exact h6
    rw [add_comm 1] at hr
    have h8 := mul_ne_zero (mul_ne_zero hq (pow_ne_zero (∑ i, (r i).val) ht))
      (right_ne_zero_of_mul hr)
    refine mul_right_cancel₀ h8 ?_
    rw [← h7]
    linear_combination q * t ^ (∑ i, (r i).val) * S.loopNumber ((fun i => (r i).val) + 1) *
      mul_div_cancel₀ (ρ ^ 4) (pow_ne_zero 4 ht)
  have h6 : ψ (∏ i, aeval (MvPolynomial.X i) (ratePart ρ)) =
      ψ ((4 * ρ) ^ Fintype.card I •
        ∏ i, aeval (MvPolynomial.X i) (Lagrange.basis (rateSet R) id ρ)) := by
    refine eq_of_mk_eq ?_
    show ν _ = ν _
    rw [map_smul, map_prod, map_prod]
    simp only [← aeval_algHom_apply]
    exact prod_aeval_ratePart hρ hρ0 surjective_id hν
  rw [h6, map_smul] at h5
  exact right_ne_zero_of_smul h5

end Forms

section Join

variable {n : Counting} {K : SurfaceNeck} {R : ℚ} {I J : Type} {X Y : TwistedSpace}
  {e : J → K.piece → X.toPiece}

theorem SurfaceNeck.neckForm_prod [Fintype J] (he : ∀ j, Piece.IsPart (e j))
    (l : List (Place X.toPiece)) (n : Counting) (m : J → ℕ) :
    neckForm he l n (∏ j, MvPolynomial.X j ^ m j) = n X (K.allPlaces he m ++ l) := by
  have h1 := neckForm_monomial he (l := l) (n := n) (Finsupp.equivFunOnFinite.symm m)
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (by simp)] at h1
  exact h1

/-- Numbers which are zero for at least four copies of the surface in every neck are zero for at
least one copy in every neck. -/
theorem SurfaceNeck.HasRate.number_eq_zero [Fintype J] (hR : K.HasRate n R) (hR0 : R ≠ 0)
    (hn : IsInvariant n) (hX : X.IsConnected) (he : ∀ j, Piece.IsPart (e j))
    (hd : Pairwise (Disjoint on fun j => Set.range (e j))) {l : List (Place X.toPiece)}
    (hl : IsSeparated l) (hle : ∀ p ∈ l, ∀ j, Disjoint p.zeros (Set.range (e j)))
    (h : ∀ m : J → ℕ, (∀ j, 4 ≤ m j) → n X (K.allPlaces he m ++ l) = 0) {m : J → ℕ}
    (hm : ∀ j, 0 < m j) : n X (K.allPlaces he m ++ l) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m' : J → ℕ, m = fun j => m' j + 1 :=
    ⟨fun j => m j - 1, funext fun j => (Nat.sub_add_cancel (hm j)).symm⟩
  choose c hc h1 using HasRate.exists_mem_formIdeal he hd hl hle hR hn hX
  have h2 : Ideal.Quotient.mk (formIdeal (neckForm he l n)) (∏ j, MvPolynomial.X j ^ (m j + 5)) =
      Ideal.Quotient.mk _ ((∏ j, (c j : ℂ)) • ∏ j, MvPolynomial.X j ^ (m j + 1)) := by
    rw [MvPolynomial.smul_eq_C_mul, map_prod MvPolynomial.C, ← prod_mul_distrib, map_prod, map_prod]
    refine prod_congr rfl fun j _ => Ideal.Quotient.eq.2 ?_
    convert Ideal.mul_mem_left _ (MvPolynomial.X j ^ m j) (h1 j) using 1
    ring
  have h3 := eq_of_mk_eq h2
  rw [map_smul, neckForm_prod, neckForm_prod, h _ fun j => by omega, Int.cast_zero, eq_comm,
    smul_eq_zero] at h3
  refine Int.cast_eq_zero.1 (h3.resolve_left (prod_ne_zero_iff.2 fun j _ => ?_))
  rw [Rat.cast_ne_zero, ← abs_ne_zero, hc]
  exact hR0

variable {π : I × Bool → J} {c : I → K.piece → Y.toPiece} {V : Opens X.toPiece}
  {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} {ι : X.toPiece.restrict V hV → Y.toPiece}
  {l₁ : List (Place X.toPiece)} {l : List (Place (X.toPiece.restrict V hV))}
  {l₂ : List (Place Y.toPiece)}

/-- The surfaces in the common part are disjoint in the second space, and lie off its necks. -/
theorem Piece.IsJoin.isSeparated {τ : K.piece → ℝ} (h : Piece.IsJoin τ e π c ι)
    (hl : IsSeparated l₁) (hle : ∀ p ∈ l₁, ∀ j, Disjoint p.zeros (Set.range (e j)))
    (hl₁ : List.Forall₂
      (Place.IsImage (X := X.toPiece.restrict V hV) (Subtype.val : V → X.toPiece)) l l₁)
    (hl₂ : List.Forall₂ (Place.IsImage ι) l l₂) :
    IsSeparated l₂ ∧ ∀ p ∈ l₂, ∀ i, Disjoint p.zeros (Set.range (c i)) := by
  refine ⟨(IsSeparated.of_isImage h.isPart hl₂).1 ((IsSeparated.of_isImage
    (Piece.isEmbedding_val V hV).isPart hl₁).2 hl), fun p hp i => ?_⟩
  have h1 := (Place.forall_zeros_iff hl₂ (P := fun y => ∀ i, y ∉ Set.range (c i))).2
    fun p hp x hx i => by
      rintro ⟨y, hy⟩
      obtain ⟨b, -, hb⟩ := (h.apply_eq_iff x i y).1 hy.symm
      exact (Place.forall_zeros_iff hl₁ (P := fun x => ∀ j, x ∉ Set.range (e j))).1
        (fun p hp x hx j hj => Set.disjoint_left.1 (hle p hp j) hx hj) p hp x hx _ ⟨y, hb⟩
  exact Set.disjoint_left.2 fun y hy => h1 p hp y hy i

/-- **The largest rate contributes to the new necks**, if it contributes to all old ones. -/
theorem HasNetSigns.neckForm_ne_zero (hN : HasNetSigns n) (hn : IsInvariant n)
    (hK : K.complexity = 2) (hR : K.HasRate n R) {Θ : Type} [Fintype I] [Nonempty I] [Fintype J]
    [Fintype Θ] {θ : J → Θ} (h : Piece.IsJoin (fun x => Real.log ‖K.plane x‖) e π c ι)
    (hπ : Surjective π) {l₀ : List (Place X.toPiece)} (hX : X.IsConnected) (hY : Y.IsConnected)
    (hE : ∀ D, Piece.IsSide {x | ∀ j y, Real.log ‖K.plane y‖ = 0 → e j y ≠ x} D → D.Nonempty →
      ∀ t, ∃ x ∈ D, t < X.time x)
    (hF : ∃ C, IsCompact C ∧ ∀ x : V, ι x ∉ C → ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) ι x ((X.toPiece.restrict V hV).frame i x) =
        ∑ j, A i j • Y.toPiece.frame j (ι x))
    (hθ : ∀ i, θ (π (i, false)) = θ (π (i, true)))
    (hf : ∀ t, ∃ (F : Fin 4 → (x : K.piece) → TangentSpace (𝓡 4) x)
      (hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F Set.univ)
      (hFt : IsTwist F pairTwist) (u : K.piece → ℍ[ℝ]), ∀ j, θ j = t →
        Piece.CarriesField (X := K.piece.reframe hF hFt) (e j) u X.complexField)
    (hl : IsSeparated (l₀ ++ l₁)) (hl₀ : ∀ p ∈ l₀, Disjoint p.zeros V)
    (hle : ∀ p ∈ l₀ ++ l₁, p.IsInRest e)
    (hl₁ : List.Forall₂
      (Place.IsImage (X := X.toPiece.restrict V hV) (Subtype.val : V → X.toPiece)) l l₁)
    (hl₂ : List.Forall₂ (Place.IsImage ι) l l₂) {ρ : ℂ} (hρ : ρ ∈ rateSet R) (hρ0 : ρ ≠ 0)
    (h0 : SurfaceNeck.neckForm h.isPart_old (l₀ ++ l₁) n
      (∏ j, aeval (MvPolynomial.X j) (Lagrange.basis (rateSet R) id ρ)) ≠ 0) :
    SurfaceNeck.neckForm h.isPart_new l₂ n
      (∏ i, aeval (MvPolynomial.X i) (Lagrange.basis (rateSet R) id ρ)) ≠ 0 := by
  classical
  obtain ⟨A, B, C, _, _, _, S, p, q, t, hp, hq, ht, h1, h2⟩ :=
    hN h hK ⟨R, ne_zero_of_mem_rateSet hρ hρ0, hR⟩ hπ hX hY hE hF hθ hf hl hl₀ hle hl₁ hl₂
  replace hle := fun p hp => (hle p hp).disjoint h.isPart_old
  obtain ⟨hl₂s, hl₂c⟩ := h.isSeparated (List.pairwise_append.1 hl).2.1
    (fun p hp => hle p (List.mem_append_right _ hp)) hl₁ hl₂
  refine NetSigns.form_ne_zero (S := S) hπ hρ hρ0 (p := p) (q := q) (t := t)
    (Rat.cast_ne_zero.2 hq) (Rat.cast_ne_zero.2 ht) (fun m => ?_) (fun m => ?_)
    (SurfaceNeck.HasRate.exists_mem_formIdeal _ h.disjoint_old hl hle hR hn hX)
    (SurfaceNeck.HasRate.exists_mem_formIdeal _ h.disjoint_new hl₂s hl₂c hR hn hY) h0
  · have h4 := congrArg (fun x : ℚ => (x : ℂ)) (h1 m)
    push_cast at h4
    rw [← h4, ← SurfaceNeck.neckForm_prod]
    refine congrArg _ ?_
    simp only [← prod_pow_eq_pow_sum]
    rw [← prod_fiberwise univ π]
    refine prod_congr rfl fun j _ => prod_congr rfl fun k hk => ?_
    rw [(mem_filter.1 hk).2]
  · have h4 := congrArg (fun x : ℚ => (x : ℂ)) (h2 m)
    push_cast at h4
    rw [← h4, ← SurfaceNeck.neckForm_prod]

end Join

end FurtherProofs.PropertyP
