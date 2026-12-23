/-
A smaller chart of the flags of ideals is the locus where a determinant is invertible.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.ChartGrading
import Canon.Lemmas.FurtherNotions.HilbertAction.SmoothCharts
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Smaller charts are localisations

Let the charts `M ⊆ M'` have the same sizes.  The monomials of a set in `M'` are a basis modulo the
ideal of a point of `M` exactly if the determinant of their coefficients in a basis of the same size
is not zero.  So the functions on the smaller chart `M'` are those on `M` with the product of these
determinants inverted, which is homogeneous.

## Main results

* `Supplements.HilbertKTheory.exists_localisation`: the smaller chart as a localisation.
-/

noncomputable section

open Matrix MvPolynomial

namespace Supplements.HilbertKTheory

open Functions

variable {M M' : Finset (Finset (ℕ × ℕ))}

/-- The coefficients of the monomials in `B` for a basis `C` of the same size. -/
def transition (C : M) {B : Finset (ℕ × ℕ)} (e : B ≃ C.1) : Matrix B B (Functions M) :=
  Matrix.of fun b b' => coeff C b (e b')

/-- The character of a sum of degrees. -/
theorem character_sum {ι : Type*} (τ : ℂˣ × ℂˣ) (s : Finset ι) (w : ι → ℤ × ℤ) :
    character τ (∑ i ∈ s, w i) = ∏ i ∈ s, character τ (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [character_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, character_add, ih]

/-- The determinant of the transition is homogeneous. -/
theorem det_transition_mem_piece (C : M) {B : Finset (ℕ × ℕ)} (e : B ≃ C.1) :
    (transition C e).det ∈ piece M (∑ b : B, degree b - ∑ b : B, degree (e b)) := fun τ => by
  have h1 : (scale (subset_refl M) τ).mapMatrix (transition C e) =
      Matrix.of fun b b' : B => algebraMap ℂ (Functions M) (character τ (degree b)) *
        (Matrix.of fun b b' : B => algebraMap ℂ (Functions M) (character τ (-degree (e b'))) *
          transition C e b b') b b' := by
    ext b b'
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, transition, Matrix.of_apply, scale_coeff]
    rw [Algebra.smul_def, sub_eq_add_neg, character_add, Units.val_mul, map_mul, mul_assoc]
  rw [AlgHom.map_det, h1, det_mul_column, det_mul_row, ← mul_assoc, ← map_prod, ← map_prod,
    ← map_mul, Algebra.smul_def, sub_eq_add_neg, ← Finset.sum_neg_distrib, character_add,
    character_sum, character_sum]
  push_cast
  rfl

/-- The transition back. -/
theorem sum_coeff_mul_coeff (h : M ⊆ M') (C : M) (B : M') (e : B.1 ≃ C.1) (m : ℕ × ℕ) (b : B.1) :
    ∑ b', res h (coeff C m (e b')) * coeff B (e b' : ℕ × ℕ) b = coeff B m b := by
  have hcard : B.1.card = C.1.card := by
    simpa using Fintype.card_congr e
  have h1 := coeff_add ⟨C.1, h C.2⟩ B hcard.le m 0 b
  simp only [add_zero] at h1
  rw [h1, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun b' _ => by rw [res_coeff]

/-- The transition is invertible where both sets are bases. -/
theorem map_transition_mul (h : M ⊆ M') (C : M) (B : M') (e : B.1 ≃ C.1) :
    (res h).mapMatrix (transition C e) *
      (Matrix.of fun b' b => coeff B (e b' : ℕ × ℕ) b) = 1 := by
  ext b b'
  rw [Matrix.mul_apply, Matrix.one_apply, ← coeff_basis B b b', ← sum_coeff_mul_coeff h C B e]
  rfl

/-- A coefficient times the determinant of the transition comes from the larger chart. -/
theorem det_mul_coeff (h : M ⊆ M') (C : M) (B : M') (e : B.1 ≃ C.1) (m : ℕ × ℕ) (b : B.1) :
    res h (transition C e).det * coeff B m b =
      res h (∑ b', coeff C m (e b') * (transition C e).adjugate b' b) := by
  have h1 := congrArg ((res h).mapMatrix (transition C e).adjugate * ·) (map_transition_mul h C B e)
  have hs : (res h).mapMatrix ((transition C e).det • (1 : Matrix B.1 B.1 (Functions M))) =
      res h (transition C e).det • 1 := by
    ext b b'
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
      Matrix.one_apply, apply_ite (res h), map_one, map_zero]
  rw [mul_one, ← mul_assoc, ← map_mul, adjugate_mul, hs, Matrix.smul_mul, one_mul] at h1
  rw [map_sum, ← sum_coeff_mul_coeff h C B e m b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b' _ => ?_
  have h2 : res h (transition C e).det * coeff B (e b' : ℕ × ℕ) b =
      res h ((transition C e).adjugate b' b) := congrFun (congrFun h1 b') b
  rw [map_mul, ← h2]
  ring

/-- Other monomials are a basis modulo an ideal if the transition is invertible. -/
theorem hasMonomialBasis_of_isUnit_det {A : Type*} [CommRing A] {B C : Finset (ℕ × ℕ)} (e : B ≃ C)
    {I : Ideal (MvPolynomial (Fin 2) A)} (hC : HasMonomialBasis C I) {c : ℕ × ℕ → C → A}
    (hc : ∀ m, mon A m - ∑ b, c m b • mon A b ∈ I)
    (hdet : IsUnit (Matrix.of fun b b' : B => c b (e b')).det) : HasMonomialBasis B I := by
  obtain ⟨nf, h0, h1, h2⟩ := hC.exists_normalForm
  set T : Matrix B B A := Matrix.of fun b b' => c b (e b')
  have hnf : ∀ m, nf (mon A m) = c m := fun m => by
    have h3 := (h0 _).2 (hc m)
    rw [map_sub, map_sum, sub_eq_zero] at h3
    rw [h3]
    ext b'
    simp [h2, Finset.sum_apply, Pi.single_apply]
  have hmem : ∀ f (d : B → A), f - ∑ b, d b • mon A b ∈ I ↔ d ᵥ* T = nf f ∘ e := fun f d => by
    rw [← h0, map_sub, sub_eq_zero, map_sum, eq_comm, ← e.surjective.injective_comp_right.eq_iff]
    refine Eq.congr_left ?_
    ext b'
    simp [hnf, T, Matrix.vecMul, dotProduct, Finset.sum_apply]
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det T).2 hdet
  intro f
  refine ⟨(nf f ∘ e) ᵥ* U⁻¹.val, (hmem _ _).2 ?_, fun d hd => ?_⟩
  · rw [vecMul_vecMul, ← hU, U.inv_mul, vecMul_one]
  · rw [← (hmem _ _).1 hd, vecMul_vecMul, ← hU, U.mul_inv, vecMul_one]

/-- Products of homogeneous functions are homogeneous. -/
theorem prod_mem_piece {ι : Type*} (s : Finset ι) {v : ι → ℤ × ℤ} {f : ι → Functions M}
    (hf : ∀ i ∈ s, f i ∈ piece M (v i)) : ∏ i ∈ s, f i ∈ piece M (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact one_mem_piece
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul_mem_piece (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A point of a chart lies in a smaller chart if the new sets are bases for it. -/
theorem exists_extension {A : Type*} [CommRing A] [Algebra ℂ A] (h : M ⊆ M')
    {g : Functions M →ₐ[ℂ] A} {I : M → Ideal (MvPolynomial (Fin 2) A)}
    (hI : ∀ B, HasMonomialBasis B.1 (I B)) (hle : ∀ B B' : M, B'.1.card ≤ B.1.card → I B ≤ I B')
    (hmem : ∀ B m, mon A m - ∑ b, g (coeff B m b) • mon A b ∈ I B)
    (hex : ∀ B : M', ∃ C : M, C.1.card = B.1.card ∧ HasMonomialBasis B.1 (I C)) :
    ∃ g' : Functions M' →ₐ[ℂ] A, g'.comp (res h) = g := by
  choose C hC hB using hex
  obtain ⟨c, hb, hm, hc⟩ := exists_coeff_of_ideals hB fun B B' hBB' =>
    hle (C B) (C B') (by rwa [hC, hC])
  refine ⟨lift c hb hm, algHom_ext fun B m b => ?_⟩
  rw [AlgHom.comp_apply, res_coeff, lift_coeff]
  obtain ⟨d, -, hd⟩ := hI B (mon _ m)
  refine congrFun ((hd (c ⟨B.1, h B.2⟩ m) ?_).trans (hd _ (hmem B m)).symm) b
  exact hle (C ⟨B.1, h B.2⟩) B (hC ⟨B.1, h B.2⟩).ge (hc ⟨B.1, h B.2⟩ m)

/-! ### The product of the determinants -/

section Minors

variable (C : M' → M) (e : ∀ B : M', B.1 ≃ (C B).1)

/-- The product of the determinants of the transitions to the members of a smaller chart. -/
def minors : Functions M := ∏ B, (transition (C B) (e B)).det

/-- It is invertible on the smaller chart. -/
theorem isUnit_res_minors (h : M ⊆ M') : IsUnit (res h (minors C e)) := by
  rw [minors, map_prod]
  refine IsUnit.prod_univ_iff.2 fun B => ?_
  have h1 := congrArg Matrix.det (map_transition_mul h (C B) B (e B))
  rw [det_mul, det_one, ← AlgHom.map_det] at h1
  exact IsUnit.of_mul_eq_one _ h1

variable {N N' : Finset (Finset (ℕ × ℕ))} (hM : M ⊆ N)

/-- The determinant of a transition over a smaller chart. -/
theorem det_transition_eq_res (B : M') :
    (transition (⟨(C B).1, hM (C B).2⟩ : N) (e B)).det = res hM (transition (C B) (e B)).det := by
  rw [AlgHom.map_det]
  congr 1
  ext b b'
  exact (res_coeff hM (C B) b _).symm

variable (hN : N ⊆ N') (hN' : N' ⊆ N ∪ M')
include hN'

/-- The functions on the smaller chart are fractions. -/
theorem exists_res_eq_minors_pow_mul (y : Functions N') :
    ∃ (k : ℕ) (x : Functions N), res hN x = res (hM.trans hN) (minors C e) ^ k * y := by
  rw [← res_res hM hN]
  induction y using functions_induction with
  | hC a => exact ⟨0, algebraMap ℂ _ a, by rw [pow_zero, one_mul]; exact (res hN).commutes a⟩
  | hadd f g hf hg =>
    obtain ⟨k, x, hx⟩ := hf
    obtain ⟨l, w, hw⟩ := hg
    refine ⟨k + l, res hM (minors C e) ^ l * x + res hM (minors C e) ^ k * w, ?_⟩
    rw [map_add, map_mul, map_mul, hx, hw, map_pow, map_pow]
    ring
  | hmul f B m b hf =>
    obtain ⟨k, x, hx⟩ := hf
    rcases Finset.mem_union.1 (hN' B.2) with hB | hB
    · refine ⟨k, x * coeff ⟨B.1, hB⟩ m b, ?_⟩
      rw [map_mul, hx, res_coeff, mul_assoc]
    · let C' : N := ⟨_, hM (C ⟨B.1, hB⟩).2⟩
      refine ⟨k + 1, x * ((∏ B' ∈ Finset.univ.erase ⟨B.1, hB⟩,
        res hM (transition (C B') (e B')).det) *
          ∑ b', coeff C' m (e ⟨B.1, hB⟩ b') * (transition C' (e ⟨B.1, hB⟩)).adjugate b' b), ?_⟩
      rw [map_mul, hx, map_mul, ← det_mul_coeff hN _ B, det_transition_eq_res,
        ← mul_assoc (res hN _) (res hN _), ← map_mul,
        Finset.prod_erase_mul _ _ (Finset.mem_univ _), ← map_prod, minors]
      ring

/-- A function that vanishes on the smaller chart is killed by a power. -/
theorem exists_minors_pow_mul_eq_zero {x : Functions N} (hx : res hN x = 0) :
    ∃ k : ℕ, res hM (minors C e) ^ k * x = 0 := by
  have hcard : ∀ B, (C B).1.card = B.1.card := fun B => by
    simpa using (Fintype.card_congr (e B)).symm
  let ι : Functions N →ₐ[ℂ] Localization.Away (res hM (minors C e)) :=
    IsScalarTower.toAlgHom ℂ (Functions N) _
  have hunit : IsUnit (ι (res hM (minors C e))) := IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨I, hI, hle, hmem⟩ := exists_ideals_of_algHom ι
  obtain ⟨g, hg⟩ := exists_extension hN hI hle hmem fun B => by
    rcases Finset.mem_union.1 (hN' B.2) with hB | hB
    · exact ⟨⟨B, hB⟩, rfl, hI ⟨B, hB⟩⟩
    · let C' : N := ⟨_, hM (C ⟨B.1, hB⟩).2⟩
      refine ⟨C', hcard ⟨B.1, hB⟩,
        hasMonomialBasis_of_isUnit_det (e ⟨B.1, hB⟩) (hI C') (hmem C') ?_⟩
      have h1 := (AlgHom.map_det ι (transition C' (e ⟨B.1, hB⟩))).symm
      rw [det_transition_eq_res] at h1
      refine (congrArg IsUnit h1).mpr (isUnit_of_dvd_unit (map_dvd ι (map_dvd (res hM)
        (Finset.dvd_prod_of_mem (fun B => (transition (C B) (e B)).det) (Finset.mem_univ _))))
          hunit)
  have hx0 : ι x = 0 := by rw [← hg, AlgHom.comp_apply, hx, map_zero]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (res hM (minors C e))) (Localization.Away (res hM (minors C e))) x).1 hx0
  exact ⟨k, hk⟩

end Minors

/-- **A smaller chart is the locus where a homogeneous function `Δ` is invertible**, if it has no
new sizes: for a chart `N` inside the larger chart `M` and its part `N'` in the smaller chart `M'`
the functions on `N'` are those on `N` with `Δ` inverted.  The function `Δ` vanishes at the fixed
point of `M`. -/
theorem exists_localisation (h : M ⊆ M') (hs : M'.image Finset.card = M.image Finset.card) :
    ∃ (v : ℤ × ℤ) (Δ : Functions M), Δ ∈ piece M v ∧ IsUnit (res h Δ) ∧
      (∀ {N N' : Finset (Finset (ℕ × ℕ))} (hM : M ⊆ N) (hN : N ⊆ N'), M' ⊆ N' → N' ⊆ N ∪ M' →
        (∀ y, ∃ (k : ℕ) (x : _), res hN x = res (hM.trans hN) Δ ^ k * y) ∧
        ∀ x, res hN x = 0 → ∃ k : ℕ, res hM Δ ^ k * x = 0) ∧
      (M ≠ M' → ∀ z : Functions M →ₐ[ℂ] ℂ,
        (∀ B m (b : B.1), z (coeff B m b) = if m = b then 1 else 0) → z Δ = 0) := by
  have hC : ∀ B : M', ∃ C : M, Nonempty (B.1 ≃ C.1) := fun B => by
    obtain ⟨C, hC, hcard⟩ := Finset.mem_image.1 (hs ▸ Finset.mem_image_of_mem _ B.2)
    exact ⟨⟨C, hC⟩, ⟨Fintype.equivOfCardEq (by simpa using hcard.symm)⟩⟩
  choose C e using hC
  replace e := fun B => (e B).some
  refine ⟨∑ B : M', (∑ b : B.1, degree b - ∑ b : B.1, degree (e B b)), minors C e,
    prod_mem_piece _ fun B _ => det_transition_mem_piece (C B) (e B), isUnit_res_minors C e h,
    fun hM hN _ hN' => ⟨exists_res_eq_minors_pow_mul C e hM hN hN',
      fun _ => exists_minors_pow_mul_eq_zero C e hM hN hN'⟩, fun hne z hz => ?_⟩
  obtain ⟨B, hB, hBM⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne h hne)
  rw [minors, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨B, hB⟩) ?_
  have hcard : (C ⟨B, hB⟩).1.card = B.card := by
    simpa using (Fintype.card_congr (e ⟨B, hB⟩)).symm
  obtain ⟨c, hc, hcB⟩ : ∃ c ∈ (C ⟨B, hB⟩).1, c ∉ B := by
    by_contra hcon
    push Not at hcon
    exact hBM (Finset.eq_of_subset_of_card_le hcon hcard.ge ▸ (C ⟨B, hB⟩).2)
  rw [AlgHom.map_det]
  refine det_eq_zero_of_column_eq_zero ((e ⟨B, hB⟩).symm ⟨c, hc⟩) fun b => ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, transition, Matrix.of_apply, hz,
    Equiv.apply_symm_apply]
  have hbc : (b : ℕ × ℕ) ≠ c := fun hbc => hcB (hbc ▸ b.2)
  exact if_neg hbc

end Supplements.HilbertKTheory

end
