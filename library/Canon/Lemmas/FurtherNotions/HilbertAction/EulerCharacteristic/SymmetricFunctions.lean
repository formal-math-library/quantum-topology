/-
The functions on the Hilbert schemes of the plane that come from the symmetric products.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FrameRatios
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# The functions on the symmetric product

The coefficients of the characteristic polynomials of the multiplications with `x` and `y` on the
quotients `ℂ[x, y] / I` are homogeneous functions on the whole Hilbert scheme.  With the ratios of
the frames they generate the functions on the charts.

## Main definitions and results

* `Supplements.HilbertKTheory.basePiece n`: the grading of the polynomial ring `BaseRing n`.
* `Supplements.HilbertKTheory.baseHom M`: a polynomial as a function on the Hilbert scheme.
* `Supplements.HilbertKTheory.eq_top_of_baseHom_mem`: these functions and the ratios of a frame
  generate the functions on its chart.
-/

noncomputable section

open Matrix

namespace Supplements.HilbertKTheory

open Functions

variable {n : ℕ} {M M' : Finset (Finset (ℕ × ℕ))}

/-- The multiplication with a monomial on the quotients in a basis. -/
def mulMatrix (B : M) (e : ℕ × ℕ) : Matrix B.1 B.1 (Functions M) :=
  .of fun b b' => coeff B (b + e) b'

theorem coeff_add_nsmul (B : M) (e m : ℕ × ℕ) (k : ℕ) (b : B.1) :
    coeff B (m + k • e) b = (coeff B m ᵥ* mulMatrix B e ^ k) b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, coeff_add B B le_rfl, pow_succ, ← vecMul_vecMul]
    exact Finset.sum_congr rfl fun b' _ => congrArg (· * _) (ih b')

/-- The theorem of Cayley and Hamilton for the coefficients. -/
theorem sum_charpoly_mul_coeff (B : M) (e m : ℕ × ℕ) (b : B.1) :
    ∑ k ∈ Finset.range (B.1.card + 1),
      (mulMatrix B e).charpoly.coeff k * coeff B (m + k • e) b = 0 := by
  nontriviality Functions M
  have h := congrArg (fun N => (coeff B m ᵥ* N) b) (aeval_self_charpoly (mulMatrix B e))
  rw [Polynomial.aeval_eq_sum_range, charpoly_natDegree_eq_dim, Fintype.card_coe] at h
  simp only [vecMul_sum, Finset.sum_apply, vecMul_smul, vecMul_zero, Pi.zero_apply, Pi.smul_apply,
    smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_add_nsmul]

/-- The characteristic polynomials do not depend on the basis. -/
theorem charpoly_mulMatrix (B B' : M) (h : B.1.card = B'.1.card) (e : ℕ × ℕ) :
    (mulMatrix B e).charpoly = (mulMatrix B' e).charpoly := by
  let σ : B.1 ≃ B'.1 := Finset.equivOfCardEq h
  let P : Matrix B.1 B.1 (Functions M) := .of fun b b' => coeff B' b (σ b')
  let Q : Matrix B.1 B.1 (Functions M) := .of fun b' b => coeff B (σ b') b
  have h1 : P * Q = 1 := by
    ext b b'
    rw [mul_apply, one_apply, ← coeff_basis B b b', coeff_eq_sum B' B h.le, ← Equiv.sum_comp σ]
    rfl
  have h2 : mulMatrix B e * P = P * reindex σ.symm σ.symm (mulMatrix B' e) := by
    ext b b'
    rw [mul_apply, mul_apply]
    exact ((coeff_eq_sum B B' h.ge _ _).symm.trans (coeff_add B' B' le_rfl _ _ _)).trans
      (Equiv.sum_comp σ fun c => coeff B' b c * coeff B' (c + e) (σ b')).symm
  rw [← mul_one (mulMatrix B e), ← h1, ← mul_assoc, h2, mul_assoc, charpoly_mul_comm, mul_assoc,
    mul_eq_one_comm.1 h1, mul_one, charpoly_reindex]

/-- The coefficients of the characteristic polynomial of a multiple. -/
theorem pow_mul_coeff_charpoly_smul {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    (N : Matrix ι ι A) (c : A) (k : ℕ) :
    c ^ k * (c • N).charpoly.coeff k = c ^ Fintype.card ι * N.charpoly.coeff k := by
  have h : (c • N).charpoly.comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ Fintype.card ι) * N.charpoly := by
    rw [charpoly, charpoly, map_pow, ← det_smul, ← Polynomial.coe_compRingHom_apply,
      RingHom.map_det]
    congr 1
    ext1 i j
    by_cases hij : i = j <;> simp [mul_sub, hij]
  have h1 := congrArg (Polynomial.coeff · k) h
  simp only [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_C_mul] at h1
  rw [← h1, mul_comm]

theorem character_zsmul (τ : ℂˣ × ℂˣ) (z : ℤ) (w : ℤ × ℤ) :
    character τ (z • w) = character τ w ^ z := by
  simp only [character, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zpow, ← zpow_mul, mul_comm z]

/-- The coefficients of the characteristic polynomials are homogeneous. -/
theorem charpoly_coeff_mem_piece (B : M) (e : ℕ × ℕ) (k : ℕ) :
    (mulMatrix B e).charpoly.coeff k ∈ piece M (((B.1.card : ℤ) - k) • degree e) := fun τ => by
  let d (v : ℤ × ℤ) : Functions M := algebraMap ℂ _ (character τ v)
  have hd (v w : ℤ × ℤ) : d (v + w) = d v * d w := by
    simp only [d, character_add, Units.val_mul, map_mul]
  have hd0 : d 0 = 1 := by simp only [d, character_zero, Units.val_one, map_one]
  have h1 : (scale (subset_refl M) τ).toRingHom.mapMatrix (mulMatrix B e) =
      diagonal (fun b : B.1 => d (degree b)) * (d (degree e) • mulMatrix B e) *
        diagonal (fun b : B.1 => d (-degree b)) := by
    ext b b'
    rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    refine (scale_coeff (subset_refl M) τ B (b + e) b').trans ?_
    have h : degree (b + e) - degree b' = degree b + degree e + -degree b' := by
      simp [degree, sub_eq_add_neg]
    rw [Algebra.smul_def, h]
    show d _ * coeff B (b + e) b' = _
    rw [hd, hd, mul_right_comm, mul_assoc (d _)]
    rfl
  have h2 : diagonal (fun b : B.1 => d (-degree b)) * diagonal (fun b : B.1 => d (degree b)) =
      1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun b => by rw [← hd, neg_add_cancel, hd0])
  have h3 := pow_mul_coeff_charpoly_smul (mulMatrix B e) (d (degree e)) k
  have h4 : scale (subset_refl M) τ ((mulMatrix B e).charpoly.coeff k) =
      (d (degree e) • mulMatrix B e).charpoly.coeff k := by
    refine (Polynomial.coeff_map (scale (subset_refl M) τ).toRingHom k).symm.trans ?_
    rw [← charpoly_map, ← RingHom.mapMatrix_apply, h1, charpoly_mul_comm, ← mul_assoc, h2, one_mul]
  have h5 (j : ℕ) : d (degree e) ^ j = d ((j : ℤ) • degree e) := by
    simp only [d, character_zsmul, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
  rw [h5, h5, Fintype.card_coe] at h3
  refine h4.trans (Eq.trans ?_ (Algebra.smul_def _ _).symm)
  show _ = d (((B.1.card : ℤ) - k) • degree e) * _
  rw [sub_smul, sub_eq_add_neg, add_comm, hd, mul_assoc, ← h3, ← mul_assoc, ← hd, neg_add_cancel,
    hd0, one_mul]

theorem res_charpoly_coeff (h : M ⊆ M') (B : M) (e : ℕ × ℕ) (k : ℕ) :
    res h ((mulMatrix B e).charpoly.coeff k) = (mulMatrix ⟨B.1, h B.2⟩ e).charpoly.coeff k := by
  refine (Polynomial.coeff_map (res h).toRingHom k).symm.trans ?_
  rw [← charpoly_map]
  congr 2
  ext b b'
  exact res_coeff h B _ b'

/-! ### The base -/

/-- The monomials `x` and `y`. -/
def axis : Fin 2 → ℕ × ℕ := ![(0, 1), (1, 0)]

/-- The polynomials in the coefficients of the characteristic polynomials of `x` and `y`. -/
abbrev BaseRing (n : ℕ) : Type := MvPolynomial (Fin 2 × Fin n) ℂ

/-- The degrees of the coefficients. -/
def baseDegree (p : Fin 2 × Fin n) : ℤ × ℤ := ((n : ℤ) - p.2) • degree (axis p.1)

variable (n) in
/-- The parts of the base of one degree. -/
abbrev basePiece : ℤ × ℤ → Submodule ℂ (BaseRing n) :=
  MvPolynomial.weightedHomogeneousSubmodule ℂ baseDegree

instance : GradedAlgebra (basePiece n) := MvPolynomial.weightedGradedAlgebra ℂ baseDegree

/-- The coefficients of the characteristic polynomials as functions on a chart. -/
def symmetricFunction (M : Finset (Finset (ℕ × ℕ))) (p : Fin 2 × Fin n) : Functions M :=
  if h : M.Nonempty then (mulMatrix ⟨h.choose, h.choose_spec⟩ (axis p.1)).charpoly.coeff p.2 else 0

/-- The functions from the base on a chart. -/
def baseHom (M : Finset (Finset (ℕ × ℕ))) : BaseRing n →ₐ[ℂ] Functions M :=
  MvPolynomial.aeval (symmetricFunction M)

theorem symmetricFunction_eq (hM : M.image Finset.card = {n}) (B : M) (p : Fin 2 × Fin n) :
    symmetricFunction M p = (mulMatrix B (axis p.1)).charpoly.coeff p.2 := by
  have hcard (C : M) : C.1.card = n :=
    Finset.mem_singleton.1 (hM ▸ Finset.mem_image_of_mem Finset.card C.2)
  have h : M.Nonempty := ⟨B.1, B.2⟩
  rw [symmetricFunction, dif_pos h, charpoly_mulMatrix _ B ((hcard _).trans (hcard B).symm)]

theorem symmetricFunction_mem_piece (hM : M.image Finset.card = {n}) (p : Fin 2 × Fin n) :
    symmetricFunction M p ∈ piece M (baseDegree p) := by
  obtain ⟨B, hB⟩ : M.Nonempty := Finset.image_nonempty.1 (hM ▸ Finset.singleton_nonempty n)
  have h := charpoly_coeff_mem_piece ⟨B, hB⟩ (axis p.1) p.2
  rwa [← symmetricFunction_eq hM, show B.card = n from
    Finset.mem_singleton.1 (hM ▸ Finset.mem_image_of_mem Finset.card hB)] at h

theorem weight_baseDegree (d : Fin 2 × Fin n →₀ ℕ) :
    Finsupp.weight baseDegree d = ∑ p, d p • baseDegree p := by
  rw [Finsupp.weight_apply]
  exact Finsupp.sum_fintype _ _ fun p => zero_smul ℕ _

theorem baseHom_mem_piece (hM : M.image Finset.card = {n}) {w : ℤ × ℤ} {f : BaseRing n}
    (hf : f ∈ basePiece n w) : baseHom M f ∈ piece M w := by
  rw [baseHom, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine sum_mem fun d hd => ?_
  rw [← Algebra.smul_def, ← hf (MvPolynomial.mem_support_iff.1 hd), weight_baseDegree]
  exact Submodule.smul_mem _ _ (prod_mem_piece _ fun p _ =>
    SetLike.pow_mem_graded (d p) (symmetricFunction_mem_piece hM p))

/-- The parts of the base have finite dimension. -/
theorem finite_basePiece (w : ℤ × ℤ) : Module.Finite ℂ (basePiece n w) := by
  have h1 := MvPolynomial.weightedHomogeneousSubmodule_fg ℂ (fun p : Fin 2 × Fin n => n - p.2.val)
    (fun p => Nat.sub_ne_zero_of_lt p.2.2) (w.1 + w.2).toNat
  have h2 : basePiece n w ≤ MvPolynomial.weightedHomogeneousSubmodule ℂ
      (fun p : Fin 2 × Fin n => n - p.2.val) (w.1 + w.2).toNat := fun f hf d hd => by
    have h3 (p : Fin 2 × Fin n) : (baseDegree p).1 + (baseDegree p).2 = (n - p.2.val : ℕ) := by
      have h4 : (degree (axis p.1)).1 + (degree (axis p.1)).2 = 1 := by
        rcases p with ⟨i, p⟩
        fin_cases i <;> rfl
      rw [Nat.cast_sub p.2.2.le]
      simp only [baseDegree, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_add, h4, mul_one]
    have h5 : (∑ p, d p • baseDegree p).1 + (∑ p, d p • baseDegree p).2 =
        (∑ p, d p * (n - p.2.val) : ℕ) := by
      rw [Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib, Nat.cast_sum]
      exact Finset.sum_congr rfl fun p _ => by
        rw [Prod.smul_fst, Prod.smul_snd, ← smul_add, h3, nsmul_eq_mul, Nat.cast_mul]
    rw [← hf hd, weight_baseDegree, h5, Int.toNat_natCast, Finsupp.weight_apply]
    exact Finsupp.sum_fintype _ _ fun p => zero_smul ℕ _
  have := Module.Finite.iff_fg.2 h1
  exact Module.Finite.of_injective (Submodule.inclusion h2) (Submodule.inclusion_injective h2)

theorem res_baseHom (h : M ⊆ M') (hM : M.image Finset.card = {n})
    (hM' : M'.image Finset.card = {n}) (f : BaseRing n) : res h (baseHom M f) = baseHom M' f := by
  refine DFunLike.congr_fun (f := (res h).comp (baseHom M)) (MvPolynomial.algHom_ext fun p => ?_) f
  obtain ⟨B, hB⟩ : M.Nonempty := Finset.image_nonempty.1 (hM ▸ Finset.singleton_nonempty n)
  rw [AlgHom.comp_apply, baseHom, baseHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    symmetricFunction_eq hM ⟨B, hB⟩, symmetricFunction_eq hM' ⟨B, h hB⟩, res_charpoly_coeff]

/-- **The ratios generate the functions** on the chart of one frame over the base. -/
theorem eq_top_of_baseHom_mem {j : Frame n} {N : Finset (Finset (ℕ × ℕ))} (hj : j.1 ∈ N)
    (hN : N.image Finset.card = {n}) (hN' : ∀ B ∈ N, B = j.1) {T : Subalgebra ℂ (Functions N)}
    (hbase : ∀ f : BaseRing n, baseHom N f ∈ T) (hT : ∀ k, ratio N j k ∈ T) : T = ⊤ := by
  have hcard : j.1.card = n := (Finset.mem_powersetCard.1 j.2).2
  have hstep (a : Fin 2) (m : ℕ × ℕ)
      (hm : ∀ k < n, ∀ b : j.1, coeff ⟨j.1, hj⟩ (m + k • axis a) b ∈ T) (b : j.1) :
      coeff ⟨j.1, hj⟩ (m + n • axis a) b ∈ T := by
    rcases subsingleton_or_nontrivial (Functions N) with _ | _
    · exact Subsingleton.elim 0 (coeff ⟨j.1, hj⟩ (m + n • axis a) b) ▸ zero_mem T
    have h := sum_charpoly_mul_coeff ⟨j.1, hj⟩ (axis a) m b
    have h1 : (mulMatrix ⟨j.1, hj⟩ (axis a)).charpoly.coeff n = 1 := by
      have h2 := (charpoly_monic (mulMatrix ⟨j.1, hj⟩ (axis a))).coeff_natDegree
      rwa [charpoly_natDegree_eq_dim, Fintype.card_coe, hcard] at h2
    rw [hcard, Finset.sum_range_succ, h1, one_mul] at h
    rw [eq_neg_of_add_eq_zero_right h]
    refine neg_mem (sum_mem fun k hk => mul_mem ?_ (hm k (Finset.mem_range.1 hk) b))
    have h2 := hbase (MvPolynomial.X (a, ⟨k, Finset.mem_range.1 hk⟩))
    rwa [baseHom, MvPolynomial.aeval_X, symmetricFunction_eq hN ⟨j.1, hj⟩] at h2
  have hcoeff (l : ℕ) : ∀ m : ℕ × ℕ, m.1 + m.2 = l → ∀ b : j.1, coeff ⟨j.1, hj⟩ m b ∈ T := by
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro m hm b
      by_cases hm' : m ∈ Finset.Iic (n, n)
      · exact coeff_mem_of_ratio_mem hj hT hm' b
      have h (a : Fin 2) (m' : ℕ × ℕ) (h' : m' + n • axis a = m) : coeff ⟨j.1, hj⟩ m b ∈ T := by
        rw [← h']
        refine hstep a m' (fun k hk => ih _ ?_ _ rfl) b
        rw [← hm, ← h']
        fin_cases a <;> simp [axis] <;> omega
      rw [Finset.mem_Iic, Prod.le_def, not_and_or, not_le, not_le] at hm'
      rcases hm' with hm' | hm'
      · exact h 1 (m.1 - n, m.2) (by simp [axis, Prod.ext_iff]; omega)
      · exact h 0 (m.1, m.2 - n) (by simp [axis, Prod.ext_iff]; omega)
  refine eq_top_of_coeff_mem T fun ⟨B, hB⟩ m b => ?_
  obtain rfl := hN' B hB
  exact hcoeff _ m rfl b

end Supplements.HilbertKTheory

end
