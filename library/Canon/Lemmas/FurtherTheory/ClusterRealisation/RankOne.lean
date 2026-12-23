import Canon.Lemmas.FurtherTheory.ClusterRealisation.CoproductIntertwining

/-!
# The coproduct of `E` in rank one

For `n = 1` conjugation by the Cartan factor changes the image of `Δ E` in `D_1 ⊗ D_1`, to neither
that of the opposite coproduct nor the conjugate of that.  The exponents are those of the two pieces
of the `V`-path, of `K` and of `K'`.

## Main results

* `FurtherTheory.ClusterRealisation.RankOne.comul_E_ne`: this statement.
* `FurtherTheory.ClusterRealisation.eq_zero_of_quasiRMatrix_mul_eq_neg`: nothing but zero
  anticommutes with the quasi R-matrix.
-/

namespace FurtherTheory.ClusterRealisation

open Cluster Skein HahnSeries QuasiRFactorisation NoncommutativeDilog
open QuantumGroup QuantumGroup.ClusterRealisation

variable {k : Type*} [Field k] {v : kˣ}

/-- Where `2 ≠ 0`, only zero anticommutes with the quasi R-matrix, which starts with `1`. -/
theorem eq_zero_of_quasiRMatrix_mul_eq_neg {n : ℕ} (hq : IsGeneric ((v : k) ^ 2)) (h2 : (2 : k) ≠ 0)
    {z : Completion k v n} (h : quasiRMatrix v * z = -(z * quasiRMatrix v)) : z = 0 := by
  obtain ⟨P, hP, h1⟩ : ∃ P : PowerSeries (DoubleTorus k v n),
      quasiRMatrix v = ofPowerSeries ℤ _ P ∧ PowerSeries.coeff 0 P = 1 := by
    refine ⟨_, quasiRMatrix_eq_theta hq, ?_⟩
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, theta_eq_prod, map_list_prod]
    refine List.prod_eq_one fun x hx => ?_
    simp only [List.mem_map, List.mem_flatMap] at hx
    obtain ⟨_, ⟨a, -, d, -, rfl⟩, rfl⟩ := hx
    exact constantCoeff_dilog _
  have hc : (ofPowerSeries ℤ _ P).coeff 0 = 1 := by
    simpa [h1] using ofPowerSeries_apply_coeff (Γ := ℤ) P 0
  have h0 : ofPowerSeries ℤ _ P ≠ 0 := fun e => by simp [e] at hc
  have ho : (ofPowerSeries ℤ _ P).order = 0 := by
    refine le_antisymm (order_le_of_coeff_ne_zero (by simp [hc])) ((le_order_iff_forall h0).2 ?_)
    intro d hd
    rw [ofPowerSeries_apply]
    refine embDomain_of_notMem_range ?_
    rintro ⟨m, rfl⟩
    exact absurd hd (by simp)
  have hl : (ofPowerSeries ℤ _ P).leadingCoeff = 1 := by rw [leadingCoeff_eq, ho, hc]
  rw [hP] at h
  have hz := coeff_mul_order_add_order (ofPowerSeries ℤ _ P) z
  have hz' := coeff_mul_order_add_order z (ofPowerSeries ℤ _ P)
  rw [h, ho, zero_add, hl, one_mul, coeff_neg] at hz
  rw [ho, add_zero, hl, mul_one] at hz'
  rw [hz', neg_eq_iff_add_eq_zero, ← two_smul k] at hz
  exact leadingCoeff_eq_zero.1 ((smul_eq_zero.1 hz).resolve_left h2)

namespace RankOne

/-- `2` as a unit of the rational numbers. -/
noncomputable def two : ℚˣ := Units.mk0 2 two_ne_zero

/-- `2` is no root of unity. -/
theorem two_pow_ne_one : ∀ j : ℕ, 0 < j → (two : ℚ) ^ j ≠ 1 := fun j hj =>
  (one_lt_pow₀ (by norm_num [two] : (1 : ℚ) < two) (by omega)).ne'

/-- The shorter piece of the `V`-path. -/
abbrev eA : DiscVertex 1 → ℤ := pathExponent false (0 : Fin 1) 1

/-- The longer piece of the `V`-path. -/
abbrev eAB : DiscVertex 1 → ℤ := pathExponent false (0 : Fin 1) 2

/-- The exponent of `K`. -/
abbrev eK : DiscVertex 1 → ℤ := exponentK (n := 1) 0

/-- The exponent of `K'`. -/
abbrev eK' : DiscVertex 1 → ℤ := exponentK' (n := 1) 0

/-- A monomial of `D_1 ⊗ D_1`. -/
noncomputable abbrev mono (v : kˣ) (a b : DiscVertex 1 → ℤ) : DoubleTorus k v 1 :=
  QuantumTorus.e v (quiverForm (doubleMatrix 1)) (Sum.elim a b)

/-- The product of monomials in the two factors is the monomial of the pair. -/
theorem firstFactor_mul_secondFactor_e (v : kˣ) (a b : DiscVertex 1 → ℤ) :
    firstFactor v (QuantumTorus.e v _ a) * secondFactor v (QuantumTorus.e v _ b) = mono v a b := by
  rw [firstFactor, secondFactor, QuantumTorus.map_e, QuantumTorus.map_e, QuantumTorus.e_mul_e,
    show firstExponent 1 a = Sum.elim a (0 : DiscVertex 1 → ℤ) from rfl,
    show secondExponent 1 b = Sum.elim (0 : DiscVertex 1 → ℤ) b from rfl, form_doubleMatrix,
    ← Sum.elim_add_add]
  simp

/-- The image of the coproduct of `E`. -/
theorem comulImage_E (v : kˣ) : comulImage v (BorelDouble.E k (v ^ 2) 1 0) =
    mono v eA 0 + mono v eAB 0 + mono v eK eA + mono v eK eAB := by
  have h1 : ∀ a : DiscVertex 1 → ℤ, firstFactor (k := k) v (QuantumTorus.e v _ a) = mono v a 0 :=
    fun a => by simpa [QuantumTorus.e_zero] using firstFactor_mul_secondFactor_e v a 0
  rw [(comulImage_values v (0 : Fin 1)).1, (signedHom_values v (0 : Fin 1)).1, one_smul,
    (signedHom_values v (0 : Fin 1)).2.2.1, imageK, pathImage,
    show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp only [map_add, mul_add, firstFactor_mul_secondFactor_e]
  simp only [h1, add_assoc]

/-- The flip exchanges the exponents of a monomial. -/
theorem flip_mono (a b : DiscVertex 1 → ℤ) :
    ClusterRealisation.flip v (mono v a b) = mono v b a := by
  rw [mono, ClusterRealisation.flip, QuantumTorus.map_e]
  congr 1
  ext (i | i) <;> rfl

/-- Conjugation by the Cartan factor on a monomial: each factor moves the other by its weight. -/
theorem adCartan_mono (a b : DiscVertex 1 → ℤ) : adCartan (k := k) v (mono v a b) =
    mono v (a - pathWeight 1 b 0 • eK) (b + pathWeight 1 a 0 • eK') := by
  rw [mono, adCartan, ← QuantumTorus.basis_apply, Module.Basis.constr_basis, cartanShift_eq]
  simp

/-- The weights of the exponents. -/
theorem weight_values :
    (pathWeight 1 eA 0 = 1 ∧ pathWeight 1 eAB 0 = 1) ∧ pathWeight 1 eK 0 = 0 := by
  rw [pathWeight_exponentK, pathWeight_pathExponent _ _ (by simp),
    pathWeight_pathExponent _ _ (by simp)]
  simp [pieceWeight]

/-- Conjugation by the Cartan factor changes the image of `Δ E`, to neither the opposite coproduct
nor the conjugate of that. -/
theorem comul_E_ne (v : kˣ) :
    let x := comulImage v (BorelDouble.E k (v ^ 2) 1 0)
    toCompletion v (adCartan v x) ≠ toCompletion v x ∧
      toCompletion v (adCartan v x) ≠ toCompletion v (ClusterRealisation.flip v x) ∧
      toCompletion v (adCartan v x) ≠
        toCompletion v (adCartan v (ClusterRealisation.flip v x)) := by
  intro x
  have hb : ∀ a b c d : DiscVertex 1 → ℤ, (QuantumTorus.basis v
      (quiverForm (doubleMatrix 1))).repr (mono (k := k) v a b) (Sum.elim c d) =
        if a = c ∧ b = d then 1 else 0 := fun a b c d => by
    rw [mono, ← QuantumTorus.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
    congr 1
    rw [Sum.elim_eq_iff]
  have hne : ∀ {y : DoubleTorus k v 1} (c d : DiscVertex 1 → ℤ), (QuantumTorus.basis v
      (quiverForm (doubleMatrix 1))).repr (adCartan v x) (Sum.elim c d) = 1 →
      (QuantumTorus.basis v (quiverForm (doubleMatrix 1))).repr y (Sum.elim c d) = 0 →
      toCompletion v (adCartan v x) ≠ toCompletion v y := fun {y} c d h h' e => by
    rw [toCompletion_eq_torusToHahn] at e
    rw [torusToHahn_injective e, h'] at h
    exact zero_ne_one h
  obtain ⟨⟨wA, wB⟩, wK⟩ := weight_values
  obtain ⟨h1, h2, h3, h4⟩ : (eA ≠ 0 ∧ eAB ≠ 0) ∧ eAB ≠ eA ∧ (eK ≠ 0 ∧ -eK ≠ 0) ∧ eK ≠ eK' := by
    decide +kernel
  have hE := comulImage_E (k := k) v
  have hx : adCartan v x = mono v eA eK' + mono v eAB eK' + mono v 0 eA + mono v 0 eAB := by
    simp [x, hE, adCartan_mono, wA, wB, wK]
  refine ⟨hne 0 eA ?_ ?_, hne eA eK' ?_ ?_, hne 0 eA ?_ ?_⟩
  · simp [hx, hb, h1, h2]
  · simp [x, hE, hb, h1, h3]
  · simp [hx, hb, h1.1.symm, h2]
  · simp [x, hE, hb, flip_mono, h1.1.symm, h2, h4]
  · simp [hx, hb, h1, h2]
  · simp [x, hE, hb, flip_mono, adCartan_mono, wA, wB, wK, h1, h3]

end RankOne

end FurtherTheory.ClusterRealisation
