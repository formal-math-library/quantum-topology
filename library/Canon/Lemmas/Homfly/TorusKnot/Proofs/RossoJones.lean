/-
The formula of Rosso and Jones as the coloured invariant of the torus knot.
-/
import Canon.Homfly.TorusKnotExpansion
import Canon.Lemmas.LowDimensionalTopology.UnknotRecursion.Recursion
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Schur
import Canon.Lemmas.Homfly.TorusKnot.Proofs.SatelliteValue
import Canon.Lemmas.Homfly.TorusKnot.Proofs.TorusFraming
import Canon.Lemmas.Homfly.TorusKnot.QuantumDimension
import Canon.Lemmas.Homfly.TorusPlethysm.Basis
import Canon.Lemmas.SkeinStructure.EllipticHall.RayMap

/-!
# The formula of Rosso and Jones

* `Homfly.TorusKnot.isColouredInvariant_iff_eq_colouredTorusKnot`: the series `colouredTorusKnot P Q
  l R` is the coloured HOMFLY-PT invariant of the torus knot `T(P, Q)` with the framing `P Q`.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction

/-- The Adams operation over the rationals is the one of the symmetric functions over the
integers. -/
theorem adams_map {P : ℕ} {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (h : IsPowerSumPlethysm P ψ) (f : MvPolynomial ℕ ℤ) :
    adams P (MvPolynomial.map (Int.castRingHom ℚ) f) =
      MvPolynomial.map (Int.castRingHom ℚ) (ψ f) := by
  set φ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℚ := MvPolynomial.map (Int.castRingHom ℚ) with hφ
  let χ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPolynomial ℕ ℚ :=
    MvPolynomial.aeval fun j => φ (ψ (MvPolynomial.X j))
  have hagree : ∀ g, χ (φ g) = φ (ψ g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp [χ, hφ]
    | add a b ha hb => simp [ha, hb]
    | mul_X a j ha => simp [χ, hφ] at ha ⊢; simp [ha]
  have hχ : adams P = χ := SkeinStructure.algHom_ext_powerSum fun k hk => by
    rw [← SkeinStructure.map_powerSum_ringHom (Int.castRingHom ℚ), ← hφ, hagree, h k hk, hφ,
      SkeinStructure.map_powerSum_ringHom, SkeinStructure.map_powerSum_ringHom]
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact specializePowerSum_apply_powerSum _ j
  rw [hχ, hagree]

/-- The coefficients of the Adams operation are those over the integers. -/
theorem adamsCoefficient_eq {P : ℕ} {ψ : MvPolynomial ℕ ℤ →+* MvPolynomial ℕ ℤ}
    (h : IsPowerSumPlethysm P ψ) {R : YoungDiagram} {c : YoungDiagram →₀ ℤ}
    (hc : ψ (schur ℤ R) = c.sum fun μ a => a • schur ℤ μ) :
    adamsCoefficient P R = c.mapRange (Int.cast : ℤ → ℚ) Int.cast_zero := by
  have e := adams_map h (schur ℤ R)
  rw [TorusPlethysm.map_schur_coeff, hc, map_finsuppSum] at e
  rw [adamsCoefficient, e, ← (schurBasis ℚ).repr_linearCombination (c.mapRange _ _),
    Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun μ (a : ℚ) => a • schurBasis ℚ μ) fun μ => zero_smul ℚ _]
  refine congrArg _ (Finsupp.sum_congr fun μ _ => ?_)
  rw [map_zsmul, TorusPlethysm.map_schur_coeff, schurBasis_apply, Int.cast_smul_eq_zsmul]

/-- The product over hooks and contents at `q^(1/2)` is the quantum dimension. -/
theorem hookContent_halfUnit {l : ℂˣ} {L : (LaurentSeries ℂ)ˣ}
    (hL : (L : LaurentSeries ℂ) = HahnSeries.C (l : ℂ)) (V : YoungDiagram) :
    LowDimensionalTopology.hookContent halfUnit L V = quantumDimension l V := by
  refine Finset.prod_congr rfl fun c _ => ?_
  have hq : ∀ m : ℤ, ((halfUnit ^ m : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      qPow ((m : ℂ) / 2) := fun m => by
    rw [halfUnit_zpow, halfPow, expPow_eq_qPow, Rat.smul_def]
    congr 1
    push_cast
    ring
  have hL2 : ((L⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = HahnSeries.C ((l⁻¹ : ℂˣ) : ℂ) := by
    rw [← (Units.ext hL.symm : Units.map (HahnSeries.C : ℂ →+* LaurentSeries ℂ).toMonoidHom l = L)]
    rfl
  rw [bracket, bracket, zpow_one, zpow_neg_one, mul_inv_rev, ← zpow_neg, Units.val_mul,
    Units.val_mul, hL, hL2, hq, hq, hq, hq]
  push_cast
  ring_nf

/-- A framed knot has at most one invariant over a field. -/
theorem isColouredInvariant_unique {F : Type*} [Field F] {v s : Fˣ}
    (hz : (s : F) - ((s⁻¹ : Fˣ) : F) ≠ 0) {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    {μ : YoungDiagram} {c c' : F} (h : SkeinCount.IsColouredInvariant v s K μ c)
    (h' : SkeinCount.IsColouredInvariant v s K μ c') : c = c' := by
  obtain ⟨E, hE, W, hW, e⟩ := h
  obtain ⟨E', hE', W', hW', e'⟩ := h'
  obtain rfl := SkeinCount.isIdempotentClosure_unique hW hW'
  rw [hE.pushMap_eq hE', e'] at e
  have := congrArg (planeValue 1 v hz.isUnit) e
  rwa [map_smul, map_smul, planeValue_empty, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    eq_comm] at this

/-- Isotopic framed knots have the same invariants. -/
theorem isColouredInvariant_of_isotopicB {R : Type*} [CommRing R] {v s : Rˣ}
    {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} (h : K.IsotopicB K') {μ : YoungDiagram}
    {c : R} (hc : SkeinCount.IsColouredInvariant v s K μ c) :
    SkeinCount.IsColouredInvariant v s K' μ c := by
  obtain ⟨E, hE, W, hW, e⟩ := hc
  obtain ⟨E', hE'⟩ := exists_isTubularFamily K'
  exact ⟨E', hE', W, hW, by rw [← e, hE.pushMap_eq_of_isotopicB hE' h]⟩

/-- **The formula of Rosso and Jones.**  For coprime `P > 0` and `Q` the series `colouredTorusKnot P
Q l R` is the coloured HOMFLY-PT invariant of the torus knot `T(P, Q)` with the framing `P Q`, where
a positive curl is the factor `l` and `s = q^(1/2)`. -/
theorem isColouredInvariant_iff_eq_colouredTorusKnot {P Q : ℕ} (hP : 0 < P)
    (h : Int.gcd P Q = 1) (l : ℂˣ) {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : K.toLink.toSphere.IsotopicB (Knot.torusKnot P Q h))
    (hf : K.IsSelfLinkingNumber (P * Q)) {v s : (LaurentSeries ℂ)ˣ}
    (hv : ((v⁻¹ : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) = HahnSeries.C (l : ℂ))
    (hs : (s : LaurentSeries ℂ) = qPow (1 / 2)) (R : YoungDiagram) {c : LaurentSeries ℂ} :
    SkeinCount.IsColouredInvariant v s K R c ↔ c = colouredTorusKnot P Q l R := by
  have hP' : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hP.ne'
  let w : (LaurentSeries ℂ)ˣ := ⟨expPow (1 / (2 * P) : ℂ), expPow (-(1 / (2 * P)) : ℂ),
    by rw [← expPow_add, add_neg_cancel, expPow_zero],
    by rw [← expPow_add, neg_add_cancel, expPow_zero]⟩
  have hwk (k : ℤ) : ((w ^ k : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
      qPow ((k : ℂ) * (1 / (2 * P))) := by
    obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, Int.cast_natCast]
      exact expPow_pow _ j
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Int.cast_neg,
        Int.cast_natCast, neg_mul_comm]
      exact expPow_pow _ j
  have hwP : w ^ P = s := Units.ext <| by
    rw [← zpow_natCast, hwk, hs, Int.cast_natCast]
    congr 1
    field_simp
  have hsh : s = halfUnit := Units.ext <| by
    rw [hs, ← zpow_one halfUnit, halfUnit_zpow, halfPow, expPow_eq_qPow, Rat.smul_def]
    congr 1
    push_cast
    ring
  have hw (r : ℕ) : w ^ (2 * P * (r + 1)) ≠ 1 := fun e => by
    refine halfUnit_zpow_ne_one (m := 2 * (r + 1)) (by omega) ?_
    rw [mul_comm 2 P, mul_assoc, pow_mul, hwP, hsh] at e
    exact_mod_cast e
  have hE := Annulus.isTorusKnotTube_torusTube hP (Int.isCoprime_iff_gcd_eq_one.2 h)
  obtain ⟨L, hL, hKL⟩ := Annulus.IsTorusKnotTube.exists_isTubularFamily hP h hE hK hf
  obtain ⟨a, ha, hval⟩ := isColouredInvariant_of_isTorusKnotTube hP h (v := v) hw hL hE R
  obtain ⟨ψ, hψ, -⟩ := existsUnique_isPowerSumPlethysm hP
  have key : SkeinCount.IsColouredInvariant v s K R (colouredTorusKnot P Q l R) := by
    have h1 := isColouredInvariant_of_isotopicB hKL.symm hval
    rw [hwP] at h1
    refine Eq.mp (congrArg (SkeinCount.IsColouredInvariant v s K R) ?_) h1
    rw [colouredTorusKnot, adamsCoefficient_eq hψ (ha ψ hψ),
      Finsupp.sum_mapRange_index fun V => by simp]
    refine Finsupp.sum_congr fun V _ => ?_
    have hvk : ((v ^ (-((Q : ℤ) * R.cells.card)) : (LaurentSeries ℂ)ˣ) : LaurentSeries ℂ) =
        HahnSeries.C ((l : ℂ) ^ (Q * R.cells.card)) := by
      rw [zpow_neg, ← inv_zpow, ← Nat.cast_mul, zpow_natCast, Units.val_pow_eq_pow_val, hv, map_pow]
    rw [hsh, hookContent_halfUnit hv, GromovWitten.two_mul_contentSum, Units.val_mul, hvk, hwk,
      map_mul, ← mul_assoc]
    congr 3
    push_cast
    ring
  refine ⟨fun h1 => isColouredInvariant_unique ?_ h1 key, fun h1 => h1 ▸ key⟩
  rw [sub_ne_zero, hsh]
  intro e
  refine halfUnit_zpow_ne_one two_ne_zero ?_
  rw [zpow_two]
  nth_rewrite 1 [Units.ext e]
  exact inv_mul_cancel _

end Homfly.TorusKnot
