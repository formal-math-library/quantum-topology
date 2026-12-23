import Canon.Lemmas.FurtherTheorems.KnotsQuivers.PhaseSeries
import Canon.Lemmas.FurtherTheorems.KnotsQuivers.TangleValues
import Canon.Lemmas.QuiverSeries.RibbonSkein.PlatValue

/-!
# The invariants of rational knots in quiver form
-/

open Finset Homfly Homfly.SymColour KnotsQuivers QuiverSeries QuiverSeries.RibbonSkein
open Complex (I)

namespace FurtherTheorems.KnotsQuivers

/-- The first term of a sequence in quiver form has the same value at `a = 1` and `a = -1`. -/
theorem IsPhaseFamily.exists_specialises {R : ℕ → AQField} {c : ZMod 4}
    (hR : IsPhaseFamily 𝔮 (𝔞 ^ 2) (fun _ : Fin 1 => c) fun g => R (g 0)) :
    ∃ y : ℂ, ∀ ε : ℂ, ε ^ 2 = 1 →
      Specialises (MvPolynomial.aeval ![ε, I]) (R 1 * qPochhammerSelf (𝔮 ^ 2) 1) y := by
  obtain ⟨m, x, y, C, -, -, h⟩ := hR.exists_sum
  have hne : qPochhammerSelf (𝔮 ^ 2) 1 ≠ 0 := qPochhammerSelf_ne_zero (fun n hn => by
    rw [← pow_mul]; exact aq_q_pow_ne_one _ (by omega)) 1
  have hw (i : Fin m) : quiverWeight 𝔮 (Pi.single i 1) = (qPochhammerSelf (𝔮 ^ 2) 1)⁻¹ := by
    rw [quiverWeight, Finset.prod_eq_single_of_mem i (mem_univ i) fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, qPochhammerSelf_zero', inv_one], Pi.single_eq_same]
  refine ⟨∑ i, (-I) ^ x i * 1 ^ y i * I ^ C i i, fun ε hε => ?_⟩
  have hX := fun i => Specialises.algebraMap (φ := MvPolynomial.aeval ![ε, I]) (MvPolynomial.X i)
  simp only [MvPolynomial.aeval_X] at hX
  rw [h 1]
  simp only [sum_piAntidiag_one, hw]
  rw [← sum_mul, inv_mul_cancel_right₀ hne]
  refine Specialises.sum _ fun i _ => ?_
  convert (((hX 1).neg.zpow (by simp) (x i)).mul (((hX 0).pow 2).zpow (by simp [hε]) (y i))).mul
    ((hX 1).zpow (by simp) (C i i)) using 1
  · simp [Pi.single_apply]
    rfl
  · simp [hε]

/-- An even Gaussian integer has no odd norm. -/
theorem not_odd_of_norm_eq {v : GaussianInt} (hv : 2 ∣ v) {p : ℕ} (h : ‖(v : ℂ)‖ = p) :
    ¬ Odd p := by
  obtain ⟨w, rfl⟩ := hv
  have h1 : (4 * w.norm : ℤ) = p ^ 2 := by
    have h2 := congrArg (· ^ 2) h
    rw [map_mul, map_ofNat] at h2
    simp only [Complex.norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq] at h2
    rw [← GaussianInt.intCast_real_norm, Complex.normSq_ofNat] at h2
    exact_mod_cast h2
  rw [← Int.odd_coe_nat, Int.not_odd_iff_even, ← Int.even_pow' two_ne_zero, ← h1]
  exact ⟨2 * w.norm, by ring⟩

/-- The invariants of a plat with an odd value are in quiver form. -/
theorem exists_isPhaseFamily {P : ℕ → AQField} {W : List (Fin 3 × Bool)} {e : ℤ}
    (hP : ∀ r, P r = twistFactor 𝔮 𝔞 r ^ e * platSeq 𝔮 𝔞 W r) {p : ℕ} (hp : Odd p) {y : ℂ}
    (hy : ‖y‖ = p) (h1 : Specialises (MvPolynomial.aeval ![1, I]) (P 1) y)
    (h2 : Specialises (MvPolynomial.aeval ![-1, I]) (P 1) y) :
    ∃ c : ZMod 4, IsPhaseFamily 𝔮 (𝔞 ^ 2) (fun _ : Fin 1 => c) fun g =>
      P (g 0) / qPochhammerSelf (𝔮 ^ 2) (g 0) := by
  have hq := aq_q_pow_ne_one
  have hq0 := AQField.q.ne_zero
  have ha := AQField.a.ne_zero
  obtain ⟨p', n, e', g, hg, hW⟩ := isRationalPair_wordCoord (hq := hq) (hq0 := hq0) (ha := ha)
    (W.map reduceLetter)
  have ht : ∀ n, twistFactor 𝔮 𝔞 n ≠ 0 := fun n =>
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hq0)
  have hPX : ∀ r, P r = twistFactor 𝔮 𝔞 r ^ (e + e') * closePair 𝔮 𝔞
      ((crossPerm hq hq0 ^ n * (turnPerm hq hq0 ha)⁻¹) g) r := fun r => by
    rw [hP, platSeq, ← closePair_pairCoord, hW, Equiv.Perm.mul_apply (twistPerm hq0 ha ^ e'),
      closePair_twistPerm_zpow, zpow_add₀ (ht r), mul_assoc]
  have ht1 : twistFactor 𝔮 𝔞 1 = 𝔞 := by simp [twistFactor]
  have hodd : Odd (p' + n) := by
    by_contra hev
    rw [Int.not_odd_iff_even] at hev
    obtain ⟨v, hv, hv'⟩ := (((hg.hasEvenValue hq hq0 ha).turnPerm_inv hq hq0 ha).crossPerm_zpow
      hq hq0 n).closure hev
    have h3 : Specialises (MvPolynomial.aeval ![1, I]) (P 1) v := by
      rw [hPX, ht1]
      simpa using (specialises_a_one.zpow one_ne_zero (e + e')).mul hv'
    exact not_odd_of_norm_eq hv (h1.unique h3 ▸ hy) hp
  obtain ⟨E, c, hF⟩ := (hg.isForm hq hq0 ha).2 n hodd
  have hne : ∀ n, qPochhammerSelf (𝔮 ^ 2) n ≠ 0 := qPochhammerSelf_ne_zero (sq_pow_ne_one_of hq)
  set R : ℕ → AQField := fun r => twistFactor 𝔮 𝔞 r ^ E * (closePair 𝔮 𝔞
    ((crossPerm hq hq0 ^ n * (turnPerm hq hq0 ha)⁻¹) g) r / qPochhammerSelf (𝔮 ^ 2) r)
  have hPR : ∀ r, P r / qPochhammerSelf (𝔮 ^ 2) r = twistFactor 𝔮 𝔞 r ^ (e + e' - E) * R r :=
    fun r => by
      rw [hPX, zpow_sub₀ (ht r)]
      have := zpow_ne_zero E (ht r)
      simp only [R]
      field_simp
  obtain ⟨z, hz⟩ := hF.exists_specialises (R := R)
  have hP1 : P 1 = 𝔞 ^ (e + e' - E) * (R 1 * qPochhammerSelf (𝔮 ^ 2) 1) := by
    rw [← mul_assoc, ← ht1, ← hPR, div_mul_cancel₀ _ (hne 1)]
  have hval : ∀ ε : ℂ, ε ^ 2 = 1 → Specialises (MvPolynomial.aeval ![ε, I]) (P 1)
      (ε ^ (e + e' - E) * z) := fun ε hε => by
    have hX := Specialises.algebraMap (φ := MvPolynomial.aeval ![ε, I]) (MvPolynomial.X 0)
    rw [MvPolynomial.aeval_X] at hX
    rw [hP1]
    exact (hX.zpow (fun h : ε = 0 => by simp [h] at hε) _).mul (hz ε hε)
  have hE : Even (e + e' - E) := by
    by_contra ho
    rw [Int.not_even_iff_odd] at ho
    have h3 := h1.unique (hval 1 (one_pow 2))
    have h4 := h2.unique (hval (-1) (by norm_num))
    rw [one_zpow, one_mul] at h3
    rw [ho.neg_one_zpow, ← h3] at h4
    have h5 : y = 0 := by linear_combination h4 / 2
    rw [h5, norm_zero] at hy
    rw [Nat.cast_eq_zero.1 hy.symm] at hp
    exact absurd hp (by decide)
  obtain ⟨k, hk⟩ := hE.two_dvd
  refine ⟨c, ?_⟩
  convert (hF.monomial_mul hq0 (pow_ne_zero 2 ha) (isPhaseMonomial_twist hq0 univ k)).congr
    (add_zero _) using 2 with g'
  rw [hPR, hk, Fin.sum_univ_one]

end FurtherTheorems.KnotsQuivers
