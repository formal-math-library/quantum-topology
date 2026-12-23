/-
The pairing of the states of quantum mechanics on adjacent intervals.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.PhaseFactor
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Mechanics.StarProduct
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.OrderedTimes

/-!
# Gluing for quantum mechanics

The pairing of the phase factor times `F` and the phase factor times `G` is the phase factor times
the star product `G ⋆ F`.  The star powers of the Hamiltonian multiply, and a time between two
others cuts the increasing sequences of times.  So the pairing of the states on two adjacent
intervals is the state on their union.

## Main results

* `FurtherTheorems.BVBFVGluing.coeff_phaseFactor_mul_starProduct`
* `FurtherTheorems.BVBFVGluing.isMechanicsPairing_mechanicsState`
-/

open MeasureTheory

noncomputable section

namespace FurtherTheorems.BVBFVGluing

open BVBFV

variable {κ : Type} [Fintype κ]

omit [Fintype κ] in
/-- A sum over exponents whose terms without the variable `j` are zero can be shifted. -/
theorem finsum_add_single {M : Type*} [AddCommMonoid M] {f : (κ →₀ ℕ) → M} {j : κ}
    (h : ∀ m, m j = 0 → f m = 0)
    (hfin : (Function.support fun m => f (m + Finsupp.single j 1)).Finite) :
    (Function.support f).Finite ∧ ∑ᶠ m, f m = ∑ᶠ m, f (m + Finsupp.single j 1) := by
  have hrange : Function.support f ⊆ Set.range (· + Finsupp.single j 1) := fun m hm =>
    (exists_eq_add_single fun h0 => hm (h m h0)).imp fun _ => Eq.symm
  refine ⟨(hfin.image (· + Finsupp.single j 1)).subset fun m hm => ?_, ?_⟩
  · obtain ⟨m', rfl⟩ := hrange hm
    exact ⟨m', hm, rfl⟩
  · rw [← finsum_mem_range (add_left_injective _), ← finsum_mem_univ]
    exact finsum_mem_inter_support_eq' _ _ _ fun m hm => ⟨fun _ => hrange hm, fun _ => trivial⟩

/-- The derivative by `qʲ` of the phase factor times `G`. -/
theorem coeff_add_single_phaseFactor_mul (G : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ))
    (m b : κ →₀ ℕ) (j : κ) :
    hbarMonomial Complex.I 1 * (m j + 1) * MvPowerSeries.coeff
        (Finsupp.sumElim (m + Finsupp.single j 1) b) (phaseFactor κ * G.toMvPowerSeries) =
      MvPowerSeries.coeff (Finsupp.sumElim m b)
        (phaseFactor κ * (rightMomentum G j).toMvPowerSeries) := by
  have hderiv : phaseFactor κ * (rightMomentum G j).toMvPowerSeries =
      hbarMonomial Complex.I 1 • MvPowerSeries.pderiv _ (Sum.inl j)
        (phaseFactor κ * G.toMvPowerSeries) := by
    rw [Derivation.leibniz, smul_add, smul_eq_mul, smul_eq_mul, ← mul_smul_comm, ← mul_smul_comm,
      pderiv_phaseFactor, rightMomentum, MvPolynomial.coe_add, MvPolynomial.coe_mul,
      MvPolynomial.coe_X, MvPolynomial.coe_smul, MvPowerSeries.pderiv_coe]
    ring
  rw [hderiv, map_smul, MvPowerSeries.coeff_pderiv, sumElim_add_single_inl, smul_eq_mul,
    Finsupp.sumElim_inl]
  ring

/-- The pairing of the phase factor times `F` and the phase factor times `G` is the phase factor
times `G ⋆ F`. -/
theorem coeff_phaseFactor_mul_starProduct
    (F G : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) (a b : κ →₀ ℕ) :
    let term := fun m : κ →₀ ℕ => hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
      (MvPowerSeries.coeff (Finsupp.sumElim a m) (phaseFactor κ * F.toMvPowerSeries) *
        MvPowerSeries.coeff (Finsupp.sumElim m b) (phaseFactor κ * G.toMvPowerSeries))
    (Function.support term).Finite ∧ MvPowerSeries.coeff (Finsupp.sumElim a b)
      (phaseFactor κ * (starProduct G F).toMvPowerSeries) = ∑ᶠ m, term m := by
  classical
  induction F using MvPolynomial.induction_on generalizing G a b with
  | C c =>
    have hterm (m : κ →₀ ℕ) :
        hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
          (MvPowerSeries.coeff (Finsupp.sumElim a m) (phaseFactor κ *
            (MvPolynomial.C c).toMvPowerSeries) *
          MvPowerSeries.coeff (Finsupp.sumElim m b) (phaseFactor κ * G.toMvPowerSeries)) =
        if m = a then c * MvPowerSeries.coeff (Finsupp.sumElim a b)
          (phaseFactor κ * G.toMvPowerSeries) else 0 := by
      rw [MvPolynomial.coe_C, MvPowerSeries.coeff_mul_C, ← mul_assoc, ← mul_assoc,
        pairingWeight_mul_coeff_phaseFactor]
      split_ifs with h
      · rw [one_mul, h]
      · rw [zero_mul, zero_mul]
    simp only [hterm]
    refine ⟨(Set.finite_singleton a).subset fun m hm => by_contra fun h => hm (if_neg h), ?_⟩
    rw [finsum_eq_single _ a fun m hm => if_neg hm, if_pos rfl, starProduct_C,
      MvPolynomial.coe_smul, mul_smul_comm, map_smul, smul_eq_mul]
  | add F F' hF hF' =>
    obtain ⟨h₁, h₂⟩ := hF G a b
    obtain ⟨h₁', h₂'⟩ := hF' G a b
    simp only [MvPolynomial.coe_add, mul_add, map_add, add_mul, starProduct_add]
    refine ⟨(h₁.union h₁').subset (Function.support_add _ _), ?_⟩
    rw [h₂, h₂']
    exact (finsum_add_distrib h₁ h₁').symm
  | mul_X F j hF =>
    rcases j with j | j
    · simp only [starProduct_mul_position, MvPolynomial.coe_mul, MvPolynomial.coe_X,
        ← mul_assoc (phaseFactor κ)]
      by_cases ha : a j = 0
      · have hzero (m : κ →₀ ℕ) (f : MvPowerSeries (κ ⊕ κ) (LaurentPolynomial ℂ)) :
            MvPowerSeries.coeff (Finsupp.sumElim a m) (f * MvPowerSeries.X (Sum.inl j)) = 0 :=
          coeff_mul_X_eq_zero (n := Finsupp.sumElim a m) (s := Sum.inl j) ha f
        simp only [hzero, zero_mul, mul_zero, finsum_zero, and_true]
        exact Set.finite_empty.subset fun m hm => hm rfl
      · obtain ⟨a, rfl⟩ := exists_eq_add_single ha
        simp only [← sumElim_add_single_inl, coeff_add_single_mul_X]
        exact hF G a b
    · obtain ⟨h₁, h₂⟩ := hF (rightMomentum G j) a b
      have hshift (m : κ →₀ ℕ) :
          hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
            (MvPowerSeries.coeff (Finsupp.sumElim a m) (phaseFactor κ * F.toMvPowerSeries) *
              MvPowerSeries.coeff (Finsupp.sumElim m b) (phaseFactor κ *
                (rightMomentum G j).toMvPowerSeries)) =
          hbarMonomial (∏ i, Complex.I ^ (m + Finsupp.single j 1 : κ →₀ ℕ) i *
              ((m + Finsupp.single j 1 : κ →₀ ℕ) i).factorial) (m + Finsupp.single j 1).degree *
            (MvPowerSeries.coeff (Finsupp.sumElim a (m + Finsupp.single j 1)) (phaseFactor κ *
                (F * MvPolynomial.X (Sum.inr j)).toMvPowerSeries) *
              MvPowerSeries.coeff (Finsupp.sumElim (m + Finsupp.single j 1) b)
                (phaseFactor κ * G.toMvPowerSeries)) := by
        rw [← coeff_add_single_phaseFactor_mul, pairingWeight_add_single, MvPolynomial.coe_mul,
          MvPolynomial.coe_X, ← mul_assoc (phaseFactor κ), ← sumElim_add_single_inr,
          coeff_add_single_mul_X]
        ring
      simp only [hshift] at h₁ h₂
      intro term
      have hzero (m : κ →₀ ℕ) (hm : m j = 0) : term m = 0 := by
        simp only [term]
        rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, ← mul_assoc (phaseFactor κ),
          coeff_mul_X_eq_zero (n := Finsupp.sumElim a m) (s := Sum.inr j) hm, zero_mul, mul_zero]
      obtain ⟨h₃, h₄⟩ := finsum_add_single hzero h₁
      exact ⟨h₃, by rw [h₄, ← h₂, starProduct_mul_momentum]⟩

/-- The constant `1` is a left unit of the star product. -/
theorem one_starProduct (f : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) : starProduct 1 f = f := by
  rw [starProduct_eq_sum f (N := 1) (by rw [MvPolynomial.totalDegree_one]; exact one_pos),
    Finset.sum_range_one, starTerm_zero, one_mul]
  simp [hbarMonomial]

/-- The star powers of `H`. -/
theorem starProduct_iterate (H : MvPolynomial (κ ⊕ κ) (LaurentPolynomial ℂ)) (k l : ℕ) :
    starProduct ((starProduct H)^[k] 1) ((starProduct H)^[l] 1) = (starProduct H)^[k + l] 1 := by
  induction k with
  | zero => rw [Function.iterate_zero, id, one_starProduct, zero_add]
  | succ k ih =>
    rw [Function.iterate_succ_apply', starProduct_assoc, ih, add_right_comm,
      Function.iterate_succ_apply']

/-- The coefficients of the state of quantum mechanics. -/
theorem coeff_mechanicsState (H : MvPolynomial (κ ⊕ κ) ℂ) (t₁ t₂ : ℝ) (a : κ ⊕ κ →₀ ℕ) (k : ℕ) :
    PowerSeries.coeff k (MvPowerSeries.coeff a (mechanicsState H t₁ t₂)) =
      hbarMonomial (Complex.I ^ k * (volume.real
        {s : Fin k → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₁ t₂} : ℂ)) (-k) *
      MvPowerSeries.coeff a (phaseFactor κ *
        ((starProduct (H.map LaurentPolynomial.C))^[k] 1).toMvPowerSeries) := by
  rw [MvPowerSeries.coeff_apply, mechanicsState, PowerSeries.coeff_mk]

/-- **Gluing for quantum mechanics.** The pairing of the states on two adjacent intervals is the
state on their union. -/
theorem isMechanicsPairing_mechanicsState (H : MvPolynomial (κ ⊕ κ) ℂ) {t₁ t₂ t₃ : ℝ}
    (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ t₃) :
    IsMechanicsPairing (mechanicsState H t₁ t₂) (mechanicsState H t₂ t₃)
      (mechanicsState H t₁ t₃) := by
  intro a b k term
  have hterm (m : κ →₀ ℕ) : term m = ∑ p ∈ Finset.antidiagonal k,
      hbarMonomial (Complex.I ^ k * (volume.real
        {s : Fin p.1 → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₁ t₂} * volume.real
        {s : Fin p.2 → ℝ | StrictMono s ∧ ∀ j, s j ∈ Set.Ioo t₂ t₃} : ℝ)) (-k) *
      (hbarMonomial (∏ i, Complex.I ^ m i * (m i).factorial) m.degree *
      (MvPowerSeries.coeff (Finsupp.sumElim a m) (phaseFactor κ *
          ((starProduct (H.map LaurentPolynomial.C))^[p.1] 1).toMvPowerSeries) *
        MvPowerSeries.coeff (Finsupp.sumElim m b) (phaseFactor κ *
          ((starProduct (H.map LaurentPolynomial.C))^[p.2] 1).toMvPowerSeries))) := by
    simp only [term]
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [coeff_mechanicsState, coeff_mechanicsState, mul_mul_mul_comm, hbarMonomial_mul,
      mul_left_comm, ← Finset.mem_antidiagonal.1 hp]
    congr 2
    · push_cast
      ring
    · push_cast
      ring
  have hpair (p : ℕ × ℕ) := coeff_phaseFactor_mul_starProduct
    ((starProduct (H.map LaurentPolynomial.C))^[p.1] 1)
    ((starProduct (H.map LaurentPolynomial.C))^[p.2] 1) a b
  refine ⟨?_, ?_⟩
  · refine ((Finset.antidiagonal k).finite_toSet.biUnion fun p _ => (hpair p).1).subset
      fun m hm => ?_
    rw [Function.mem_support, hterm] at hm
    obtain ⟨p, hp, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    exact Set.mem_biUnion hp (right_ne_zero_of_mul h)
  · rw [finsum_congr hterm, finsum_sum_comm _ _ fun p _ => (hpair p).1.subset fun m hm =>
      right_ne_zero_of_mul hm, coeff_mechanicsState, ← sum_volume_orderedTimes k h₁ h₂,
      Complex.ofReal_sum, Finset.mul_sum, hbarMonomial_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← mul_finsum' _ _ (hpair p).1, ← (hpair p).2, starProduct_iterate, add_comm p.2,
      Finset.mem_antidiagonal.1 hp]

end FurtherTheorems.BVBFVGluing

end
