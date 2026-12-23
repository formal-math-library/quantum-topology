/-
Quantum theta functions of seeds with one exchangeable index.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.OneExchangeable
import Canon.Lemmas.Links3.Cluster.QuantumDiagramUnique

/-!
# Quantum theta functions with one exchangeable index

When only the index `e` is exchangeable, the hyperplane `x e = 0` with the function `1 + X` is a
quantum scattering diagram.  A broken line bends at most once, when it crosses this wall towards
the side on which its exponent is negative.

## Main results

* `Published3.QuantumRankOne.exists_isQuantumClusterDiagram`: the diagram.
* `Published3.QuantumRankOne.quantumTheta_of_nonneg`, `quantumTheta_of_neg`: the theta functions.
-/

open Cluster Matrix Finset GarsideBaxter.OneExchangeable

namespace Published3.QuantumRankOne

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {e : ex} (he : ∀ j : ex, j = e)
  {B : Matrix ι ex ℤ} {k : Type*} [CommRing k] {q : kˣ}

include he

/-- The hyperplane of the exchangeable index is a quantum scattering diagram. -/
theorem exists_isQuantumClusterDiagram (h0 : B e e = 0) (hinj : Function.Injective B.mulVec)
    (q : kˣ) : ∃ (𝔇 : ScatteringDiagram B k) (W : Wall B k), 𝔇.IsQuantumClusterDiagram q ∧
      𝔇.walls = {W} ∧ W.IsInitial e := by
  obtain ⟨-, V, -, hs, hn, -, -⟩ := exists_isClusterDiagram he h0 hinj
  let W : Wall B k := ⟨V.support, V.normal, 1 + PowerSeries.X, V.skew, V.injective,
    V.normal_primitive, by simp, V.support_polyhedral, V.support_dim⟩
  have hW : W.IsInitial e := ⟨hn, hs, rfl⟩
  refine ⟨⟨{W}, fun N => (Set.finite_singleton W).subset fun _ h => h.1⟩, W,
    ⟨ScatteringDiagram.isQuantumConsistent_of_walls_eq_singleton _ q rfl (hs.trans (hn ▸ rfl)),
      fun j => ⟨W, rfl, he j ▸ hW⟩, fun W' hW' h => ?_⟩, rfl, hW⟩
  obtain rfl : W' = W := hW'
  exact absurd hW (h e)

omit he in
/-- At a point of the initial wall, if it is the only one, a monomial of height `s` bends by the
coefficients of its wall factor. -/
theorem bendCoeff_eq {𝔇 : ScatteringDiagram B k} {W : Wall B k} (h : 𝔇.walls = {W})
    (hW : W.IsInitial e) {x : ι → ℝ} (hx : x e = 0) (m : ι → ℤ) {j : ℕ} (hj : 0 < j) :
    𝔇.bendCoeff q x (Finsupp.single e 1) m j = ((q ^ ((j : ℤ) * m e) : kˣ) : k) *
      PowerSeries.coeff j (wallFactor q (1 + PowerSeries.X) (m e)) := by
  nontriviality k
  have hset : 𝔇.wallsAt (j * (Finsupp.single e 1 : ex →₀ ℕ).degree) x = {W} := by
    ext V
    rw [ScatteringDiagram.mem_wallsAt, h, Finset.mem_singleton, Set.mem_singleton_iff]
    refine ⟨fun hV => hV.1, ?_⟩
    rintro rfl
    refine ⟨rfl, ?_, 1, one_pos, ?_, by simp [hW.2.2]⟩
    · rw [hW.2.1]
      exact (intPairing_wallNormal_single e x).trans hx
    · rw [hW.1, one_mul]
      exact Nat.le_mul_of_pos_left _ hj
  rw [𝔇.bendCoeff_eq_wallProductAt, ScatteringDiagram.wallProductAt, hset, Finset.prod_singleton,
    hW.2.2, wallHeight_single]

/-- The sums over broken lines. -/
theorem lineSum_eq {𝔇 : ScatteringDiagram B k} {W : Wall B k} (h : 𝔇.walls = {W})
    (hW : W.IsInitial e) (m : ι → ℤ) (Q : ι → ℝ) (j : ℕ) :
    𝔇.lineSum q m Q (Finsupp.single e j) = (if j = 0 then 1 else 0) +
      if j ≠ 0 ∧ 0 < -Q e / (m e : ℝ) then ((q ^ ((j : ℤ) * m e) : kˣ) : k) *
        PowerSeries.coeff j (wallFactor q (1 + PowerSeries.X) (m e)) else 0 := by
  have hz (n : ex →₀ ℕ) : (m + wallExponent B n) e = m e := by
    have := W.skew e e
    rw [Pi.add_apply, wallExponent_apply he, show B e e = 0 by omega, zero_mul, add_zero]
  have hd {p : (ex →₀ ℕ) × ℕ} (hp : p ∈ bendDegrees (Finsupp.single e j)) :
      p.1 = Finsupp.single e 1 ∧ 0 < p.2 ∧ p.2 ≤ j := by
    obtain ⟨h1, h2, h3⟩ := mem_bendDegrees.1 hp
    have h4 := eq_single_of_gcd he h2
    exact ⟨h4, h1, by simpa [h4] using h3 e⟩
  rw [ScatteringDiagram.lineSum]
  congr 1
  · simp
  split_ifs with hc
  · obtain ⟨hj, hc⟩ := hc
    have hme : m e ≠ 0 := fun h0 => by simp [h0] at hc
    set x := ScatteringDiagram.bendPoint Q (m + wallExponent B (Finsupp.single e j))
      (Finsupp.single e 1 : ex →₀ ℕ) with hx
    have hxe : x e = 0 := by
      have hne : (m e : ℝ) ≠ 0 := Int.cast_ne_zero.2 hme
      rw [hx, ScatteringDiagram.bendPoint, intPairing_wallNormal_single, wallHeight_single, hz,
        Pi.add_apply, Pi.smul_apply, hz, smul_eq_mul, div_mul_cancel₀ _ hne, add_neg_cancel]
    have inner (μ : ex →₀ ℕ) : 𝔇.lineSum q m x μ = if μ = 0 then 1 else 0 := by
      rw [ScatteringDiagram.lineSum]
      refine add_eq_left.2 (Finset.sum_eq_zero fun p _ => if_neg fun hp => ?_)
      have := hp.2
      rw [eq_single_of_gcd he (mem_bendDegrees.1 p.2).2.1, intPairing_wallNormal_single,
        hxe] at this
      simp at this
    have hmem : ((Finsupp.single e 1 : ex →₀ ℕ), j) ∈ bendDegrees (Finsupp.single e j) :=
      mem_bendDegrees.2 ⟨Nat.pos_of_ne_zero hj, gcd_single_one e, by simp⟩
    rw [Finset.sum_eq_single ⟨_, hmem⟩ (fun p _ hp => ?_) fun h => absurd (mem_attach _ _) h,
      if_pos (by
        simpa only [intPairing_wallNormal_single, wallHeight_single, hz] using ⟨hme, hc⟩)]
    · simp only [← hx, inner, Finsupp.smul_single_one, tsub_self, if_true, one_mul]
      rw [bendCoeff_eq h hW hxe _ (Nat.pos_of_ne_zero hj), hz]
    · refine ite_eq_right_iff.2 fun _ => ?_
      rw [(hd p.2).1, ← hx, inner, if_neg, zero_mul]
      intro h0
      refine hp (Subtype.ext (Prod.ext (hd p.2).1 ((hd p.2).2.2.antisymm ?_)))
      have := DFunLike.congr_fun h0 e
      simpa [tsub_eq_zero_iff_le] using this
  · refine Finset.sum_eq_zero fun p _ => if_neg fun hp => hc ⟨?_, ?_⟩
    · have := hd p.2
      omega
    · have := hp.2
      rwa [(hd p.2).1, intPairing_wallNormal_single, wallHeight_single, hz] at this

omit he in
/-- The wall factor of `1 + X` at a monomial of height `s` is a polynomial of degree `|s|`. -/
theorem coeff_wallFactor_eq_zero {s : ℤ} {j : ℕ} (hj : s.natAbs < j) :
    PowerSeries.coeff j (wallFactor q (1 + PowerSeries.X : PowerSeries k) s) = 0 := by
  have h : wallFactor q (1 + PowerSeries.X : PowerSeries k) s =
      ((∏ i ∈ Finset.range s.natAbs, (1 + Polynomial.C (((q ^ (-(SignType.sign s : ℤ) *
        (2 * (i : ℤ) + 1)) : kˣ) : k)) * Polynomial.X) : Polynomial k) : PowerSeries k) := by
    rw [wallFactor, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    simp [PowerSeries.rescale_X]
  rw [h, Polynomial.coeff_coe]
  refine Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
    ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_))
    (by simpa using hj))
  compute_degree

variable {𝔇 : ScatteringDiagram B k} (h : 𝔇.IsQuantumClusterDiagram q) {Q : ι → ℝ}
  (hQ : IsGenericOn 0 Q) {m : ι → ℤ}

include h hQ

/-- The coefficients of the theta functions. -/
theorem quantumTheta_eq (hm : m ≠ 0) (j : ℕ) :
    𝔇.quantumTheta q Q m (m + j • fun i => B i e) = (if j = 0 then 1 else 0) +
      if j ≠ 0 ∧ 0 < -Q e / (m e : ℝ) then ((q ^ ((j : ℤ) * m e) : kˣ) : k) *
        PowerSeries.coeff j (wallFactor q (1 + PowerSeries.X) (m e)) else 0 := by
  obtain ⟨V, -, -⟩ := h.2.1 e
  have h0 := V.skew e e
  obtain ⟨𝔇', W, h', hw, hW⟩ := exists_isQuantumClusterDiagram (k := k) he (by omega) V.injective q
  have hj : (j • fun i => B i e) = wallExponent B (Finsupp.single e j) := funext fun i => by
    rw [wallExponent_apply he]
    simp [mul_comm]
  rw [QuantumDiagram.quantumTheta_eq h h' hQ, hj, ScatteringDiagram.quantumTheta_eq_lineSum
    (QuantumDiagram.wallExponent_injective h) hQ hm, lineSum_eq he hw hW]

/-- The theta functions of the exponents of negative height at the points of the positive side. -/
theorem quantumTheta_of_neg (hm : m e < 0) (hQe : 0 < Q e) :
    𝔇.quantumTheta q Q m = ∑ j ∈ Finset.range ((m e).natAbs + 1),
      Finsupp.single (m + j • fun i => B i e) (((q ^ ((j : ℤ) * m e) : kˣ) : k) *
        PowerSeries.coeff j (wallFactor q (1 + PowerSeries.X) (m e))) := by
  have hm0 : m ≠ 0 := fun h0 => by simp [h0] at hm
  have hw (j : ℕ) : (j • fun i => B i e) = wallExponent B (Finsupp.single e j) := funext fun i => by
    rw [wallExponent_apply he]
    simp [mul_comm]
  have hinj := QuantumDiagram.wallExponent_injective h
  funext a
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [eq_single_apply he ν, ← hw, quantumTheta_eq he h hQ hm0]
    simp only [hw, add_right_inj, hinj.eq_iff, (Finsupp.single_injective e).eq_iff,
      Finset.sum_ite_eq', Finset.mem_range]
    have hc : 0 < -Q e / (m e : ℝ) :=
      div_pos_of_neg_of_neg (neg_lt_zero.2 hQe) (Int.cast_lt_zero.2 hm)
    rcases eq_or_ne (ν e) 0 with h0 | h0
    · simp [h0, wallFactor, map_prod]
    · rw [if_neg h0, if_pos ⟨h0, hc⟩, zero_add]
      split_ifs with hlt
      · rfl
      · rw [coeff_wallFactor_eq_zero (by omega), mul_zero]
  · rw [ScatteringDiagram.quantumTheta_eq_zero hm0 (not_exists.1 ha)]
    exact (Finset.sum_eq_zero fun j _ => if_neg fun hj => ha ⟨_, (hw j ▸ hj).symm⟩).symm

/-- The theta functions of the exponents on the side of the end point are monomials. -/
theorem quantumTheta_of_nonneg (hm : 0 ≤ m e * Q e) :
    𝔇.quantumTheta q Q m = Finsupp.single m 1 := by
  funext a
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [ScatteringDiagram.quantumTheta, if_pos rfl, Finsupp.single_apply]
    simp only [eq_comm]
  have hw (j : ℕ) : (j • fun i => B i e) = wallExponent B (Finsupp.single e j) := funext fun i => by
    rw [wallExponent_apply he]
    simp [mul_comm]
  rw [Finsupp.single_apply]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    have hc : ¬ 0 < -Q e / (m e : ℝ) := fun hc => by
      rcases div_pos_iff.1 hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
    rw [eq_single_apply he ν, ← hw, quantumTheta_eq he h hQ hm0, if_neg (c := _ ∧ _) (hc ·.2),
      add_zero, hw]
    have hz : wallExponent B (0 : ex →₀ ℕ) = 0 := by simp [wallExponent]
    refine if_congr ?_ rfl rfl
    rw [left_eq_add, ← hz, (QuantumDiagram.wallExponent_injective h).eq_iff,
      Finsupp.single_eq_zero]
  · rw [ScatteringDiagram.quantumTheta_eq_zero hm0 (not_exists.1 ha)]
    exact (if_neg fun hj => ha ⟨0, by simp [wallExponent, hj]⟩).symm

/-- At height `-1` there are two broken lines. -/
theorem quantumTheta_of_eq_neg_one (hm : m e = -1) (hQe : 0 < Q e) :
    𝔇.quantumTheta q Q m =
      (Finsupp.single m 1 + Finsupp.single (m + fun i => B i e) 1 : (ι → ℤ) →₀ k) := by
  rw [quantumTheta_of_neg he h hQ (by omega) hQe, hm]
  simp [Finset.sum_range_succ, wallFactor, PowerSeries.rescale_X]

/-- At height `-2` the middle coefficient is a quantum integer. -/
theorem quantumTheta_of_eq_neg_two (hm : m e = -2) (hQe : 0 < Q e) :
    𝔇.quantumTheta q Q m = (Finsupp.single m 1 +
      Finsupp.single (m + fun i => B i e) (((q⁻¹ : kˣ) : k) + q) +
        Finsupp.single (m + 2 • fun i => B i e) 1 : (ι → ℤ) →₀ k) := by
  have hf : wallFactor q (1 + PowerSeries.X : PowerSeries k) (-2) =
      1 + PowerSeries.C ((q : k) + q ^ 3) * PowerSeries.X +
        PowerSeries.C ((q : k) ^ 4) * PowerSeries.X ^ 2 := by
    have h2 : (-2 : ℤ).natAbs = 2 := rfl
    have h3 : (q ^ (3 : ℤ) : kˣ) = q ^ 3 := rfl
    simp only [wallFactor, h2, Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num [PowerSeries.rescale_X, h3]
    ring
  have h1 : ((q ^ (-2 : ℤ) : kˣ) : k) * (q + q ^ 3) = ((q⁻¹ : kˣ) : k) + q := by
    have : q ^ (-2 : ℤ) * q = q⁻¹ ∧ q ^ (-2 : ℤ) * q ^ 3 = q := by
      constructor <;> group
    rw [mul_add, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, this.1, this.2]
  have h4 : ((q ^ (-4 : ℤ) : kˣ) : k) * q ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, show q ^ (-4 : ℤ) * q ^ 4 = 1 by group,
      Units.val_one]
  have c : PowerSeries.coeff 0 (wallFactor q (1 + PowerSeries.X : PowerSeries k) (-2)) = 1 ∧
      PowerSeries.coeff 1 (wallFactor q (1 + PowerSeries.X : PowerSeries k) (-2)) = q + q ^ 3 ∧
      PowerSeries.coeff 2 (wallFactor q (1 + PowerSeries.X : PowerSeries k) (-2)) = q ^ 4 := by
    rw [hf]
    refine ⟨by simp, ?_, ?_⟩ <;>
      rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
        PowerSeries.coeff_X_pow, PowerSeries.coeff_one] <;> norm_num
  rw [quantumTheta_of_neg he h hQ (by omega) hQe, hm, show (-2 : ℤ).natAbs + 1 = 3 from rfl,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, c.1, c.2.1, c.2.2]
  refine congrArg _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_)
  · simp
  · rw [one_smul, Nat.cast_one, one_mul, h1]
  · exact congrArg _ h4

end Published3.QuantumRankOne
