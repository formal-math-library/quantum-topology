import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.Cluster.Scattering.Mutation.Walls
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.OneExchangeable

/-!
# The first bend of a theta function

For fixed data with any exchangeable indices, the coefficient of a theta function one step along
the column of an exchangeable index `e` is decided by the hyperplane of `e` alone: with the end
point on the positive side it is the negative part of the height of the exponent at `e`.

## Main results

* `GarsideBaxter.FirstDegree.lineSum_single`: the sum over broken lines in the degree of `e`.
* `GarsideBaxter.FirstDegree.multiplierTheta_add_column`: the coefficient of the theta function.
-/

open Matrix Finset

namespace GarsideBaxter.FirstDegree

open Cluster

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}

omit [Fintype ι] in
/-- A bend below the degree of `e` is a single bend along `e`. -/
theorem eq_of_mem_bendDegrees_single {e : ex} {q : (ex →₀ ℕ) × ℕ}
    (hq : q ∈ bendDegrees (Finsupp.single e 1)) : q = (Finsupp.single e 1, 1) := by
  obtain ⟨hj, hn, hle⟩ := mem_bendDegrees.1 hq
  have hsum : q.1 e * q.2 ≤ 1 := by simpa [mul_comm] using hle e
  have hoff : ∀ i, i ≠ e → q.1 i = 0 := fun i hi => by
    have h := hle i
    simp [hi] at h
    omega
  have hn' : q.1 e = 1 := Nat.dvd_one.1 (hn ▸ Finset.dvd_gcd fun i _ => by
    rcases eq_or_ne i e with rfl | hi
    · exact dvd_rfl
    · simp [hoff i hi])
  refine Prod.ext (Finsupp.ext fun i => ?_) ?_
  · rcases eq_or_ne i e with rfl | hi
    · simp [hn']
    · simp [hi, hoff i hi]
  · rw [hn', one_mul] at hsum
    change q.2 = 1
    omega

/-- In the degree zero there is only the straight line. -/
theorem lineSum_zero {k : Type*} [CommRing k] (𝔇 : ScatteringDiagram B k) (q : kˣ) (p : ι → ℤ)
    (y : ι → ℝ) : 𝔇.lineSum q p y 0 = 1 := by
  rw [ScatteringDiagram.lineSum, if_pos rfl, add_eq_left]
  refine Finset.sum_eq_zero fun b _ => ?_
  obtain ⟨hj, hn, hle⟩ := mem_bendDegrees.1 b.2
  have := Finsupp.degree_mono hle
  rw [map_nsmul, smul_eq_mul, map_zero] at this
  exact absurd this (Nat.not_le.2 (Nat.mul_pos hj (degree_pos_of_gcd_eq_one hn)))

variable {𝔇 : ScatteringDiagram B ℚ}

/-- The wall product of a cluster diagram on the hyperplane of `e` is `1 + X` up to the first
order. -/
theorem coeff_one_wallProductAt (h : 𝔇.IsClusterDiagram fun _ => 1) (e : ex) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal (Finsupp.single e 1 : ex →₀ ℕ)) y) :
    PowerSeries.coeff 1 ((𝔇.rescale fun _ => 1).wallProductAt
      (1 * (Finsupp.single e 1 : ex →₀ ℕ).degree) y) = 1 := by
  have h1 := (h.isClusterFamily h.skew).series_single e hy
  rw [← (𝔇.rescale fun _ => 1).coeff_wallFunctionAt (gcd_single_one e) hy le_rfl, h1,
    OneExchangeable.multiplierLcm_const_one, show (((1 : ℕ+) : ℕ) : ℚ) / ((1 : ℕ) : ℚ) =
      ((1 : ℕ) : ℚ) by norm_num,
    ratPower_natCast (show PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ) = 1 by
      simp), pow_one]
  simp

/-- **The broken lines that bend once along `e`.** With the end point on the positive side of the
hyperplane of `e` their sum is the negative part of the height of the exponent at `e`. -/
theorem lineSum_single (h : 𝔇.IsClusterDiagram fun _ => 1) (e : ex) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (hQe : 0 < Q e) (p : ι → ℤ) :
    (𝔇.rescale fun _ => 1).lineSum 1 p Q (Finsupp.single e 1) = ((-p e).toNat : ℚ) := by
  classical
  have hne : (Finsupp.single e 1 : ex →₀ ℕ) ≠ 0 := by simp
  have hee : B e e = 0 := by
    have := h.skew e e
    omega
  have hre : (p + wallExponent B (Finsupp.single e 1)) e = p e := by
    rw [Pi.add_apply, add_eq_left]
    simp [wallExponent, mulVec, dotProduct, Finsupp.single_apply, hee]
  rw [ScatteringDiagram.lineSum, if_neg hne, zero_add]
  by_cases hp : p e < 0
  swap
  · rw [Int.toNat_of_nonpos (by omega : -p e ≤ 0), Nat.cast_zero]
    refine Finset.sum_eq_zero fun b _ => if_neg ?_
    rintro ⟨-, hlt⟩
    rw [eq_of_mem_bendDegrees_single b.2] at hlt
    simp only [intPairing_wallNormal_single, wallHeight_single, hre] at hlt
    exact absurd hlt (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by exact_mod_cast not_lt.1 hp)))
  have hmem : ((Finsupp.single e 1 : ex →₀ ℕ), 1) ∈ bendDegrees (Finsupp.single e 1) :=
    mem_bendDegrees.2 ⟨one_pos, gcd_single_one e, by simp⟩
  rw [Finset.sum_eq_single ⟨_, hmem⟩
    (fun b _ hb => absurd (Subtype.ext (eq_of_mem_bendDegrees_single b.2)) hb)
    (fun h' => absurd (Finset.mem_attach _ _) h')]
  set r := p + wallExponent B (Finsupp.single e 1) with hr
  set x := ScatteringDiagram.bendPoint Q r (Finsupp.single e 1 : ex →₀ ℕ) with hx
  have hre' : ((r e : ℤ) : ℝ) ≠ 0 := by
    rw [hre]
    exact_mod_cast hp.ne
  have hxe : x e = 0 := by
    rw [hx, ScatteringDiagram.bendPoint, intPairing_wallNormal_single, wallHeight_single]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hxgen : IsGenericOn (wallNormal (Finsupp.single e 1 : ex →₀ ℕ)) x := by
    obtain ⟨n, hn⟩ := (hQ.isArrivalPoint r).exists_isGenericOn_add_smul
      (-intPairing (wallNormal (Finsupp.single e 1 : ex →₀ ℕ)) Q /
        (wallHeight (Finsupp.single e 1 : ex →₀ ℕ) r : ℝ))
    refine hn.of_intPairing_eq_zero
      (wallNormal_ne_zero (ne_zero_of_gcd_eq_one (gcd_single_one e))) ?_
    change intPairing _ x = 0
    rw [intPairing_wallNormal_single, hxe]
  rw [if_pos]
  · change (𝔇.rescale fun _ => 1).lineSum 1 p x
        (Finsupp.single e 1 - 1 • Finsupp.single e 1) *
      (𝔇.rescale fun _ => 1).bendCoeff 1 x (Finsupp.single e 1)
        (p + wallExponent B (Finsupp.single e 1 - 1 • Finsupp.single e 1)) 1 = _
    rw [one_smul, tsub_self, lineSum_zero, one_mul, wallExponent_zero, add_zero,
      ScatteringDiagram.bendCoeff_eq_wallProductAt, one_zpow, Units.val_one, one_mul,
      wallFactor_one_eq_pow, wallHeight_single, PowerSeries.coeff_one_pow,
      coeff_one_wallProductAt h e hxgen, ScatteringDiagram.wallProductAt, map_prod,
      Finset.prod_eq_one fun W _ => by simpa using W.series_constantCoeff, one_pow, mul_one,
      mul_one, show (p e).natAbs = (-p e).toNat by omega]
  · simp only [intPairing_wallNormal_single, wallHeight_single, hre]
    exact ⟨hp.ne, div_pos_of_neg_of_neg (by linarith) (by exact_mod_cast hp)⟩

/-- **The coefficient of a theta function next to its exponent.** At a general end point on the
positive side of the hyperplane of `e`, the coefficient at the exponent plus the column of `e` is
the negative part of the height of the exponent at `e`. -/
theorem multiplierTheta_add_column (h : 𝔇.IsClusterDiagram fun _ => 1)
    (hinj : Function.Injective B.mulVec) (e : ex) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hQe : 0 < Q e) (p : ι → ℤ) :
    𝔇.multiplierTheta (fun _ => 1) Q p (p + fun i => B i e) = ((-p e).toNat : ℚ) := by
  classical
  have hinj' : Function.Injective (wallExponent B) := fun μ μ' hμ =>
    Finsupp.ext fun j => Int.ofNat.inj (congrFun (hinj hμ) j)
  have hcol : (fun i => B i e) = wallExponent B (Finsupp.single e 1) := funext fun i => by
    simp [wallExponent, mulVec, dotProduct, Finsupp.single_apply]
  rw [hcol]
  by_cases hp0 : p = 0
  · subst hp0
    rw [ScatteringDiagram.multiplierTheta, if_pos rfl, if_neg]
    · simp
    · rw [zero_add, ← wallExponent_zero (B := B), hinj'.eq_iff]
      simp
  rw [ScatteringDiagram.multiplierTheta_eq_quantumTheta_rescale
      OneExchangeable.hasMultipliers_const_one
      (OneExchangeable.isMultiplierExponent_const_one p),
    ScatteringDiagram.quantumTheta_eq_lineSum hinj' hQ hp0, lineSum_single h e hQ hQe]

end GarsideBaxter.FirstDegree
