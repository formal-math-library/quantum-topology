import Canon.Lemmas.Cluster.Scattering.ThetaFamily

/-!
# Series of exponents and theta functions

For a consistent family of wall functions the proofs determine a series for every exponent and base
point by its values far along the exponents (`Cluster.thetaSeries`).  For the wall functions of an
official scattering diagram this is the official theta function
`Cluster.ScatteringDiagram.quantumTheta`, a sum over broken lines that end at the base point.

## Main results

* `Published2.Links.ClusterScattering.quantumTheta_eq_coeff_thetaSeries`: the coefficients agree.
* `Published2.Links.ClusterScattering.quantumTheta_eq_zero_of_forall_ne`: there are no others.
-/

namespace Published2.Links.ClusterScattering

open Cluster ScatteringDiagram Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {k : Type*} [CommRing k]
  {B : Matrix ι ex ℤ} {q : kˣ} {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}

/-- Crossings fix the constant `1`. -/
theorem eventProduct_zero {l : List ((ex →₀ ℕ) × PowerSeries k × SignType)} (hl : IsEventSeq l) :
    eventProduct B q l 0 = 1 := by
  classical
  induction l with
  | nil => rfl
  | cons e l ih =>
    have h : ∀ μ, MvPowerSeries.coeff μ (wallAutomorphism q e.1 e.2.1 e.2.2 0) =
        if μ = 0 then (1 : k) else 0 := fun μ =>
      coeff_wallAutomorphism_of_wallHeight_eq_zero q (hl e List.mem_cons_self).1 _ _
        (zero_dotProduct _) μ
    ext ν
    rw [eventProduct, coeff_crossingComp, Finset.sum_eq_single (0, ν)]
    · rw [h, if_pos rfl, one_mul, wallExponent_zero, add_zero,
        ih fun x hx => hl x (List.mem_cons_of_mem e hx)]
    · rintro ⟨a, b⟩ hp hne
      rw [h, if_neg, zero_mul]
      rintro rfl
      exact hne (Prod.ext rfl ((zero_add b).symm.trans (mem_antidiagonal.1 hp)))
    · simp

/-- The transport of a consistent family fixes the constant `1`. -/
theorem pathTransport_zero (hF : IsConsistentFamily B q F) {a b : ι → ℝ} (ha : IsGenericOn 0 a)
    (hb : IsGenericOn 0 b) : pathTransport B q F a b 0 = 1 := by
  rcases eq_or_ne a b with rfl | hne
  · rw [pathTransport_self]
  obtain ⟨γ, hγ, rfl, rfl, -⟩ := exists_isGenericPath_segment hne ha hb isOpen_univ
    fun _ _ => Set.mem_univ _
  ext ν
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  rw [hF.coeff_pathTransport_eq hγ hne hts le_rfl,
    eventProduct_zero (isEventSeq_crossingEvent hF.1 hts)]

/-- The series of the exponent `0` is the constant `1`. -/
theorem thetaSeries_zero (hF : IsConsistentFamily B q F) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) :
    thetaSeries B q F 0 Q = 1 := by
  classical
  ext ν
  rw [MvPowerSeries.coeff_one]
  change thetaSeed B q F 0 Q ν = _
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ N ih =>
    subst hN
    rw [thetaSeed]
    refine if_congr Iff.rfl rfl (neg_eq_zero.2 (Finset.sum_eq_zero fun p _ => ?_))
    obtain ⟨⟨a, b⟩, hp⟩ := p
    obtain ⟨hp, hb⟩ := Finset.mem_filter.1 hp
    rcases eq_or_ne a 0 with rfl | ha
    · rw [wallExponent_zero, add_zero,
        pathTransport_zero hF hQ (Classical.choose_spec (exists_isFarPoint _ _)).1,
        MvPowerSeries.coeff_one, if_neg hb, mul_zero]
    · have hdeg : a.degree < ν.degree := by
        have h : a + b = ν := mem_antidiagonal.1 hp
        have h' : b.degree ≠ 0 := fun h => hb ((Finsupp.degree_eq_zero_iff b).1 h)
        rw [← h, map_add]
        omega
      rw [ih _ hdeg a rfl, if_neg ha, zero_mul]

variable {𝔇 : ScatteringDiagram B k}

/-- For a consistent scattering diagram with injective `p*`, the coefficient of the official theta
function of the exponent `m` with end point `Q` at `m + p*(ν)` is the coefficient at `ν` of the
series of `m` based at `Q`, for the wall functions of the diagram. -/
theorem quantumTheta_eq_coeff_thetaSeries (hB : ∀ i j : ex, B i j = -B j i)
    (hinj : Function.Injective (wallExponent B)) (h𝔇 : 𝔇.IsQuantumConsistent q) {Q : ι → ℝ}
    (hQ : IsGenericOn 0 Q) (m : ι → ℤ) (ν : ex →₀ ℕ) :
    𝔇.quantumTheta q Q m (m + wallExponent B ν) =
      MvPowerSeries.coeff ν (thetaSeries B q 𝔇.wallFunctionAt m Q) := by
  classical
  have hF := 𝔇.isConsistentFamily_wallFunctionAt hB h𝔇
  rcases eq_or_ne m 0 with rfl | hm
  · rw [thetaSeries_zero hF hQ, quantumTheta, if_pos rfl, zero_add, MvPowerSeries.coeff_one]
    exact if_congr ⟨fun h => hinj (h.trans (wallExponent_zero B).symm), fun h => by
      rw [h, wallExponent_zero]⟩ rfl rfl
  · rw [quantumTheta_eq_lineSum hinj hQ hm, lineSum_eq_coeff_thetaTransport hB hF hQ
      (hQ.isArrivalPoint _) hQ (hQ.isBehind_self _ _), thetaTransport, pathTransport_self,
      crossingComp_one_left]

omit [DecidableEq ι] in
/-- The official theta function of the exponent `m` has no other coefficients. -/
theorem quantumTheta_eq_zero_of_forall_ne {Q : ι → ℝ} {m a : ι → ℤ}
    (ha : ∀ ν : ex →₀ ℕ, a ≠ m + wallExponent B ν) : 𝔇.quantumTheta q Q m a = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [quantumTheta, if_pos rfl, if_neg]
    simpa [wallExponent_zero] using ha 0
  · exact quantumTheta_eq_zero hm ha

end Published2.Links.ClusterScattering
