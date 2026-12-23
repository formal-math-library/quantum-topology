import Canon.Cluster.Scattering.MultiplierTheta
import Canon.Lemmas.Cluster.Scattering.ClusterUnique
import Canon.Lemmas.Cluster.Scattering.LineBrokenLines
import Canon.Lemmas.Cluster.Scattering.Mutation.Walls
import Canon.Lemmas.Cluster.Scattering.NatLineSum

/-!
# Theta functions of fixed data with one exchangeable index

Without multipliers the initial wall alone is a cluster diagram.  Every cluster diagram has its
wall functions at the general points, so a theta function of non-negative height has one term and
one of height `-n < 0` has the binomial coefficients of `(1 + X) ^ n` on the positive side.

* `GarsideBaxter.OneExchangeable.exists_isClusterDiagram`: a cluster diagram exists.
* `GarsideBaxter.OneExchangeable.multiplierTheta_eq`: the theta functions of height at least
  `-1`.
* `GarsideBaxter.OneExchangeable.multiplierTheta_eq_choose`: those of negative height.
-/

open Matrix Finset

namespace GarsideBaxter.OneExchangeable

open Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {e : ex}

/-- Without multipliers the common multiple is one. -/
theorem multiplierLcm_const_one : multiplierLcm (fun _ : ι => (1 : ℕ+)) = 1 :=
  Nat.dvd_one.1 (Finset.lcm_dvd fun _ _ => by simp)

/-- Without multipliers every exponent is one of `M°`. -/
theorem isMultiplierExponent_const_one (m : ι → ℤ) :
    IsMultiplierExponent (fun _ : ι => (1 : ℕ+)) m := fun i => by
  simp [multiplierLcm_const_one]

/-- Without multipliers every matrix is a form of fixed data. -/
theorem hasMultipliers_const_one : HasMultipliers B (fun _ : ι => (1 : ℕ+)) := fun i j => by
  simp [multiplierLcm_const_one]

/-- Without multipliers the rescaling exponents are one. -/
theorem rescaleExponent_const_one (n : ex →₀ ℕ) :
    rescaleExponent (fun _ : ι => (1 : ℕ+)) n = 1 := by
  have h : normalMultiplier (fun _ : ι => (1 : ℕ+)) n = 1 :=
    Nat.dvd_one.1 (Finset.lcm_dvd fun j _ => by simp)
  simp [rescaleExponent, h, multiplierLcm_const_one]

variable (he : ∀ j : ex, j = e)

omit [Fintype ι] in
include he in
/-- A primitive degree is the unit degree. -/
theorem eq_single_of_gcd {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) :
    n = Finsupp.single e 1 := by
  have h : n e = 1 := Nat.dvd_one.1 (hn ▸ Finset.dvd_gcd fun j _ => by rw [he j])
  exact Finsupp.ext fun j => by rw [he j, h, Finsupp.single_eq_same]

omit [Fintype ι] in
include he in
/-- A degree is a multiple of the unit degree. -/
theorem eq_single_apply (ν : ex →₀ ℕ) : ν = Finsupp.single e (ν e) :=
  Finsupp.ext fun j => by rw [he j, Finsupp.single_eq_same]

omit [Fintype ι] in
include he in
/-- The exponent of a degree is a multiple of the column of the index. -/
theorem wallExponent_apply (ν : ex →₀ ℕ) (i : ι) :
    wallExponent B ν i = B i e * (ν e : ℤ) := by
  simp only [wallExponent, mulVec, dotProduct, Function.comp_apply]
  rw [Finset.sum_eq_single e]
  · exact fun j _ hj => absurd (he j) hj
  · exact fun h => absurd (Finset.mem_univ e) h

variable [DecidableEq ι]

include he in
/-- **A cluster diagram of fixed data with one exchangeable index.** -/
theorem exists_isClusterDiagram (h0 : B e e = 0) (hinj : Function.Injective B.mulVec) :
    ∃ (𝔇 : ScatteringDiagram B ℚ) (W : Wall B ℚ), 𝔇.walls = {W} ∧
      W.support = wallHyperplane (Finsupp.single e 1) ∧ W.normal = Finsupp.single e 1 ∧
      W.series = 1 + PowerSeries.X ∧ 𝔇.IsClusterDiagram fun _ => 1 := by
  have hsupp : ∀ n : ex →₀ ℕ, wallHyperplane n = {x : ι → ℝ |
      (Int.cast ∘ wallNormal n : ι → ℝ) ⬝ᵥ x = 0 ∧
        ∀ a ∈ (∅ : Finset (ι → ℝ)), 0 ≤ a ⬝ᵥ x} := fun n => by
    ext x
    simp [wallHyperplane, intPairing]
  let W : Wall B ℚ :=
    { support := wallHyperplane (Finsupp.single e 1)
      normal := Finsupp.single e 1
      series := 1 + PowerSeries.X
      skew := fun i j => by rw [he i, he j, h0, neg_zero]
      injective := hinj
      normal_primitive := gcd_single_one e
      series_constantCoeff := by simp
      support_polyhedral := ⟨∅, by simp⟩
      support_dim := by
        rw [hsupp]
        refine finrank_span_polyhedralCone ?_ _ (p := 0) (by simp) (by simp)
        intro h
        have h1 := congrFun h e
        simp [wallNormal_coe] at h1 }
  let 𝔇 : ScatteringDiagram B ℚ :=
    ⟨{W}, fun N => (Set.finite_singleton W).subset fun _ h => h.1⟩
  refine ⟨𝔇, W, rfl, rfl, rfl, rfl, hasMultipliers_const_one, ?_, fun j => ?_, ?_⟩
  · refine ScatteringDiagram.isConsistent_of_isQuantumConsistent_rescale
      hasMultipliers_const_one ?_
    exact ScatteringDiagram.isQuantumConsistent_of_walls_eq_singleton _ 1
      (W := W.rescale fun _ => 1) (Set.image_singleton ..) rfl
  · exact ⟨W, rfl, by rw [he j]; exact ⟨rfl, rfl, rfl⟩⟩
  · intro W' hW' h
    obtain rfl : W' = W := hW'
    exact absurd ⟨rfl, rfl, rfl⟩ (h e)

variable {𝔇 : ScatteringDiagram B ℚ}

include he in
/-- Every cluster diagram has the function `1 + X` at the general points of the hyperplane. -/
theorem coeff_wallFunctionAt (h : 𝔇.IsClusterDiagram fun _ => 1)
    (hinj : Function.Injective B.mulVec) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal (Finsupp.single e 1 : ex →₀ ℕ)) y) (j : ℕ) :
    PowerSeries.coeff j ((𝔇.rescale fun _ => 1).wallFunctionAt (Finsupp.single e 1) y) =
      PowerSeries.coeff j ((1 : PowerSeries ℚ) + PowerSeries.X) := by
  have h0 : B e e = 0 := by
    have := h.skew e e
    omega
  obtain ⟨𝔇', W, hw, hs, hn, hf, h'⟩ := exists_isClusterDiagram he h0 hinj
  rw [h.coeff_rescale_eq h' (gcd_single_one e) hy j,
    (𝔇'.rescale fun _ => 1).coeff_wallFunctionAt (gcd_single_one e) hy
      (N := j + 1) (by simp)]
  have hN : ∀ N, (W.rescale fun _ => 1).series = (1 : PowerSeries ℚ) + PowerSeries.X ∧
      (0 < N → (W.rescale fun _ => 1).NontrivialAt N) := by
    intro N
    have e1 : (W.rescale fun _ => 1).series = (1 : PowerSeries ℚ) + PowerSeries.X := by
      rw [Wall.rescale_series, rescaleExponent_const_one, ← Nat.cast_one,
        ratPower_natCast W.series_constantCoeff, pow_one, hf]
    refine ⟨e1, fun hN => ⟨1, one_pos, ?_, ?_⟩⟩
    · rw [Wall.rescale_normal, hn]
      simp
      omega
    · rw [e1]
      simp
  have hset : (𝔇'.rescale fun _ => 1).wallsAt (j + 1) y = {W.rescale fun _ => 1} := by
    ext V
    rw [ScatteringDiagram.mem_wallsAt, Finset.mem_singleton]
    refine ⟨fun hV => ?_, fun hV => ?_⟩
    · have := hV.1
      rw [show (𝔇'.rescale fun _ => 1).walls = Wall.rescale (fun _ => 1) '' 𝔇'.walls from rfl,
        hw, Set.image_singleton] at this
      exact this
    · subst hV
      refine ⟨⟨W, by rw [hw]; rfl, rfl⟩, ?_, (hN _).2 (Nat.succ_pos j)⟩
      rw [Wall.rescale_support, hs]
      exact hy.1
  rw [ScatteringDiagram.wallProductAt, hset, Finset.prod_singleton, (hN 1).1]

include he in
/-- The sums over broken lines at an exponent of negative height, or of non-negative height with the
end point on the positive side. -/
theorem lineSum_eq (h : 𝔇.IsClusterDiagram fun _ => 1) (hinj : Function.Injective B.mulVec)
    {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) {p : ι → ℤ} (hp : p e < 0 ∨ 0 ≤ p e ∧ 0 < Q e)
    (ν : ex →₀ ℕ) :
    (𝔇.rescale fun _ => 1).lineSum 1 p Q ν =
      if ν = 0 then 1 else if p e < 0 ∧ 0 < Q e then ((p e).natAbs.choose (ν e) : ℚ) else 0 := by
  classical
  have h0 : B e e = 0 := by
    have := h.skew e e
    omega
  have hz : ∀ n : ex →₀ ℕ, (p + wallExponent B n) e = p e := fun n => by
    rw [Pi.add_apply, wallExponent_apply he, h0, zero_mul, add_zero]
  rw [ScatteringDiagram.lineSum]
  by_cases hν : ν = 0
  · subst hν
    rw [if_pos rfl, if_pos rfl, add_eq_left]
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨hq, hn, hle⟩ := mem_bendDegrees.1 q.2
    have := Finsupp.degree_mono hle
    rw [map_nsmul, smul_eq_mul, map_zero] at this
    exact absurd this (Nat.not_le.2 (Nat.mul_pos hq (degree_pos_of_gcd_eq_one hn)))
  rw [if_neg hν, if_neg hν, zero_add]
  have hpos : 0 < ν e := by
    refine Nat.pos_of_ne_zero fun h => hν ?_
    rw [eq_single_apply he ν, h, Finsupp.single_zero]
  have hterm : ∀ q ∈ bendDegrees ν, q.1 = Finsupp.single e 1 ∧ 0 < q.2 ∧ q.2 ≤ ν e := by
    intro q hq
    obtain ⟨hq2, hn, hle⟩ := mem_bendDegrees.1 hq
    have h1 := eq_single_of_gcd he hn
    refine ⟨h1, hq2, ?_⟩
    simpa [h1] using hle e
  by_cases hs : p e < 0 ∧ 0 < Q e
  swap
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun q _ => if_neg ?_
    rintro ⟨-, hlt⟩
    rw [(hterm q.1 q.2).1, intPairing_wallNormal_single, wallHeight_single, hz] at hlt
    rcases hp with hp | ⟨hp, hQe⟩
    · have : Q e ≤ 0 := not_lt.1 fun hh => hs ⟨hp, hh⟩
      exact absurd hlt (not_lt.2 (div_nonpos_of_nonneg_of_nonpos (by linarith)
        (by exact_mod_cast hp.le)))
    · exact absurd hlt (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (by linarith)
        (by exact_mod_cast hp)))
  obtain ⟨hpe, hQe⟩ := hs
  rw [if_pos (show p e < 0 ∧ 0 < Q e from ⟨hpe, hQe⟩)]
  -- the last bend is at the hyperplane; before it there is none
  set r := p + wallExponent B ν with hr
  set x := ScatteringDiagram.bendPoint Q r (Finsupp.single e 1 : ex →₀ ℕ) with hx
  have hre : r e = p e := hz ν
  have hxe : x e = 0 := by
    rw [hx, ScatteringDiagram.bendPoint, intPairing_wallNormal_single, wallHeight_single, hre]
    have hne : ((p e : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hpe.ne
    field_simp
    simp [hre]; field_simp; ring
  have hxgen : IsGenericOn (wallNormal (Finsupp.single e 1 : ex →₀ ℕ)) x := by
    obtain ⟨n, hn⟩ := (hQ.isArrivalPoint r).exists_isGenericOn_add_smul
      (-intPairing (wallNormal (Finsupp.single e 1 : ex →₀ ℕ)) Q /
        (wallHeight (Finsupp.single e 1 : ex →₀ ℕ) r : ℝ))
    refine hn.of_intPairing_eq_zero
      (wallNormal_ne_zero (ne_zero_of_gcd_eq_one (gcd_single_one e))) ?_
    change intPairing _ x = 0
    rw [intPairing_wallNormal_single, hxe]
  have hinner : ∀ μ : ex →₀ ℕ, (𝔇.rescale fun _ => 1).lineSum 1 p x μ =
      if μ = 0 then 1 else 0 := by
    intro μ
    rw [ScatteringDiagram.lineSum]
    refine add_eq_left.2 (Finset.sum_eq_zero fun q _ => if_neg ?_)
    rintro ⟨-, hlt⟩
    rw [eq_single_of_gcd he (mem_bendDegrees.1 q.2).2.1, intPairing_wallNormal_single, hxe] at hlt
    simp at hlt
  have hcond : ∀ q ∈ bendDegrees ν, wallHeight q.1 r ≠ 0 ∧
      0 < -intPairing (wallNormal q.1) Q / (wallHeight q.1 r : ℝ) := by
    intro q hq
    rw [(hterm q hq).1, intPairing_wallNormal_single, wallHeight_single, hre]
    refine ⟨hpe.ne, ?_⟩
    exact div_pos_of_neg_of_neg (by linarith) (by exact_mod_cast hpe)
  have hmem : ((Finsupp.single e 1 : ex →₀ ℕ), ν e) ∈ bendDegrees ν :=
    mem_bendDegrees.2 ⟨hpos, gcd_single_one e, le_of_eq (by
      conv_rhs => rw [eq_single_apply he ν]
      simp)⟩
  rw [Finset.sum_eq_single ⟨_, hmem⟩]
  · rw [if_pos (hcond _ hmem)]
    change (𝔇.rescale fun _ => 1).lineSum 1 p x (ν - ν e • Finsupp.single e 1) *
      (𝔇.rescale fun _ => 1).bendCoeff 1 x (Finsupp.single e 1)
        (p + wallExponent B (ν - ν e • Finsupp.single e 1)) (ν e) = _
    have hsub : ν - ν e • Finsupp.single e 1 = 0 := by
      refine Finsupp.ext fun j => ?_
      rw [he j]
      simp
    rw [hsub, hinner, if_pos rfl, one_mul, ScatteringDiagram.bendCoeff_eq_wallProductAt, one_zpow,
      Units.val_one, one_mul, wallFactor_one_eq_pow, wallHeight_single, hz]
    have hc := coeff_wallFunctionAt he h hinj hxgen (ν e)
    rw [ScatteringDiagram.wallFunctionAt, PowerSeries.coeff_mk] at hc
    clear hc
    have key : ∀ i ≤ ν e, PowerSeries.coeff i ((𝔇.rescale fun _ => 1).wallProductAt
        (ν e * (Finsupp.single e 1 : ex →₀ ℕ).degree) x) =
        PowerSeries.coeff i ((1 : PowerSeries ℚ) + PowerSeries.X) := fun i hi => by
      rw [← coeff_wallFunctionAt he h hinj hxgen i]
      exact ((𝔇.rescale fun _ => 1).coeff_wallFunctionAt (gcd_single_one e) hxgen
        (Nat.mul_le_mul_right _ hi)).symm
    have tr : PowerSeries.trunc (ν e + 1) ((𝔇.rescale fun _ => 1).wallProductAt
        (ν e * (Finsupp.single e 1 : ex →₀ ℕ).degree) x) =
        PowerSeries.trunc (ν e + 1) ((1 : PowerSeries ℚ) + PowerSeries.X) := by
      ext i
      simp only [PowerSeries.coeff_trunc]
      split_ifs with hi
      exacts [key i (Nat.lt_succ_iff.1 hi), rfl]
    rw [← PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self _), ← PowerSeries.trunc_trunc_pow,
      tr, PowerSeries.trunc_trunc_pow, PowerSeries.coeff_coe_trunc_of_lt (Nat.lt_succ_self _),
      show (1 : PowerSeries ℚ) + PowerSeries.X = ((1 + Polynomial.X : Polynomial ℚ) : PowerSeries ℚ)
        by simp, ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  · intro q _ hq
    rw [if_pos (hcond q.1 q.2)]
    change (𝔇.rescale fun _ => 1).lineSum 1 p _ _ * _ = 0
    rw [(hterm q.1 q.2).1, ← hx, hinner, if_neg, zero_mul]
    intro h
    refine hq (Subtype.ext (Prod.ext (hterm q.1 q.2).1 (le_antisymm (hterm q.1 q.2).2.2 ?_)))
    have h' := congrArg (fun μ : ex →₀ ℕ => μ e) h
    simp only [Finsupp.tsub_apply, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul,
      mul_one, Finsupp.coe_zero, Pi.zero_apply, Nat.sub_eq_zero_iff_le] at h'
    exact h'
  · exact fun h => absurd (Finset.mem_attach _ _) h

include he in
/-- The theta functions of every height with one exchangeable index. -/
theorem multiplierTheta_eq_choose (h : 𝔇.IsClusterDiagram fun _ => 1)
    (hinj : Function.Injective B.mulVec) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) {p : ι → ℤ}
    (hpe : p e < 0) (hQe : 0 < Q e) (a : ι → ℤ) :
    𝔇.multiplierTheta (fun _ => 1) Q p a = ∑ j ∈ Finset.range ((p e).natAbs + 1),
      if a = p + (j : ℤ) • (fun i => B i e) then ((p e).natAbs.choose j : ℚ) else 0 := by
  classical
  have hinj' : Function.Injective (wallExponent B) := fun μ μ' hμ =>
    Finsupp.ext fun j => Int.ofNat.inj (congrFun (hinj hμ) j)
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hpe
  have hw : ∀ j : ℕ, wallExponent B (Finsupp.single e j) = (j : ℤ) • fun i => B i e := fun j => by
    funext i
    rw [wallExponent_apply he]
    simp [mul_comm]
  rw [ScatteringDiagram.multiplierTheta_eq_quantumTheta_rescale hasMultipliers_const_one
    (isMultiplierExponent_const_one p)]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = p + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [ScatteringDiagram.quantumTheta_eq_lineSum hinj' hQ hp0,
      lineSum_eq he h hinj hQ (.inl hpe)]
    simp only [← hw, add_right_inj, hinj'.eq_iff, hpe, hQe, and_self, if_true]
    have hi : ∀ j : ℕ, ν = Finsupp.single e j ↔ ν e = j := fun j =>
      ⟨fun h => by rw [h, Finsupp.single_eq_same], fun h =>
        (eq_single_apply he ν).trans (by rw [h])⟩
    simp only [hi, Finset.sum_ite_eq, Finset.mem_range]
    have hz : ν = 0 ↔ ν e = 0 := by simpa using hi 0
    by_cases h0 : ν e = 0
    · simp [hz.2 h0]
    · rw [if_neg (mt hz.1 h0)]
      split_ifs with hj
      · rfl
      · exact_mod_cast Nat.choose_eq_zero_of_lt (by omega)
  · push Not at ha
    rw [ScatteringDiagram.quantumTheta_eq_zero hp0 ha, Finset.sum_eq_zero fun j _ => if_neg ?_]
    rw [← hw]
    exact ha _

include he in
/-- **The theta functions of fixed data with one exchangeable index.** -/
theorem multiplierTheta_eq (h : 𝔇.IsClusterDiagram fun _ => 1)
    (hinj : Function.Injective B.mulVec) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) {p : ι → ℤ}
    (hp : p e = -1 ∨ 0 ≤ p e ∧ 0 < Q e) (a : ι → ℤ) :
    𝔇.multiplierTheta (fun _ => 1) Q p a =
      (if a = p then 1 else 0) +
        if p e = -1 ∧ 0 < Q e ∧ a = p + (fun i => B i e) then 1 else 0 := by
  classical
  have hinj' : Function.Injective (wallExponent B) := fun μ μ' hμ =>
    Finsupp.ext fun j => Int.ofNat.inj (congrFun (hinj hμ) j)
  by_cases hp0 : p = 0
  · subst hp0
    rw [ScatteringDiagram.multiplierTheta, if_pos rfl, if_neg (c := _ ∧ _) (by simp), add_zero]
  rw [ScatteringDiagram.multiplierTheta_eq_quantumTheta_rescale hasMultipliers_const_one
    (isMultiplierExponent_const_one p)]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = p + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [ScatteringDiagram.quantumTheta_eq_lineSum hinj' hQ hp0,
      lineSum_eq he h hinj hQ (hp.imp_left fun h => by omega)]
    have h1 : p + wallExponent B ν = p ↔ ν = 0 :=
      ⟨fun h => hinj' (by rw [wallExponent_zero]; simpa using h), fun h => by
        rw [h, wallExponent_zero, add_zero]⟩
    have h2 : p + wallExponent B ν = p + (fun i => B i e) ↔ ν = Finsupp.single e 1 := by
      rw [add_right_inj, show (fun i => B i e) = wallExponent B (Finsupp.single e 1) from
        funext fun i => by rw [wallExponent_apply he]; simp, hinj'.eq_iff]
    have h3 : ν = Finsupp.single e 1 ↔ ν e = 1 :=
      ⟨fun h => by rw [h, Finsupp.single_eq_same],
        fun h => (eq_single_apply he ν).trans (by rw [h])⟩
    simp only [h1, h2, h3]
    by_cases hν : ν = 0
    · simp [hν]
    have hpos : ν e ≠ 0 := fun h =>
      hν ((eq_single_apply he ν).trans (by rw [h, Finsupp.single_zero]))
    rcases hp with hp | ⟨hp, -⟩
    · by_cases hQe : 0 < Q e
      · by_cases hj : ν e = 1
        · simp [hν, hp, hQe, hj]
        · simp [hν, hp, hQe, hj, Nat.choose_eq_zero_of_lt (show 1 < ν e by omega)]
      · simp [hν, hQe]
    · simp [hν, show ¬ p e < 0 by omega, show p e ≠ -1 by omega]
  · push Not at ha
    rw [ScatteringDiagram.quantumTheta_eq_zero hp0 ha, if_neg, if_neg, add_zero]
    · rintro ⟨-, -, rfl⟩
      exact ha (Finsupp.single e 1) (funext fun i => by
        rw [Pi.add_apply, Pi.add_apply, wallExponent_apply he]; simp)
    · rintro rfl
      exact ha 0 (by rw [wallExponent_zero, add_zero])

end GarsideBaxter.OneExchangeable
