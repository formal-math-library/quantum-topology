/-
Quantum scattering diagrams and their theta functions under a change of the ground ring.
-/
import Canon.Lemmas.Cluster.Scattering.FamilyDiagram
import Canon.Lemmas.Cluster.Scattering.FamilyMap
import Canon.Lemmas.Cluster.Scattering.Unscale
import Canon.Lemmas.Links3.Cluster.QuantumDiagramUnique

/-!
# Quantum scattering diagrams over another ground ring

A ring map carries the wall functions of a quantum scattering diagram of a seed to those of one over
the new ground ring.  The bends, the sums over broken lines and the theta functions are carried
along.

## Main results

* `Published3.QuantumDiagram.map_quantumTheta`: the theta functions.
* `Published3.QuantumDiagram.exists_map`: the diagram over the new ground ring.
-/

open Cluster Matrix Finset

namespace Published3.QuantumDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*}
  [CommRing k] {K : Type*} [CommRing K] {φ : k →+* K} {𝔇 : ScatteringDiagram B k}
  {𝔇' : ScatteringDiagram B K} {q : kˣ}

/-- The wall factors are carried along by a ring map. -/
theorem map_wallFactor (φ : k →+* K) (q : kˣ) (f : PowerSeries k) (s : ℤ) :
    PowerSeries.map φ (wallFactor q f s) =
      wallFactor (Units.map φ.toMonoidHom q) (PowerSeries.map φ f) s := by
  rw [wallFactor, wallFactor, map_prod]
  refine Finset.prod_congr rfl fun i _ => PowerSeries.ext fun j => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale,
    PowerSeries.coeff_map, map_mul, map_pow, ← map_zpow]
  rfl

/-- Where the wall functions correspond, so do the bends. -/
theorem map_bendCoeff
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y → ∀ j,
      φ (PowerSeries.coeff j (𝔇.wallFunctionAt n y)) = PowerSeries.coeff j (𝔇'.wallFunctionAt n y))
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y)
    (m : ι → ℤ) (j : ℕ) :
    φ (𝔇.bendCoeff q y n m j) = 𝔇'.bendCoeff (Units.map φ.toMonoidHom q) y n m j := by
  rw [𝔇.bendCoeff_eq_wallProductAt, 𝔇'.bendCoeff_eq_wallProductAt, map_mul, ← map_zpow,
    ← PowerSeries.coeff_map, map_wallFactor]
  refine congrArg (_ * ·) (coeff_wallFactor_congr (fun i hi => ?_) _)
  rw [PowerSeries.coeff_map, ← 𝔇.coeff_wallFunctionAt hn hy (Nat.mul_le_mul_right _ hi),
    ← 𝔇'.coeff_wallFunctionAt hn hy (Nat.mul_le_mul_right _ hi), h n hn y hy]

/-- Where the wall functions correspond, so do the sums over broken lines. -/
theorem map_lineSum (hB : ∀ i j : ex, B i j = -B j i)
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y → ∀ j,
      φ (PowerSeries.coeff j (𝔇.wallFunctionAt n y)) = PowerSeries.coeff j (𝔇'.wallFunctionAt n y))
    (m : ι → ℤ) (ν : ex →₀ ℕ) {y : ι → ℝ} (hy : IsArrivalPoint y (m + wallExponent B ν)) :
    φ (𝔇.lineSum q m y ν) = 𝔇'.lineSum (Units.map φ.toMonoidHom q) m y ν := by
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν y with
  | _ N ih =>
  subst hN
  rw [ScatteringDiagram.lineSum, ScatteringDiagram.lineSum, map_add, apply_ite φ, map_one, map_zero,
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [apply_ite φ, map_zero]
  split_ifs with hp
  · obtain ⟨hj, hn, hle⟩ := mem_bendDegrees.1 p.2
    have hz : intPairing (wallNormal p.1.1)
        (ScatteringDiagram.bendPoint y (m + wallExponent B ν) p.1.1) = 0 := by
      rw [ScatteringDiagram.bendPoint, intPairing_add_right, intPairing_smul_right,
        intPairing_intCast, dotProduct_comm, ← wallHeight,
        div_mul_cancel₀ _ (Int.cast_ne_zero.2 hp.1), add_neg_cancel]
    obtain ⟨c, hc⟩ := hy.exists_isGenericOn_add_smul
      (-intPairing (wallNormal p.1.1) y / (wallHeight p.1.1 (m + wallExponent B ν) : ℝ))
    have hgen : IsGenericOn (wallNormal p.1.1)
        (ScatteringDiagram.bendPoint y (m + wallExponent B ν) p.1.1) :=
      hc.of_intPairing_eq_zero (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hz
    rw [map_mul, ih _ (degree_sub_lt_of_mem_bendDegrees p.2) (ν - p.1.2 • p.1.1) ?_ rfl,
      map_bendCoeff h hn hgen]
    refine hy.add_smul hz ?_
    rw [dotProduct_comm, ← wallHeight, ← wallHeight_add_nsmul hB p.1.1 _ p.1.2, add_assoc,
      ← wallExponent_add, tsub_add_cancel_of_le hle]
    exact hp.1
  · rfl

/-- **Where the wall functions correspond, so do the theta functions.** -/
theorem map_quantumTheta (hB : ∀ i j : ex, B i j = -B j i)
    (hinj : Function.Injective (wallExponent B))
    (h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y → ∀ j,
      φ (PowerSeries.coeff j (𝔇.wallFunctionAt n y)) = PowerSeries.coeff j (𝔇'.wallFunctionAt n y))
    {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (m a : ι → ℤ) :
    φ (𝔇.quantumTheta q Q m a) = 𝔇'.quantumTheta (Units.map φ.toMonoidHom q) Q m a := by
  by_cases hm : m = 0
  · rw [ScatteringDiagram.quantumTheta, ScatteringDiagram.quantumTheta, if_pos hm, if_pos hm,
      apply_ite φ, map_one, map_zero]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [ScatteringDiagram.quantumTheta_eq_lineSum hinj hQ hm,
      ScatteringDiagram.quantumTheta_eq_lineSum hinj hQ hm,
      map_lineSum hB h m ν (hQ.isArrivalPoint _)]
  · rw [ScatteringDiagram.quantumTheta_eq_zero hm (not_exists.1 ha),
      ScatteringDiagram.quantumTheta_eq_zero hm (not_exists.1 ha), map_zero]

/-- Far along `p*(n)` a diagram has no walls on the hyperplane of `n` but initial ones. -/
theorem exists_coeff_wallFunctionAt_eq_zero (h : 𝔇.IsQuantumClusterDiagram q) {n : ex →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) (hunit : ∀ i : ex, n ≠ Finsupp.single i 1) (y : ι → ℝ) {j : ℕ}
    (hj : 0 < j) : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      IsGenericOn (wallNormal n) (y + T • fun i => (wallExponent B n i : ℝ)) →
        PowerSeries.coeff j (𝔇.wallFunctionAt n (y + T • fun i => (wallExponent B n i : ℝ))) =
          0 := by
  have hev : ∀ W ∈ (𝔇.finite_nontrivialAt (j * n.degree)).toFinset, ∀ᶠ T : ℝ in Filter.atTop,
      W.normal = n → y + T • (fun i => (wallExponent B n i : ℝ)) ∉ W.support := fun W hW => by
    by_cases hc : W.normal = n
    · subst hc
      exact (eventually_notMem_support W (h.2.2 W ((Set.Finite.mem_toFinset _).1 hW).1
        fun i hi => hunit i hi.1) y).mono fun _ hT _ => hT
    · exact .of_forall fun _ h1 => absurd h1 hc
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 ((Finset.eventually_all _).2 hev)
  refine ⟨T₀, fun T hT hgen => ?_⟩
  have hempty : 𝔇.wallsAt (j * n.degree) (y + T • fun i => (wallExponent B n i : ℝ)) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun W hW => ?_
    obtain ⟨h1, h2, h3⟩ := ScatteringDiagram.mem_wallsAt.1 hW
    exact hT₀ T hT W ((Set.Finite.mem_toFinset _).2 ⟨h1, h3⟩)
      (hgen.normal_eq hn W.normal_primitive (W.intPairing_eq_zero h2)) h2
  rw [ScatteringDiagram.wallFunctionAt, PowerSeries.coeff_mk, ScatteringDiagram.wallProductAt,
    hempty, Finset.prod_empty, PowerSeries.coeff_one, if_neg hj.ne']

/-- **A ring map carries a quantum scattering diagram to one over the new ground ring.** -/
theorem exists_map (φ : k →+* K) (h𝔇 : 𝔇.IsQuantumClusterDiagram q)
    (hinj : Function.Injective (wallExponent B)) (hB : ∀ i j : ex, B i j = -B j i)
    (hinit : ∀ (i : ex) (y : ι → ℝ), IsGenericOn (wallNormal (Finsupp.single i 1 : ex →₀ ℕ)) y →
      𝔇.wallFunctionAt (Finsupp.single i 1) y = 1 + PowerSeries.X) :
    ∃ 𝔇' : ScatteringDiagram B K, 𝔇'.IsQuantumClusterDiagram (Units.map φ.toMonoidHom q) ∧
      ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y → ∀ j,
        φ (PowerSeries.coeff j (𝔇.wallFunctionAt n y)) =
          PowerSeries.coeff j (𝔇'.wallFunctionAt n y) := by
  have hF := (𝔇.isConsistentFamily_wallFunctionAt hB h𝔇.1).map φ
  obtain ⟨𝔇', hi, ho, hwall⟩ := exists_scatteringDiagram_of_wallFunctions hB hinj
    (fun n y => PowerSeries.map φ (𝔇.wallFunctionAt n y)) (fun n _ y _ => hF.1 n y)
    (fun n hn y y' hy hy' j hs =>
      hF.coeff_eq_of_sign_eq hn hy hy' (fun ν hν => (hs ν hν).symm) le_rfl)
    (fun i y hy => by rw [hinit i y hy, map_add, map_one, PowerSeries.map_X])
    (fun n hn hunit y _ j hj => by
      obtain ⟨T₀, hT₀⟩ := exists_coeff_wallFunctionAt_eq_zero h𝔇 hn hunit y hj
      exact ⟨T₀, fun T hT hgen => by rw [PowerSeries.coeff_map, hT₀ T hT hgen, map_zero]⟩)
  have h : ∀ n : ex →₀ ℕ, Finset.univ.gcd n = 1 → ∀ y : ι → ℝ, IsGenericOn (wallNormal n) y → ∀ j,
      φ (PowerSeries.coeff j (𝔇.wallFunctionAt n y)) =
        PowerSeries.coeff j (𝔇'.wallFunctionAt n y) := fun n hn y hy j => by
    rw [𝔇'.coeff_wallFunctionAt hn hy le_rfl, hwall n hn y hy _ j le_rfl, PowerSeries.coeff_map]
  refine ⟨𝔇', ⟨ScatteringDiagram.isQuantumConsistent_of_isConsistentFamily hB
    (hF.congr (fun n y => 𝔇'.constantCoeff_wallFunctionAt n y) fun n hn y hy j => ?_), hi, ho⟩, h⟩
  rw [PowerSeries.coeff_map, h n hn y hy j]

end Published3.QuantumDiagram
