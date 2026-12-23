/-
Two quantum scattering diagrams of one seed have the same theta functions.
-/
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily
import Canon.Lemmas.Cluster.Scattering.LineSum

/-!
# Quantum theta functions do not depend on the scattering diagram

A seed has many quantum scattering diagrams, since walls may be cut into pieces and their functions
into factors.  On every hyperplane the outgoing walls stay behind in the direction `p*(n)`, where
only the initial walls are left.  So two diagrams of one seed have the same functions at the generic
points, and with them the same bends, the same sums over broken lines and the same theta functions.

## Main results

* `Published3.QuantumDiagram.coeff_wallFunctionAt_eq`: the wall functions.
* `Published3.QuantumDiagram.quantumTheta_eq`: the theta functions.
-/

open Cluster Matrix Finset

namespace Published3.QuantumDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*}
  [CommRing k] {𝔇 𝔇' : ScatteringDiagram B k} {q : kˣ}

/-- The exchangeable rows of the matrix of a diagram are skew-symmetric. -/
theorem skew (h : 𝔇.IsQuantumClusterDiagram q) (i j : ex) : B i j = -B j i :=
  let ⟨W, _, _⟩ := h.2.1 i
  W.skew i j

/-- The exponents of different degrees are different. -/
theorem wallExponent_injective (h : 𝔇.IsQuantumClusterDiagram q) :
    Function.Injective (wallExponent B) := by
  intro μ ν hμ
  rcases isEmpty_or_nonempty ex with he | ⟨⟨i⟩⟩
  · exact Subsingleton.elim μ ν
  · obtain ⟨W, _, _⟩ := h.2.1 i
    exact Finsupp.ext fun j => Int.ofNat.inj (congrFun (W.injective hμ) j)

omit [DecidableEq ι] in
/-- The exponent of a degree lies on its hyperplane. -/
theorem intPairing_wallExponent (hB : ∀ i j : ex, B i j = -B j i) (n : ex →₀ ℕ) :
    intPairing (wallNormal n) (fun i => (wallExponent B n i : ℝ)) = 0 := by
  rw [intPairing_intCast, dotProduct_comm, wallExponent_dotProduct_wallNormal hB, Int.cast_zero]

omit [DecidableEq ι] in
/-- Far in the direction of its exponent no outgoing wall is left. -/
theorem eventually_notMem_support (W : Wall B k) (hW : ¬ W.IsIncoming) (y : ι → ℝ) :
    ∀ᶠ T : ℝ in Filter.atTop,
      y + T • (fun i => (wallExponent B W.normal i : ℝ)) ∉ W.support := by
  obtain ⟨S, hS⟩ := W.support_polyhedral
  rw [Wall.IsIncoming, hS] at hW
  obtain ⟨a, ha, hlt⟩ : ∃ a ∈ S, intPairing a (fun i => (wallExponent B W.normal i : ℝ)) < 0 := by
    by_contra! hc
    exact hW ⟨intPairing_wallExponent W.skew W.normal, Set.mem_iInter₂.2 hc⟩
  filter_upwards [Filter.eventually_gt_atTop
    (intPairing a y / -intPairing a fun i => (wallExponent B W.normal i : ℝ))] with T hT hmem
  rw [hS] at hmem
  have h : 0 ≤ intPairing a (y + T • _) := Set.mem_iInter₂.1 hmem.2 a ha
  rw [intPairing_add_right, intPairing_smul_right] at h
  rw [div_lt_iff₀ (neg_pos.2 hlt)] at hT
  linarith

/-- Far along `p*(n)` on its hyperplane a diagram has only walls of every other diagram. -/
theorem exists_wallsAt_subset (h : 𝔇.IsQuantumClusterDiagram q)
    (h' : 𝔇'.IsQuantumClusterDiagram q) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) (y : ι → ℝ)
    (N : ℕ) : ∃ T₀ : ℝ, ∀ T ≥ T₀,
      IsGenericOn (wallNormal n) (y + T • fun i => (wallExponent B n i : ℝ)) →
        𝔇.wallsAt N (y + T • fun i => (wallExponent B n i : ℝ)) ⊆
          𝔇'.wallsAt N (y + T • fun i => (wallExponent B n i : ℝ)) := by
  have hev : ∀ W ∈ (𝔇.finite_nontrivialAt N).toFinset, ∀ᶠ T : ℝ in Filter.atTop,
      W.normal = n → (∀ i : ex, ¬ W.IsInitial i) →
        y + T • (fun i => (wallExponent B n i : ℝ)) ∉ W.support := fun W hW => by
    by_cases hc : W.normal = n ∧ ∀ i : ex, ¬ W.IsInitial i
    · obtain ⟨rfl, hi⟩ := hc
      exact (eventually_notMem_support W (h.2.2 W ((Set.Finite.mem_toFinset _).1 hW).1 hi) y).mono
        fun _ hT _ _ => hT
    · exact .of_forall fun _ h1 h2 => absurd ⟨h1, h2⟩ hc
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 ((Finset.eventually_all _).2 hev)
  refine ⟨T₀, fun T hT hgen W hW => ?_⟩
  obtain ⟨h1, h2, h3⟩ := ScatteringDiagram.mem_wallsAt.1 hW
  obtain ⟨i, hi⟩ : ∃ i : ex, W.IsInitial i := by
    by_contra! hc
    exact hT₀ T hT W ((Set.Finite.mem_toFinset _).2 ⟨h1, h3⟩)
      (hgen.normal_eq hn W.normal_primitive (W.intPairing_eq_zero h2)) hc h2
  obtain ⟨W', hW', hi'⟩ := h'.2.1 i
  obtain rfl : W = W' := by
    obtain ⟨a1, a2, a3⟩ := hi
    obtain ⟨b1, b2, b3⟩ := hi'
    cases W
    cases W'
    simp_all
  exact ScatteringDiagram.mem_wallsAt.2 ⟨hW', h2, h3⟩

/-- At a generic point of a hyperplane two diagrams of a seed have the same function. -/
theorem coeff_wallFunctionAt_eq (h : 𝔇.IsQuantumClusterDiagram q)
    (h' : 𝔇'.IsQuantumClusterDiagram q) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ}
    (hy : IsGenericOn (wallNormal n) y) (j : ℕ) :
    PowerSeries.coeff j (𝔇.wallFunctionAt n y) = PowerSeries.coeff j (𝔇'.wallFunctionAt n y) := by
  refine IsConsistentFamily.map_coeff_eq (φ := RingHom.id k)
    (𝔇.isConsistentFamily_wallFunctionAt (skew h) h.1)
    (𝔇'.isConsistentFamily_wallFunctionAt (skew h) h'.1)
    (fun n i => wallExponent B n i) (intPairing_wallExponent (skew h)) (fun n y hn _ j _ => ?_) hn
    hy j
  obtain ⟨T₁, h₁⟩ := exists_wallsAt_subset h h' hn y (j * n.degree)
  obtain ⟨T₂, h₂⟩ := exists_wallsAt_subset h' h hn y (j * n.degree)
  refine ⟨max T₁ T₂, fun T hT hgen => ?_⟩
  rw [RingHom.id_apply, ScatteringDiagram.wallFunctionAt, ScatteringDiagram.wallFunctionAt,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, ScatteringDiagram.wallProductAt,
    ScatteringDiagram.wallProductAt, (h₁ T (le_of_max_le_left hT) hgen).antisymm
      (h₂ T (le_of_max_le_right hT) hgen)]

/-- The coefficients of a wall factor depend on those of the wall function up to the same degree. -/
theorem coeff_wallFactor_congr {f g : PowerSeries k} {j : ℕ}
    (h : ∀ i ≤ j, PowerSeries.coeff i f = PowerSeries.coeff i g) (s : ℤ) :
    PowerSeries.coeff j (wallFactor q f s) = PowerSeries.coeff j (wallFactor q g s) := by
  have hmk : Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ (j + 1)})
      (wallFactor q f s) = Ideal.Quotient.mk _ (wallFactor q g s) := by
    rw [wallFactor, wallFactor, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)
    refine PowerSeries.X_pow_dvd_iff.2 fun l hl => ?_
    rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, h l (Nat.lt_succ_iff.1 hl),
      sub_self]
  have := PowerSeries.X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 hmk)) j
    j.lt_succ_self
  rwa [map_sub, sub_eq_zero] at this

/-- At a generic point of a hyperplane two diagrams of a seed bend the lines alike. -/
theorem bendCoeff_eq (h : 𝔇.IsQuantumClusterDiagram q) (h' : 𝔇'.IsQuantumClusterDiagram q)
    {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {y : ι → ℝ} (hy : IsGenericOn (wallNormal n) y)
    (m : ι → ℤ) (j : ℕ) : 𝔇.bendCoeff q y n m j = 𝔇'.bendCoeff q y n m j := by
  rw [𝔇.bendCoeff_eq_wallProductAt, 𝔇'.bendCoeff_eq_wallProductAt,
    coeff_wallFactor_congr fun i hi => ?_]
  rw [← 𝔇.coeff_wallFunctionAt hn hy (Nat.mul_le_mul_right _ hi),
    ← 𝔇'.coeff_wallFunctionAt hn hy (Nat.mul_le_mul_right _ hi), coeff_wallFunctionAt_eq h h' hn hy]

/-- The sums over broken lines of two diagrams of a seed agree. -/
theorem lineSum_eq (h : 𝔇.IsQuantumClusterDiagram q) (h' : 𝔇'.IsQuantumClusterDiagram q)
    (m : ι → ℤ) (ν : ex →₀ ℕ) {y : ι → ℝ} (hy : IsArrivalPoint y (m + wallExponent B ν)) :
    𝔇.lineSum q m y ν = 𝔇'.lineSum q m y ν := by
  induction hN : ν.degree using Nat.strong_induction_on generalizing ν y with
  | _ N ih =>
  subst hN
  rw [ScatteringDiagram.lineSum, ScatteringDiagram.lineSum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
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
    rw [ih _ (degree_sub_lt_of_mem_bendDegrees p.2) (ν - p.1.2 • p.1.1) ?_ rfl]
    · rw [bendCoeff_eq h h' hn hgen]
    · refine hy.add_smul hz ?_
      rw [dotProduct_comm, ← wallHeight, ← wallHeight_add_nsmul (skew h) p.1.1 _ p.1.2, add_assoc,
        ← wallExponent_add, tsub_add_cancel_of_le hle]
      exact hp.1
  · rfl

/-- **The theta functions of a seed do not depend on its scattering diagram.** -/
theorem quantumTheta_eq (h : 𝔇.IsQuantumClusterDiagram q) (h' : 𝔇'.IsQuantumClusterDiagram q)
    {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) (m a : ι → ℤ) :
    𝔇.quantumTheta q Q m a = 𝔇'.quantumTheta q Q m a := by
  by_cases hm : m = 0
  · rw [ScatteringDiagram.quantumTheta, ScatteringDiagram.quantumTheta, if_pos hm, if_pos hm]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    rw [ScatteringDiagram.quantumTheta_eq_lineSum (wallExponent_injective h) hQ hm,
      ScatteringDiagram.quantumTheta_eq_lineSum (wallExponent_injective h) hQ hm,
      lineSum_eq h h' m ν (hQ.isArrivalPoint _)]
  · rw [ScatteringDiagram.quantumTheta_eq_zero hm (not_exists.1 ha),
      ScatteringDiagram.quantumTheta_eq_zero hm (not_exists.1 ha)]

end Published3.QuantumDiagram
