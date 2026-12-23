/-
Quantum theta functions of a seed by transport and by broken lines.
-/
import Canon.Bridge.Proofs.Cluster.ThetaScattering.Main
import Canon.Lemmas.Cluster.Scattering.PrincipalWall
import Canon.Lemmas.Links3.Cluster.QuantumDiagramMap
import Canon.Lemmas.Links3.Proofs.Cluster.QuantumSeed
import Canon.Published3.Cluster.QuantumThetaFunction

/-!
# Quantum theta functions of a seed

Some proofs find the quantum theta function of an exponent by transport along path ordered products:
its coefficients are integral Laurent polynomials in `v`, taken at the parameter of the seed.  The
official theta function is the one of a quantum scattering diagram over the ground ring of the seed,
a sum over broken lines.

## Main results

* `Published3.Links.QuantumThetaFunction.quantumTheta_apply`: the coefficients of the two.
* `Published3.Links.QuantumThetaFunction.isThetaFunction_iff`: the theta functions of a seed.
-/

open Cluster Matrix Canon.QuantumSeed
open scoped LaurentPolynomial

namespace Published3.Links.QuantumThetaFunction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

section Diagram

variable {B : Matrix ι ex ℤ} {Λ : Matrix ι ι ℤ} {d : ℕ} {k : Type*} [CommRing k] {m : ι → ℤ}

/-- A diagram over the integral Laurent polynomials, carried to the ground ring. -/
private theorem exists_diagram (h : IsScalarCompatible B Λ d) (v : kˣ) :
    ∃ (u : ℤ[T;T⁻¹]ˣ) (𝔇₀ : ScatteringDiagram B ℤ[T;T⁻¹]) (𝔇 : ScatteringDiagram B k),
      (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 ∧ 𝔇₀.IsQuantumClusterDiagram (u ^ d) ∧
      𝔇.IsQuantumClusterDiagram (v ^ d) ∧ ∀ Q : ι → ℝ, IsGenericOn 0 Q → ∀ m a,
        LaurentPolynomial.eval₂ (Int.castRingHom k) v (𝔇₀.quantumTheta (u ^ d) Q m a) =
          𝔇.quantumTheta (v ^ d) Q m a := by
  obtain ⟨u, hu⟩ : ∃ u : ℤ[T;T⁻¹]ˣ, (u : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1 :=
    LaurentPolynomial.isUnit_T 1
  have hq := map_laurentHom_pow hu d
  obtain ⟨𝔇₀, h₀⟩ := h.exists_isQuantumClusterDiagram laurentHom_injective hq
  obtain ⟨g, hg, -⟩ := existsUnique_isScatteringSeries B Λ h.2.1
  have hv : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom k) v).toMonoidHom (u ^ d) =
      v ^ d := by
    rw [map_pow]
    refine congrArg (· ^ d) (Units.ext ?_)
    change LaurentPolynomial.eval₂ (Int.castRingHom k) v u = _
    rw [hu, LaurentPolynomial.eval₂_T, zpow_one]
  obtain ⟨𝔇, h𝔇, hmap⟩ := QuantumDiagram.exists_map
    (LaurentPolynomial.eval₂ (Int.castRingHom k) v) h₀ h.wallExponent_injective h.skew
    fun i y hy => PowerSeries.ext fun j => laurentHom_injective <| by
      rw [𝔇₀.coeff_wallFunctionAt (gcd_single_one i) hy le_rfl,
        h.map_coeff_wallProductAt hg hq h₀ (gcd_single_one i) hy le_rfl,
        h.scatterSeries_single hg i hy.1, ← PowerSeries.coeff_map, map_add (PowerSeries.map _),
        map_one, PowerSeries.map_X]
  rw [hv] at h𝔇
  refine ⟨u, 𝔇₀, 𝔇, hu, h₀, h𝔇, fun Q hQ m a => ?_⟩
  rw [QuantumDiagram.map_quantumTheta h.skew h.wallExponent_injective hmap hQ, hv]

/-- **The coefficients of the official theta function are those of the theta series at the
parameter.** -/
theorem quantumTheta_apply (h : IsScalarCompatible B Λ d) {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]}
    (hP : IsThetaSeries B Λ m fun ν => laurentHom (P ν)) {v : kˣ} {𝔇 : ScatteringDiagram B k}
    (h𝔇 : 𝔇.IsQuantumClusterDiagram (v ^ d)) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q)
    (hpos : ∀ j ∈ ex, 0 < Q j) (ν : ex →₀ ℕ) :
    𝔇.quantumTheta (v ^ d) Q m (m + wallExponent B ν) =
      ((v ^ seriesPairing B Λ ν m : kˣ) : k) *
        LaurentPolynomial.eval₂ (Int.castRingHom k) v (P ν) := by
  obtain ⟨u, 𝔇₀, 𝔇', hu, h₀, h', hmap⟩ := exists_diagram h v
  have h1 : 𝔇₀.quantumTheta (u ^ d) Q m (m + wallExponent B ν) =
      LaurentPolynomial.T (seriesPairing B Λ ν m) * P ν := laurentHom_injective <| by
    rw [h.map_quantumTheta_eq (map_laurentHom_pow hu d) h₀ hP hQ hpos, map_mul,
      LaurentPolynomial.eval₂_T]
  rw [QuantumDiagram.quantumTheta_eq h𝔇 h' hQ, ← hmap Q hQ, h1, map_mul, LaurentPolynomial.eval₂_T]

/-- The theta series of an exponent has integral coefficients. -/
private theorem exists_isThetaSeries (h : IsScalarCompatible B Λ d) (m : ι → ℤ) :
    ∃ P : (ex →₀ ℕ) → ℤ[T;T⁻¹], IsThetaSeries B Λ m fun ν => laurentHom (P ν) := by
  obtain ⟨u, 𝔇, -, hu, h𝔇, -⟩ := exists_diagram h (1 : ℤˣ)
  obtain ⟨P, hP, -⟩ := existsUnique_isThetaSeries B Λ m h.2.1
  obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber ex
  refine ⟨fun ν => LaurentPolynomial.T (-seriesPairing B Λ ν m) *
    𝔇.quantumTheta (u ^ d) Q m (m + wallExponent B ν), ?_⟩
  convert hP using 2 with ν
  rw [map_mul, h.map_quantumTheta_eq (map_laurentHom_pow hu d) h𝔇 hP (.of_linearIndependent hli)
    fun j => pos_of_mem_interior_positiveChamber hQ hli, LaurentPolynomial.eval₂_T, ← mul_assoc,
    ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]

end Diagram

section Seed

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  {S : Canon.QuantumSeed v F ex} {m : ι → ℤ} {x : F}

/-- A seed with one number for all exchangeable indices is a compatible pair with this scalar. -/
private theorem isScalarCompatible {d : ℕ}
    (hd : ∀ (i : ι) (j : ex), (S.Λ * S.B) i j = if i = j then (d : ℤ) else 0) :
    ∃ e : ℕ, IsScalarCompatible S.B S.Λ e ∧ (Nonempty ex → e = d) := by
  rcases isEmpty_or_nonempty ex with he | ⟨⟨j⟩⟩
  · exact ⟨1, ⟨one_pos, S.Λ_skew, fun i j => he.elim j⟩, fun h => (he.elim h.some)⟩
  · obtain ⟨D, hD, hS⟩ := S.compatible
    refine ⟨d, ⟨?_, S.Λ_skew, hd⟩, fun _ => rfl⟩
    have := (hS j j).symm.trans (hd j j)
    rw [if_pos rfl, if_pos rfl] at this
    exact this ▸ hD j

/-- A finite theta series at the parameter of the seed is the theta function of every diagram. -/
private theorem exists_quantumTheta_eq {e : ℕ} (he : IsScalarCompatible S.B S.Λ e)
    {P : (ex →₀ ℕ) → ℤ[T;T⁻¹]} (hP : IsThetaSeries S.B S.Λ m fun ν => laurentHom (P ν))
    {s : Finset (ex →₀ ℕ)} (hs : ∀ ν, ν ∉ s → P ν = 0) {𝔇 : ScatteringDiagram S.B k}
    (h𝔇 : 𝔇.IsQuantumClusterDiagram (v ^ e)) : ∃ θ : (ι → ℤ) →₀ k,
      (∀ Q ∈ interior (positiveChamber ex), LinearIndependent ℚ Q →
        𝔇.quantumTheta (v ^ e) Q m = θ) ∧
      ∑ ν ∈ s, LaurentPolynomial.eval₂ (Int.castRingHom k) v (P ν) •
        (S.M m * S.M (seriesExponent S.B ν)) = Finsupp.linearCombination k S.M θ := by
  have hne : ∀ {μ ν : ex →₀ ℕ}, μ ≠ ν → m + wallExponent S.B μ ≠ m + wallExponent S.B ν :=
    fun hμ h => hμ (he.wallExponent_injective (add_left_cancel h))
  refine ⟨∑ ν ∈ s, Finsupp.single (m + wallExponent S.B ν)
    (((v ^ seriesPairing S.B S.Λ ν m : kˣ) : k) *
      LaurentPolynomial.eval₂ (Int.castRingHom k) v (P ν)), fun Q hQ hli => funext fun a => ?_, ?_⟩
  · rw [Finsupp.finsetSum_apply]
    by_cases ha : ∃ ν : ex →₀ ℕ, a = m + wallExponent S.B ν
    · obtain ⟨ν, rfl⟩ := ha
      rw [quantumTheta_apply he hP h𝔇 (.of_linearIndependent hli)
        (fun j => pos_of_mem_interior_positiveChamber hQ hli) ν]
      by_cases hν : ν ∈ s
      · rw [Finset.sum_eq_single_of_mem ν hν fun μ _ hμ => Finsupp.single_eq_of_ne (hne hμ).symm,
          Finsupp.single_eq_same]
      · rw [hs ν hν, map_zero, mul_zero, Finset.sum_eq_zero fun μ hμ => Finsupp.single_eq_of_ne
          (hne fun h : μ = ν => hν (h ▸ hμ)).symm]
    · rw [Finset.sum_eq_zero fun μ _ => Finsupp.single_eq_of_ne (not_exists.1 ha μ),
        IsScalarCompatible.quantumTheta_eq_zero_of_forall_ne (not_exists.1 ha)]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [Finsupp.linearCombination_single, S.M_mul, smul_smul, mul_comm]
    rfl

/-- Without exchangeable indices the theta functions do not depend on the parameter. -/
private theorem quantumTheta_eq_of_isEmpty [IsEmpty ex] {B : Matrix ι ex ℤ}
    (𝔇 𝔇' : ScatteringDiagram B k) (q q' : kˣ) {Q : ι → ℝ} (hQ : IsGenericOn 0 Q) :
    𝔇.quantumTheta q Q m = 𝔇'.quantumTheta q' Q m := by
  funext a
  by_cases hm : m = 0
  · rw [ScatteringDiagram.quantumTheta, ScatteringDiagram.quantumTheta, if_pos hm, if_pos hm]
  by_cases ha : ∃ ν : ex →₀ ℕ, a = m + wallExponent B ν
  · obtain ⟨ν, rfl⟩ := ha
    have h1 : ∀ (𝔇 : ScatteringDiagram B k) (q : kˣ), 𝔇.lineSum q m Q ν = 1 := fun 𝔇 q => by
      rw [ScatteringDiagram.lineSum, if_pos (Subsingleton.elim ν 0), Finset.sum_eq_zero, add_zero]
      exact fun p _ => absurd (Subsingleton.elim p.1.1 0)
        (ne_zero_of_gcd_eq_one (mem_bendDegrees.1 p.2).2.1)
    have hinj : Function.Injective (wallExponent B) := Function.injective_of_subsingleton _
    rw [ScatteringDiagram.quantumTheta_eq_lineSum hinj hQ hm,
      ScatteringDiagram.quantumTheta_eq_lineSum hinj hQ hm, h1, h1]
  · rw [ScatteringDiagram.quantumTheta_eq_zero hm (not_exists.1 ha),
      ScatteringDiagram.quantumTheta_eq_zero hm (not_exists.1 ha)]

/-- In a seed with one number `d` for all exchangeable indices the theta functions found by
transport are official ones, whatever the parameter is. -/
theorem isThetaFunction_of_transport {d : ℕ}
    (hd : ∀ (i : ι) (j : ex), (S.Λ * S.B) i j = if i = j then (d : ℤ) else 0)
    (h : S.IsThetaFunction m x) : Published3.IsThetaFunction (QuantumSeed.seedEquiv S) m x := by
  obtain ⟨e, he, -⟩ := isScalarCompatible hd
  obtain ⟨s, P, hs, hP, rfl⟩ := h
  obtain ⟨-, -, 𝔇, -, -, h𝔇, -⟩ := exists_diagram he v
  obtain ⟨θ, hθ, hx⟩ := exists_quantumTheta_eq he hP hs h𝔇
  exact ⟨e, 𝔇, θ, he.2.2, h𝔇, hθ, hx⟩

/-- **Quantum theta functions.** Let the parameter `v` satisfy no algebraic equation over `ℤ`.  The
official theta functions of a seed are those found by transport, in the seeds that have one number
`d` for all exchangeable indices, and the other seeds have none. -/
theorem isThetaFunction_iff
    (hv : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom k) v)) :
    Published3.IsThetaFunction (QuantumSeed.seedEquiv S) m x ↔
      (∃ d : ℕ, ∀ (i : ι) (j : ex), (S.Λ * S.B) i j = if i = j then (d : ℤ) else 0) ∧
        S.IsThetaFunction m x := by
  refine ⟨?_, fun ⟨⟨_, hd⟩, h⟩ => isThetaFunction_of_transport hd h⟩
  rintro ⟨d, 𝔇, θ, hd, h𝔇, hθ, rfl⟩
  refine ⟨⟨d, hd⟩, ?_⟩
  obtain ⟨e, he, hed⟩ := isScalarCompatible hd
  obtain ⟨P, hP⟩ := exists_isThetaSeries he m
  obtain ⟨Q, hQ, hli⟩ := exists_mem_interior_positiveChamber ex
  obtain ⟨-, -, 𝔇', -, -, h𝔇', -⟩ := exists_diagram he v
  have hval : 𝔇'.quantumTheta (v ^ e) Q m = θ := by
    rw [← hθ Q hQ hli]
    rcases isEmpty_or_nonempty ex with hex | hex
    · exact quantumTheta_eq_of_isEmpty _ _ _ _ (.of_linearIndependent hli)
    · obtain rfl := hed hex
      exact funext (QuantumDiagram.quantumTheta_eq h𝔇' h𝔇 (.of_linearIndependent hli) m)
  have hs : ∀ ν, ν ∉ θ.support.preimage (fun ν => m + wallExponent S.B ν)
      ((add_right_injective m).comp he.wallExponent_injective).injOn → P ν = 0 := fun ν hν => by
    rw [Finset.mem_preimage, Finsupp.notMem_support_iff, ← hval, quantumTheta_apply he hP h𝔇'
      (.of_linearIndependent hli) fun j => pos_of_mem_interior_positiveChamber hQ hli,
      Units.mul_right_eq_zero] at hν
    exact hv (hν.trans (map_zero _).symm)
  obtain ⟨θ', hθ', hx⟩ := exists_quantumTheta_eq he hP hs h𝔇'
  obtain rfl : θ' = θ := DFunLike.coe_injective ((hθ' Q hQ hli).symm.trans hval)
  exact ⟨_, P, hs, hP, hx.symm⟩

end Seed

end Published3.Links.QuantumThetaFunction
