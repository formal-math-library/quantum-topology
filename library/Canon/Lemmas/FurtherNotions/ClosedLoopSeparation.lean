/-
The separation formula for closed loops that may cross themselves.
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.SeparationFormula
import Canon.Lemmas.MarkedSurface.BandGraph.LoopPathExists

/-!
# The separation formula for closed loops

A closed loop that does not contract, a bracelet for example, has as its element a polynomial in
`ŷ j = y j * ∏ x i ^ b i j`, with constant term one, times a monomial, divided by the value of the
polynomial at `y` in the semifield. So for principal coefficients one term is free of coefficients.

## Main results

* `FurtherNotions.exists_isLoopElement_separation`: the formula.
* `FurtherNotions.eq_one_of_constantCoeff`: for principal coefficients the divisor is one.
-/

open ClusterAlgebra Cluster FurtherTheory MarkedSurface
open scoped Classical ContDiff Manifold

noncomputable section

namespace FurtherNotions

universe u v

/-- A polynomial with constant term one has the value one at the generators of a tropical
semifield. -/
theorem eq_one_of_constantCoeff {P : Type*} [CoefficientSemifield P] {n : ℕ} {y : Fin n → P}
    (hy : IsTropicalSemifield y) {Φ : MvPolynomial (Fin n) ℕ} (hΦ : Φ.constantCoeff = 1) {s : P}
    (hs : (s : WithZero P) =
      ∑ e ∈ Φ.support, Φ.coeff e • ((∏ i, y i ^ e i : P) : WithZero P)) : s = 1 := by
  -- one summand for each monomial, counted with its coefficient
  have h0 : Φ.coeff 0 = 1 := hΦ
  have hmem : (⟨0, ⟨0, h0 ▸ one_pos⟩⟩ : Σ e, Fin (Φ.coeff e)) ∈
      Φ.support.sigma fun _ => Finset.univ := by simp [h0]
  have key := sum_coe_eq_one hy (fun a : Σ _ : Fin n, ℕ => a.1)
    (J := fun b : Σ e, Fin (Φ.coeff e) => Finset.univ.sigma fun i => Finset.range (b.1 i)) hmem
    (by simp)
  refine WithZero.coe_inj.1 (hs.trans (Eq.trans ?_ key))
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Finset.prod_sigma]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}

/-- **The separation formula for closed loops.** For all coefficients the element of a closed loop
that does not contract is `Φ(ŷ) * x ^ g` over the value of `Φ` at `y` in the semifield, for one
polynomial `Φ` with constant term one and one tuple `g` of exponents. -/
theorem exists_isLoopElement_separation (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (R : Realisation o T) {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hζ : ¬ ζ.Nullhomotopic) :
    ∃ (Φ : MvPolynomial (Fin n) ℕ) (g : Fin n → ℤ), Φ.constantCoeff = 1 ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
        (S₀ : SemifieldSeed P F (Fin n)), S₀.B = R.matrix → ∃ s : P,
        (s : WithZero P) =
            ∑ e ∈ Φ.support, Φ.coeff e • ((∏ i, S₀.y i ^ e i : P) : WithZero P) ∧
          IsLoopElement R S₀ ζ 0
            (Φ.aeval (fun j => SemifieldSeed.coeff (S₀.y j) * ∏ i, S₀.x i ^ S₀.B i j) /
              SemifieldSeed.coeff s * ∏ i, S₀.x i ^ g i) := by
  obtain ⟨d, q, η, hη, hf⟩ := R.exists_followsLoop_of_not_nullhomotopic hζ
  have hq : q.IsLoopCrossingSequence ζ := ⟨⟨η, hη, hf⟩, fun d' q' ⟨η', hη', hf'⟩ =>
    (hf.length_eq hf' (hη.symm.trans hη')).le⟩
  have hcl := hq.isClosed
  have hd : 0 < d := hcl.1
  obtain ⟨Pmin, hmin, -⟩ := q.existsUnique_isMinimalMatching hd
  choose! J hJ using fun Q (hQ : q.IsPerfectMatching Q) =>
    (q.existsUnique_isHeightSet hmin hQ).exists
  have hmem : ∀ Q ∈ q.goodMatchings, q.IsPerfectMatching Q := fun Q hQ => by
    simpa [CrossingPath.perfectMatchings] using (q.mem_goodMatchings.1 hQ).1
  have hgood := minimal_mem_goodMatchings q hcl hmin
  refine ⟨heightPolynomial q q.goodMatchings J,
    q.matchingExponent Pmin - q.crossedExponent - CrossingPath.labelExponent (q.cutLabel hd),
    constantCoeff_heightPolynomial q hgood (heightSet_minimal q hmin (hJ _ hmin.1))
      fun Q hQ hne => heightSet_nonempty q (hJ Q (hmem Q hQ)) hne,
    fun {_ _ F _ _} S₀ hB => ?_⟩
  obtain ⟨s, hs⟩ := exists_coe_eq_sum_heightPolynomial q S₀.y J ⟨Pmin, hgood⟩
  refine ⟨s, hs, hbd, Or.inr ⟨d, q, Pmin, J, s, hq, hmin,
    fun Q hQ => hJ Q (hmem Q hQ), hs.trans (sum_heightPolynomial q _ _ _), ?_⟩⟩
  have hx := S₀.algebraicIndependent.ne_zero
  have hs0 : SemifieldSeed.coeff s ≠ (0 : F) := ((Group.isUnit s).map _).ne_zero
  set u := Sum.elim S₀.x (fun _ => (1 : F)) (q.cutLabel hd) with hu
  have hu0 : u ≠ 0 := by rw [hu]; cases q.cutLabel hd <;> simp [hx]
  have hcut : ∏ a, S₀.x a ^ CrossingPath.labelExponent (q.cutLabel hd) a = u := by
    rw [hu]; cases q.cutLabel hd <;> simp [CrossingPath.labelExponent, Finset.prod_ite_eq]
  have hw : ∀ Q ∈ q.goodMatchings,
      q.goodWeight hq.isClosed S₀.x Q * u = q.matchingWeight S₀.x Q := fun Q hQ =>
    q.goodWeight_mul_cut hq.isClosed S₀.x (q.mem_goodMatchings.1 hQ).2
  rw [sum_coeff_mul_eq q S₀ hB (q.goodWeight hq.isClosed S₀.x Pmin) fun Q hQ =>
    mul_right_cancel₀ hu0 ?_]
  · have h := (prod_mul_prod_zpow_sub q S₀ Pmin).trans (hw Pmin hgood).symm
    have h' : ∏ i, S₀.x i ^ (q.matchingExponent Pmin - q.crossedExponent) i =
        (∏ i, S₀.x i ^ (q.matchingExponent Pmin - q.crossedExponent -
          CrossingPath.labelExponent (q.cutLabel hd)) i) * u := by
      rw [← hcut, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun a _ => by rw [← zpow_add₀ (hx a)]; simp
    rw [h', ← mul_assoc] at h
    rw [← mul_right_cancel₀ hu0 h]
    field_simp
  · rw [mul_right_comm, hw Q hQ, hw Pmin hgood]
    exact matchingWeight_eq_mul_prod q hbd hd hmin (hmem Q hQ) (hJ Q (hmem Q hQ)) hx

end FurtherNotions

end
