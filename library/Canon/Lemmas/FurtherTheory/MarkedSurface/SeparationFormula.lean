/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.MatchingSums
import Canon.Lemmas.MarkedSurface.BandGraph.CrossingCount
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopElement
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingSequence
import Canon.Lemmas.MarkedSurface.SnakeGraph.Numerator
import Canon.MarkedSurface.BandGraph.Collection

/-!
# The separation formula for arcs and loops

The weight of a matching of a snake graph is that of the minimal matching times, for every tile of
its height set, a monomial whose exponents are a column of the signed adjacency matrix. So the
element of an arc or essential loop is a polynomial in `ŷ j = y j * ∏ x i ^ b i j`, times a
monomial, divided by the value of the polynomial at `y` in the semifield. The polynomial and the
monomial do not depend on the coefficients.

## Main definitions

* `FurtherTheory.heightPolynomial`: the polynomial of some matchings.

## Main results

* `FurtherTheory.exists_isCurveElement_separation`: the formula.
-/

open ClusterAlgebra Cluster MarkedSurface
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory

universe u v

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ}
  {T : Fin n → Arc (𝓡∂ 2) M} {R : Realisation o T} {d : ℕ}
  (q : CrossingPath R.triangulation.side d)

/-- The polynomial with a monomial for every matching, the product over its height set. -/
def heightPolynomial (Ps : Finset (Finset q.SnakeEdge)) (J : Finset q.SnakeEdge → Finset (Fin d)) :
    MvPolynomial (Fin n) ℕ :=
  ∑ Q ∈ Ps, ∏ j ∈ J Q, MvPolynomial.X (q.label j)

/-- The constant term comes from the minimal matching alone. -/
theorem constantCoeff_heightPolynomial {Ps : Finset (Finset q.SnakeEdge)}
    {J : Finset q.SnakeEdge → Finset (Fin d)} {Pmin : Finset q.SnakeEdge} (h : Pmin ∈ Ps)
    (h0 : J Pmin = ∅) (h1 : ∀ Q ∈ Ps, Q ≠ Pmin → (J Q).Nonempty) :
    (heightPolynomial q Ps J).constantCoeff = 1 := by
  rw [heightPolynomial, map_sum, Finset.sum_eq_single_of_mem _ h fun Q hQ hne => ?_, h0]
  · simp
  · obtain ⟨j, hj⟩ := h1 Q hQ hne
    rw [map_prod]
    exact Finset.prod_eq_zero hj (by simp)

/-- The value of the polynomial in a semifield. -/
theorem sum_heightPolynomial {P : Type*} [CoefficientSemifield P] (y : Fin n → P)
    (Ps : Finset (Finset q.SnakeEdge)) (J : Finset q.SnakeEdge → Finset (Fin d)) :
    ∑ e ∈ (heightPolynomial q Ps J).support,
        (heightPolynomial q Ps J).coeff e • ((∏ i, y i ^ e i : P) : WithZero P) =
      ∑ Q ∈ Ps, ((∏ j ∈ J Q, y (q.label j) : P) : WithZero P) := by
  let b : (Fin n →₀ ℕ) → ℕ → WithZero P := fun e k => k • ((∏ i, y i ^ e i : P) : WithZero P)
  let f : MvPolynomial (Fin n) ℕ →+ WithZero P :=
    { toFun := fun Φ => (AddMonoidAlgebra.coeff Φ).sum b
      map_zero' := by simp
      map_add' := fun Φ Ψ => by
        rw [AddMonoidAlgebra.coeff_add]
        exact Finsupp.sum_add_index' (fun _ => zero_nsmul _) fun _ _ _ => add_nsmul _ _ _ }
  have hf : ∀ Φ, f Φ = ∑ e ∈ Φ.support, b e (Φ.coeff e) := fun Φ => MvPolynomial.sum_def
  refine (hf _).symm.trans ?_
  rw [heightPolynomial, map_sum]
  refine Finset.sum_congr rfl fun Q _ => ?_
  have h : ∏ j ∈ J Q, (MvPolynomial.X (q.label j) : MvPolynomial (Fin n) ℕ) =
      MvPolynomial.monomial (∑ j ∈ J Q, Finsupp.single (q.label j) 1) 1 :=
    (MvPolynomial.monomial_sum_one _ _).symm
  rw [h, hf, MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, if_pos rfl]
  simp only [b, one_smul]
  congr 1
  simp only [Finsupp.finsetSum_apply, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.single_apply]

/-- The value of the polynomial in a semifield is an element of it. -/
theorem exists_coe_eq_sum_heightPolynomial {P : Type*} [CoefficientSemifield P] (y : Fin n → P)
    {Ps : Finset (Finset q.SnakeEdge)} (J : Finset q.SnakeEdge → Finset (Fin d))
    (h : Ps.Nonempty) : ∃ s : P, (s : WithZero P) = ∑ e ∈ (heightPolynomial q Ps J).support,
      (heightPolynomial q Ps J).coeff e • ((∏ i, y i ^ e i : P) : WithZero P) := by
  rw [sum_heightPolynomial]
  exact Finset.sum_induction_nonempty _ (fun x => ∃ s : P, (s : WithZero P) = x)
    (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, WithZero.coe_add a b⟩) h fun Q _ => ⟨_, rfl⟩

/-- **The weight of a matching** is that of the minimal one times a monomial for every tile of its
height set, whose exponents are a column of the matrix. -/
theorem matchingWeight_eq_mul_prod [T2Space S] [CompactSpace S]
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hd : 0 < d) {Pmin Q : Finset q.SnakeEdge}
    (hmin : q.IsMinimalMatching Pmin) (hQ : q.IsPerfectMatching Q) {J : Finset (Fin d)}
    (hJ : q.IsHeightSet Pmin Q J) {F : Type*} [Field F] {x : Fin n → F} (hx : ∀ i, x i ≠ 0) :
    q.matchingWeight x Q =
      q.matchingWeight x Pmin * ∏ j ∈ J, ∏ a, x a ^ R.matrix a (q.label j) := by
  have hadd : ∀ i, ∀ a b : ℤ, x i ^ (a + b) = x i ^ a * x i ^ b := fun i => zpow_add₀ (hx i)
  have key : ∀ Q, q.matchingWeight x Q = ∏ a, x a ^ q.matchingExponent Q a := fun Q =>
    (CrossingPath.prod_zpow_labelExponent (R := R) x hadd Q q.edgeLabel).symm
  rw [key, key, q.matchingExponent_eq (R.not_isFolded_of_boundary hbd) hd hmin hQ hJ,
    Finset.prod_comm, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Pi.add_apply, hadd, ← CrossingPath.zpow_finsetSum (hadd a)]
  congr 2
  simp only [Matrix.mulVec, dotProduct, CrossingPath.tileExponent, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [CrossingPath.labelExponent]

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  (S₀ : SemifieldSeed P F (Fin n))

/-- The sum over some matchings, by their polynomial at `ŷ`. -/
theorem sum_coeff_mul_eq (hB : S₀.B = R.matrix) {Ps : Finset (Finset q.SnakeEdge)}
    {J : Finset q.SnakeEdge → Finset (Fin d)} (w₀ : F) {w : Finset q.SnakeEdge → F}
    (hw : ∀ Q ∈ Ps, w Q = w₀ * ∏ j ∈ J Q, ∏ a, S₀.x a ^ R.matrix a (q.label j)) :
    ∑ Q ∈ Ps, SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (q.label j)) * w Q =
      w₀ * MvPolynomial.aeval (fun j => SemifieldSeed.coeff (S₀.y j) * ∏ i, S₀.x i ^ S₀.B i j)
        (heightPolynomial q Ps J) := by
  rw [heightPolynomial, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  simp only [hw Q hQ, map_prod, MvPolynomial.aeval_X, hB, Finset.prod_mul_distrib]
  ring

/-- The exponents of a matching without those of the crossed variables. -/
theorem prod_mul_prod_zpow_sub (Q : Finset q.SnakeEdge) :
    (∏ j, S₀.x (q.label j)) * ∏ i, S₀.x i ^ (q.matchingExponent Q - q.crossedExponent) i =
      q.matchingWeight S₀.x Q := by
  have hx := S₀.algebraicIndependent.ne_zero
  have key : q.matchingWeight S₀.x Q = ∏ a, S₀.x a ^ q.matchingExponent Q a :=
    (CrossingPath.prod_zpow_labelExponent (R := R) S₀.x (fun i => zpow_add₀ (hx i)) Q
      q.edgeLabel).symm
  rw [key, ← q.prod_zpow_crossedExponent S₀, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => by rw [← zpow_add₀ (hx a)]; simp

omit [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F] in
/-- **The separation formula.** For all coefficients the element of an arc or essential loop is
`Φ(ŷ) * x ^ g` over the value of `Φ` at `y` in the semifield, for one polynomial `Φ` with constant
term one and one tuple `g` of exponents. -/
theorem exists_isCurveElement_separation [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (R : Realisation o T) (c : CurveClass (𝓡∂ 2) M) :
    ∃ (Φ : MvPolynomial (Fin n) ℕ) (g : Fin n → ℤ), Φ.constantCoeff = 1 ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
        (S₀ : SemifieldSeed P F (Fin n)), S₀.B = R.matrix → ∃ s : P,
        (s : WithZero P) =
            ∑ e ∈ Φ.support, Φ.coeff e • ((∏ i, S₀.y i ^ e i : P) : WithZero P) ∧
          IsCurveElement R S₀ (c.map Sum.inl id)
            (Φ.aeval (fun j => SemifieldSeed.coeff (S₀.y j) * ∏ i, S₀.x i ^ S₀.B i j) /
              SemifieldSeed.coeff s * ∏ i, S₀.x i ^ g i) := by
  classical
  rcases c with γ | ℓ
  · by_cases hγ : γ ∈ Set.range T
    · obtain ⟨i, rfl⟩ := hγ
      refine ⟨1, Pi.single i 1, map_one _, fun S₀ hB => ⟨1, ?_, hbd, Or.inl ⟨i, rfl, ?_⟩⟩⟩
      · simp [MvPolynomial.support_one]
      · simp [Pi.single_apply]
    · obtain ⟨d, q, hq⟩ := exists_isCrossingSequence (R := R) hγ
      have hd := hq.one_le hγ
      obtain ⟨Pmin, hmin, -⟩ := q.existsUnique_isMinimalMatching hd
      choose! J hJ using fun Q (hQ : q.IsPerfectMatching Q) =>
        (q.existsUnique_isHeightSet hmin hQ).exists
      have hmem : ∀ Q, Q ∈ q.perfectMatchings ↔ q.IsPerfectMatching Q := fun Q => by
        simp [CrossingPath.perfectMatchings]
      refine ⟨heightPolynomial q q.perfectMatchings J,
        q.matchingExponent Pmin - q.crossedExponent, constantCoeff_heightPolynomial q
          ((hmem _).2 hmin.1) (heightSet_minimal q hmin (hJ _ hmin.1)) fun Q hQ hne =>
            heightSet_nonempty q (hJ Q ((hmem Q).1 hQ)) hne, fun {_ _ F _ _} S₀ hB => ?_⟩
      obtain ⟨s, hs⟩ := exists_coe_eq_sum_heightPolynomial q S₀.y J ⟨Pmin, (hmem _).2 hmin.1⟩
      refine ⟨s, hs, hbd, Or.inr ⟨hγ, d, q, Pmin, J, s, hq, hmin, hJ,
        hs.trans (sum_heightPolynomial q _ _ _), ?_⟩⟩
      rw [sum_coeff_mul_eq q S₀ hB (q.matchingWeight S₀.x Pmin) fun Q hQ =>
        matchingWeight_eq_mul_prod q hbd hd hmin ((hmem Q).1 hQ) (hJ Q ((hmem Q).1 hQ))
          S₀.algebraicIndependent.ne_zero, ← prod_mul_prod_zpow_sub q S₀ Pmin]
      have hs0 : SemifieldSeed.coeff s ≠ (0 : F) := ((Group.isUnit s).map _).ne_zero
      field_simp
  · obtain ⟨d, q, hcl, ζ, hζ, hη⟩ := ℓ.exists_runsAround R
    have hq : q.IsLoopCrossingSequence ζ := ⟨hη, fun d' q' h' =>
      (CrossingPath.RunsAround.length_eq ⟨hcl, ζ, hζ, hη⟩
        ⟨h'.elim fun _ h => h.2.1, ζ, hζ, h'⟩).le⟩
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
    refine ⟨s, hs, hbd, ζ, hζ, hbd, Or.inr ⟨d, q, Pmin, J, s, hq, hmin,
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

end FurtherTheory

end
