/-
Values of the element of an essential loop.
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.SeparationFormula
import Canon.Lemmas.MarkedSurface.BandGraph.AnnulusBandValue
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Values of the element of an essential loop

The element of an essential loop is a sum over the good matchings of its band graph, in which the
terms differ by factors `ŷ j = y j * ∏ x i ^ b i j`. So where all `ŷ j` have the value one it has
the number of good matchings times a monomial as value.

## Main results

* `FurtherNotions.LoopElement.exists_value`: the values of the element of an essential loop.
-/

open ClusterAlgebra Cluster MarkedSurface MvPolynomial
open scoped Classical ContDiff Manifold

noncomputable section

namespace FurtherNotions.LoopElement

variable {P : Type*} [CoefficientSemifield P] {n : ℕ}

/-- The value of a polynomial over the group ring for values `χ` of the coefficients and `w` of the
variables. -/
def valueAt {K : Type*} [Field K] (χ : P →* K) (w : Fin n → K) :
    MvPolynomial (Fin n) (MonoidAlgebra ℤ P) →+* K :=
  eval₂Hom (MonoidAlgebra.lift ℤ K P χ).toRingHom w

/-- A variable has its value. -/
@[simp] theorem valueAt_X {K : Type*} [Field K] (χ : P →* K) (w : Fin n → K) (i : Fin n) :
    valueAt χ w (X i) = w i := by
  simp [valueAt]

/-- An element of the coefficient group has its value. -/
@[simp] theorem valueAt_C {K : Type*} [Field K] (χ : P →* K) (w : Fin n → K) (p : P) :
    valueAt χ w (C (MonoidAlgebra.of ℤ P p)) = χ p := by
  simp [valueAt]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {T : Fin n → Arc (𝓡∂ 2) M}
  {R : Realisation o T} {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

/-- **The values of the element of an essential loop.** Where all `ŷ j` have the value one, it has
the value `N * m`, with `N` the number of good matchings and `m` not zero. -/
theorem exists_value {ℓ : EssentialLoop (𝓡∂ 2) M} {u : F}
    (hu : IsCurveElement R S₀ (Sum.inr ℓ) u) :
    ∃ N : ℕ, ∀ {K : Type} [Field K] (χ : P →* K) (w : Fin n → K), (∀ i, w i ≠ 0) →
      (∀ j, χ (S₀.y j) * ∏ i, w i ^ R.matrix i j = 1) →
      ∃ m : K, m ≠ 0 ∧ (χ = 1 → w = 1 → m = 1) ∧
        ∀ a b : MvPolynomial (Fin n) (MonoidAlgebra ℤ P), u * aeval S₀.x b = aeval S₀.x a →
          valueAt χ w a = N * m * valueAt χ w b := by
  obtain ⟨hbd, ζ, hζ, h⟩ := hu
  obtain ⟨d, q, Pmin, J, s, hq, hmin, hJ, -, he⟩ := (hζ.isLoopElement_iff hbd u).1 h
  refine ⟨q.goodMatchings.card, fun {K} _ χ w hw hy => ?_⟩
  have hχ : ∀ p, χ p ≠ 0 := fun p => ((Group.isUnit p).map χ).ne_zero
  have hprod : ∏ j, w (q.label j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hw _
  have hg : ∀ Q, q.goodWeight hq.isClosed w Q ≠ 0 := fun Q =>
    Finset.prod_ne_zero_iff.2 fun b _ => by cases q.bandLabel hq.isClosed b <;> simp [hw]
  have hcut : Sum.elim w (fun _ => 1) (q.cutLabel hq.isClosed.1) ≠ 0 := by
    cases q.cutLabel hq.isClosed.1 <;> simp [hw]
  have hterm : ∀ Q ∈ q.goodMatchings, χ (∏ j ∈ J Q, S₀.y (q.label j)) *
      q.goodWeight hq.isClosed w Q = q.goodWeight hq.isClosed w Pmin := fun Q hQ => by
    refine mul_right_cancel₀ hcut ?_
    rw [mul_assoc, q.goodWeight_mul_cut _ w (q.mem_goodMatchings.1 hQ).2, q.goodWeight_mul_cut _ w
      (q.mem_goodMatchings.1 (FurtherTheory.minimal_mem_goodMatchings q hq.isClosed hmin)).2,
      FurtherTheory.matchingWeight_eq_mul_prod q hbd hq.isClosed.1 hmin
        (Finset.mem_filter.1 (q.mem_goodMatchings.1 hQ).1).2 (hJ Q hQ) hw, mul_left_comm, map_prod,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one fun j _ => hy _, mul_one]
  refine ⟨q.goodWeight hq.isClosed w Pmin / (χ s * ∏ j, w (q.label j)),
    div_ne_zero (hg _) (mul_ne_zero (hχ s) hprod), ?_, fun a b hab => ?_⟩
  · rintro rfl rfl
    exact (congrArg₂ _ (FurtherTheory.goodWeight_one q hq.isClosed Pmin) (by simp)).trans (div_one 1)
  · have key : C (MonoidAlgebra.of ℤ P s) * (∏ j, X (q.label j)) * a =
        (∑ Q ∈ q.goodMatchings, C (MonoidAlgebra.of ℤ P (∏ j ∈ J Q, S₀.y (q.label j))) *
          q.goodWeight hq.isClosed X Q) * b := S₀.algebraicIndependent (by
      have hC : ∀ p : P, aeval S₀.x (C (MonoidAlgebra.of ℤ P p)) = SemifieldSeed.coeff p :=
        fun p => by simp [SemifieldSeed.coeff]
      have hW : ∀ Q, aeval S₀.x (q.goodWeight hq.isClosed
          (X : Fin n → MvPolynomial (Fin n) (MonoidAlgebra ℤ P)) Q) =
            q.goodWeight hq.isClosed S₀.x Q := fun Q => by
        simpa using FurtherTheory.map_goodWeight q hq.isClosed
          (MonoidHomClass.toMonoidHom (aeval (R := MonoidAlgebra ℤ P) S₀.x)) X Q
      change aeval S₀.x _ = aeval S₀.x _
      rw [map_mul, map_mul, map_mul, map_sum, ← hab, hC, map_prod]
      simp only [aeval_X, map_mul, hC, hW]
      rw [← he]
      ring)
    have hV : ∀ Q, valueAt χ w (q.goodWeight hq.isClosed
        (X : Fin n → MvPolynomial (Fin n) (MonoidAlgebra ℤ P)) Q) =
          q.goodWeight hq.isClosed w Q := fun Q => by
      simpa using FurtherTheory.map_goodWeight q hq.isClosed
        (MonoidHomClass.toMonoidHom (valueAt χ w)) X Q
    have h := congrArg (valueAt χ w) key
    rw [map_mul, map_mul, map_mul, map_sum, valueAt_C, map_prod] at h
    simp only [valueAt_X, map_mul, valueAt_C, hV] at h
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul] at h
    have := hχ s
    field_simp
    linear_combination h

/-- Times the crossing monomial of a closed path the element of an essential loop is a polynomial,
up to a coefficient. -/
theorem exists_mul_prod_eq_aeval [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    (hS : IsBordered o M) (hT : Function.Injective T) (hTri : IsIdealTriangulation (Set.range T))
    (hB : S₀.B = R.matrix) {ℓ : EssentialLoop (𝓡∂ 2) M} {u : F}
    (hu : IsCurveElement R S₀ (Sum.inr ℓ) u) {d : ℕ} {q : CrossingPath R.triangulation.side d}
    (hq : q.RunsAround ℓ) : ∃ (s : P) (p : MvPolynomial (Fin n) (MonoidAlgebra ℤ P)),
      SemifieldSeed.coeff s * (u * ∏ j, S₀.x (q.label j)) = aeval S₀.x p := by
  obtain ⟨hbd, ζ, hζ, h⟩ := hu
  obtain ⟨Pmin, hmin, -⟩ := q.existsUnique_isMinimalMatching hq.1.1
  choose! J hJ using fun Q (hQ : Q ∈ q.goodMatchings) => (q.existsUnique_isHeightSet hmin
    (Finset.mem_filter.1 (q.mem_goodMatchings.1 hQ).1).2).exists
  obtain ⟨s, -, hsum⟩ := h.sum_goodMatchings_eq hζ hS hbd hT hTri hB hq hmin hJ
  refine ⟨s, ∑ Q ∈ q.goodMatchings, C (MonoidAlgebra.of ℤ P (∏ j ∈ J Q, S₀.y (q.label j))) *
    q.goodWeight hq.1 X Q, ?_⟩
  have hW : ∀ Q, aeval S₀.x (q.goodWeight hq.1
      (X : Fin n → MvPolynomial (Fin n) (MonoidAlgebra ℤ P)) Q) =
        q.goodWeight hq.1 S₀.x Q := fun Q => by
    simpa using FurtherTheory.map_goodWeight q hq.1
      (MonoidHomClass.toMonoidHom (aeval (R := MonoidAlgebra ℤ P) S₀.x)) X Q
  rw [map_sum, mul_comm u, ← mul_assoc, hsum]
  exact Finset.sum_congr rfl fun Q _ => by rw [map_mul, hW, aeval_C]; rfl

section Annulus

open AnnulusBand

/-- The generators of the coefficient group take any values that are not zero. -/
theorem exists_character {K : Type*} [Field K] {v : Fin 2 → K} (hv : ∀ i, v i ≠ 0) :
    ∃ χ : AnnulusBand.P →* K, ∀ i, χ (gens i) = v i := by
  refine ⟨⟨⟨fun p => ∏ i, v i ^ Tropical.untrop (p i), by simp⟩, fun p q => ?_⟩, fun i => ?_⟩
  · simp [Fin.prod_univ_two, zpow_add₀ (hv _), mul_mul_mul_comm]
  · fin_cases i <;> simp [gens, TropicalSemifield.gen, Pi.mulSingle, Function.update]

/-- **The value of the core of the annulus belongs to its coefficients.** The element of a loop has
not the value `(x₀² + y₁ + y₀ y₁ x₁²) / (x₀ x₁)` if this is zero, for values `v` of the
coefficients `y` and `w` of the variables, at a point at which all `ŷ` of the loop's own seed have
the value one. -/
theorem ne_core {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {T : Fin 2 → Arc (𝓡∂ 2) M}
    {R : Realisation o T} {S₀ : SemifieldSeed AnnulusBand.P AnnulusBand.F (Fin 2)}
    {ℓ : EssentialLoop (𝓡∂ 2) M} {u : AnnulusBand.F} (hu : IsCurveElement R S₀ (Sum.inr ℓ) u)
    {K : Type} [Field K] [CharZero K] (v w : Fin 2 → K) (hv : ∀ i, v i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hy : ∀ χ : AnnulusBand.P →* K, (∀ i, χ (gens i) = v i) →
      ∀ j, χ (S₀.y j) * ∏ i, w i ^ R.matrix i j = 1)
    (h0 : w 0 ^ 2 + (v 1 + v 0 * v 1 * w 1 ^ 2) = 0) :
    S₀.x 0 * S₀.x 1 * u ≠ S₀.x 0 ^ 2 + (SemifieldSeed.coeff (gens 1) +
      SemifieldSeed.coeff (gens 0 * gens 1) * S₀.x 1 ^ 2) := by
  intro h
  obtain ⟨N, hN⟩ := exists_value hu
  obtain ⟨χ, hχ⟩ := exists_character hv
  have hab : u * aeval S₀.x (X 0 * X 1 : MvPolynomial (Fin 2) (MonoidAlgebra ℤ AnnulusBand.P)) =
      aeval S₀.x (X 0 ^ 2 + (C (MonoidAlgebra.of ℤ _ (gens 1)) +
        C (MonoidAlgebra.of ℤ _ (gens 0 * gens 1)) * X 1 ^ 2)) := by
    simpa [SemifieldSeed.coeff, mul_comm, mul_assoc] using h
  obtain ⟨m, -, h1, hm⟩ := hN (K := K) 1 1 (by simp) (by simp)
  obtain ⟨m', hm0, -, hm'⟩ := hN χ w hw (hy χ hχ)
  have e := hm _ _ hab
  have e' := hm' _ _ hab
  simp only [map_mul, map_add, map_pow, valueAt_X, valueAt_C, h1 rfl rfl, hχ, h0] at e e'
  have hN3 : (N : K) = 3 := by
    norm_num at e
    exact e.symm
  rw [hN3] at e'
  exact mul_ne_zero (mul_ne_zero three_ne_zero hm0) (mul_ne_zero (hw 0) (hw 1)) e'.symm

end Annulus

end FurtherNotions.LoopElement

end
