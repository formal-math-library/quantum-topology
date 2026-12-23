/-
From hooks of rank one to the four L-space knot statements.
-/
import Canon.Lemmas.FloerAnalysis.SURG.ColumnComplex
import Canon.Lemmas.FloerAnalysis.SURG.HookEuler
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.GridLevelPieces
import Canon.Lemmas.FurtherProofs.RationalSurgery.GridConcordance.EulerCharacteristic.Model

/-!
# Knots whose hooks all have rank one

Let a full knot complex have the line `i = 0` of the filtered type of the hat grid complexes of
the knot `K` and all hooks of rank one.  Then the hat grid homology of `K` has rank at most one
in each Alexander grading and the normalised Alexander polynomial has coefficients `0` and `±1`,
alternating in sign, with top coefficient one.  These are the conclusions of Ozsváth and Szabó
for knots with a positive L-space surgery.
-/

open scoped DirectSum Manifold LaurentPolynomial
open HeegaardFloer KnotFloer Finsupp Module

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

/-- The full complex `D` with gradings `A`, `M` is a staircase of the knot `K`: a full knot
complex whose line `i = 0` has the filtered type of the hat grid complexes of `K` and whose hooks
all have rank one. -/
structure IsStaircaseOf (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {G : Type} [Fintype G] (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (A M : G → ℤ) :
    Prop where
  /-- The differential squares to zero. -/
  sq : D ∘ₗ D = 0
  /-- The differential lowers both levels. -/
  fil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1
  /-- The differential commutes with the translation. -/
  shift : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b)
  /-- The differential has degree `-1`. -/
  deg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1
  /-- All hooks have rank one. -/
  hook : ∀ s, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1
  /-- The line `i = 0` is a model of the hat grid complexes of the knot. -/
  model : GridConcordance.IsHatKnotComplex K (columnComplex D A M sq fil deg)

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G : Type} [Fintype G] {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}

/-- The hat grid homology of a knot with a staircase has rank at most one in each Alexander
grading. -/
theorem IsStaircaseOf.finrank_gridHomology_le_one (h : IsStaircaseOf K D A M) :
    (∃ (n : ℕ) (E : Grid.Diagram n), E.Presents K) ∧
      ∀ (n : ℕ) (E : Grid.Diagram n), E.Presents K → ∀ (i : Fin n) (j : ℤ),
        Module.Finite (ZMod 2)
            (⨁ d : ℤ, E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ∧
          finrank (ZMod 2)
            (⨁ d : ℤ, E.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ≤ 1 := by
  refine ⟨h.model.1, fun n E hE i j => ?_⟩
  obtain ⟨e⟩ := nonempty_directSum_gridHomology_equiv_levelPiece
    (C := columnComplex D A M h.sq h.fil h.deg) i hE.comp_eq (h.model.2 n E hE i) j
  have := finite_differentialHomology (levelComponent (columnComplex D A M h.sq h.fil h.deg).level
    (columnComplex D A M h.sq h.fil h.deg).level {j} (columnComplex D A M h.sq h.fil h.deg).d)
  refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans_le ?_⟩
  exact (finrank_levelPiece_columnComplex D A j).trans_le
    (finrank_homology_point_le_one h.sq h.fil h.shift h.hook j)

/-- The Euler sum of a staircase is the normalised Alexander polynomial. -/
theorem IsStaircaseOf.isNormalizedAlexanderPolynomial_eulerSum (h : IsStaircaseOf K D A M) :
    Alexander.IsNormalizedAlexanderPolynomial ↥K.complement
      (IsKnotFilteredComplex.eulerSum M A) :=
  GridConcordance.IsHatKnotComplex.isNormalizedAlexanderPolynomial h.model

/-- The signed count of the generators is one when the line `i = 0` is a model of the hat grid
complexes of the knot. -/
theorem sum_negOnePow_of_model {sq : D ∘ₗ D = 0}
    {fil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1}
    {deg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1}
    (model : GridConcordance.IsHatKnotComplex K (columnComplex D A M sq fil deg)) :
    ∑ x : G, ((M x).negOnePow : ℤ) = 1 := by
  have h : (IsKnotFilteredComplex.eulerSum M A).eval₂ (RingHom.id ℤ) (1 : ℤˣ) = 1 :=
    (GridConcordance.IsHatKnotComplex.isNormalizedAlexanderPolynomial model).2.2
  rw [IsKnotFilteredComplex.eulerSum, finsum_eq_sum_of_fintype, map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) h
  rw [map_zsmul, LaurentPolynomial.eval₂_T, one_zpow, Units.val_one, smul_eq_mul, mul_one]

/-- The signed count of the generators of a staircase is one. -/
theorem IsStaircaseOf.sum_negOnePow (h : IsStaircaseOf K D A M) :
    ∑ x : G, ((M x).negOnePow : ℤ) = 1 :=
  sum_negOnePow_of_model h.model

/-- The normalised Alexander polynomial of a knot with a staircase has coefficients in
`{-1, 0, 1}`, alternating in sign, with top coefficient one. -/
theorem IsStaircaseOf.alexander_shape (h : IsStaircaseOf K D A M) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    (∀ i, Δ.coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
        (∀ c, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0) ∧
      ∃ t, IsGreatest {i : ℤ | Δ.coeff i ≠ 0} t ∧ Δ.coeff t = 1 := by
  rw [(Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K).unique hΔ
    h.isNormalizedAlexanderPolynomial_eulerSum]
  exact eulerSum_shape h.sq h.fil h.shift h.deg h.hook h.sum_negOnePow

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
