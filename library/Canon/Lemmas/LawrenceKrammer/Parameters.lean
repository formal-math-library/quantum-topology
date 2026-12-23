import Canon.Lemmas.LawrenceKrammer.Relations
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases

/-!
# Parameter rings for the Lawrence–Krammer representation

The Lawrence–Krammer representation is faithful when its two parameters satisfy no polynomial
relation with integer coefficients (`LawrenceKrammer.rep_injective_of_eval₂Hom_injective`). This
file provides that independence, as injectivity of the evaluation of integer polynomials in two
variables, in two of the three cases of the theorem of Bigelow and Krammer, and the parameters
of the third:

* `eval₂Hom_single_injective`: the two monomials `q`, `t` of the ring of Laurent polynomials
  `ℤ[q^{±1}, t^{±1}]`, taken as the group ring of `ℤ × ℤ` over `ℤ`;
* `eval₂Hom_algebraMap_X_injective`: the two variables in a ring containing the polynomial ring
  in two variables over `ℝ`, such as its field of fractions;
* `exists_algebraicIndependent_real`: there are two invertible real numbers that are
  algebraically independent over `ℚ`, and so over `ℤ`.

It also counts the pairs `(j, k)` with `j < k < n` that index the basis of the representation
(`card_pair`).
-/

namespace LawrenceKrammer

/-- The number of pairs `(j, k)` with `j < k < n` is `n (n - 1) / 2`. -/
theorem card_pair (n : ℕ) : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  have h : ∀ k : Fin n, (∑ j : Fin n, if j < k then 1 else 0) = (k : ℕ) := by
    intro k
    rw [← Finset.card_filter, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) n, Finset.sum_range_id]

/-- The additive map `(Fin 2 →₀ ℕ) → ℤ × ℤ` that sends an exponent vector to its two entries. -/
noncomputable def expHom : (Fin 2 →₀ ℕ) →+ ℤ × ℤ :=
  AddMonoidHom.prod ((Nat.castAddMonoidHom ℤ).comp (Finsupp.applyAddHom 0))
    ((Nat.castAddMonoidHom ℤ).comp (Finsupp.applyAddHom 1))

/-- An exponent vector is determined by its two entries: `expHom` is injective. -/
theorem expHom_injective : Function.Injective expHom := by
  intro a b h
  have h0 : (a 0 : ℤ) = b 0 := congrArg Prod.fst h
  have h1 : (a 1 : ℤ) = b 1 := congrArg Prod.snd h
  ext i
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1

/-- The two monomials `q`, `t` of the ring of Laurent polynomials `ℤ[q^{±1}, t^{±1}]`, the group
ring of `ℤ × ℤ`, satisfy no polynomial relation with integer coefficients. -/
theorem eval₂Hom_single_injective :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom (AddMonoidAlgebra ℤ (ℤ × ℤ)))
      ![AddMonoidAlgebra.single (1, 0) 1, AddMonoidAlgebra.single (0, 1) 1]) := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom (AddMonoidAlgebra ℤ (ℤ × ℤ)))
      ![AddMonoidAlgebra.single (1, 0) 1, AddMonoidAlgebra.single (0, 1) 1] =
      AddMonoidAlgebra.mapDomainRingHom ℤ expHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C]
      simp [MvPolynomial.C, MvPolynomial.monomial]
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      fin_cases i
      · simp [MvPolynomial.X, MvPolynomial.monomial, expHom]
      · simp [MvPolynomial.X, MvPolynomial.monomial, expHom]
  rw [h]
  exact AddMonoidAlgebra.mapDomain_injective expHom_injective

/-- In a commutative ring containing the polynomial ring in two variables over `ℝ`, for instance
in the field of rational functions in two variables over `ℝ`, the two variables satisfy no
polynomial relation with integer coefficients. -/
theorem eval₂Hom_algebraMap_X_injective {K : Type*} [CommRing K]
    [Algebra (MvPolynomial (Fin 2) ℝ) K]
    (hK : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℝ) K)) :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom K)
      ![algebraMap (MvPolynomial (Fin 2) ℝ) K (MvPolynomial.X 0),
        algebraMap (MvPolynomial (Fin 2) ℝ) K (MvPolynomial.X 1)]) := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom K)
      ![algebraMap (MvPolynomial (Fin 2) ℝ) K (MvPolynomial.X 0),
        algebraMap (MvPolynomial (Fin 2) ℝ) K (MvPolynomial.X 1)] =
      (algebraMap (MvPolynomial (Fin 2) ℝ) K).comp (MvPolynomial.map (Int.castRingHom ℝ)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      fin_cases i <;> simp
  rw [h]
  exact hK.comp (MvPolynomial.map_injective _ Int.cast_injective)

/-- There are two invertible real numbers that are algebraically independent over the rationals:
a transcendence basis of the reals over the rationals is uncountable, as the reals are, and any
two of its members will do. -/
theorem exists_algebraicIndependent_real :
    ∃ q t : ℝˣ, AlgebraicIndependent ℚ ![(q : ℝ), (t : ℝ)] := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hne : Nonempty s := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have halg : Algebra.IsAlgebraic ℚ ℝ := hs.isEmpty_iff_isAlgebraic.1 hempty
    have h1 : Cardinal.mk ℝ ≤ max (Cardinal.mk ℚ) Cardinal.aleph0 :=
      Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
    rw [Cardinal.mk_real, Cardinal.mkRat, max_self] at h1
    exact absurd Cardinal.aleph0_lt_continuum (not_lt.2 h1)
  have hcard := hs.lift_cardinalMk_eq_max_lift
  simp only [Cardinal.lift_id, Cardinal.mk_real, Cardinal.mkRat] at hcard
  have hlt : Cardinal.aleph0 < Cardinal.mk s := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : Cardinal.continuum ≤ Cardinal.aleph0 := by
      rw [hcard]
      exact sup_le (sup_le le_rfl hle) le_rfl
    exact absurd Cardinal.aleph0_lt_continuum (not_lt.2 h1)
  have hnt : Nontrivial s := Cardinal.one_lt_iff_nontrivial.1 (Cardinal.one_lt_aleph0.trans hlt)
  obtain ⟨a, b, hab⟩ := exists_pair_ne s
  have hinj : Function.Injective (![a, b] : Fin 2 → s) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h hab | exact absurd h.symm hab
  have h2 := hs.1.comp _ hinj
  have e : (Subtype.val ∘ ![a, b] : Fin 2 → ℝ) = ![(a : ℝ), (b : ℝ)] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h2
  exact ⟨Units.mk0 (a : ℝ) (h2.ne_zero 0), Units.mk0 (b : ℝ) (h2.ne_zero 1), h2⟩

end LawrenceKrammer
