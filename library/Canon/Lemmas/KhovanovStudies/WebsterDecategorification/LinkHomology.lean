/-
The Poincaré series of the homology of a link is well defined.
-/
import Canon.Lemmas.FloerLinks.Webster.LinkHomology
import Mathlib.RingTheory.LaurentSeries

/-!
# The Poincaré series of the homology of a link

The cohomology of a complex in `C↑` vanishes in all sufficiently high degrees. So there is exactly
one Laurent series in `t` over the Laurent polynomials in `q^(1/D)` whose coefficient of
`t^n q^(-j/D)` is `(-1)^n` times the dimension of the homology of degree `(-n, j)` of a link.

## Main results

* `KhovanovStudies.WebsterClasses.exists_forall_subsingleton_cohomology`
* `KhovanovStudies.WebsterClasses.existsUnique_poincareSeries`
-/

universe u v

open CategoryTheory KLR KLR.CupCap FoamCat.Webster FloerLinks.Webster QuantumGroup

open scoped LaurentPolynomial

noncomputable section

namespace KhovanovStudies.WebsterClasses

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- The cohomology of an object of `𝒱` vanishes in all sufficiently high degrees. -/
theorem exists_forall_subsingleton_cohomology {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
    (s : StendhalTriple ls ν) (X : ScaledDerivedCategory C Q D ls ν) :
    ∃ N : ℤ, ∀ i j : ℤ, N ≤ i → Subsingleton ((cohomology C Q D ls s i j).obj X) := by
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  obtain ⟨M, N, hK⟩ := K.property
  exact ⟨N, fun i j hi => subsingleton_cohomology_of_piece C Q D ls s i j K
    (subsingleton_piece_of_deg s _ _ (hK i j (Or.inl hi)))⟩

variable [Fintype I] [DecidableEq I] {w : List I} [NeZero D] {r s : Fin 0 → (I → ℕ) × Bool}
  (L : Diagram r s) {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
  (hΦ : IsDiagramFunctor C D Q w L Φ)

/-- **The Poincaré series of a link is well defined**: exactly one Laurent series in `t` over the
Laurent polynomials in `T = q^(1/D)` has `(-1)^n dim H^(-n, j)` as coefficient of `t^n T^(-j)`. -/
theorem existsUnique_poincareSeries :
    ∃! P : LaurentSeries ℤ[T;T⁻¹], ∀ n j : ℤ, (P.coeff n).coeff (-j) =
      (n.negOnePow : ℤ) * (Module.finrank k (linkHomology C w Q D L hΦ (-n) j) : ℤ) := by
  classical
  have hfin : ∀ n : ℤ, {j : ℤ | ¬Subsingleton (linkHomology C w Q D L hΦ (-n) j)}.Finite :=
    fun n => (linkHomology_degreewise_finite L hΦ).2.1 (-n)
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ i j : ℤ, N ≤ i →
      Subsingleton (linkHomology C w Q D L hΦ i j) := by
    obtain ⟨N, hN⟩ := exists_forall_subsingleton_cohomology (C := C) (Q := Q) (D := D)
      (emptyTriple _) (Φ.obj (unitObject C Q D _) 0)
    exact ⟨N, fun i j hi => (nonempty_linkHomology_iso C w Q D L hΦ i
      j).some.toLinearEquiv.toEquiv.subsingleton_congr.2 (hN i j hi)⟩
  let p : ℤ → ℤ[T;T⁻¹] := fun n => ∑ j ∈ (hfin n).toFinset,
    LaurentPolynomial.C ((n.negOnePow : ℤ) *
      (Module.finrank k (linkHomology C w Q D L hΦ (-n) j) : ℤ)) * LaurentPolynomial.T (-j)
  have hp : ∀ n j : ℤ, (p n).coeff (-j) =
      (n.negOnePow : ℤ) * (Module.finrank k (linkHomology C w Q D L hΦ (-n) j) : ℤ) := by
    intro n j
    simp only [p, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_sum,
      AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply, neg_inj]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have : Subsingleton (linkHomology C w Q D L hΦ (-n) j) := by
        simpa using h
      rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]
  have hbdd : BddBelow (Function.support p) := ⟨-N, fun n hn => by
    by_contra hlt
    refine hn ?_
    show p n = 0
    refine Finset.sum_eq_zero fun j hj => ?_
    exact absurd (hN (-n) j (by omega)) (by simpa using hj)⟩
  refine ⟨HahnSeries.ofSuppBddBelow p hbdd, hp, fun P hP => HahnSeries.ext (funext fun n => ?_)⟩
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  have h := hP n (-a)
  rw [neg_neg] at h
  have h' := hp n (-a)
  rw [neg_neg] at h'
  exact h.trans h'.symm

end KhovanovStudies.WebsterClasses
