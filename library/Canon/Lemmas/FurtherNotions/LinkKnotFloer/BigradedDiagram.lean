/-
Lemmas only: gradings of the diagrams of knots and links.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeGrading
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.SymmetricRanks

/-!
# Gradings of diagrams

A Maslov grading and an Alexander grading of a diagram with one pair of basepoints are the relative
degree and the filtration level of its hat complex.  The relative gradings of a diagram of a link
give such gradings for all its pairs of basepoints at once.

## Main definitions and results

* `FurtherNotions.LinkKnotFloer.HasEulerSum D z χ`: the signed count of the generators, with the
  gradings counted from the top, is `χ` up to a power of the variable.
* `FurtherNotions.LinkKnotFloer.sub_eq_of_isBigraded`, `FurtherNotions.LinkKnotFloer.isLevel_of_isBigraded`.
* `FurtherNotions.LinkKnotFloer.hasEulerSum_of_even`, `FurtherNotions.LinkKnotFloer.exists_isBigraded`.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Link FurtherNotions.KnotFloer
open scoped Manifold ContDiff

namespace FurtherNotions.LinkKnotFloer

/-- The *Euler sum* of the diagram `D` with the second basepoints `z` is the Laurent polynomial `χ`,
up to a power of the variable: for a generic path there are gradings for which the hat complex has
its top class in degree zero, and the signed count of the generators by their Alexander gradings is
`χ`. -/
def HasEulerSum (D : PointedDiagram) (z : Set D.Surface) (χ : LaurentPolynomial ℤ) : Prop :=
  ∃ 𝒟 : AnalyticData D, 𝒟.HoldsForGenericPath fun J => ∃ M A, IsBigraded D z M A ∧
    IsGreatest (classDegrees (D.hatDifferential J) M) 0 ∧
      ∃ k, χ = LaurentPolynomial.T k * IsKnotFilteredComplex.eulerSum M A

variable {D : PointedDiagram} {z : Set D.Surface} {M A : D.Generator → ℤ}

/-- The Maslov grading gives the relative degrees. -/
theorem sub_eq_of_isBigraded (h : IsBigraded D z M A) {x y : D.Generator} {m : ℤ}
    (hm : D.HasDegreeDifference x y m) : M x - M y = m := by
  obtain ⟨φ, μ, n, hμ, hn, rfl⟩ := hm
  obtain ⟨P, hP⟩ := exists_isDomain φ
  rw [(h.eq_sub x y φ μ P hμ hP).1, maslovDifference]
  simp only [fun i => ((hP _ (D.w_notMem i) _).1 (hn i)).symm]

/-- Any two generators have a relative degree. -/
theorem exists_hasDegreeDifference (h : IsBigraded D z M A) (x y : D.Generator) :
    ∃ m, D.HasDegreeDifference x y m := by
  obtain ⟨φ⟩ := h.joined x y
  obtain ⟨P, hP⟩ := exists_isDomain φ
  obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ).exists
  exact ⟨_, φ, μ, fun i => P (D.w i), hμ, fun i => (hP _ (D.w_notMem i) _).2 rfl, rfl⟩

/-- On a diagram with one basepoint the Alexander grading gives the filtration levels. -/
theorem isLevel_of_isBigraded {p : D.Surface} (h : IsBigraded D {p} M A) (hk : D.k = 1)
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) : D.IsLevel {p} A := by
  intro x y φ c n hc hn
  obtain ⟨P, hP⟩ := exists_isDomain φ
  obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ).exists
  rw [(h.eq_sub x y φ μ P hμ hP).2, finsum_mem_singleton, Finset.sum_singleton, Int.cast_id,
    ← (hP _ hp _).1 (hn p (Finset.mem_singleton_self p)),
    Finset.sum_congr rfl fun i _ => ((hP _ (D.w_notMem i) _).1 (hc i)).symm, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, hk, one_smul]

/-- **Gradings with an even top degree** give the Euler sum. -/
theorem hasEulerSum_of_even (𝒟 : AnalyticData D) (h : IsBigraded D z M A)
    (htop : 𝒟.HoldsForGenericPath fun J =>
      ∃ c, IsGreatest (classDegrees (D.hatDifferential J) M) c ∧ (c.negOnePow : ℤ) = 1) (k : ℤ) :
    HasEulerSum D z (LaurentPolynomial.T k * IsKnotFilteredComplex.eulerSum M A) := by
  obtain ⟨U, hU, hUd, hUP⟩ := htop
  refine ⟨𝒟, U, hU, hUd, fun J hJ => ?_⟩
  obtain ⟨c, hc, hε⟩ := hUP J hJ
  refine ⟨fun x => M x - c, A, ⟨h.joined, fun x y φ μ f hμ hf => ?_⟩,
    isGreatest_classDegrees_sub hc, k, by rw [eulerSum_sub_left, hε, one_smul]⟩
  rw [sub_sub_sub_cancel_right]
  exact h.eq_sub x y φ μ f hμ hf

/-- **Relative gradings of a link** give gradings for all pairs of basepoints: the Maslov grading,
and the sum of the Alexander gradings of the components up to a constant. -/
theorem exists_isBigraded {l : ℕ} {P : LinkPointed l} (hP : P.IsValid id)
    (hz : Function.Injective P.z) {M : P.D.Generator → ℤ} {A : P.D.Generator → Fin l → ℚ}
    (h : P.IsRelativeGrading id M A) :
    ∃ (A₀ : P.D.Generator → ℤ) (c : ℚ), IsBigraded P.D (range P.z) M A₀ ∧
      ∀ x, ∑ i, A x i = A₀ x + c := by
  have hw : ∀ f : P.D.Surface → ℤ, ∑ i, f (P.w i) = ∑ m, f (P.D.w m) := fun f => by
    rw [← finsum_eq_sum_of_fintype, ← finsum_mem_range P.w_injective, P.range_w,
      finsum_mem_range P.D.w_injective, finsum_eq_sum_of_fintype]
  have key : ∀ (x y : P.D.Generator) (φ : WhitneyClass (torus (range ∘ P.D.lower))
      (torus (range ∘ P.D.upper)) x.1 y.1) (f : P.D.Surface → ℤ),
      IsDomain (range ∘ P.D.lower) (range ∘ P.D.upper) φ f →
        ∑ i, A x i - ∑ i, A y i = ((∑ᶠ p ∈ range P.z, f p) - ∑ i, f (P.D.w i) : ℤ) := by
    intro x y φ f hf
    rw [← hw, finsum_mem_range hz, finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.2 x y φ j (fun i => f (P.w i)) (fun i => f (P.z i))
      (fun i _ => (hf _ (P.w_mem_offCurves i) _).2 rfl)
      fun i _ => (hf _ (hP.z_mem_offCurves i) _).2 rfl, alexanderDifference]
    simp [Finset.filter_eq']
  rcases isEmpty_or_nonempty P.D.Generator with he | ⟨⟨x₀⟩⟩
  · exact ⟨0, 0, ⟨fun x => he.elim x, fun x => he.elim x⟩, fun x => he.elim x⟩
  choose f hf using fun x : P.D.Generator => exists_isDomain (hP.joined x x₀).some
  have hA : ∀ x, ∑ i, A x i =
      (((∑ᶠ p ∈ range P.z, f x p) - ∑ i, f x (P.D.w i) : ℤ) : ℚ) + ∑ i, A x₀ i := fun x =>
    sub_eq_iff_eq_add.1 (key x x₀ _ (f x) (hf x))
  refine ⟨_, _, ⟨hP.joined, fun x y φ μ g hμ hg => ⟨?_, ?_⟩⟩, hA⟩
  · rw [h.1 x y φ μ (fun i => g (P.w i)) hμ fun i => (hg _ (P.w_mem_offCurves i) _).2 rfl,
      maslovDifference, hw]
  · have := key x y φ g hg
    rw [hA x, hA y, add_sub_add_right_eq_sub] at this
    exact_mod_cast this

end FurtherNotions.LinkKnotFloer
