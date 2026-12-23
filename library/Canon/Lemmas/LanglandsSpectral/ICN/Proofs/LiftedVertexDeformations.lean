import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.PoleLiftLegs
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PoleDeformations

/-!
# Connected deformations of the two parts of connections with poles

The vertices other than the second copy of the second chart are covered by those under the two
copies of the first chart and those under the second chart, which meet under the overlap; the
vertices under the second copy of the second chart have a least one.  So maps out of either part
have connected deformations in positive degrees.

## Main results

* `LanglandsSpectral.PoleChart.injectiveOnShift_liftedStack`
* `LanglandsSpectral.PoleChart.injectiveOnShift_secondPrimedStack`
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral.PoleChart

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (P : PoleChart X) {Z : DerivedGeometry.Prestack k} (hi : ∀ n : ℕ, InjectiveOnShift Z.obj n)

include hi

/-- **The part under the second copy of the second chart has connected deformations.** -/
theorem injectiveOnShift_secondPrimedStack (n : ℕ) :
    InjectiveOnShift (diagramStack (IsSecondPrimedVertex.ι ⋙ P.poleDiagram) Z).obj n := by
  refine injectiveOnShift_diagramStack_of_least P.poleDiagram IsSecondPrimedVertex
    (v := .chart₁') (Or.inl rfl) ?_ (hi n)
  rintro w (rfl | rfl | rfl | rfl)
  exacts [⟨𝟙 _⟩, ⟨PoleArrow.chart₁'_overlap'⟩, ⟨PoleArrow.chart₁'_dual₁⟩,
    ⟨PoleArrow.chart₁'_dual⟩]

/-- **The lifted part has connected deformations in positive degrees.** -/
theorem injectiveOnShift_liftedStack (hZ : IsPostnikovLocal Z.obj) (n : ℕ) :
    InjectiveOnShift (diagramStack (IsLiftedVertex.ι ⋙ P.poleDiagram) Z).obj ((n : ℤ) + 1) := by
  let A : ObjectProperty IsLiftedVertex.{u}.FullSubcategory := fun w =>
    w.obj ≠ .chart₁ ∧ w.obj ≠ .dual₁
  let B : ObjectProperty IsLiftedVertex.{u}.FullSubcategory := fun w =>
    w.obj = .chart₁ ∨ w.obj = .overlap ∨ w.obj = .dual₁ ∨ w.obj = .dual
  let m : IsLiftedVertex.{u}.FullSubcategory := ⟨.overlap, by simp⟩
  have hA : InjectiveOnShift
      (diagramStack (A.ι ⋙ IsLiftedVertex.ι ⋙ P.poleDiagram) Z).obj ((n : ℤ) + 1) := by
    refine injectiveOnShift_diagramStack_of_two _
      (a := ⟨⟨.chart₀, by simp⟩, by simp [A]⟩) (b := ⟨⟨.chart₀', by simp⟩, by simp [A]⟩)
      (m := ⟨⟨.dual₀, by simp⟩, by simp [A]⟩)
      (nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀_dual₀⟩))
      (nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory ⟨PoleArrow.chart₀'_dual₀⟩))
      ?_ ?_ hZ hi n
    · rintro ⟨⟨w, hw⟩, hw'⟩
      cases w <;> first
        | (exfalso; simp [A] at hw hw'; done)
        | exact Or.inl (nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory
            ⟨by constructor⟩))
        | exact Or.inr (nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory
            ⟨by constructor⟩))
    · exact fun w f g => nonempty_hom_fullSubcategory (nonempty_hom_fullSubcategory
        (nonempty_dual₀_hom f.some.hom.hom g.some.hom.hom))
  have hm : ∀ w, (A ⊓ B) w → Nonempty (m ⟶ w) := by
    rintro ⟨w, hw⟩ ⟨h₁, h₂⟩
    rcases h₂ with rfl | rfl | rfl | rfl
    exacts [absurd rfl h₁.1, ⟨𝟙 _⟩, absurd rfl h₁.2,
      nonempty_hom_fullSubcategory ⟨PoleArrow.overlap_dual⟩]
  refine injectiveOnShift_diagramStack_of_cover (P := A) (Q := B) ?_ ?_ hZ hA
    (injectiveOnShift_diagramStack_of_least _ B (v := ⟨.chart₁, by simp⟩) (Or.inl rfl) ?_
      (hi (n + 1)))
    (injectiveOnShift_diagramStack_of_least _ (A ⊓ B) (v := m)
      ⟨⟨by simp [m], by simp [m]⟩, Or.inr (Or.inl rfl)⟩ hm (hi (n + 1)))
    (injectiveOnShift_diagramStack_of_least _ (A ⊓ B) (v := m)
      ⟨⟨by simp [m], by simp [m]⟩, Or.inr (Or.inl rfl)⟩ hm (hi n))
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ f h
    have f' : PoleArrow x y := f.hom
    cases f' <;> first
      | (exact absurd rfl hx)
      | simp_all [A, B]
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ f h
    have f' : PoleArrow x y := f.hom
    cases f' <;> first
      | (exact absurd rfl hx)
      | simp_all [A, B]
  · rintro ⟨w, hw⟩ (rfl | rfl | rfl | rfl)
    exacts [⟨𝟙 _⟩, nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_overlap⟩,
      nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_dual₁⟩,
      nonempty_hom_fullSubcategory ⟨PoleArrow.chart₁_dual⟩]

end LanglandsSpectral.PoleChart

end
