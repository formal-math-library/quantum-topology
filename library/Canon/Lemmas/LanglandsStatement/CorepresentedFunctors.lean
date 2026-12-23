import Canon.LanglandsStatement.HalfTwistedModule
import Canon.Lemmas.LanglandsStatement.TensorAdjoint

/-!
# Functors corepresented by compact half-twisted D-modules

A functor from half-twisted D-modules to complexes that is corepresented by a compact `A` has at `B`
the complex of maps from `A` to `B`: its classes are the classes of maps from `A` to `B`.  The
composite of such a functor with the right adjoint of a linear functor `F` is corepresented by
`F A`.

## Main results

* `LanglandsStatement.IsCompactlyCorepresented.exists_homEquiv`: maps out of the object.
* `LanglandsStatement.IsCompactlyCorepresented.comp_rightAdjoint`: composites.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open scoped Cardinal

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **The value at `B` of a corepresented functor is the complex of maps from `A` to `B`.** -/
theorem IsCompactlyCorepresented.exists_homEquiv
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsCompactlyCorepresented c) :
    ∃ A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ A ∧
      ∀ B, Nonempty ((hoObj (Prestack.structureSheaf (Prestack.point k)) ⟶ hoObj (c.app _ B)) ≃
        (hoObj A ⟶ hoObj B)) :=
  let ⟨A, _, hA, hT, hR⟩ := hc
  ⟨A, hA, nonempty_homEquiv_of_isRightAdjointOn hT hR⟩

/-- **Composites with right adjoints**: if `F` commutes with tensoring by complexes, keeps compact
objects and has the right adjoint `G`, and `c` is corepresented by `A`, then `G` followed by `c` is
corepresented by `F A`. -/
theorem IsCompactlyCorepresented.comp_rightAdjoint {X' : ClassicalPrestack k} {L' : StackLine X'}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsCompactlyCorepresented c) {F : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L'}
    {G : (halfTwisted L' : SSet.{u + 1}) ⟶ halfTwisted L} (hG : IsRightAdjointOn F (𝟙 _) G)
    (hF : ∀ (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
      (Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L),
      IsTensorWith A.1 (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
          (Ψ ≫ (halfTwisted L).ι) →
        IsTensorWith (F.app _ A).1
          (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L').deRham))
          ((Ψ ≫ F) ≫ (halfTwisted L').ι))
    (hF' : ∀ A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ A →
      SSet.IsCardinalCompact.{u} ℵ₀ (F.app _ A)) : IsCompactlyCorepresented (G ≫ c) := by
  obtain ⟨A, Ψ, hA, hT, hR⟩ := hc
  let P : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}),
    Prestack.quasicategory_qcoh _⟩
  let H : SSet.QCat.{u + 1} := ⟨(halfTwisted L : SSet.{u + 1}), quasicategory_halfTwisted⟩
  let H' : SSet.QCat.{u + 1} := ⟨(halfTwisted L' : SSet.{u + 1}), quasicategory_halfTwisted⟩
  obtain ⟨adj⟩ := nonempty_adjunction_of_isRightAdjointOn (C := P) (D := H)
    (Ψ := ObjectProperty.homMk Ψ) (c := ObjectProperty.homMk c) hR
  obtain ⟨adj'⟩ := nonempty_adjunction_of_isRightAdjointOn (C := H) (D := H')
    (Ψ := ObjectProperty.homMk F) (c := ObjectProperty.homMk G) hG
  obtain ⟨adj''⟩ := adj.nonempty_comp adj'
  exact ⟨F.app _ A, Ψ ≫ F, hF' A hA, hF A Ψ hT,
    (isRightAdjointOn_iff adj'' (𝟙 _) (G ≫ c)).2 (areNaturallyEquivalent_refl _)⟩

end LanglandsStatement

end
