import Canon.Lemmas.LanglandsSpectral.ICN.PoleDiagram

/-!
# Adapted charts with poles

Charts with poles are adapted when they are two open charts covering the scheme and meeting in the
overlap, with étale coordinates such that the field of the second chart is dual to its coordinate
and that of the first is the dual field times the equation `h` of the poles, a unit on the overlap.
Then connections along these fields are connections on the scheme with poles along `h`.

## Main definitions

* `LanglandsSpectral.PoleChart.IsAdapted`: the condition.
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial

noncomputable section

namespace LanglandsSpectral.PoleChart

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- The charts are open, cover and meet in the overlap; their fields are dual to étale coordinates,
that of the first chart times `h`, which is invertible on the overlap. -/
structure IsAdapted (P : PoleChart X) : Prop where
  isOpenImmersion₀ : IsOpenImmersion P.ι₀.left
  isOpenImmersion₁ : IsOpenImmersion P.ι₁.left
  covers : Set.range P.ι₀.left ∪ Set.range P.ι₁.left = Set.univ
  isPullback : IsPullback (algHomEquivSpec P.C.i₀) (algHomEquivSpec P.C.i₁) P.ι₀ P.ι₁
  exists_coordinate₀ : ∃ φ : k[X] →ₐ[k] P.C.A₀,
    φ.toRingHom.Etale ∧ P.F.D₀ (φ Polynomial.X) = P.h
  exists_coordinate₁ : ∃ φ : k[X] →ₐ[k] P.C.A₁,
    φ.toRingHom.Etale ∧ P.F.D₁ (φ Polynomial.X) = 1
  isUnit_overlap : IsUnit (P.C.i₀ P.h)

end LanglandsSpectral.PoleChart

end
