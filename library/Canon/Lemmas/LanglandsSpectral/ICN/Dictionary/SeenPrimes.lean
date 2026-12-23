import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.ChartSquare
import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.FamilyCategory
import Canon.Lemmas.LanglandsSpectral.ICN.FamilyOpen
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# The primes of a family met by a chart of bundles

The primes of a family on two charts at which it is met by a chart of bundles are the image of a
smooth algebra over it, so open.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: Stacks Project, Section 4, Lemma 4.7.

## Main results

* `LanglandsSpectral.ChartFamily.isOpen_seenPrimes`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open AlgebraicGeometry InfinityCat DerivedGeometry
open ClassicalLanglands ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor
open ClassicalLanglands.Picard (TwoChartCover)

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {R : Type u} [CommRing R]
  [Algebra k R] {TR : TwoChartTorsor H C.toTwoChartCurve R}

/-- **The primes of a family met by a chart of bundles form an open set.** -/
theorem ChartFamily.isOpen_seenPrimes (M : Model TR)
    (hM : (Bun.toBase : Bun X ((Spec (.of H)).asOver (Spec (.of k))) ⥤ _).IsSchematicAt
      (@IsAffineHom ⊓ @Smooth) M.obj) (c : ChartFamily H C.toTwoChartCurve) :
    IsOpen (seenPrimes (ChartFamily.algebra H C.toTwoChartCurve)
      (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve) c) := by
  obtain ⟨A, _, _, a, b, U, v₁, v₂, hb, huniv⟩ := exists_smooth_square M hM c.family
  suffices h : seenPrimes (ChartFamily.algebra H C.toTwoChartCurve)
      (⟨CommAlgCat.of k R, TR⟩ : ChartFamily H C.toTwoChartCurve) c =
      Set.range (PrimeSpectrum.comap b.toRingHom) by
    rw [h]
    algebraize [b.toRingHom]
    exact (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
      (R := c.base) (S := A)).isOpen_range
  ext q
  constructor
  · rintro ⟨c', m, n, q', rfl⟩
    obtain ⟨g, ⟨w, -, hw⟩, -⟩ := huniv c'.base n.base.hom m.base.hom c'.family n.map m.map
    exact ⟨PrimeSpectrum.comap g.toRingHom q',
      congrArg (fun φ : c.base →ₐ[k] c'.base ↦ PrimeSpectrum.comap φ.toRingHom q') hw.1⟩
  · rintro ⟨q', rfl⟩
    exact ⟨⟨CommAlgCat.of k A, U⟩, ⟨CommAlgCat.ofHom b, v₂⟩, ⟨CommAlgCat.ofHom a, v₁⟩, q',
     
      rfl⟩

end LanglandsSpectral

end
