import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PerfectEquivalences
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.QuotientSchemePerfect
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnitLocusScheme

/-!
# The quotient of a smooth unit locus is perfect

For a group acting on the points of an algebra at which finitely many functions with smooth
localisations generate the unit ideal, every stack universal under the points of the quotient is a
perfect Artin stack.

See more: Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*, Corollary 3.22.

## Main results

* `LanglandsSpectral.isPerfectArtinStack_quotient_unitLocus`: the theorem.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] {A : ActedFunctor (affineGroupFunctor k H)}

/-- **The quotient of a smooth unit locus is perfect.** -/
theorem isPerfectArtinStack_quotient_unitLocus (A₀ : CommAlgCat.{u} k) {ι : Type*} [Finite ι]
    (f : ι → A₀) (hf : ∀ i, Algebra.Smooth k (Localization.Away (f i)))
    (e : ∀ R : CommAlgCat.{u} k,
      A.space.obj R ≃ {x : A₀ ⟶ R // Ideal.span (Set.range fun i => x.hom (f i)) = ⊤})
    (he : ∀ {R S : CommAlgCat.{u} k} (g : R ⟶ S) (x : A.space.obj R),
      (e S (A.space.map g x)).1 = (e R x).1 ≫ g)
    {W : DerivedGeometry.Prestack k} {η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W.obj}
    (hη' : IsUniversalMapTo IsDerivedStack η') : IsPerfectArtinStack W := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨X, hsep, hsm, hqa, eX, heX, -⟩ := exists_scheme_unitLocus A₀ f hf
  let α := unitLocusPointsIso f e he eX heX
  obtain ⟨B, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H)
  obtain ⟨W₁, φ, e', η'', hφ, he', hη'', hfac, -⟩ := exists_quotientModel η η' hη.2.1 hη'
  let BG : DerivedGeometry.Prestack k := ⟨B, hη.1⟩
  let W' : DerivedGeometry.Prestack k := ⟨W₁, hη''.1⟩
  have hP : IsPerfectArtinStack W' :=
    isPerfectArtinStack_quotientModel (BG := BG) (W := W') α hη hη'' φ hφ hfac
  obtain ⟨-, g, hg, h₁, h₂⟩ := he'
  have : Quasicategory W.obj.left := quasicategory_of_leftFibrations W.property
  have : Quasicategory W'.obj.left := quasicategory_of_leftFibrations W'.property
  exact isPerfectArtinStack_of_equivalence (ObjectProperty.homMk (Over.homMk g hg) : W' ⟶ W)
    ⟨inferInstance, inferInstance, e'.left, h₂.areNaturallyEquivalent.symm,
      h₁.areNaturallyEquivalent.symm⟩ hP

end LanglandsSpectral

end
