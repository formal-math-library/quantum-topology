import Canon.LanglandsStatement.LanglandsFunctor

/-!
# The two laws of the coarse Langlands functor

A Langlands functor has two properties: it intertwines Hecke functors with tensor products with the
evaluations, and its global sections are the vacuum coefficient.  Most lemmas about it use these
alone, for any groups, any map of families and any functor in place of the coefficient, and also
for functors whose other data are not fixed yet.

## Main definitions

* `LanglandsStatement.HasLanglandsLawsFor`: the laws for one ratio of relative determinants.
* `LanglandsStatement.HasLanglandsLaws`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat
  ClassicalLanglands

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  (η : classifyingPoints k Hd ⟶ BG.obj) {L : StackLine (bunStack X (hopfGroup k H))}
  (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))

/-- The two properties that characterise the coarse Langlands functor, for any map `S` of families,
any functor `coeff` and the ratio `χ` of relative determinants: the functor `coarse` from
half-twisted crystals on the stack of bundles to quasi-coherent sheaves on the stack of local
systems intertwines the Hecke functors of `S` with tensor products with the evaluations, and global
sections after it are `coeff`, linearly over complexes.  The ratio compares the half-twists at the
two ends of a modification. -/
def HasLanglandsLawsFor {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k))
    (coarse : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)) : Prop :=
  ∃ (Φ : satakeDomain (globalAutomorphicFamily.keepColours χ hχ) S ⟶ spectralFamily X BG)
    (e : (halfTwisted L : SSet.{u + 1}) ⟶
      fibre (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S ≫
        globalAutomorphicFamily.proj χ hχ) moduleVertex),
    IntertwinesHecke (spectralFamily.proj X BG) X η (globalAutomorphicFamily.proj χ hχ)
        (globalAutomorphicFamily.keepScalars χ hχ) (spectralFamily.keepColours X BG)
        (spectralFamily.keepScalars X BG) (globalAutomorphicFamily.fromBunSheaves χ hχ)
        (spectralFamily.fromSheaves X BG) Φ e coarse ∧
      HasSections (pointFamily.proj k) (pointFamily.toLocalSystems X BG)
        (spectralFamily.keepScalars X BG) (pullback.fst _ S ≫ globalAutomorphicFamily.proj χ hχ)
        (pullback.fst _ S ≫ globalAutomorphicFamily.keepScalars χ hχ) Φ e
        (pointFamily.fromComplexes k) coeff

/-- The two properties that characterise the coarse Langlands functor, for some ratio of relative
determinants. -/
def HasLanglandsLaws
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k))
    (coarse : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)) : Prop :=
  ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ), HasLanglandsLawsFor η S hχ coeff coarse

end LanglandsStatement

end
