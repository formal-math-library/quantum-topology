import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.PointModuleFibre
import Canon.Lemmas.LanglandsStatement.LanglandsLaws
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullbackClause

/-!
# Coefficients up to natural equivalence

Two functors that read one functor at a point agree up to natural equivalence, and being a
Langlands functor depends on the coefficient only up to natural equivalence.  So for a torus one
coefficient stands for all.

## Main results

* `LanglandsTheory.areNaturallyEquivalent_of_isPullbackToPoint`
* `LanglandsTheory.hasLanglandsLaws_of_coefficient`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  DerivedGeometry LanglandsStatement AlgebraicGeometry ClassicalLanglands

namespace LanglandsTheory

/-- Two functors that read one functor at the point are naturally equivalent, on a prestack with
contractible spaces of points. -/
theorem areNaturallyEquivalent_of_isPullbackToPoint {k : Type u} [CommRing k] [Algebra ℚ k]
    {A : SSet.{u + 1}} {Z : Prestack k} (hZ : SSet.trivialFibrations Z.proj)
    {Q : A ⟶ Prestack.QCoh Z} {c c' : A ⟶ Prestack.QCoh (Prestack.point k)}
    (hc : IsPullbackToPoint Q c) (hc' : IsPullbackToPoint Q c') :
    AreNaturallyEquivalent c c' := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hP, hQ, G, h₁, -⟩ := Prestack.isEquivalence_underlyingPullback_toPoint Z hZ
  have h := (hc.trans hc'.symm).comp_right G
  have ha := h₁.comp_left c
  have hb := h₁.comp_left c'
  simp only [Category.assoc, Category.comp_id] at h ha hb
  exact (ha.trans h).trans hb.symm

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- A Langlands functor over a coefficient is one over every equivalent coefficient. -/
theorem hasLanglandsLaws_of_coefficient
    {coeff coeff' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (h : HasLanglandsLaws η S coeff c) (hd : AreNaturallyEquivalent coeff coeff') :
    HasLanglandsLaws η S coeff' c := by
  have := quasicategory_fibre_pointFamily k
  obtain ⟨χ, hχ, Φ, e, hI, G, hG, e', g₁, g₂, g₃, g₄, g₅⟩ := h
  exact ⟨χ, hχ, Φ, e, hI, G, hG, e', g₁, g₂, g₃, g₄,
    g₅.trans (hd.comp_right (pointFamily.fromComplexes k))⟩

end LanglandsTheory

end
