import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.FurtherNotions.CrossChains.PushedScalar

/-!
# A run of a chain over a field with lattices of index two

Let the functions on the disc of a chain over a field be the power series, with the graph cut out
by the variable, and let the ends of a run have bases of adjoint sections in which the agreeing
pairs are `(t² a, b, c)`, `(a, b, t² c)`.  Then these pairs are a common lattice of codimension two,
the relative determinant of the run has dimension one, and an endomorphism that acts by
`diag(c₀, c₁, c₂)` multiplies it by `(c₂ / c₀) ^ 2`.

## Main results

* `LanglandsTheory.RunDetExamples.exists_commonLattice_and_finrank_runDet`
* `LanglandsTheory.RunDetExamples.isRunPushed_diagonal_iff`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra InfinityCat
open LanglandsStatement FactorisationOperation RelativeDet
open scoped PowerSeries

namespace LanglandsTheory.RunDetExamples

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)}
  (hA : IsField A.algebra) {D : RootSet A.operation} (hL : D.labels = Set.univ)
  (φ : (PuncturedDiscData.functionsFunctor.obj (A.discOn Set.univ) : Type u) ≃+*
    PowerSeries (A.algebra : Type u))
  (hC : ∀ r, φ (PuncturedDiscData.baseHom (A.discOn Set.univ) r) = PowerSeries.C r)
  (hJ : A.graphsUnionIdeal Set.univ = Ideal.span {φ.symm PowerSeries.X})
  (B₀ : Module.Basis (Fin 3) (PuncturedDiscData.functionsFunctor.obj (A.discOn Set.univ))
    (A.SectionsOn Set.univ D.before))
  (B₁ : Module.Basis (Fin 3) (PuncturedDiscData.functionsFunctor.obj (A.discOn Set.univ))
    (A.SectionsOn Set.univ D.after))
  (hΓ : ∀ (h : ChainNode.AgreesOff D.before D.after Set.univ) s t, (s, t) ∈ A.agreeing h ↔
    φ (B₀.repr s 0) = PowerSeries.X ^ 2 * φ (B₁.repr t 0) ∧
      φ (B₀.repr s 1) = φ (B₁.repr t 1) ∧ φ (B₁.repr t 2) = PowerSeries.X ^ 2 * φ (B₀.repr s 2))

include hA hL hC hJ hΓ

/-- **The agreeing pairs are a common lattice of codimension two, and the relative determinant has
dimension one.** -/
theorem exists_commonLattice_and_finrank_runDet :
    (∃ L : CommonLattice A.algebra (A.graphsUnionIdeal D.labels)
        (A.agreeing D.agreesOff_before_after), L.pairs = A.agreeing D.agreesOff_before_after ∧
      Module.finrank A.algebra (_ ⧸ L.left) = 2 ∧ Module.finrank A.algebra (_ ⧸ L.right) = 2) ∧
      Module.finrank A.algebra (A.RunDet D) = 1 := by
  have key : ∀ (L' : Set (Label A.operation)), L' = Set.univ →
      ∀ h : ChainNode.AgreesOff D.before D.after L',
        (∃ L : CommonLattice A.algebra (A.graphsUnionIdeal L') (A.agreeing h),
          L.pairs = A.agreeing h ∧ Module.finrank A.algebra (_ ⧸ L.left) = 2 ∧
            Module.finrank A.algebra (_ ⧸ L.right) = 2) ∧
          Module.finrank A.algebra
            (relativeDetLine A.algebra (A.graphsUnionIdeal L') (A.agreeing h)) = 1 := by
    rintro _ rfl h
    exact exists_commonLattice_and_finrank hA φ hC B₀ B₁ (hΓ h) hJ
  exact key _ hL _

/-- **An endomorphism that acts by `diag(c₀, c₁, c₂)`** pushes an element of the relative
determinant to its multiple by `(c₂ / c₀) ^ 2` alone. -/
theorem isRunPushed_diagonal_iff (g : ChainPoint.Hom A A) (hg : ∀ r, g.map.hom r = r)
    (hD : RootSet.IsComap g.operation D D) {c : Fin 3 → A.algebraˣ}
    (h₀ : ∀ (h : D.before.around Set.univ ≤ (D.before.around Set.univ).lift g.operation) v i,
      B₀.repr (ChainPoint.pushSections g h v) i =
        B₀.repr v i * PuncturedDiscData.baseHom (A.discOn Set.univ) (c i))
    (h₁ : ∀ (h : D.after.around Set.univ ≤ (D.after.around Set.univ).lift g.operation) v i,
      B₁.repr (ChainPoint.pushSections g h v) i =
        B₁.repr v i * PuncturedDiscData.baseHom (A.discOn Set.univ) (c i))
    {ω ζ : A.RunDet D} :
    ChainPoint.IsRunPushed g hD ω ζ ↔ (c 0 : A.algebra) ^ 2 • ζ = (c 2 : A.algebra) ^ 2 • ω := by
  have key : ∀ (L : Set (Label A.operation)), L = Set.univ →
      ∀ (h : ChainNode.AgreesOff D.before D.after L)
        (hb : D.before.around L ≤ (D.before.around L).lift g.operation)
        (ha : D.after.around L ≤ (D.after.around L).lift g.operation)
        (ω ζ : relativeDetLine A.algebra (A.graphsUnionIdeal L) (A.agreeing h)),
        IsPushedBy (ChainPoint.pushSections g hb) (ChainPoint.pushSections g ha) ω.1 ζ.1 ↔
          (c 0 : A.algebra) ^ 2 • ζ = (c 2 : A.algebra) ^ 2 • ω := by
    rintro _ rfl h hb ha ω ζ
    exact FurtherNotions.CrossChains.isPushedBy_diagonal_iff hA φ hC B₀ B₁ (hΓ h) hJ hg (h₀ hb) (h₁ ha)
  exact key _ hL _ hD.before_le_lift hD.after_le_lift ω ζ

end LanglandsTheory.RunDetExamples

end
