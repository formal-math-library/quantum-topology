import Canon.Lemmas.LanglandsTheory.LoopFamilies.CellArc
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.Attainment
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionValues

/-!
# Bounds at positions from bounds at charts

For every dominant cocharacter `l` there is a model of dimension `⟨2ρ, l⟩ + 1` of a point at a label
from no rational point of the shape of `l`: the orbit contains an affine space of dimension
`⟨2ρ, l⟩`, moved along the curve.  So vanishing above `s - d` at smooth quasi-finite charts of
dimension `d` gives vanishing above `s - ⟨2ρ, l⟩ - 1` at the points of position `l`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 2.1.5.

## Main results

* `LanglandsTheory.exists_positionModel`: the model;
* `LanglandsTheory.forall_homologyVanishes_of_position`: the bound.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  ClassicalLanglands LanglandsStatement AlgebraicGeometry

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ}
  (hH : HopfAlgebra.IsReductive k H) (hl : P.IsDominant l)

include hH hl in
/-- **Every dominant position has a model of full dimension.** -/
theorem exists_positionModel :
    ∃ (a b : (grassmannianGerbe k H X 0).obj) (φ : a ⟶ b) (e : ℕ),
      (e : ℤ) = l P.twoRho + 1 ∧
      IsDomain ((grassmannianGerbe k H X 0).p.obj a) ∧
      Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a) ∧
      HasFiniteRationalFibres _ a ∧
      ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e ∧
      Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom ∧
      IsField ((grassmannianGerbe k H X 0).p.obj b) ∧ (∀ x, ¬ RootedGrassmannianPoint.IsAt x b) ∧
      HasPositionShape b.obj P l := by
  obtain ⟨d, a, hd, ha⟩ := LoopFamilies.exists_cellArc P hH hl
  obtain ⟨A, b, φ, h⟩ := exists_positionModel_of_arc (X := X) (l := l) hH a ha
  exact ⟨A, b, φ, d + 1, by push_cast; rw [hd], h⟩

include hH hl in
/-- **Vanishing at charts bounds the values at the points of a position.** -/
theorem forall_homologyVanishes_of_position (M : (localHeckeSheaves k H X) _⦋0⦌)
    (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) (s : ℤ)
    (hF : ∀ (d : ℕ) z, IsSmoothQuasiFiniteChart (grassmannianGerbe k H X 0) d z → ∀ n, s - d < n →
      ValueVanishes _ (grassmannianRestriction M hM) z n)
    {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} (hR : IsFieldAlgebra R)
    {y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    {c : (grassmannianGerbe k H X 0).obj} (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (hc : IsField ((grassmannianGerbe k H X 0).p.obj c))
    (hlc : ∀ x, ¬ RootedGrassmannianPoint.IsAt x c) (hsc : HasPositionShape c.obj P l)
    {n : ℤ} (hn : s - (l P.twoRho + 1) < n) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  obtain ⟨a, b, φ, e, he, _, _, hfin, hdim, hφ, hb, hlb, hsb⟩ :=
    exists_positionModel (X := X) hH hl
  exact forall_homologyVanishes_of_positionModel hH M hM s hF hfin hdim φ hφ hb hlb hsb hR hy m hc
    hlc hsc (he ▸ hn)

end LanglandsTheory

end
