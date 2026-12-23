import Canon.Lemmas.LanglandsTheory.LoopPosition.FieldPosition
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionDimension
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionValues

/-!
# From bounds at positions to smooth quasi-finite charts

A sheaf on the local Hecke space whose values vanish at the field points at rational labels and
above `β l` at those that after an extension have the shape of a dominant `l`, with
`β l + ⟨2ρ, l⟩ + 1 ≤ s`, vanishes above `s - d` at all smooth quasi-finite charts of dimension `d`:
over an open a model has one position, and then dimension at most `⟨2ρ, l⟩ + 1`.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 2.1.5.

## Main results

* `LanglandsTheory.exists_position_of_model`: the position of a model, with the dimension bound;
* `LanglandsTheory.valueVanishes_of_positionBounds`: the bound at charts.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  LanglandsStatement AlgebraicGeometry

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **The position of a model.**  The field point reached injectively by a model of dimension `e`
with finite rational fibres, at a label from no rational point, has after an extension the shape of
a dominant `l` with `e ≤ ⟨2ρ, l⟩ + 1`. -/
theorem exists_position_of_model (a b : (grassmannianGerbe k H X 0).obj)
    [IsDomain ((grassmannianGerbe k H X 0).p.obj a)]
    [Algebra.FiniteType k ((grassmannianGerbe k H X 0).p.obj a)]
    (hfin : HasFiniteRationalFibres _ a) {e : ℕ}
    (he : ringKrullDim ((grassmannianGerbe k H X 0).p.obj a) = e) (φ : a ⟶ b)
    (hφ : Function.Injective ((grassmannianGerbe k H X 0).p.map φ).hom)
    (hb : IsField ((grassmannianGerbe k H X 0).p.obj b))
    (hlb : ∀ x, ¬ RootedGrassmannianPoint.IsAt x b) :
    ∃ (c : (grassmannianGerbe k H X 0).obj) (_ : b ⟶ c) (l : Λ →+ ℤ), P.IsDominant l ∧
      IsField ((grassmannianGerbe k H X 0).p.obj c) ∧ HasPositionShape c.obj P l ∧
        (e : ℤ) ≤ l P.twoRho + 1 := by
  obtain ⟨g, hg, l, hl, hfield, hrat⟩ := exists_open_fieldPosition hH P a
  obtain ⟨d, hd, hle⟩ := exists_le_twoRho_add_one hH hl hfin he φ hφ hb hlb hg hrat
  have : Nontrivial ((grassmannianGerbe k H X 0).p.obj b) := hb.nontrivial
  obtain ⟨c, m, hc, hsc⟩ := hfield b φ hb ((map_ne_zero_iff _ hφ).2 hg)
  exact ⟨c, m, l, hl, hc, hsc, by omega⟩

variable (M : (localHeckeSheaves k H X) _⦋0⦌)
  (hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0)))

include hH in
/-- **From bounds by position to charts.** -/
theorem valueVanishes_of_positionBounds (s : ℤ) (β : (Λ →+ ℤ) → ℤ)
    (hβ : ∀ l, P.IsDominant l → β l + l P.twoRho + 1 ≤ s)
    (hzero : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
        ∀ x, RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt y) → ∀ (n : ℤ) i,
          ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
            ).toDGModule.HomologyVanishes n)
    (hpos : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
        ∀ (c : (grassmannianGerbe k H X 0).obj) (_ : ClassicalPrestack.classicalPointAt y ⟶ c)
          (l : Λ →+ ℤ), P.IsDominant l → IsField ((grassmannianGerbe k H X 0).p.obj c) →
          (∀ x, ¬ RootedGrassmannianPoint.IsAt x c) → HasPositionShape c.obj P l →
          ∀ n, β l < n → ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
            ).toDGModule.HomologyVanishes n)
    {d : ℕ} {z : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌}
    (hz : IsSmoothQuasiFiniteChart (grassmannianGerbe k H X 0) d z) {n : ℤ} (hn : s - d < n) :
    ValueVanishes _ (grassmannianRestriction M hM) z n := by
  refine valueVanishes_of_positions M hM (P := P) s β hzero hpos
    (fun a b ha hft hfin e he φ hφ hb hlb => ?_) hz hn
  obtain ⟨c, m, l, hl, hc, hsc, hle⟩ := exists_position_of_model P hH a b hfin he φ hφ hb hlb
  exact ⟨c, m, l, hl, hc, hsc, by have := hβ l hl; omega⟩

end LanglandsTheory

end
