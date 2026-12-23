import Canon.Lemmas.LanglandsTheory.GrassmannianModels.Model
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PositionCharts
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitBounds
import Canon.Lemmas.LanglandsTheory.UnitLocus.Position
import Canon.Lemmas.LanglandsTheory.UnitSupport.Proofs.UnitLocusSupport

/-!
# Vanishing top degrees leave nothing off the unit locus

A sheaf on the local Hecke space of one point that is perverse on the Grassmannian and is the delta
crystal at the unit over every rational point has no values off the unit locus, as soon as at the
field points of the shape of a dominant `l ≠ 0` its top degree `-⟨2ρ, l⟩` vanishes: then its
values there are strictly below the bound of perversity.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main results

* `LanglandsTheory.isTrivialModification_of_hasPositionShape_zero`: the shape of position zero is
  that of the unit;
* `LanglandsTheory.forall_homologyVanishes_offUnit`: no values off the unit locus.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  ClassicalLanglands LanglandsStatement AlgebraicGeometry CartesianMonoidalCategory
open scoped MonObj

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ}

open FactorisationOperation ChainMoves in
/-- A point of the shape of position zero has trivial modification. -/
theorem isTrivialModification_of_hasPositionShape_zero [IsProper X.hom]
    {A : RootedGrassmannianPoint k H X 0} (h : HasPositionShape A P 0) :
    UnitLocus.IsTrivialModification A := by
  obtain ⟨s, hs, a, ϖ, v, -, -, hb⟩ := h
  rw [UnitLocus.cocharacterPoint_zero, mul_one] at hb
  let h₀ := A.startNode_le_offNode
  let h₁ := (ChainPoint.endNode A.isHecke).around_le_offPoints
    (Set.univ : Set (Label A.point.chain.operation))
  have hs' := act_proj_eq_id (C := A.point.chain)
    ((ChainPoint.endNode A.isHecke).around Set.univ) hs a⁻¹
  have hb' := hb.act_right a⁻¹
  rw [GrpObj.comp_inv, mul_inv_cancel] at hb'
  refine ⟨_, sectionAt h₀ A.frame A.frame_proj, hs',
    ⟨sectionAt_proj h₀ A.frame A.frame_proj, sectionAt_restrict h₀ A.frame A.frame_proj⟩, ?_⟩
  have he : sectionAt h₀ A.frame A.frame_proj =
      sectionAt h₁ _ hs' := ((GrpObj.RightAction.act_one_point _ _).symm.trans hb' :)
  rw [he]
  exact sectionAt_restrict h₁ _ hs'

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] [IsSmoothProjectiveCurve X.hom]
  {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

open UnitSupport in
omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- A point avoiding the unit locus has no extension of the shape of position zero. -/
theorem ne_zero_of_mem_offUnit {b c : (grassmannianGerbe k H X 0).obj}
    (hb : b ∈ (offUnit : Set (grassmannianGerbe k H X 0).obj)) (m : b ⟶ c)
    (hc : IsField ((grassmannianGerbe k H X 0).p.obj c)) {l : Λ →+ ℤ}
    (hs : HasPositionShape c.obj P l) : l ≠ 0 := by
  rintro rfl
  exact hb c m hc.nontrivial (isTrivialModification_of_hasPositionShape_zero hs)

open UnitSupport in
/-- **No values off the unit locus**, when the top degree vanishes at the field points that are of
the shape of a dominant `l ≠ 0` after an extension. -/
theorem forall_homologyVanishes_offUnit (hH : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H Λ) (hperverse : IsShiftedPerverse M hM)
    (hdelta : ∀ x, IsDeltaAtUnit P M hM x)
    (htop : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
        ∀ (c : (grassmannianGerbe k H X 0).obj) (_ : ClassicalPrestack.classicalPointAt y ⟶ c)
          (l : Λ →+ ℤ), IsField ((grassmannianGerbe k H X 0).p.obj c) → P.IsDominant l → l ≠ 0 →
          HasPositionShape c.obj P l →
          ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
            ).toDGModule.HomologyVanishes (-(l P.twoRho)))
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌)
    (hy : ClassicalPrestack.classicalPointAt y ∈ offUnit) (n : ℤ) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes n := by
  refine homologyVanishes_of_avoiding M hM hperverse
    (fun a ha hft hfin e he R hR z hz hoff φ hφ j hj => ?_) y hy n
  have hb := isField_classicalPointAt hR hz
  by_cases hx : ∃ x, RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt z)
  · obtain ⟨x, hx⟩ := hx
    obtain ⟨a', x', ψ, m, hft', hx', hψ⟩ := exists_model_grassmannianRoots hH _ hb
    let _ : Field ((grassmannianGerbe k H X 0).p.obj x') := hx'.toField
    have : IsDomain ((grassmannianGerbe k H X 0).p.obj a') :=
      hψ.isDomain ((grassmannianGerbe k H X 0).p.map ψ).hom.toRingHom
    obtain ⟨g, hg, l, hl, hfield, -⟩ := exists_open_fieldPosition hH P a'
    obtain ⟨c, m', hc, hs⟩ := hfield x' ψ hx' ((map_ne_zero_iff _ hψ).2 hg)
    exact forall_homologyVanishes_of_isDeltaAtUnit hH (hdelta x) hR hz (m ≫ m') hc
      (hx.of_hom (m ≫ m')) hl hs (Or.inl (ne_zero_of_mem_offUnit hoff (m ≫ m') hc hs))
  obtain ⟨c, m, l, hl, hc, hs, hle⟩ :=
    exists_position_of_model P hH a _ hfin he φ hφ hb fun x h => hx ⟨x, h⟩
  rcases eq_or_lt_of_le (show -(l P.twoRho) ≤ j by omega) with h | h
  · exact h ▸ htop R hR z hz c m l hc hl (ne_zero_of_mem_offUnit hoff m hc hs) hs
  · exact forall_homologyVanishes_of_twoRho_lt hH hperverse hdelta hR hz m hc hl hs h

end LanglandsTheory

end
