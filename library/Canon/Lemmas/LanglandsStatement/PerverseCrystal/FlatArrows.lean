import Canon.Lemmas.DerivedGeometry.SingularSupport.SupportedRetract
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.LanglandsTheory.Rigidity.MapSpaceSpheres
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.BoundedMaps
import Canon.Lemmas.FurtherNotions.InfinityCat.Generation
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Contraction
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.SectionMaps

/-!
# Maps of quasi-coherent sheaves at a flat dg point

The space of maps between the values of two quasi-coherent sheaves at a dg point is the fibre there
of the arrows between the sheaves.  Bounds on the homology of the values pass along flat maps of dg
points.  So let `y` be flat over a dg point `w` where `F` has no homology below degree `a`.

## Main results

* `DerivedGeometry.trivialFibrations_fibre_sheafArrows`: the maps from `F` to `M` at `y` form a
  contractible space if `M` has no homology from degree `a` on at `w`;
* `DerivedGeometry.exists_filler_fibre_sheafArrows`: they form a discrete space if `M` has no
  homology above degree `a` at `w`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open SatakeTheory (sheafArrows)

noncomputable section

namespace DerivedGeometry

open Prestack

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {F M : (QCoh Y : SSet.{u + 1}) _⦋0⦌}
  {w y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **The fibre of the arrows between two sheaves** at a dg point is the space of maps between their
values there. -/
theorem exists_mapSpace_iso_fibre_sheafArrows (F M : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (hy : (dgPoints.algebra Y).app _ y = algebraVertex S) :
    ∃ b c : (moduleCategory S) _⦋0⦌, (moduleCategoryIncl S).app _ b = sectionValue Y F y ∧
      (moduleCategoryIncl S).app _ c = sectionValue Y M y ∧
      Nonempty ((moduleCategory S).mapSpace b c ≅
        (InfinityCat.fibre (sheafArrows F M).hom y : SSet.{u + 1})) := by
  obtain ⟨κ, hκ, -⟩ := SatakeTheory.Tori.exists_mapSpace_iso rfl (M := F) (N := M) hy
  exact ⟨_, _, (SatakeTheory.Tori.value_app_eq_incl rfl hy).symm.trans (MarkedPair.value_app_eq _ y),
    (SatakeTheory.Tori.value_app_eq_incl rfl hy).symm.trans (MarkedPair.value_app_eq _ y),
    ⟨asIso κ ≪≫ (IsPullback.of_hasPullback _ _).isoIsPullback _ _ (isPullback_fibre_const _ _)⟩⟩

/-- A flat edge of dg points is one over a flat map of algebras. -/
theorem exists_isFlatMap_of_edge (e : SSet.Edge w y)
    (he : animatedAlgebras.IsFlat ((toAnimated k).app _ ((dgPoints.algebra Y).app _ e.edge))) :
    ∃ (R S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ S.1),
      CommDGAlgCat.IsFlatMap φ ∧ (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ w)
  obtain ⟨S, hS⟩ := exists_algebraVertex_eq ((dgPoints.algebra Y).app _ y)
  obtain ⟨φ, hφ⟩ := exists_algebraEdge_eq ((e.map (dgPoints.algebra Y)).ofEq hR.symm hS.symm)
  exact ⟨R, S, φ, isFlatMap_of_isFlat φ (hφ ▸ he), hφ.symm⟩

variable (e : SSet.Edge w y) {φ : R.1 ⟶ S.1} (hφ : CommDGAlgCat.IsFlatMap φ)
  (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge)

include hφ he

/-- Vanishing homology of the values of a sheaf passes along flat maps. -/
theorem homologyVanishes_sectionValue_of_isFlatMap {m : ℤ}
    (h : ∀ i, ((tupleOf (sectionValue Y F w)).obj i).toDGModule.HomologyVanishes m) :
    ∀ i, ((tupleOf (sectionValue Y F y)).obj i).toDGModule.HomologyVanishes m := by
  obtain ⟨P, Q, hP, hQ, hg⟩ := exists_homology_baseChange F e hφ he
  obtain ⟨g, hg⟩ := hg m
  have hval (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
      tupleOf (sectionValue Y F z) = valueTuple Y F z :=
    congrArg tupleOf (sectionValue_eq_underlyingEvaluation F z)
  rw [hval, hP] at h
  rw [hval, hQ]
  have := (DGModule.homologyVanishes_iff_subsingleton m).1 (h 0)
  exact fun _ => (DGModule.homologyVanishes_iff_subsingleton m).2 hg.subsingleton_target

/-- The arrows between two sheaves at a flat dg point are the maps between two modules without
homology where the sheaves have none. -/
theorem exists_mapSpace_iso_of_isFlatMap (F M : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ b c : (moduleCategory S) _⦋0⦌,
      (∀ m, (∀ i, ((tupleOf (sectionValue Y F w)).obj i).toDGModule.HomologyVanishes m) →
        ∀ i, ((tupleOf ((moduleCategoryIncl S).app _ b)).obj i).toDGModule.HomologyVanishes m) ∧
      (∀ m, (∀ i, ((tupleOf (sectionValue Y M w)).obj i).toDGModule.HomologyVanishes m) →
        ∀ i, ((tupleOf ((moduleCategoryIncl S).app _ c)).obj i).toDGModule.HomologyVanishes m) ∧
      Nonempty ((moduleCategory S).mapSpace b c ≅
        (InfinityCat.fibre (sheafArrows F M).hom y : SSet.{u + 1})) := by
  obtain ⟨b, c, hb, hc, hκ⟩ := exists_mapSpace_iso_fibre_sheafArrows F M (y := y) (S := S) (by
    rw [← e.tgt_eq, SSet.δ_naturality_apply, he]
    exact (algebraEdge φ).tgt_eq)
  refine ⟨b, c, fun m h => ?_, fun m h => ?_, hκ⟩
  · rw [hb]
    exact homologyVanishes_sectionValue_of_isFlatMap e hφ he h
  · rw [hc]
    exact homologyVanishes_sectionValue_of_isFlatMap e hφ he h

variable {a : ℤ}
  (hF : ∀ m < a, ∀ i, ((tupleOf (sectionValue Y F w)).obj i).toDGModule.HomologyVanishes m)

include hF

/-- **At a flat dg point maps from `F` to `M` form a contractible space** if `F` has no homology
below degree `a` and `M` none from degree `a` on. -/
theorem trivialFibrations_fibre_sheafArrows
    (hM : ∀ m, a ≤ m →
      ∀ i, ((tupleOf (sectionValue Y M w)).obj i).toDGModule.HomologyVanishes m) :
    SSet.trivialFibrations
      (toUnit (InfinityCat.fibre (sheafArrows F M).hom y : SSet.{u + 1})) := by
  obtain ⟨b, c, hb, hc, ⟨κ⟩⟩ := exists_mapSpace_iso_of_isFlatMap e hφ he F M
  exact (trivialFibrations_toUnit_iff_of_iso κ).1
    ((FurtherNotions.Generation.trivialFibrations_toUnit_homSpace_iff b c).2
      (arrowsFill_of_bounds (fun i m hm => hb m (hF m hm) i) fun i m hm => hc m (hM m hm) i))

/-- **At a flat dg point maps from `F` to `M` form a discrete space** if `F` has no homology below
degree `a` and `M` none above. -/
theorem exists_filler_fibre_sheafArrows
    (hM : ∀ m, a < m →
      ∀ i, ((tupleOf (sectionValue Y M w)).obj i).toDGModule.HomologyVanishes m) (n : ℕ)
    (u : (∂Δ[n + 2] : SSet.{u + 1}) ⟶
      (InfinityCat.fibre (sheafArrows F M).hom y : SSet.{u + 1})) :
    ∃ t : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ t = u := by
  obtain ⟨b, c, hb, hc, ⟨κ⟩⟩ := exists_mapSpace_iso_of_isFlatMap e hφ he F M
  have hC := FurtherNotions.PerfectModules.isStableCategory_moduleCategory S
  obtain ⟨v, hv⟩ := exists_isSuspension_to hC c
  obtain ⟨t, ht⟩ := LanglandsTheory.exists_filler_mapSpace_of_loop hC hv
    (arrowsFill_of_bounds (fun i m hm => hb m (hF m hm) i) fun i m hm =>
      (SheafSuspensions.homologyVanishes_iff_of_isSuspension hv m).1
        (hc _ (hM _ (by omega))) i) n (u ≫ κ.inv)
  exact ⟨t ≫ κ.hom, by rw [reassoc_of% ht, Iso.inv_hom_id, Category.comp_id]⟩

end DerivedGeometry
