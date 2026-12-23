import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.LeftFibrationHomotopies

/-!
# Maps to constant left fibrations

The morphisms from a left fibration `X` over `T` to a constant one with fibre a Kan complex `W`
are, in the homotopy category of left fibrations, the homotopy classes of maps from the total
object of `X` to `W`.  So a base change that is bijective on these morphisms for every `W` is a
weak equivalence of total objects.

## Main results

* `FurtherNotions.homMk_nerveEdge_eq_iff_mk_eq`: classes of morphisms to a constant left fibration.
* `FurtherNotions.isWeakEquivalence_pullbackOverMap_of_bijective`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory HigherCat
open InfinityCat InfinityFoundations CoherentNerve
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FurtherNotions

/-- A map of simplicial sets is bijective on the classes of edges between two vertices. -/
def IsClassBijection {A B : SSet.{u}} (f : A ⟶ B) (x y : A _⦋0⦌) : Prop :=
  Function.Bijective fun m : LeftClass.hoObj x ⟶ LeftClass.hoObj y =>
    (hoFunctor.map f).toFunctor.map m

variable {S T W : SSet.{u}}

/-- A left fibration with its total object mapped to `W` is constant with fibre `W`. -/
abbrev IsConstantFibration (Y : SSet.LFib T) (w : Y.obj.left ⟶ W) : Prop :=
  IsPullback w Y.obj.hom (stdSimplex.isTerminalObj₀.from W) (stdSimplex.isTerminalObj₀.from T)

variable {X Y : SSet.LFib T} {w : Y.obj.left ⟶ W} (hw : IsConstantFibration Y w)
include hw

/-- Maps to the fibre of a constant left fibration are morphisms to it. -/
theorem IsConstantFibration.exists_hom (k : X.obj.left ⟶ W) :
    ∃ g : X ⟶ Y, g.hom.left ≫ w = k :=
  ⟨ObjectProperty.homMk (Over.homMk (hw.lift k X.obj.hom (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (hw.lift_snd _ _ _)), hw.lift_fst _ _ _⟩

/-- **Two morphisms to a constant left fibration have one class exactly when their maps to the
fibre are homotopic.** -/
theorem homMk_nerveEdge_eq_iff_mk_eq [SSet.KanComplex W] (g g' : X ⟶ Y) :
    HomotopyCategory.homMk (nerveEdge g').toTruncated =
        HomotopyCategory.homMk (nerveEdge g).toTruncated ↔
      HomotopyClass.mk (g.hom.left ≫ w) = HomotopyClass.mk (g'.hom.left ≫ w) := by
  have : Quasicategory (SimplicialNerve (SSet.LFib T)) := SSet.LFib.quasicategory_nerve T
  rw [homMk_nerveEdge_eq_iff]
  refine ⟨fun ⟨e, h₁, h₀⟩ => ?_, fun h => ?_⟩
  · obtain ⟨H, -, H₀, H₁⟩ := exists_homotopy_of_sHomEdge e h₁ h₀
    exact HomotopyClass.mk_eq_of_homotopy (homotopyMk (H ≫ w)
      (by rw [← Category.assoc, H₀]) (by rw [← Category.assoc, H₁]))
  · obtain ⟨H⟩ := nonempty_homotopy_of_mk_eq h
    refine exists_sHomEdge_of_mapOverHomotopy (hw.lift H.h (fst _ _ ≫ X.obj.hom)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)) (hw.lift_snd _ _ _) ?_ ?_ <;>
      refine hw.hom_ext ?_ ?_
    · rw [Category.assoc, hw.lift_fst, H.h₀]
    · rw [Category.assoc, hw.lift_snd, ι₀_fst_assoc]
      exact (Over.w g.hom).symm
    · rw [Category.assoc, hw.lift_fst, H.h₁]
    · rw [Category.assoc, hw.lift_snd, ι₁_fst_assoc]
      exact (Over.w g'.hom).symm

omit hw in
/-- The base change of a constant left fibration is constant. -/
theorem IsConstantFibration.baseChange (hw : IsConstantFibration Y w) (i : S ⟶ T) :
    IsConstantFibration ((pullbackEnrichedFunctor i).obj Y) (pullbackOverMap i Y.obj ≫ w) := by
  have h := (isPullback_pullbackOver i Y.obj).paste_horiz hw
  rwa [stdSimplex.isTerminalObj₀.hom_ext (i ≫ _) (stdSimplex.isTerminalObj₀.from S)] at h

omit hw in
/-- **Base change that is bijective on morphisms to constant left fibrations is a weak
equivalence.** -/
theorem isWeakEquivalence_pullbackOverMap_of_bijective (i : S ⟶ T) (X : SSet.LFib T)
    (h : ∀ (W : SSet.{u}) [SSet.KanComplex W], ∃ (Y : SSet.LFib T) (w : Y.obj.left ⟶ W),
      IsConstantFibration Y w ∧
        IsClassBijection (leftFibrationPullback i) (objVertex X) (objVertex Y)) :
    HigherCat.IsWeakEquivalence (pullbackOverMap i X.obj) := by
  intro W _
  have : Quasicategory (SimplicialNerve (SSet.LFib T)) := SSet.LFib.quasicategory_nerve T
  obtain ⟨Y, w, hw, hb⟩ := h W
  let P := pullbackEnrichedFunctor i
  have hw' : IsConstantFibration (P.obj Y) (pullbackOverMap i Y.obj ≫ w) := hw.baseChange i
  have hv := map_app_objVertex P
  -- the map to the fibre of a base change
  have hP : ∀ g : X ⟶ Y, ((underlying P).map g).hom.left ≫ pullbackOverMap i Y.obj ≫ w =
      pullbackOverMap i X.obj ≫ g.hom.left ≫ w := fun g =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) (underlying_pullback_map_left i g)).trans
      (Category.assoc _ _ _))
  refine ⟨fun c c' hc => ?_, fun c => ?_⟩
  · obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨k', rfl⟩ := HomotopyClass.mk_surjective c'
    obtain ⟨g, rfl⟩ := hw.exists_hom (X := X) k
    obtain ⟨g', rfl⟩ := hw.exists_hom (X := X) k'
    refine (homMk_nerveEdge_eq_iff_mk_eq hw g g').1 (hb.1 ?_)
    refine homMk_congr_of_edge_eq (nerveEdge_map P g').symm (nerveEdge_map P g).symm (hv X).symm
      (hv Y).symm ((homMk_nerveEdge_eq_iff_mk_eq hw' _ _).2 ?_)
    exact (congrArg HomotopyClass.mk (hP g)).trans
      (hc.trans (congrArg HomotopyClass.mk (hP g').symm))
  · obtain ⟨k, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨m, rfl⟩ := hw'.exists_hom (X := P.obj X) k
    let E : SSet.Edge ((mapOfEnriched P).app _ (objVertex X))
        ((mapOfEnriched P).app _ (objVertex Y)) :=
      SSet.Edge.mk (nerveEdge m).edge ((nerveEdge m).src_eq.trans (hv X).symm)
        ((nerveEdge m).tgt_eq.trans (hv Y).symm)
    obtain ⟨n, hn⟩ := hb.2 (HomotopyCategory.homMk E.toTruncated)
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq (E := SimplicialNerve (SSet.LFib T)) n
    obtain ⟨g, hg⟩ := exists_nerveEdge_eq e
    obtain rfl : nerveEdge g = e := SSet.Edge.ext hg
    refine ⟨HomotopyClass.mk (g.hom.left ≫ w), (congrArg HomotopyClass.mk (hP g)).symm.trans ?_⟩
    refine (homMk_nerveEdge_eq_iff_mk_eq hw' _ m).1 ?_
    exact homMk_congr_of_edge_eq (a := E) (b := (nerveEdge g).map (mapOfEnriched P)) rfl
      (nerveEdge_map P g) (hv X) (hv Y) hn.symm

end FurtherNotions

end
