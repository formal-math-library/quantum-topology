import Canon.Lemmas.FurtherTheory.StolzTeichner.CylinderFamily
import Canon.Lemmas.FurtherTheory.StolzTeichner.Plane
import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneGroup

/-!
# The plane covers the cylinder

The map `z ↦ exp (2πiz)` from the super Euclidean plane to the cylinder is an isometry.

## Main definitions

* `FurtherTheory.SuperCylinder.covering`: this isometry.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.SuperCylinder

open CSManifold Supermanifold

variable {p : ℕ} (V : Opens (EuclideanSpace ℝ (Fin p))) (q : ℕ)

/-- The map `z ↦ exp (2πiz)` from the plane to the cylinder. -/
def coverMap : Hom (wholePlane q V) (planeDomain q (cylinderOpens V)) :=
  fibreMap q (F := fun x => wind x.2) (contDiff_wind.comp contDiff_snd).contDiffOn
    fun _ hx => ⟨hx, wind_ne_zero _⟩

variable {V}

theorem splitPlane_coverMap (x : joinOpens (wholeOpens V)) :
    splitPlane p (coverMap V q x).1 = ((splitPlane p x.1).1, wind (splitPlane p x.1).2) :=
  (splitPlane p).apply_symm_apply _

theorem coverMap_eq (x : joinOpens (wholeOpens V)) :
    coverMap V q x = cover (⟨(splitPlane p x.1).1, x.2⟩, (splitPlane p x.1).2) :=
  Subtype.ext ((splitPlane p).injective ((splitPlane_coverMap q x).trans
    (splitPlane_cover (⟨(splitPlane p x.1).1, x.2⟩, (splitPlane p x.1).2)).symm))

theorem surjective_coverMap : Function.Surjective (coverMap V q) := fun y => by
  obtain ⟨⟨s, w⟩, rfl⟩ := surjective_cover y
  refine ⟨(⟨(splitPlane p).symm (s.1, w), symm_mem_joinOpens s.2⟩ : joinOpens (wholeOpens V)),
    (coverMap_eq q _).trans (congrArg cover ?_)⟩
  have h := Prod.ext_iff.1 ((splitPlane p).apply_symm_apply (s.1, w))
  exact Prod.ext (Subtype.ext h.1) h.2

/-- The points `z` and `z + 1` of the plane have the same image. -/
theorem exists_coverMap_eq (x : (wholePlane q V).space) :
    ∃ y ≠ x, coverMap V q y = coverMap V q x := by
  let y : joinOpens (wholeOpens V) := ⟨(splitPlane p).symm ((splitPlane p x.1).1,
    (splitPlane p x.1).2 + 1), symm_mem_joinOpens x.2⟩
  have h : splitPlane p y.1 = ((splitPlane p x.1).1, (splitPlane p x.1).2 + 1) :=
    (splitPlane p).apply_symm_apply _
  refine ⟨y, fun e => ?_, (coverMap_eq q y).trans ((cover_eq_iff.2 ⟨?_, ?_⟩).trans
    (coverMap_eq q x).symm)⟩
  · rw [show y = x from e] at h
    exact one_ne_zero (left_eq_add.1 (congrArg Prod.snd h))
  · exact Subtype.ext (Prod.ext_iff.1 h).1
  · exact wind_eq_iff.2 ⟨1, (Prod.ext_iff.1 h).2.trans (by rw [Int.cast_one])⟩

theorem isometricAt_coverMap (b : ℝ) {y : joinOpens (wholeOpens V)}
    (hy : coverMap V q y ∈ (branchChart V q b).domain) :
    PlaneChart.IsometricAt (wholeProj q V) (standardChart q (wholeOpens V))
      ((branchChart V q b).pullback (coverMap V q)) y := by
  let O : Opens (EuclideanSpace ℝ (Fin p) × ℂ) :=
    ⟨(fun x => (x.1, wind x.2)) ⁻¹' branchOpens V b, (branchOpens V b).2.preimage
      (continuous_fst.prodMk (contDiff_wind.continuous.comp continuous_snd))⟩
  have hO : ∀ x : joinOpens (wholeOpens V), coverMap V q x ∈ (branchChart V q b).domain ↔
      splitPlane p x.1 ∈ O := fun x => by
    change splitPlane p (coverMap V q x).1 ∈ branchOpens V b ↔ _
    rw [splitPlane_coverMap]
    rfl
  have hb : ContinuousAt (branch b) (wind (splitPlane p y.1).2) :=
    (contDiffAt_branch ((hO y).1 hy).2).continuousAt
  obtain ⟨n, hn⟩ := exists_int_add (f := fun x : EuclideanSpace ℝ (Fin p) × ℂ => x.2)
    (g := fun x => branch b (wind x.2)) (y := splitPlane p y.1) continuousAt_snd
    (hb.comp (f := fun x : EuclideanSpace ℝ (Fin p) × ℂ => wind x.2)
      (contDiff_wind.continuous.comp continuous_snd).continuousAt)
    (Eventually.of_forall fun x => wind_branch b (wind_ne_zero _))
  obtain ⟨W, hW, ho, hyW⟩ := mem_nhds_iff.1 (hn.and ((O.2.eventually_mem ((hO y).1 hy)).and
    ((wholeOpens V).2.eventually_mem y.2)))
  refine isometricAt_planeChart (W := ⟨W, ho⟩) (τ := fun _ => n) (fun _ h => h)
    contDiff_snd.contDiffOn (fun x hx => (hW hx).2.2) contDiffOn_const _
    (fun x hx => (hO x).2 (hW hx).2.1) (fun x => ?_) (fun x => ?_)
    (fun x => ExteriorAlgebra.map_apply_ι _ _) hyW
  · refine Eq.trans (b := ExteriorAlgebra.map .id (algebraMap ℂ _ (branch b
      (splitPlane p (coverMap V q ⟨x.1, (mem_openImage x).1⟩).1).2))) rfl ?_
    rw [AlgHom.commutes, splitPlane_coverMap q ⟨x.1, (mem_openImage x).1⟩]
    exact congrArg _ (hW (mem_openImage x).2).1
  · refine Eq.trans (b := ExteriorAlgebra.map .id (algebraMap ℂ _ (starRingEnd ℂ (branch b
      (splitPlane p (coverMap V q ⟨x.1, (mem_openImage x).1⟩).1).2)))) rfl ?_
    rw [AlgHom.commutes, splitPlane_coverMap q ⟨x.1, (mem_openImage x).1⟩]
    exact congrArg (fun c => algebraMap ℂ _ (starRingEnd ℂ c)) (hW (mem_openImage x).2).1

theorem isometricAt_smallChart {U : Opens (wholePlane q V).space} {y : (wholePlane q V).space}
    (hy : y ∈ U) : PlaneChart.IsometricAt (wholeProj q V) (smallChart U)
      (standardChart q (wholeOpens V)) y := by
  refine ⟨⊤, 1, U, le_rfl, fun x _ => x.2, fun _ _ => trivial, hy, PlaneIsometry.sends_iff.2 ?_⟩
  refine Eq.trans ?_ ((congrArg (PlaneIsometry.act · _) (PlaneIsometry.along_one _ _)).trans
    ((PlaneIsometry.one_act _).trans (PlanePoint.restrict_restrict _ _ _))).symm
  exact PlanePoint.ext (Subtype.ext (funext fun x => (zCoord_apply ⟨x.1, _⟩).symm))
    (Subtype.ext (funext fun x => (zbarCoord_apply ⟨x.1, _⟩).symm)) rfl

/-- The plane covers the cylinder isometrically. -/
def covering {A : Set (Opens (wholePlane q V).space)} {hA : ∀ y, ∃ U ∈ A, y ∈ U} :
    EuclideanFamily.Isometry (.id _) (wholeFamily A hA) (cylinderFamily V q) where
  map := coverMap V q
  proj_comp := planeProj_comp_fibreMap _ _ (fun _ h => h) fun _ => fst_mem_of_mem
  isometricAt := by
    rintro _ ⟨U, -, rfl⟩ _ ⟨b, rfl⟩ y hy hy'
    exact (isometricAt_smallChart q hy).trans (isometricAt_coverMap q b hy')

end FurtherTheory.SuperCylinder

end
