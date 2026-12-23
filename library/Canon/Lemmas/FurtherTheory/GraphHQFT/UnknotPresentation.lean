/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertCoupons
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.SphereLinkingNumber
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# Surgery on the unknot with framing zero

The closure of one strand is an unknot with blackboard framing `0`.  Surgery on it gives the product
of a circle and a sphere.

## Main definitions

* `FurtherTheory.GraphHQFT.closedCobordism`: a closed 3-manifold as a cobordism.
* `FurtherTheory.GraphHQFT.PlainPresentation.unknot`: the presentation by the unknot.
-/

open Set DefectTQFT HQFT Braid
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (spacePoint drawnPoint mk_refl_eq_one)

variable {X : Type v'} [TopologicalSpace X]

/-- A closed 3-manifold with the constant map, as a cobordism between empty surfaces. -/
def closedCobordism (x : X) (N : BordismB.ClosedOrientedManifold 3) : XCobordism.{0} X x 2 where
  W := Manifold.OverHalfSpace 3 N.carrier
  orientation := SphereCobordism.ofOrientation (Manifold.OverHalfSpace.orientation 3 N.orientation)
  base₀ := SphereCobordism.emptySurface
  base₁ := SphereCobordism.emptySurface
  incl₀ e := isEmptyElim e
  incl₁ e := isEmptyElim e
  isClosedEmbedding₀ := .of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  isClosedEmbedding₁ := .of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
  contMDiff₀ e := isEmptyElim e
  contMDiff₁ e := isEmptyElim e
  disjoint_range := by simp [Set.range_eq_empty]
  range_union := by
    rw [Set.range_eq_empty, Set.union_empty]
    exact (ModelWithCorners.Boundaryless.boundary_eq_empty).symm
  orientation₀ e := isEmptyElim e
  orientation₁ e := isEmptyElim e
  charMap := .const _ x
  charMap_basepoint₀ e := isEmptyElim e
  charMap_basepoint₁ e := isEmptyElim e

theorem exists_unknotSurgery (x : X) : ∃ (N : BordismB.ClosedOrientedManifold 3)
    (T : Knot.Tube Knot.unknot.toSphere)
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → (closedCobordism x N).W),
    Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1
      (closedCobordism x N).orientation.toOrientation g ∧
        ∀ c, (T.corePair c).sphereLinkingNumber 0 1 = 0 := by
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 } (Knot.SphereTube.tube 0)
    (fun i => Knot.SphereTube.preserves_sphereOrientation 0 i) (p := 0) (q := 1)
    fun _ => isCoprime_one_right
  obtain ⟨g, hg⟩ :=
    (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ 0 1 N.orientation).1 hN
  refine ⟨N, ?_⟩
  rw [← Knot.SphereTube.greatCircle_eq_unknot_toSphere]
  refine ⟨_, _, hg.comp_diffeomorph (Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞) ?_,
    fun c => ?_⟩
  · change N.orientation.Preserves (SphereCobordism.ofOrientation _).toOrientation _
    rw [SphereCobordism.toOrientation_ofOrientation]
    exact Manifold.ModelChange.preserves_equiv _ _ _
  · rw [Subsingleton.elim c 0, Knot.SphereTube.sphereLinkingNumber_corePair_tube]

/-- The result of surgery on the unknot with framing zero, with the constant map. -/
def unknotCobordism (x : X) : XCobordism.{0} X x 2 :=
  closedCobordism x (exists_unknotSurgery x).choose

variable {x : X} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The result of surgery on the unknot with framing zero, presented by the closure of one strand
without coupon. -/
def PlainPresentation.unknot :
    PlainPresentation φ (GGraph.ofXCobordism (unknotCobordism x)) where
  isUpright := ⟨fun r => r.elim0, fun c => c.elim0⟩
  components := 1
  link := Knot.unknot
  tube := (exists_unknotSurgery x).choose_spec.choose
  surgery := (exists_unknotSurgery x).choose_spec.choose_spec.choose
  isSurgeryMap := (exists_unknotSurgery x).choose_spec.choose_spec.choose_spec.1
  map := ⟨_, rfl⟩
  viewed := .const _ x
  homotopy := .refl _
  viewed_high _ _ _ := rfl
  slots := 1
  word := []
  tracks := Sum.rec (fun r => r.elim0) fun c => c.elim0
  page := [.inr (1, .inr 0)]
  page_perm := List.Perm.refl _
  degree := Sum.elim (fun r => r.elim0) fun _ => 1
  degree_arc r := r.elim0
  label _ := (1, .inr 0)
  row_eq := rfl
  wordRow_eq := rfl
  componentSlot := ![0]
  label_componentSlot c := by rw [Subsingleton.elim c 0]
  link_eq c s := by
    have h : Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool))) (![0] c) = 1 :=
      Function.minimalPeriod_eq_one_iff_isFixedPt.2 rfl
    have h₀ : drawnPoint ([] : List (Fin (1 - 1) × Bool)) (![0] c) (1 * s) = 0 :=
      (congrArg Nat.cast (Fin.val_eq_zero _)).trans Nat.cast_zero
    rw [h, Nat.cast_one, h₀, one_mul]
    ext i
    fin_cases i <;> simp [spacePoint, ClosedBraid.cyl, ClosedBraid.pagePos] <;> rfl
  framing_eq c := ((exists_unknotSurgery x).choose_spec.choose_spec.choose_spec.2 c).trans
    (by decide +revert)
  slot r := r.elim0
  turns r := r.elim0
  slot_eq c := c.elim0
  slot_end c := c.elim0
  turns_pos r := r.elim0
  slot_ne r := r.elim0
  cover i := Or.inr ⟨0, by rw [Subsingleton.elim i 0]; rfl⟩
  coupon_eq c := c.elim0
  arc_eq r := r.elim0
  meridian i := ⟨Path.refl x, fun s => ⟨fun h => (RibbonGraph.support_empty _).subset h, rfl⟩,
    by simp [mk_refl_eq_one, strandDegree]⟩
  track_eq c := c.elim0

/-- The unknot has framing `0`. -/
theorem sphereLinkingNumber_unknot (c : Fin (PlainPresentation.unknot φ (x := x)).components) :
    ((PlainPresentation.unknot φ).tube.corePair c).sphereLinkingNumber 0 1 = 0 :=
  (exists_unknotSurgery x).choose_spec.choose_spec.choose_spec.2 c

end FurtherTheory.GraphHQFT

end
