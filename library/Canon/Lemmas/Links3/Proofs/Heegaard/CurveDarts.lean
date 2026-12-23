import Canon.Lemmas.Links3.Proofs.Heegaard.SquareMap
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.DiagramMap
import Canon.Published3.Heegaard.CircleUnion

/-!
# The circles and the darts of a curve system

A proof in the library works with a system of `α` and `β` circles on a surface.  It has the union of
each family of circles, as a set, and the quadrants at the crossings, which it calls darts.  The
union is the official one for all parametrisations of the circles.  If the regions are polygons, the
circles make a cell decomposition of the surface, and the quadrants are the darts of the official
combinatorial map of this decomposition: each quadrant stands for the half-edge on its clockwise
side.

## Main definition

* `Published3.Links.CurveDarts.cellMap`: the combinatorial map that the circles make.

## Main result

* `Published3.Links.CurveDarts.circleUnion_eq`: the union of a family of circles.
-/

open Set Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.CurveDarts

/-- **The union of a family of circles.**  For all parametrisations `γ` of the circles of a family
the union of the circles is the official one. -/
theorem circleUnion_eq {S : Type*} {m k : ℕ} (H : CurveSystem S m k) (a : Bool)
    {γ : Fin m → Circle → S} (hγ : ∀ i, range (γ i) = H.circle a i) :
    H.circleUnion a = Published3.Heegaard.circleUnion γ :=
  iUnion_congr fun i => (hγ i).symm

variable {S : Type} {m k : ℕ} {H : CurveSystem S m k}

variable (H) in
/-- The next quadrant at the same crossing, counterclockwise. -/
def turn : Equiv.Perm H.Dart :=
  (Equiv.refl _).prodCongr (Equiv.addRight 1)

open scoped Fin.CommRing in
/-- Two quadrants are at one crossing exactly when one can turn from the one to the other. -/
theorem fst_eq_iff [Finite H.crossings] (d d' : H.Dart) :
    d.1 = d'.1 ↔ (turn H).SameCycle d d' := by
  have hpow (n : ℕ) (p : H.crossings) (q : Fin 4) :
      (turn H ^ n) (p, q) = (p, q + (n : Fin 4)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Nat.cast_succ, ← add_assoc]
      rfl
  obtain ⟨p, q⟩ := d
  obtain ⟨p', q'⟩ := d'
  refine ⟨?_, fun h => ?_⟩
  · rintro rfl
    exact ⟨((q' - q : Fin 4) : ℕ), by simp [hpow]⟩
  · obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    exact (Prod.ext_iff.1 ((hpow n p q).symm.trans hn)).1

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  [T2Space S] {o : Canon.ManifoldOrientation (𝓡 2) S}

/-- The next half-edge at a crossing belongs to the next quadrant. -/
theorem rot_eq_turn (F : H.CurveFrame o) : SquareMap.rot F.toSquareMap = turn H := by
  have h : ∀ q : Fin 4,
      (bif decide (q.val % 2 = 1) then flipSide true q else flipSide false q) = q + 1 := by decide
  refine Equiv.ext fun ⟨p, q⟩ => ?_
  change (bif decide (q.val % 2 = 1) then (p, flipSide true q) else (p, flipSide false q)) =
    (p, q + 1)
  rw [← h q]
  cases decide (q.val % 2 = 1) <;> rfl

/-- **The darts of a curve system.**  On a compact surface a system of circles with polygons as
regions makes a cell decomposition.  Its official combinatorial map has the darts of the system as
darts, the crossings as vertices and the regions as faces. -/
def cellMap [CompactSpace S] [Finite H.crossings] (F : H.CurveFrame o) (h : H.HasPolygonRegions o) :
    CombinatorialMapB H.Dart H.crossings
      (Quotient (Equiv.Perm.SameCycle.setoid (SquareMap.flip F.toSquareMap))) H.Region where
  rot := turn H
  flip := SquareMap.flip F.toSquareMap
  vert := Prod.fst
  edge := Quotient.mk _
  face := dartRegion F.isTransverse
  flip_flip := (SquareMap.toMap F.toSquareMap).flip_flip
  flip_ne := (SquareMap.toMap F.toSquareMap).flip_ne
  vert_surjective p := ⟨(p, 0), rfl⟩
  edge_surjective := Quotient.mk_surjective
  face_surjective := CurveFrame.exists_dartRegion_eq (F := F) h
  vert_eq_iff := fst_eq_iff
  edge_eq_iff := (SquareMap.toMap F.toSquareMap).edge_eq_iff
  face_eq_iff d d' := by
    rw [← rot_eq_turn F]
    exact (CurveFrame.sameFace_toSquareMap_iff (F := F) h).symm.trans
      (SquareMap.face_eq_iff.symm.trans ((SquareMap.toMap F.toSquareMap).face_eq_iff d d'))

end Published3.Links.CurveDarts

end
