/-
Truncated semi-simplicial spaces and their realisations.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.SimplexBoundary

/-!
# Truncated semi-simplicial spaces

A semi-simplicial space with `m` levels consists of spaces `D_0, …, D_(m - 1)` and face maps.  Its
realisation is glued from the spaces `D_p × Δ^p`.

## Main definitions

* `FurtherNotions.WeightFiltration.TruncatedSpace m`: semi-simplicial spaces with `m` levels.
* `FurtherNotions.WeightFiltration.TruncatedSpace.Realisation`: the realisation.
* `FurtherNotions.WeightFiltration.TruncatedSpace.cell`: the maps `D_p × Δ^p → |D|`.
* `FurtherNotions.WeightFiltration.TruncatedSpace.Hom`: maps, also from fewer levels, with the map
  `FurtherNotions.WeightFiltration.TruncatedSpace.Hom.realisation` of the realisations.
* `FurtherNotions.WeightFiltration.TruncatedSpace.firstLevels`: the first levels.
-/

open Topology Set

universe u

namespace FurtherNotions.WeightFiltration

/-- A **semi-simplicial space with `m` levels**. -/
structure TruncatedSpace (m : ℕ) where
  /-- The space of the simplices of dimension `p`. -/
  obj : Fin m → Type u
  /-- The topology of the spaces. -/
  [topologicalSpace : ∀ p, TopologicalSpace (obj p)]
  /-- The face maps. -/
  face : ∀ (p : ℕ) (hp : p + 1 < m), Fin (p + 2) →
    C(obj ⟨p + 1, hp⟩, obj ⟨p, Nat.lt_of_succ_lt hp⟩)
  face_face : ∀ (p : ℕ) (hp : p + 2 < m) (i j : Fin (p + 2)), i ≤ j → ∀ x,
    face p (Nat.lt_of_succ_lt hp) i (face (p + 1) hp j.succ x) =
      face p (Nat.lt_of_succ_lt hp) j (face (p + 1) hp i.castSucc x)

namespace TruncatedSpace

noncomputable section

variable {m r : ℕ}

instance (D : TruncatedSpace.{u} m) (p : Fin m) : TopologicalSpace (D.obj p) := D.topologicalSpace p

section

variable (D : TruncatedSpace.{u} m)

/-- The disjoint union of the spaces `D_p × Δ^p`. -/
abbrev Cells : Type u := Σ p : Fin m, D.obj p × stdSimplex ℝ (Fin (p.1 + 1))

/-- A point on a face of a simplex is glued to a point of the simplex of the face. -/
def Glue (u v : D.Cells) : Prop :=
  ∃ (p : ℕ) (hp : p + 1 < m) (i : Fin (p + 2)) (x : D.obj ⟨p + 1, hp⟩)
    (t : stdSimplex ℝ (Fin (p + 1))),
    u = ⟨⟨p + 1, hp⟩, x, stdSimplex.map i.succAbove t⟩ ∧
      v = ⟨⟨p, Nat.lt_of_succ_lt hp⟩, D.face p hp i x, t⟩

/-- The **realisation** of a truncated semi-simplicial space. -/
abbrev Realisation : Type u := Quot D.Glue

/-- The simplices of dimension `p` in the realisation. -/
def cell (p : ℕ) (hp : p < m) :
    C(D.obj ⟨p, hp⟩ × stdSimplex ℝ (Fin (p + 1)), D.Realisation) :=
  ⟨fun x => Quot.mk _ ⟨⟨p, hp⟩, x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩

/-- The face of a simplex is the simplex of the face. -/
theorem cell_face {p : ℕ} (hp : p + 1 < m) (i : Fin (p + 2)) (x : D.obj ⟨p + 1, hp⟩)
    (t : stdSimplex ℝ (Fin (p + 1))) :
    D.cell (p + 1) hp (x, simplexMap i.succAbove t) =
      D.cell p (Nat.lt_of_succ_lt hp) (D.face p hp i x, t) :=
  Quot.sound ⟨p, hp, i, x, t, rfl, rfl⟩

/-- The faces of the simplices of a level. -/
theorem faceMap_cell {p : ℕ} (hp : p + 1 < m) (i : Fin (p + 2)) :
    faceMap (D.cell (p + 1) hp) i =
      (D.cell p (Nat.lt_of_succ_lt hp)).comp ((D.face p hp i).prodMap (ContinuousMap.id _)) :=
  ContinuousMap.ext fun x => D.cell_face hp i x.1 x.2

/-- Each point of the realisation lies in a simplex. -/
theorem exists_cell_eq (y : D.Realisation) : ∃ p hp x, D.cell p hp x = y := by
  obtain ⟨⟨⟨p, hp⟩, x⟩, rfl⟩ := Quot.mk_surjective y
  exact ⟨p, hp, x, rfl⟩

/-- A subset of the realisation is closed when its preimages in the simplices are closed. -/
theorem isClosed_of_forall {C : Set D.Realisation} (h : ∀ p hp, IsClosed (D.cell p hp ⁻¹' C)) :
    IsClosed C :=
  isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sigma_iff.2 fun p => h p.1 p.2)

/-- A subset of the realisation is open when its preimages in the simplices are open. -/
theorem isOpen_of_forall {C : Set D.Realisation} (h : ∀ p hp, IsOpen (D.cell p hp ⁻¹' C)) :
    IsOpen C :=
  isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sigma_iff.2 fun p => h p.1 p.2)

/-- The first `r` levels. -/
@[reducible] def firstLevels (h : r ≤ m) : TruncatedSpace.{u} r where
  obj p := D.obj ⟨p.1, p.2.trans_le h⟩
  face p hp := D.face p (hp.trans_le h)
  face_face p hp := D.face_face p (hp.trans_le h)

end

/-- A **map of semi-simplicial spaces** from `D`, with `r` levels, to the first levels of `E`. -/
structure Hom (h : r ≤ m) (D : TruncatedSpace.{u} r) (E : TruncatedSpace.{u} m) where
  /-- The maps of the levels. -/
  toFun : ∀ (p : ℕ) (hp : p < r), C(D.obj ⟨p, hp⟩, E.obj ⟨p, hp.trans_le h⟩)
  face_toFun : ∀ p hp i x, E.face p (hp.trans_le h) i (toFun (p + 1) hp x) =
    toFun p (Nat.lt_of_succ_lt hp) (D.face p hp i x)

namespace Hom

variable {h : r ≤ m} {D : TruncatedSpace.{u} r} {E : TruncatedSpace.{u} m}

/-- The map of the realisations. -/
def realisation (f : Hom h D E) : C(D.Realisation, E.Realisation) where
  toFun := Quot.map (fun u => ⟨⟨u.1.1, u.1.2.trans_le h⟩, f.toFun u.1.1 u.1.2 u.2.1, u.2.2⟩) <| by
    rintro _ _ ⟨p, hp, i, x, t, rfl, rfl⟩
    exact ⟨p, hp.trans_le h, i, f.toFun (p + 1) hp x, t, rfl, by rw [f.face_toFun]⟩
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun p =>
    ((E.cell p.1 (p.2.trans_le h)).comp ((f.toFun p.1 p.2).prodMap (ContinuousMap.id _))).continuous

/-- The map of the realisations on the simplices. -/
theorem realisation_comp_cell (f : Hom h D E) (p : ℕ) (hp : p < r) :
    f.realisation.comp (D.cell p hp) =
      (E.cell p (hp.trans_le h)).comp ((f.toFun p hp).prodMap (ContinuousMap.id _)) :=
  rfl

end Hom

/-- The inclusion of the first levels. -/
def firstLevelsHom (D : TruncatedSpace.{u} m) (h : r ≤ m) : Hom h (D.firstLevels h) D where
  toFun p hp := ContinuousMap.id (D.obj ⟨p, hp.trans_le h⟩)
  face_toFun _ _ _ _ := rfl

end

end TruncatedSpace

end FurtherNotions.WeightFiltration
