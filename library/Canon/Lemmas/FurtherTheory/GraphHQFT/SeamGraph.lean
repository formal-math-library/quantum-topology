/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Filling
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedMap
import Canon.Lemmas.FurtherTheory.GraphHQFT.SeamHalves
import Canon.Lemmas.FurtherTheory.GraphHQFT.TrivialLines
import Canon.Lemmas.TensorCat.PointedSkelRigid

/-!
# Cylinders coloured by lines

The cylinder over a surface with one marked point, with and without a coupon at half the height of
its arc.  If the map of the surface extends over the marked point, the graph is coloured by a line.

## Main definitions

* `FurtherTheory.GraphHQFT.strandOver`, `seamOver`: one arc, and two arcs with a coupon between
  them, with a map of the surface off the marked point.
* `FurtherTheory.GraphHQFT.strandLine`: one arc, coloured by a line.
* `FurtherTheory.GraphHQFT.seamColouring`, `seamLine`: two arcs with a coupon between them, coloured
  by a line and a scalar.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open scoped Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {M : HQFT.XManifold.{0} PUnit.{1} PUnit.unit 2}

section Map

variable {X : Type*} [TopologicalSpace X] {x : X}

/-- A ribbon graph in a cylinder with a map of its complement. -/
def overMap (Γ : RibbonGraph M.cylinderCobordism.toCobordism) (g : HQFT.BasedMap X x ↥Γ.supportᶜ
    (Subtype.val ⁻¹' (boundaryPoints M.cylinderCobordism.toCobordism ∪ ∅))) : GGraph X x where
  space := M.cylinderCobordism.toCobordism
  graph := Γ
  points := ∅
  point_mem _ h := h.elim
  existsUnique_point w _ h := (not_disjoint_boundary w h).elim
  mapClass := .mk g

variable {i : ℝ × ℝ → M.M}

theorem eq_of_mem_boundaryPoints {Γ : RibbonGraph M.cylinderCobordism.toCobordism}
    {c : C({m : M.M // m ≠ i (1 / 2, 0)}, X)} (hc : ∀ m, m.1 ∈ M.basepoints → c m = x)
    (p : C(↥Γ.supportᶜ, {m : M.M // m ≠ i (1 / 2, 0)})) (hp : ∀ w, (p w).1 = (pair w.1).2)
    (w : ↥Γ.supportᶜ) (hw : w.1 ∈ boundaryPoints M.cylinderCobordism.toCobordism ∪ ∅) :
    c (p w) = x := by
  refine hc _ (hp w ▸ ?_)
  obtain ⟨w, hw'⟩ := w
  obtain (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | h := hw
  exacts [hm, hm, h.elim]

variable (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
  (c : C({m : M.M // m ≠ i (1 / 2, 0)}, X)) (hc : ∀ m, m.1 ∈ M.basepoints → c m = x)

/-- The cylinder with one arc over a marked point of the surface and the map `c` off this point. -/
def strandOver : GGraph X x :=
  overMap (column (isThick_third hi) (third_notMem h)) ⟨c.comp (thirdProj hi h),
    eq_of_mem_boundaryPoints hc (thirdProj hi h) fun _ => rfl⟩

/-- The cylinder with two arcs and a coupon between them over a marked point of the surface and the
map `c` off this point. -/
def seamOver : GGraph X x :=
  overMap (seam hi h) ⟨c.comp (seamProj hi h),
    eq_of_mem_boundaryPoints hc (seamProj hi h) fun _ => rfl⟩

end Map

/-- A ribbon graph in a cylinder with the map to a point. -/
def overPoint (Γ : RibbonGraph M.cylinderCobordism.toCobordism) :
    GGraph PUnit.{1} PUnit.unit :=
  overMap Γ ⟨.const _ _, fun _ _ => rfl⟩

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type} [CommGroup G]
  (φ : FundamentalGroup.Concat X x ≃* G) {A : Type} [CommGroup A] (a : A)

/-- All arcs are coloured by the line labelled by `a`, if the map extends over the graph. -/
def lineColours {P : GGraph X x} (g : P.mapClass.Rep) (f : C(P.space.W, X))
    (hf : ∀ w, g.1.1 w = f w) : Precolouring (lines (1 : A →* G)) φ P where
  colour _ := ⟨a⟩
  colour_mem γ := (GGraph.degree_eq_one φ g f hf γ).symm
  iso _ _ _ _ _ _ := PointedSkel.scalarIso rfl 1
  iso_refl _ _ _ := by
    ext
    exact PointedSkel.hom_ext (lines_unitIso_inv_val _ _).symm
  iso_trans _ _ _ _ _ _ _ _ _ _ _ _ _ := by
    ext
    exact PointedSkel.hom_ext (show (1 : ℚ) = 1 * (1 * 1) by norm_num)

variable {i : ℝ × ℝ → M.M} (hi : IsThick M.cylinderCobordism.toCobordism univ (upright M i))
  (h : ∀ e, upright M i (1 / 2, level e, 0) ∉ boundaryPoints M.cylinderCobordism.toCobordism)
  (f : C(M.M, X)) (hf : ∀ m ∈ M.basepoints, f m = x)

/-- The map `f` of the surface, on the whole cylinder. -/
def cylMap : C(M.cylinderCobordism.W, X) :=
  f.comp ⟨fun w => (pair (M := M) w).2, by fun_prop⟩

/-- The cylinder with one arc, coloured by a line. -/
def strandLine : ColouredXGraph (lines (1 : A →* G)) φ where
  toXGraph := strandOver hi h (f.comp ⟨Subtype.val, continuous_subtype_val⟩) fun m => hf m.1
  colouring :=
    { lineColours φ a ⟨_, rfl⟩ (cylMap f) fun _ => rfl with
      hom := fun {_ c} => c.elim0
      hom_natural := fun {_ _ c} => c.elim0 }

/-- The cylinder with two arcs and a coupon between them and the map `f`. -/
def seamMap : GGraph X x :=
  seamOver hi h (f.comp ⟨Subtype.val, continuous_subtype_val⟩) fun m => hf m.1

/-- The colouring of two arcs and a coupon between them by a line and the scalar `c`. -/
def seamColouring (c : ℚ) : Colouring (lines (1 : A →* G)) φ (seamMap hi h f hf) where
  toPrecolouring := lineColours φ a ⟨_, rfl⟩ (cylMap f) fun _ => rfl
  hom _ := PointedSkel.ofScalar rfl c
  hom_natural _ _ _ _ _ _ := PointedSkel.hom_ext (mul_comm _ _)

/-- The cylinder with two arcs and a coupon between them, coloured by a line and the scalar `c`. -/
def seamLine (c : ℚ) : ColouredXGraph (lines (1 : A →* G)) φ where
  toXGraph := seamMap hi h f hf
  colouring := seamColouring φ a hi h f hf c

end FurtherTheory.GraphHQFT
