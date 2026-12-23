/-
Half-spaces of three-space and a flat ring between them.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.FramedLinkOpens
import Canon.Lemmas.Skein.TrivialKnot

/-!
# A flat ring between two half-spaces

Examples for unions of skeins: the open half-spaces of `ℝ³` above and below a horizontal plane, and
the standard flat annulus in the plane `z = 0`, a trivial framed knot.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.SkeinUnion

open Skein

/-- The open half-space of the points of `ℝ³` above the height `h`. -/
def above (h : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | h < x 2}, isOpen_lt continuous_const (by fun_prop)⟩

/-- The open half-space of the points of `ℝ³` below the height `h`. -/
def below (h : ℝ) : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨{x | x 2 < h}, isOpen_lt (by fun_prop) continuous_const⟩

/-- The flat ring: the standard flat annulus of `ℝ³` as a framed link. -/
def flatRing : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
  ⟨standardAnnulus, 1, _, isBandFamily_tiltedBand 0, bandSet_tiltedBand_zero.symm⟩

/-- The flat ring lies below every positive height. -/
theorem flatRing_subset_below {h : ℝ} (hh : 0 < h) :
    (flatRing : Set (EuclideanSpace ℝ (Fin 3))) ⊆ below h := by
  rintro x ⟨hx, -⟩
  show x 2 < h
  rwa [hx]

/-- The flat ring does not meet the half-space above a non-negative height. -/
theorem disjoint_above_flatRing {h : ℝ} (hh : 0 ≤ h) :
    Disjoint (Set.range (Subtype.val : above h → EuclideanSpace ℝ (Fin 3)))
      (flatRing : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [Subtype.range_coe, Set.disjoint_left]
  rintro x hx ⟨h0, -⟩
  have : h < x 2 := hx
  linarith

/-- The half-spaces above and below a height have no common point. -/
theorem above_ne_below {h : ℝ} (x : above h) (y : below h) :
    (x : EuclideanSpace ℝ (Fin 3)) ≠ y := fun e =>
  lt_asymm (show h < (x : EuclideanSpace ℝ (Fin 3)) 2 from x.2)
    (show (x : EuclideanSpace ℝ (Fin 3)) 2 < h from e ▸ y.2)

/-- The class of the flat ring at `A = -1` over the rational numbers is `-2` times the class of the
empty link. -/
theorem mk_flatRing : SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) flatRing =
    (-2 : ℚ) • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) ∅ := by
  have h : IsTrivialUnion (Manifold.Orientation.euclidean 3) ∅ flatRing :=
    ⟨id, ⟨contMDiff_id, Manifold.Orientation.Preserves.id _, Set.injOn_id _⟩, by simp, by
      rw [FramedLink.coe_empty, Set.empty_union, Set.image_id]
      rfl⟩
  rw [SkeinModule.mk_trivialUnion _ _ _ h, ← neg_smul]
  norm_num

/-- At `A = -1` over the rational numbers different multiples of the class of the empty link are
different. -/
theorem smul_mk_empty_injective :
    Function.Injective fun n : ℚ =>
      n • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℚ (-1) ∅ :=
  SkeinModule.smul_mk_empty_injective _ _ _ (by norm_num)

end Published2.SkeinUnion
