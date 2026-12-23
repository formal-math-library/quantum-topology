import Canon.BoxMap.Basic
import Canon.Other.Proofs.LinkHomology.Spectrum.Box

/-!
# Spaces of little boxes

The space `Canon.LinkHomology.boxSpace k s` of families of sub-boxes of unit boxes, labelled by a
map `s : A → X` and disjoint in each unit box, is the official space `BoxMap.Config k s`: the two
are homeomorphic, and corresponding families have the same corners.

## Main results

* `Published3.Links.LittleBoxes.exists_homeomorph_boxSpace`: the homeomorphism.
-/

open Canon.LinkHomology (Box BoxSpace)

namespace Published3.Links.LittleBoxes

universe u v

variable {k : ℕ} {A : Type u} {X : Type v} {s : A → X}

/-- The box of a label of a collection, given by its corners. -/
def boxOfConfig (c : BoxMap.Config k s) (a : A) : Box k :=
  ⟨c.lower a, c.upper a, c.lower_lt_upper a⟩

/-- A box, as a set, is an interval for the coordinatewise order. -/
theorem toSet_eq_Icc (B : Box k) : B.toSet = Set.Icc B.lower B.upper :=
  Set.ext fun _ => forall_and

/-- A collection of boxes as a point of the space of families of sub-boxes. -/
def toBoxSpace (c : BoxMap.Config k s) : BoxSpace k s :=
  ⟨boxOfConfig c, fun a => by
      rw [toSet_eq_Icc, toSet_eq_Icc]
      exact c.subset_unit a,
    fun a b h hs => by
      rw [toSet_eq_Icc, toSet_eq_Icc]
      exact c.disjoint a b h hs⟩

/-- A point of the space of families of sub-boxes as a collection of boxes. -/
def ofBoxSpace (e : BoxSpace k s) : BoxMap.Config k s where
  lower a := (e.box a).lower
  upper a := (e.box a).upper
  lower_lt_upper a := (e.box a).lower_lt_upper
  subset_unit a := by
    have h := e.subset_unit a
    rwa [toSet_eq_Icc, toSet_eq_Icc] at h
  disjoint a b h hs := by
    have h := e.disjoint a b h hs
    rwa [toSet_eq_Icc, toSet_eq_Icc] at h

/-- Collections of boxes have the topology of their corners, and so have families of sub-boxes. -/
theorem continuous_toBoxSpace : Continuous (toBoxSpace : BoxMap.Config k s → BoxSpace k s) := by
  refine BoxSpace.isInducing_box.continuous_iff.2 (continuous_pi fun a =>
    continuous_induced_rng.2 ?_)
  have h : Continuous fun c : BoxMap.Config k s => (c.lower, c.upper) := continuous_induced_dom
  exact ((continuous_apply (A := fun _ : A => Fin k → ℝ) a).comp h.fst).prodMk
    ((continuous_apply (A := fun _ : A => Fin k → ℝ) a).comp h.snd)

/-- The corners of a family of sub-boxes depend continuously on the family. -/
theorem continuous_ofBoxSpace : Continuous (ofBoxSpace : BoxSpace k s → BoxMap.Config k s) :=
  continuous_induced_rng.2 <|
    (continuous_pi fun a => Box.continuous_lower.comp (BoxSpace.continuous_box a)).prodMk
      (continuous_pi fun a => Box.continuous_upper.comp (BoxSpace.continuous_box a))

/-- The two spaces of little boxes are homeomorphic. -/
def boxSpaceHomeomorph (k : ℕ) (s : A → X) : BoxMap.Config k s ≃ₜ BoxSpace k s where
  toFun := toBoxSpace
  invFun := ofBoxSpace
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toBoxSpace
  continuous_invFun := continuous_ofBoxSpace

/-- **Spaces of little boxes.** The space of families of sub-boxes of unit boxes labelled by a map
is homeomorphic to the official one by a map that keeps the corners of all boxes. -/
theorem exists_homeomorph_boxSpace (k : ℕ) (s : A → X) :
    ∃ e : BoxMap.Config k s ≃ₜ Canon.LinkHomology.boxSpace k s, ∀ (c : BoxMap.Config k s) (a : A),
      (BoxSpace.box (e c) a).lower = c.lower a ∧ (BoxSpace.box (e c) a).upper = c.upper a :=
  ⟨boxSpaceHomeomorph k s, fun _ _ => ⟨rfl, rfl⟩⟩

end Published3.Links.LittleBoxes
