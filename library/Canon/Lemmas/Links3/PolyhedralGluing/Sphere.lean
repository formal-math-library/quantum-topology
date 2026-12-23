import Canon.Published3.PolyhedralGluing.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic.FinCases

/-!
# A sphere in the three-sphere

* `Published3.PolyhedralGluing.Sphere.lens`: a ball whose boundary sphere is cut by a loop into two
  faces, which are glued; it gives the three-sphere.
* `Published3.PolyhedralGluing.Sphere.equator`: a disc in the ball that crosses the loop twice; its
  boundary is glued up and gives a sphere.

This file contains lemmas and auxiliary definitions only.
-/

namespace Published3.PolyhedralGluing.Sphere

/-- A ball with two faces that meet along a loop, glued to each other. -/
def lens : PolyhedralGluing Bool where
  next := 1
  flip := Equiv.boolNot
  glue := Equiv.boolNot
  flip_flip := by decide
  flip_ne := by decide
  glue_glue := by decide
  next_glue_next := by decide
  not_sameCycle_glue d _ h := by
    obtain ⟨n, h⟩ := h
    rw [one_zpow] at h
    exact Bool.not_ne_self d h.symm

/-- A sphere that meets the ball in one disc, whose boundary crosses the loop twice. -/
def equator : lens.Surface where
  count _ := 2
  arc p := ⟨p.1, p.2.rev⟩
  count_flip _ := rfl
  count_glue _ := rfl
  arc_arc p := by simp
  arc_ne := by decide
  sameCycle_arc _ := .refl _ _
  arc_glue _ _ := rfl
  passes_arc := by
    rintro ⟨d, i⟩ q ⟨k, hk, h₁, h₂⟩
    fin_cases i
    · exact absurd rfl (h₂ 1 hk)
    · obtain rfl | hk : k = 1 ∨ 2 ≤ k := by omega
      · exact absurd (congrArg (fun x : Place fun _ : Bool => 2 => x.2.1) h₁)
          (Nat.succ_ne_zero _).symm
      · exact absurd rfl (h₂ 2 hk)

end Published3.PolyhedralGluing.Sphere
