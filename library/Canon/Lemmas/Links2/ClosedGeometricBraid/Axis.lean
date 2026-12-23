/-
Closed braids in the solid torus as closed braids about an axis.
-/
import Canon.Lemmas.Checks.Knot.GeometricBraidClasses
import Canon.Lemmas.Links2.ClosedGeometricBraid.Word

/-!
# Closed braids in the solid torus and about an axis

The complement of the vertical axis in `ℝ³` is an open solid torus: the point `(exp (iθ), x + i y)`
of `S¹ × ℂ` is placed at the angle `θ`, the distance `exp y` from the axis and the height `x`.  A
closed braid in the solid torus becomes a closed braid about the axis, which represents the same
braids.

## Main result

* `Published2.ClosedGeometricBraid.represents_iff_representsBraid`.
-/

open Function
open Braid (strandPerm)
open Braid.ClosedBraid (cyl)
open scoped Manifold

namespace Published2.ClosedGeometricBraid

variable {n m : ℕ}

/-- **A closed braid in the solid torus and the closed braid about the axis** that it becomes in
`ℝ³` represent the same braids.  The component `c` of the link `L` follows the strands of the cycle
of `f c`. -/
theorem represents_iff_representsBraid (B : Published3.ClosedBraid n)
    {f : Fin m → Fin n} (hf : ∀ k, ∃! c, B.perm.SameCycle (f c) k)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : ∀ c t, L c t = cyl (Real.exp (B.strand (f c) (minimalPeriod B.perm (f c) * t)).im,
      (B.strand (f c) (minimalPeriod B.perm (f c) * t)).re) (minimalPeriod B.perm (f c) * t))
    {β : Braid.BraidGroup n} : Represents B.strand β ↔ L.RepresentsBraid β := by
  obtain ⟨g, w, hw, hh, hr⟩ := exists_word B
  have hf₁ : ∀ k, ∃! c, (strandPerm w).SameCycle (g (f c)) k := by
    intro k
    obtain ⟨c, hc1, hc2⟩ := hf (g.symm k)
    rw [← hw]
    exact ⟨c, (Braid.sameCycle_conj_iff g B.perm _ _).2 hc1,
      fun c' hc' => hc2 c' ((Braid.sameCycle_conj_iff g B.perm _ _).1 hc')⟩
  have hper : ∀ c, minimalPeriod (strandPerm w) (g (f c)) = minimalPeriod B.perm (f c) := fun c => by
    rw [← hw]
    exact Braid.minimalPeriod_conj g B.perm (f c)
  obtain ⟨F, hF, h0, h1, hb⟩ := Braid.joinedThrough_braided_of_confHomotopic hh
    (fun c => g (f c)) hf₁ L (Braid.ClosedBraid.closedBraid w (fun c => g (f c)) hf₁)
    (fun c t => by rw [hL, hper, Equiv.symm_apply_apply])
    (fun c t => by rw [Braid.ClosedBraid.closedBraid_apply])
  have key : L.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk w)) :=
    ⟨w, _, 1, F, rfl, Braid.ClosedBraid.isClosedBraid_closedBraid w _ hf₁, hF, h0, h1, hb⟩
  rw [hr.iff_isConj, Checks.GeometricBraid.representsBraid_iff_isConj key]

end Published2.ClosedGeometricBraid
