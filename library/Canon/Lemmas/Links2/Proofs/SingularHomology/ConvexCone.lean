/-
The cone on a singular simplex of a normed space is the official one.
-/
import Canon.Lemmas.Links2.SingularSimplex.Cone
import Canon.Lemmas.SingularHomology.Bounded.ConvexCone

/-!
# Cones on singular simplices of convex sets

The proofs cone off a singular simplex of a real normed space from any point,
`SingularSubdivision.convexCone`.  The official cone `Published2.SingularSimplex.cone` belongs to a
subset of a real topological vector space that is star convex about the apex.  For subsets of normed
spaces the two agree; the whole space is one of them, so every cone of the proofs is covered.

## Main results

* `Published2.Links.SingularHomology.coe_cone_eq_convexCone`: the cone in a star convex subset.
* `Published2.Links.SingularHomology.convexCone_eq`: the cone in the whole space.
-/

open Set Published2.SingularSimplex SingularSubdivision

namespace Published2.Links.SingularHomology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- **The cones agree.**  Let the subset `Y` of a real normed space be star convex about its point
`b`.  The official cone with apex `b` on a singular simplex of `Y` is the cone of the proofs on the
same simplex, read in the whole space. -/
theorem coe_cone_eq_convexCone {Y : Set F} (b : Y) (hb : StarConvex ℝ (b : F) Y) (σ : C(Splx n, Y))
    (t : Splx (n + 1)) :
    (cone b hb σ t : F) = convexCone (b : F) (ContinuousMap.comp ⟨_, continuous_subtype_val⟩ σ) t :=
  cone_apply hb σ t (tailPoint t) fun i => (sub_mul_tailPoint t i).symm

/-- Every cone of the proofs is an official one: that of the same simplex in the whole space, which
is star convex about every point. -/
theorem convexCone_eq (x : F) (σ : C(Splx n, F)) (t : Splx (n + 1)) :
    convexCone x σ t = cone (Y := univ) ⟨x, mem_univ x⟩ (starConvex_univ x)
      ⟨fun s => ⟨σ s, mem_univ _⟩, σ.continuous.subtype_mk _⟩ t :=
  (coe_cone_eq_convexCone (Y := univ) ⟨x, mem_univ x⟩ (starConvex_univ x)
    ⟨fun s => ⟨σ s, mem_univ _⟩, σ.continuous.subtype_mk _⟩ t).symm

end Published2.Links.SingularHomology
