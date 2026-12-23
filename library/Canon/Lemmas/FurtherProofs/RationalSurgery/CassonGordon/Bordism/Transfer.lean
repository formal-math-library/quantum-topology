/-
A finite regular covering against copies of its base.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# The transfer of a finite regular covering

Let `p : E → N` be a quotient covering of closed oriented 3-manifolds for a finite commutative
group `G`, with disjoint circle tubes in `N`.  In the bordism group of `N` the class
`|G| • [id] - [p]` is that of a map which misses the cores of the tubes.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

attribute [local instance] finrank_real_complex_fact'

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

/-- The powers of the circle are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_pow {d : ℕ} (hd : 0 < d) (z : Circle) :
    IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (fun z : Circle => z ^ d) z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine Manifold.isLocalDiffeomorphAt_of_comp_right
    (Manifold.isLocalDiffeomorph_circleExp (n := ∞) t) ?_
  have he : ((fun z : Circle => z ^ d) ∘ Circle.exp) = fun s : ℝ => Circle.exp ((d : ℝ) * s) :=
    funext fun s => (Circle.exp_natCast_mul s d).symm
  rw [he]
  exact Manifold.isLocalDiffeomorph_circleExp_mul (Nat.cast_ne_zero.2 hd.ne') t

end FurtherProofs.RationalSurgery.Knot.CassonGordon
