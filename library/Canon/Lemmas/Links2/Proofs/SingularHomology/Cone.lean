import Canon.Lemmas.Links2.SingularSimplex.Cone
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Twisted.Convex

/-!
# Cones on singular simplices

The proofs write the cone on a map of a simplex into a normed space by a formula in barycentric
coordinates.  It is the official cone on a singular simplex.

## Main results

* `Published2.Links.SingularHomology.coe_cone`: the two notions agree.
* `Published2.Links.SingularHomology.coneFun_eq_cone`: the case of the whole space.
-/

open Set

namespace Published2.Links.SingularHomology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The point of the face opposite the first vertex that the proofs use lies on the ray from that
vertex. -/
private theorem mul_tailPoint (t : Canon.ClosedSimplex (n + 1)) (i : Fin (n + 1)) :
    t i.succ = (1 - t 0) * Canon.tailPoint t i := by
  rcases (stdSimplex.le_one t 0).lt_or_eq with h | h
  · rw [Canon.tailPoint_of_lt h, mul_div_cancel₀ _ (sub_pos.2 h).ne']
  · have hs := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_succ, h, add_eq_left,
      Finset.sum_eq_zero_iff_of_nonneg fun i _ => stdSimplex.zero_le t _] at hs
    rw [h, sub_self, zero_mul, hs i (Finset.mem_univ i)]

/-- **Cones on singular simplices.**  For every singular simplex of a set that is star convex about
the apex, the official cone is given by the formula of the proofs. -/
theorem coe_cone {Y : Set E} {b : Y} (hb : StarConvex ℝ (b : E) Y)
    (σ : C(Canon.ClosedSimplex n, Y)) (t : Canon.ClosedSimplex (n + 1)) :
    (Published2.SingularSimplex.cone b hb σ t : E) =
      Canon.coneFun (b : E) ⟨fun s => σ s, by fun_prop⟩ t :=
  Published2.SingularSimplex.cone_apply hb σ t _ (mul_tailPoint t)

/-- For every apex and every map of a simplex into a normed space, the cone of the proofs is the
official cone in the whole space. -/
theorem coneFun_eq_cone (b : E) (g : C(Canon.ClosedSimplex n, E)) (t : Canon.ClosedSimplex (n + 1)) :
    Canon.coneFun b g t = (Published2.SingularSimplex.cone (⟨b, mem_univ b⟩ : (univ : Set E))
      (starConvex_univ b) ⟨fun s => ⟨g s, mem_univ _⟩, by fun_prop⟩ t : E) :=
  (coe_cone (b := (⟨b, mem_univ b⟩ : (univ : Set E))) (starConvex_univ b)
    ⟨fun s => ⟨g s, mem_univ _⟩, by fun_prop⟩ t).symm

end Published2.Links.SingularHomology
