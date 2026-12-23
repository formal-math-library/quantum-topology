/-
Parallel coordinate circles of the flat three-torus.
-/
import Canon.Lemmas.InstantonFloer.TorusPhase
import Mathlib.Topology.Homotopy.Basic

/-!
# Parallel circles of the flat three-torus

The coordinate circles of one direction are translates of each other, so they are homotopic.  The
third coordinate runs once around each of the circles `InstantonFloer.TorusAxis.parallel n k`.

## Main definition

* `InstantonFloer.TorusAxis.parallel n k`: one of `n` disjoint coordinate circles.

## Main results

* `InstantonFloer.TorusAxis.pairwise_disjoint_parallel`: the circles are disjoint.
* `InstantonFloer.TorusAxis.phase_parallel`: they are sections of the third coordinate.
* `InstantonFloer.TorusAxis.homotopic_parallel`: they are homotopic.
-/

open scoped Manifold ContDiff
open Set
open Manifold (FlatTorus)
open Manifold.FlatTorus

noncomputable section

namespace InstantonFloer.TorusAxis

/-- A coordinate circle is a translate of the one through the origin. -/
theorem circle_eq_add (j : Fin 3) (a : EuclideanSpace ℝ (Fin 3)) (z : Circle) :
    circle j a z = proj a + circle j 0 z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [circle, circle, Manifold.circleDescent_exp (periodic_curve j a),
    Manifold.circleDescent_exp (periodic_curve j 0), curve, curve, ← proj_add]
  simp [line]

/-- One of `n` parallel circles in the third coordinate direction of the flat three-torus: the first
coordinate is `k / n`. -/
def parallel (n : ℕ) (k : Fin n) : C^∞⟮𝓡 1, Circle; 𝓡 3, FlatTorus 3⟯ :=
  ⟨circle 2 (EuclideanSpace.single 0 (k / n : ℝ)), (isSmoothEmbedding_circle 2 _).contMDiff⟩

/-- The parallel circles are disjoint. -/
theorem pairwise_disjoint_parallel (n : ℕ) :
    Pairwise fun k l : Fin n => Disjoint (range (parallel n k)) (range (parallel n l)) := by
  refine fun k l hkl => disjoint_left.2 fun q hk hl => hkl ?_
  have hk : q ∈ range (circle 2 (EuclideanSpace.single 0 (k / n : ℝ))) := hk
  have hl : q ∈ range (circle 2 (EuclideanSpace.single 0 (l / n : ℝ))) := hl
  rw [range_circle] at hk hl
  have h := (hk 0 (by decide)).symm.trans (hl 0 (by decide))
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 k.pos
  have hmem (i : Fin n) : (i / n : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
    ⟨by positivity, by rw [zero_add, div_lt_one hn]; exact_mod_cast i.isLt⟩
  simp only [PiLp.single_apply, if_true] at h
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem k) (hmem l)).1 h
  exact Fin.ext (by exact_mod_cast (div_left_inj' hn.ne').1 this)

/-- The parallel circles are sections of the third coordinate. -/
theorem phase_parallel (n : ℕ) (k : Fin n) (z : Circle) : phase 2 (parallel n k z) = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  rw [show parallel n k (Circle.exp t) = curve 2 (EuclideanSpace.single 0 (k / n : ℝ)) t from
    Manifold.circleDescent_exp (periodic_curve 2 _) t, phase_curve]
  simp

/-- The parallel circles are homotopic. -/
theorem homotopic_parallel (n : ℕ) (k l : Fin n) :
    (parallel n k : C(Circle, FlatTorus 3)).Homotopic (parallel n l) := by
  have hc := (isSmoothEmbedding_circle 2 0).contMDiff.continuous
  have h (k : Fin n) : ContinuousMap.Homotopic (parallel n k : C(Circle, FlatTorus 3))
      ⟨circle 2 0, hc⟩ :=
    ⟨{ toFun := fun p => proj ((1 - (p.1 : ℝ)) • EuclideanSpace.single 0 (k / n : ℝ)) +
        circle 2 0 p.2
       continuous_toFun := (continuous_proj.comp (by fun_prop)).add (hc.comp continuous_snd)
       map_zero_left := fun z =>
        (by simp : _ = proj (EuclideanSpace.single 0 (k / n : ℝ)) + circle 2 0 z).trans
          (circle_eq_add 2 _ z).symm
       map_one_left := fun z => by simp [proj_zero] }⟩
  exact (h k).trans (h l).symm

end InstantonFloer.TorusAxis

end
