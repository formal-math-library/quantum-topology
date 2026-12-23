/-
The integral cochain of the circle that belongs to the real line as a covering space.
-/
import Canon.AlgebraicTopology.SingularCohomology
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The integral cochain of the circle

A singular edge of the circle `ℝ / ℤ` lifts to the real line, and the difference of the integral
parts at the two ends of the lift does not depend on the lift.

## Main results

* `Published3.exists_circleCochain`: the cochain with these values.
-/

noncomputable section

open AlgebraicTopology

namespace Published3

/-- The real line over the circle `ℝ / ℤ`. -/
def lineToCircle : C(ℝ, UnitAddCircle) := ⟨(↑), AddCircle.continuous_mk' 1⟩

/-- The real line is a covering space of the circle. -/
theorem isCoveringMap_lineToCircle : IsCoveringMap lineToCircle := AddCircle.isCoveringMap_coe 1

/-- Two real numbers over one point of the circle differ by an integer. -/
theorem exists_add_intCast_eq {s t : ℝ} (h : lineToCircle s = lineToCircle t) :
    ∃ k : ℤ, t + k = s := by
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
    (show ((s - t : ℝ) : UnitAddCircle) = 0 by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr h)
  exact ⟨k, by simpa using congrArg (t + ·) hk⟩

/-- Real numbers that differ by an integer lie over one point of the circle. -/
theorem lineToCircle_add_intCast (t : ℝ) (k : ℤ) : lineToCircle (t + k) = lineToCircle t := by
  change ((t + k : ℝ) : UnitAddCircle) = t
  simp

/-- Over every point of the circle lies exactly one real number with a given integral part. -/
theorem bijOn_floor_lineToCircle (x : UnitAddCircle) :
    Set.BijOn (fun t => ⌊t⌋) (lineToCircle ⁻¹' {x}) Set.univ := by
  refine ⟨fun _ _ => trivial, ?_, fun g _ => ?_⟩
  · rintro s hs t ht (hst : ⌊s⌋ = ⌊t⌋)
    obtain ⟨k, rfl⟩ := exists_add_intCast_eq (hs.trans ht.symm)
    rw [Int.floor_add_intCast, add_eq_left] at hst
    rw [hst, Int.cast_zero, add_zero]
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨t + (g - ⌊t⌋ : ℤ), lineToCircle_add_intCast t _,
      (Int.floor_add_intCast t _).trans (add_sub_cancel _ _)⟩

/-- Every singular simplex of the circle lifts to the real line. -/
theorem exists_lineToCircle_comp_eq {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), UnitAddCircle)) :
    ∃ F : C(stdSimplex ℝ (Fin (n + 1)), ℝ), lineToCircle.comp F = f := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (f (stdSimplex.vertex 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ :=
    isCoveringMap_lineToCircle.existsUnique_continuousMap_lifts f (stdSimplex.vertex 0) t ht
  exact ⟨F, ContinuousMap.ext (congrFun hF)⟩

/-- The circle has an integral cochain of degree one with the value `⌊F 1⌋ - ⌊F 0⌋` on the image of
every path `F` of the real line. -/
theorem exists_circleCochain : ∃ a : singularCochain UnitAddCircle ℤ 1,
    ∀ F : C(stdSimplex ℝ (Fin 2), ℝ), a (SingularSimplex.ofMap (lineToCircle.comp F)) =
      ⌊F (stdSimplex.vertex 1)⌋ - ⌊F (stdSimplex.vertex 0)⌋ := by
  choose θ hθ using exists_lineToCircle_comp_eq (n := 1)
  refine ⟨fun σ => ⌊θ (SingularSimplex.toMap σ) (stdSimplex.vertex 1)⌋ -
    ⌊θ (SingularSimplex.toMap σ) (stdSimplex.vertex 0)⌋, fun F => ?_⟩
  have h0 := congrFun (congrArg DFunLike.coe (hθ (lineToCircle.comp F)))
  obtain ⟨k, hk⟩ := exists_add_intCast_eq (h0 (stdSimplex.vertex 0))
  have h : θ (lineToCircle.comp F) = fun s => F s + k :=
    isCoveringMap_lineToCircle.eq_of_comp_eq (θ _).continuous (F.continuous.add_const _)
      (funext fun s => (h0 s).trans (lineToCircle_add_intCast _ k).symm) (stdSimplex.vertex 0)
      hk.symm
  change ⌊θ (SingularSimplex.toMap (SingularSimplex.ofMap _)) _⌋ -
    ⌊θ (SingularSimplex.toMap (SingularSimplex.ofMap _)) _⌋ = _
  rw [SingularSimplex.toMap_ofMap, h, Int.floor_add_intCast, Int.floor_add_intCast]
  abel

/-- Such a cochain is a cocycle: its values on the edges of a triangle add up. -/
theorem circleCochain_add {a : singularCochain UnitAddCircle ℤ 1}
    (ha : ∀ F : C(stdSimplex ℝ (Fin 2), ℝ), a (SingularSimplex.ofMap (lineToCircle.comp F)) =
      ⌊F (stdSimplex.vertex 1)⌋ - ⌊F (stdSimplex.vertex 0)⌋) (τ) :
    a ((TopCat.toSSet.obj (TopCat.of UnitAddCircle)).δ 1 τ) =
      a ((TopCat.toSSet.obj (TopCat.of UnitAddCircle)).δ 2 τ) +
        a ((TopCat.toSSet.obj (TopCat.of UnitAddCircle)).δ 0 τ) := by
  obtain ⟨F, hF⟩ := exists_lineToCircle_comp_eq (SingularSimplex.toMap τ)
  have h (i : Fin 3) : a ((TopCat.toSSet.obj (TopCat.of UnitAddCircle)).δ i τ) =
      ⌊F (stdSimplex.vertex (i.succAbove 1))⌋ - ⌊F (stdSimplex.vertex (i.succAbove 0))⌋ := by
    rw [← SingularSimplex.ofMap_toMap τ, ← hF, SingularSimplex.δ_ofMap]
    refine (ha (F.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩)).trans ?_
    change ⌊F (stdSimplex.map i.succAbove _)⌋ - ⌊F (stdSimplex.map i.succAbove _)⌋ = _
    rw [stdSimplex.map_vertex, stdSimplex.map_vertex]
  rw [h, h, h]
  change ⌊F (stdSimplex.vertex 2)⌋ - ⌊F (stdSimplex.vertex 0)⌋ =
    ⌊F (stdSimplex.vertex 1)⌋ - ⌊F (stdSimplex.vertex 0)⌋ +
      (⌊F (stdSimplex.vertex 2)⌋ - ⌊F (stdSimplex.vertex 1)⌋)
  abel

end Published3

end
