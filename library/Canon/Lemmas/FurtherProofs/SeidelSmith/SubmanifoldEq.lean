import Canon.Lemmas.Bordism.Torus.GraphChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Submanifolds of the same dimension inside one another

A submanifold `L` of a submanifold `S` of the same dimension is open in `S`, by the inverse
function theorem.  A compact one is closed as well, and so it is all of `S` when `S` is connected.

## Main results

* `SeidelSmith.eventually_mem_of_subset_of_isSubmanifold`: near a point of `L` the points of `S`
  belong to `L`.
* `SeidelSmith.eq_of_subset_of_isSubmanifold`: a nonempty compact submanifold of a connected
  submanifold of the same dimension is all of it.
-/

open Set HigherBord Filter Metric
open scoped ContDiff Topology

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  {L S : Set E}

/-- A submanifold of a submanifold of the same dimension is open in it. -/
theorem eventually_mem_of_subset_of_isSubmanifold (hL : IsSubmanifold d L)
    (hS : IsSubmanifold d S) (h : L ⊆ S) {p : E} (hp : p ∈ L) : ∀ᶠ x in 𝓝 p, x ∈ S → x ∈ L := by
  obtain ⟨C⟩ := hL.exists_graphChart hp
  obtain ⟨D⟩ := hS.exists_graphChart (h hp)
  let g u := D.proj (C.param u - p)
  let k v := C.proj (D.param v - p)
  have hg0 : g 0 = 0 := by simp [g, C.param_zero]
  have hg : ContDiff ℝ ∞ g := D.proj.contDiff.comp (C.contDiff_param.sub contDiff_const)
  have hk : ContDiff ℝ ∞ k := C.proj.contDiff.comp (D.contDiff_param.sub contDiff_const)
  have hnear : ∀ᶠ u in 𝓝 0, C.param u ∈ L ∧ D.param (g u) = C.param u := by
    have hnhd : ∀ᶠ u in 𝓝 0, C.param u ∈ D.nhd :=
      C.contDiff_param.continuous.continuousAt.eventually_mem
        (D.isOpen_nhd.mem_nhds (C.param_zero.symm ▸ D.mem_nhd))
    filter_upwards [hnhd, ball_mem_nhds 0 C.radius_pos] with u hu hur
    have huL := (C.param_mem hur).1
    exact ⟨huL, (D.param_proj (h huL) hu).2⟩
  have hkg : k ∘ g =ᶠ[𝓝 0] id := hnear.mono fun u hu =>
    (congrArg (fun x => C.proj (x - p)) hu.2).trans (C.proj_param u)
  have hinj : Function.Injective (fderiv ℝ g 0) := by
    have hcomp := fderiv_comp (𝕜 := ℝ) 0 (hk.differentiable (by simp) (g 0))
      (hg.differentiable (by simp) 0)
    rw [hkg.fderiv_eq, fderiv_id] at hcomp
    exact Function.LeftInverse.injective (g := fderiv ℝ k (g 0))
      fun u => (congrArg (· u) hcomp).symm
  have hmap : map g (𝓝 0) = 𝓝 0 := by
    rw [(hg.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
      (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj)), hg0]
  have hproj : Tendsto (fun x => D.proj (x - p)) (𝓝 p) (𝓝 0) := by
    simpa using (show Continuous fun x => D.proj (x - p) by fun_prop).tendsto p
  filter_upwards [D.isOpen_nhd.mem_nhds D.mem_nhd,
    hproj (hmap ▸ image_mem_map hnear)] with x hx ⟨u, ⟨huL, hu⟩, hux⟩ hxS
  have hxu : x = C.param u := by
    rw [← hu, ← (D.param_proj hxS hx).2]
    exact congrArg D.param hux.symm
  exact hxu ▸ huL

/-- A nonempty compact submanifold of a connected submanifold of the same dimension is all of
it. -/
theorem eq_of_subset_of_isSubmanifold (hL : IsSubmanifold d L)
    (hS : IsSubmanifold d S) (h : L ⊆ S) (hc : IsCompact L) (hn : L.Nonempty)
    (hp : IsPreconnected S) : L = S := by
  refine h.antisymm (not_not.1 fun hnot => ?_)
  obtain ⟨x, hxS, hxL⟩ := not_subset.1 hnot
  obtain ⟨q, hq⟩ := hn
  have hopen {y : E} (hy : y ∈ L) : y ∈ interior {x | x ∈ S → x ∈ L} :=
    mem_interior_iff_mem_nhds.2 (eventually_mem_of_subset_of_isSubmanifold hL hS h hy)
  obtain ⟨y, hyS, hyV, hyL⟩ := hp _ _ isOpen_interior hc.isClosed.isOpen_compl
    (fun y _ => (em (y ∈ L)).imp hopen id) ⟨q, h hq, hopen hq⟩ ⟨x, hxS, hxL⟩
  exact hyL (interior_subset hyV hyS)

end SeidelSmith
