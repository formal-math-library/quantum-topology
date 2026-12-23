import Canon.Geometry.Manifold.SymmetricProduct
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Unordered tuples with one entry

The points of a Riemann surface are the unordered tuples with one entry.  In the charts that a chart
`φ` of the surface gives, this bijection is `z ↦ -z`, since `X - φ x` is the monic polynomial with
the zero `φ x`.  So the bijection and its inverse are holomorphic.

## Main results

* `SymmetricProductSpace.bijective_mk_const`: the bijection.
* `SymmetricProductSpace.contMDiff_mk_const`, `SymmetricProductSpace.contMDiff_entry`: the bijection
  and its inverse are holomorphic.
-/

open IsManifold

open scoped Manifold ContDiff

namespace SymmetricProductSpace

universe u

variable {S : Type u} [TopologicalSpace S]

/-- Every unordered tuple with one entry is that of exactly one point. -/
theorem bijective_mk_const : Function.Bijective fun x : S => (mk fun _ : Fin 1 => x) := by
  refine ⟨fun x y h => ?_, fun s => ?_⟩
  · obtain ⟨σ, h⟩ := (mk_eq_mk_iff _ _).1 h
    exact (congrFun h 0).symm
  · obtain ⟨p, rfl⟩ := mk_surjective s
    exact ⟨p 0, congrArg mk (funext fun i => congrArg p (Subsingleton.elim 0 i))⟩

/-- The coordinate of an unordered tuple with one entry is minus that of its entry. -/
theorem chart_mk_const (φ : OpenPartialHomeomorph S ℂ) (x : S) :
    chart φ (mk fun _ : Fin 1 => x) = fun _ => -φ x :=
  funext fun i => (coefficients_mk φ _ i).trans (by simp)

/-- An unordered tuple with one entry is in the domain of a chart exactly when its entry is. -/
theorem mk_const_mem_chart_source_iff {φ : OpenPartialHomeomorph S ℂ} {x : S} :
    mk (fun _ : Fin 1 => x) ∈ (chart (d := 1) φ).source ↔ x ∈ φ.source := by
  refine ⟨fun h => h x (mem_points_mk.2 ⟨0, rfl⟩), fun hx z hz => ?_⟩
  obtain ⟨-, rfl⟩ := mem_points_mk.1 hz
  exact hx

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The chart of the first symmetric product that a chart of the surface gives. -/
theorem chart_chartAt_mem_maximalAtlas (x : S) : chart (d := 1) (chartAt ℂ x) ∈
    maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (SymmetricProductSpace S 1) :=
  subset_maximalAtlas ⟨_, chart_mem_maximalAtlas x, rfl⟩

/-- The map that sends a point to the unordered tuple with this one entry is holomorphic. -/
theorem contMDiff_mk_const :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω fun x : S => mk fun _ : Fin 1 => x := fun x => by
  have hx := mem_chart_source ℂ x
  have h1 := contMDiffAt_symm_of_mem_maximalAtlas (chart_chartAt_mem_maximalAtlas x)
    ((chart (chartAt ℂ x)).map_source (mk_const_mem_chart_source_iff.2 hx))
  rw [chart_mk_const] at h1
  have h2 : ContMDiff 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) ω fun (z : ℂ) (_ : Fin 1) => -z :=
    (contDiff_pi.2 fun _ => contDiff_neg).contMDiff
  have h3 := contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x) hx
  refine (h1.comp x (h2.contMDiffAt.comp x h3)).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds hx] with y hy
  exact ((congrArg _ (chart_mk_const _ y).symm).trans
    ((chart (chartAt ℂ x)).left_inv (mk_const_mem_chart_source_iff.2 hy))).symm

/-- The map that sends an unordered tuple with one entry to its entry is holomorphic. -/
theorem contMDiff_entry {g : SymmetricProductSpace S 1 → S} (hg : ∀ x, g (mk fun _ => x) = x) :
    ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω g := fun s => by
  obtain ⟨x, rfl⟩ := bijective_mk_const.2 s
  have hx := mem_chart_source ℂ x
  have h1 := contMDiffAt_of_mem_maximalAtlas (chart_chartAt_mem_maximalAtlas x)
    (mk_const_mem_chart_source_iff.2 hx)
  have h2 : ContMDiff 𝓘(ℂ, Fin 1 → ℂ) 𝓘(ℂ) ω fun e : Fin 1 → ℂ => -e 0 :=
    (contDiff_apply ℂ ℂ 0).neg.contMDiff
  have h3 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ x).symm
      (-chart (chartAt ℂ x) (mk fun _ : Fin 1 => x) 0) := by
    rw [chart_mk_const, neg_neg]
    exact contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x)
      ((chartAt ℂ x).map_source hx)
  refine (h3.comp (mk fun _ : Fin 1 => x) (f := fun s => -chart (chartAt ℂ x) s 0)
    (h2.contMDiffAt.comp _ h1)).congr_of_eventuallyEq ?_
  filter_upwards [(chart (chartAt ℂ x)).open_source.mem_nhds
    (mk_const_mem_chart_source_iff.2 hx)] with t ht
  obtain ⟨y, rfl⟩ := bijective_mk_const.2 t
  change g (mk fun _ => y) = (chartAt ℂ x).symm (-chart (chartAt ℂ x) (mk fun _ : Fin 1 => y) 0)
  rw [hg, chart_mk_const, neg_neg, (chartAt ℂ x).left_inv (mk_const_mem_chart_source_iff.1 ht)]

end SymmetricProductSpace
