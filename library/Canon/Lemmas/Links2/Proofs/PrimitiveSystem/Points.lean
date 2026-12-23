import Canon.Lemmas.FloerAnalysis.Diag.SphereConstant
import Canon.Published2.PrimitiveSystem

/-!
# Local primitives indexed by the points

`FloerAnalysis.Diag.IsPrimitiveSystem` gives the local primitives of a holomorphic one-form by one
function for every point, defined near this point.  Such families are the official systems of
local primitives, `Published2.PrimitiveSystem.IsPrimitiveSystem`, on covers by neighbourhoods of
the points.
-/

open scoped Manifold Topology

namespace Published2.Links.PrimitiveSystem

open Published2.PrimitiveSystem FloerAnalysis

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- **Functions `h x` at the points `x` are local primitives of one holomorphic one-form exactly
when they are an official system of local primitives on some neighbourhoods `U x` of the
points.** -/
theorem isPrimitiveSystem_iff {h : X → X → ℂ} : Diag.IsPrimitiveSystem h ↔
    ∃ U : X → Set X, (∀ x, x ∈ U x) ∧ IsPrimitiveSystem U h := by
  constructor
  · intro hh
    refine ⟨fun x => interior {y | MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (h x) y ∧
      ∃ c, ∀ᶠ z in 𝓝 y, h y z = h x z + c}, fun x => mem_interior_iff_mem_nhds.2 (hh x),
      fun _ => isOpen_interior, Set.eq_univ_of_forall fun x => Set.mem_iUnion.2
        ⟨x, mem_interior_iff_mem_nhds.2 (hh x)⟩,
      fun i x hx => (interior_subset hx).1.mdifferentiableWithinAt, fun i j x hx => ?_⟩
    obtain ⟨-, c, hc⟩ := interior_subset hx.1
    obtain ⟨-, d, hd⟩ := interior_subset hx.2
    filter_upwards [hc, hd] with y hy hy'
    linear_combination hy' - hy + hc.self_of_nhds - hd.self_of_nhds
  · rintro ⟨U, hU, hh⟩ x
    filter_upwards [(hh.isOpen x).mem_nhds (hU x)] with y hy
    refine ⟨(hh.mdifferentiableOn x).mdifferentiableAt ((hh.isOpen x).mem_nhds hy),
      h y y - h x y, ?_⟩
    filter_upwards [hh.eventually_sub_eq y x y ⟨hU y, hy⟩] with z hz
    linear_combination hz

/-- **Every official system of local primitives gives such functions at the points**, by the choice
of a set of the cover at every point. -/
theorem isPrimitiveSystem_comp {ι : Type*} {U : ι → Set X} {F : ι → X → ℂ}
    (hF : IsPrimitiveSystem U F) {i : X → ι} (hi : ∀ x, x ∈ U (i x)) :
    Diag.IsPrimitiveSystem fun x => F (i x) :=
  isPrimitiveSystem_iff.2 ⟨fun x => U (i x), hi, fun _ => hF.isOpen _,
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨x, hi x⟩, fun _ => hF.mdifferentiableOn _,
    fun _ _ => hF.eventually_sub_eq _ _⟩

end Published2.Links.PrimitiveSystem
