import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basins
import Canon.Published2.Dynamics.GradientLike

/-!
# Flows with a Lyapunov function, and basins

The proofs speak of a map `ψ` of times and points, a function `g` and a finite set `C` such that `ψ`
is a continuous flow with rest points `C` and `g` strictly increases along the other orbits.  This
means exactly that `ψ` is the map of a flow with finitely many rest points, which are the points of
`C`, and that `-g` is a strict Lyapunov function of it in the official sense, where Lyapunov
functions decrease.  The basins of the proofs are the official stable sets.

## Main results

* `Published2.Links.Dynamics.isLyapunovFlow_iff`: Lyapunov flows agree.
* `Published2.Links.Dynamics.basin_eq_stableSet`: basins agree.
-/

open Published2.Dynamics

namespace Published2.Links.Dynamics

variable {X : Type*} [TopologicalSpace X]

/-- **Flows with a Lyapunov function agree.**  A map `ψ`, a function `g` and a set `C` form a
Lyapunov flow of the proofs exactly if `ψ` is the map of a flow whose rest points are the points of
`C`, finitely many, and of which `-g` is a strict Lyapunov function. -/
theorem isLyapunovFlow_iff {ψ : ℝ → X → X} {g : X → ℝ} {C : Set X} :
    Canon.IsLyapunovFlow ψ g C ↔ ∃ φ : Flow ℝ X, φ.toFun = ψ ∧ IsStrictLyapunov φ (-g) ∧
      restPoints φ = C ∧ C.Finite := by
  constructor
  · intro h
    let φ : Flow ℝ X := ⟨ψ, h.continuous, h.map_add, h.map_zero⟩
    have hC : restPoints φ = C := by
      refine Set.Subset.antisymm (fun x hx => by_contra fun hxC => ?_) h.fixed
      exact (h.strictMono x hxC zero_lt_one).ne (congrArg g ((hx 0).trans (hx 1).symm))
    exact ⟨φ, rfl, ⟨h.continuous_height.neg, fun x hx _ _ hst =>
      neg_lt_neg (h.strictMono x (hC ▸ hx) hst)⟩, hC, h.finite⟩
  · rintro ⟨φ, rfl, hg, rfl, hfin⟩
    exact ⟨φ.cont', φ.map_zero', φ.map_add', by simpa using hg.continuous.neg, hfin,
      fun x hx => hx, fun x hx _ _ hst => neg_lt_neg_iff.1 (hg.strictAnti x hx hst)⟩

/-- **Basins agree.**  The basin of a set for the map of a flow is its stable set. -/
theorem basin_eq_stableSet (φ : Flow ℝ X) (K : Set X) : Canon.basin φ.toFun K = stableSet φ K :=
  rfl

end Published2.Links.Dynamics
