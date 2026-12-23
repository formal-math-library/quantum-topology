/-
One-sided velocities of curves in subsets of a normed space.
-/
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# One-sided velocities of curves in subsets of a normed space

A curve `γ : ℝ → E` that stays in a set `L` for all times `t ≥ 0` and is differentiable at
time `0` from the right has a one-sided velocity there.  These vectors are the tangent
directions of `L` at the starting point; the lemmas compute them for straight lines, closed
cones, half-lines and the union of the two axes of the plane.

## Main results

* `InstantonFloer.TangentRay.hasMFDerivWithinAt_line`: the straight curve `t ↦ x + t v` has
  velocity `v`.
* `InstantonFloer.TangentRay.mem_of_hasMFDerivWithinAt`: one-sided velocities lie in the closed
  cone of directions from the starting point to the points of the set.
* `InstantonFloer.TangentRay.eq_zero_of_hasMFDerivWithinAt_univ`: a two-sided velocity at the
  end of a closed half-line of the plane, of a curve in the half-line, vanishes.
* `InstantonFloer.TangentRay.snd_eq_zero_of_hasMFDerivWithinAt`: one-sided velocities at
  `(1, 0)` of curves in the union of the two axes of the plane are horizontal.
-/

namespace InstantonFloer.TangentRay

open Set Topology Filter
open scoped Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a normed space, the straight curve `t ↦ x + t v` has velocity `v` at time `0`, on every
set of times. -/
theorem hasMFDerivWithinAt_line (x v : E) (s : Set ℝ) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => x + t • v) s 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h' : HasFDerivWithinAt (fun t : ℝ => x + t • v) ((1 : ℝ →L[ℝ] ℝ).smulRight v) s 0 :=
    h.hasFDerivAt.hasFDerivWithinAt
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h'

/-- One-sided velocities lie in the closed cone of directions: if `D` is a closed set that
contains every positive multiple of `y - x` for the points `y` of `L`, then the one-sided
velocity at time `0` of a curve that starts at `x` and stays in `L` for all times `t ≥ 0` lies
in `D`. -/
theorem mem_of_hasMFDerivWithinAt {D L : Set E} (hD : IsClosed D) {x : E}
    (hL : ∀ c : ℝ, 0 < c → ∀ y ∈ L, c • (y - x) ∈ D) {γ : ℝ → E} {w : E} (h0 : γ 0 = x)
    (hγ : γ '' Ici 0 ⊆ L)
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    w ∈ D := by
  have hd1 : HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight w) (Ici 0) 0 :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hd
  have hd' : HasDerivWithinAt γ w (Ici 0) 0 := hd1
  have ht := hasDerivWithinAt_iff_tendsto_slope.1 hd'
  have hne : (𝓝[Ici 0 \ {0}] (0 : ℝ)).NeBot := by
    have : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext t
      simp [lt_iff_le_and_ne, eq_comm]
    rw [this]
    infer_instance
  refine hD.mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht.2)
  have : slope γ 0 t = t⁻¹ • (γ t - x) := by
    simp [slope, h0]
  rw [this]
  exact hL _ (inv_pos.2 htpos) _ (hγ ⟨t, ht.1, rfl⟩)

/-- A two-sided velocity, at the end `(0, 0)`, of a curve that stays in the closed half-line
`{(s, 0) | 0 ≤ s}` of the plane for all times vanishes: the first coordinate of the curve has a
minimum at time `0` and the second is constant. -/
theorem eq_zero_of_hasMFDerivWithinAt_univ {γ : ℝ → ℝ × ℝ} {w : ℝ × ℝ} (h0 : γ 0 = 0)
    (hγ : γ '' univ ⊆ {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.2 = 0})
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ univ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    w = 0 := by
  have hd1 : HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight w) univ 0 :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hd
  have hd2 : HasFDerivAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight w) 0 := hasFDerivWithinAt_univ.1 hd1
  have hfst : HasFDerivAt (fun t => (γ t).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)) 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp 0 hd2
  have hsnd : HasFDerivAt (fun t => (γ t).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp 0 hd2
  have hmin : IsLocalMin (fun t => (γ t).1) 0 := Filter.Eventually.of_forall fun t => by
    simp only [h0, Prod.fst_zero]
    exact (hγ ⟨t, mem_univ t, rfl⟩).1
  have h1 := DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero hfst) (1 : ℝ)
  have hconst : (fun t => (γ t).2) = fun _ => (0 : ℝ) :=
    funext fun t => (hγ ⟨t, mem_univ t, rfl⟩).2
  rw [hconst] at hsnd
  have h2 := DFunLike.congr_fun (hsnd.unique (hasFDerivAt_const (0 : ℝ) (0 : ℝ))) (1 : ℝ)
  refine Prod.ext ?_ ?_
  · simpa using h1
  · simpa using h2

/-- A one-sided velocity, at the point `(1, 0)`, of a curve in the union of the two coordinate
axes of the plane is horizontal: near `(1, 0)` the union is the first axis. -/
theorem snd_eq_zero_of_hasMFDerivWithinAt {γ : ℝ → ℝ × ℝ} {w : ℝ × ℝ} (h0 : γ 0 = (1, 0))
    (hγ : γ '' Ici 0 ⊆ {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0})
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ (Ici 0) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight w)) : w.2 = 0 := by
  have hd : HasFDerivWithinAt γ ((1 : ℝ →L[ℝ] ℝ).smulRight w) (Ici 0) 0 :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hd
  have hc : ContinuousWithinAt (fun t => (γ t).1) (Ici 0) 0 :=
    continuous_fst.continuousAt.comp_continuousWithinAt hd.continuousWithinAt
  have hpos : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), 0 < (γ t).1 := by
    have : Ioi (0 : ℝ) ∈ 𝓝 ((γ 0).1) := by
      rw [h0]
      exact Ioi_mem_nhds one_pos
    exact hc this
  have hev : (fun t => (γ t).2) =ᶠ[𝓝[Ici 0] (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht0
    rcases hγ ⟨t, ht0, rfl⟩ with h | h
    · exact absurd h ht.ne'
    · exact h
  have h2 : HasFDerivWithinAt (fun t => (γ t).2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)) (Ici 0) 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasFDerivWithinAt 0 hd
  have hconst : HasFDerivWithinAt (fun t => (γ t).2) (0 : ℝ →L[ℝ] ℝ) (Ici 0) 0 :=
    (hasFDerivWithinAt_const (0 : ℝ) (0 : ℝ) (Ici 0)).congr_of_eventuallyEq hev (by rw [h0])
  have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq h2 hconst
  have := DFunLike.congr_fun huniq (1 : ℝ)
  simpa using this

end InstantonFloer.TangentRay
