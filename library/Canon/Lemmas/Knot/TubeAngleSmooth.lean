/-
A continuous real function that completes twice the angle of a tube to a smooth circle-valued
map is smooth.
-/
import Canon.Lemmas.Analysis.CircleValued
import Canon.Lemmas.Knot.TubeCoordinates

/-!
# The difference of a smooth circle-valued map and the angle of a tube

Let `T` be a tube around a knot in `ℝ³ = EuclideanSpace ℝ (Fin 3)`, and let `ψ` be a map to the
circle `ℝ / 4π` that is smooth on the tube off its core (`AddCircle.HasSmoothLiftsOn`).  Suppose
that at every point `T 0 (t, w)`, `w ≠ 0`, the value of `ψ` is the class of
`2 σ arg w + u (T 0 (t, w))`, for an integer `σ` and a real function `u` that is continuous on
the tube off its core.  Then `u` is smooth there
(`Knot.Tube.contDiffOn_of_eq_arg_add`).

Near a point of the tube off its core, `ψ` has a smooth real lift `f` and the angle has a smooth
branch `α`, which differs from `arg w` by multiples of `2π`.  The smooth function `f - 2 σ α`
and the continuous function `u` have the same class modulo `4π`, so they differ by a constant
near the point (`AddCircle.eventually_sub_eq_of_coe_eq`).
-/

open scoped Manifold ContDiff Topology
open Set AddCircle

namespace Knot.Tube

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- If a smooth circle-valued map is, on a tube off its core, an integer multiple of twice the
angle plus a continuous real function, then that function is smooth. -/
theorem contDiffOn_of_eq_arg_add (T : Tube K) {σ : ℤ}
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : HasSmoothLiftsOn ψ (T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0})))
    (hu : ContinuousOn u (T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0})))
    (h : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ψ (T 0 (t, w)) =
      ((2 * σ * Complex.arg w + u (T 0 (t, w)) : ℝ) : AddCircle (4 * Real.pi))) :
    ContDiffOn ℝ ∞ u (T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0})) := by
  have hP : IsOpen (T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0})) := T.isOpen_image_prod 0 isOpen_ne
  rintro _ ⟨⟨t₀, w₀⟩, ⟨-, hw₀⟩, rfl⟩
  have hx₀ : T 0 (t₀, w₀) ∈ T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0}) :=
    ⟨(t₀, w₀), ⟨mem_univ _, hw₀⟩, rfl⟩
  obtain ⟨U₁, hU₁, hx₁, f, hf, hfψ⟩ := hψ _ hx₀
  obtain ⟨U₂, α, hU₂, hx₂, hU₂P, hα, hαarg, -, -⟩ :=
    T.exists_contDiffOn_arg_discCoordE 0 t₀ hw₀
  have hg : ContDiffAt ℝ ∞ (fun x => f x - 2 * σ * α x) (T 0 (t₀, w₀)) :=
    (hf.contDiffAt (hU₁.mem_nhds hx₁)).sub
      (contDiffAt_const.mul (hα.contDiffAt (hU₂.mem_nhds hx₂)))
  have hu₀ : ContinuousAt u (T 0 (t₀, w₀)) := hu.continuousAt (hP.mem_nhds hx₀)
  have hcoe : ∀ᶠ y in 𝓝 (T 0 (t₀, w₀)),
      ((f y - 2 * σ * α y : ℝ) : AddCircle (4 * Real.pi)) = (u y : ℝ) := by
    filter_upwards [hU₁.mem_nhds hx₁, hU₂.mem_nhds hx₂] with y hy₁ hy₂
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hU₂P hy₂
    obtain ⟨k, hk⟩ := hαarg _ hy₂
    rw [T.discCoordE_apply] at hk
    rw [AddCircle.coe_sub, hfψ _ hy₁, h t w hw, coe_two_mul_int_mul_eq hk σ, AddCircle.coe_add,
      add_sub_cancel_left]
  have hconst := eventually_sub_eq_of_coe_eq (p := 4 * Real.pi) hg.continuousAt hu₀ hcoe
  have hsm : ContDiffAt ℝ ∞ (fun x => f x - 2 * σ * α x -
      (f (T 0 (t₀, w₀)) - 2 * σ * α (T 0 (t₀, w₀)) - u (T 0 (t₀, w₀)))) (T 0 (t₀, w₀)) :=
    hg.sub contDiffAt_const
  refine (hsm.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hconst] with y hy
  linarith

end Knot.Tube
