/-
Connections near a twisted one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TorusSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Parallel

/-!
# Connections near a twisted one

If a connection is flat in a solid torus and its holonomy along the core is neither `1` nor `-1`,
then the parallel sections of all near connections over the solid torus commute.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasTwist.exists_forall_near`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T}
  {τ : Circle × ℂ → N} {X : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {r : ℝ}

theorem isParallelAlong_tubeCover (hτ : IsTube τ) (hX : F.IsConnection X) {f : N → ℍ[ℝ]}
    (hf : ∀ y ∈ τ '' {p | ‖p.2‖ < r}, F.IsSmoothAt f y ∧ F.covForm X f y = 0) :
    (F.between hX hX).IsParallelAlong (tubeCover τ : TubeCover r → N) (f ∘ tubeCover τ) :=
  fun z => ⟨f, by
    filter_upwards [(hτ.isOpen_image r).mem_nhds ⟨_, z.2, rfl⟩] with y hy
    exact ⟨(hf y hy).1, by rw [gradient_between_self, (hf y hy).2]⟩, .of_forall fun _ => rfl⟩

/-- **Connections near a flat twisted one are twisted.** -/
theorem HasTwist.exists_forall_near (hτ : IsTube τ) (hr : 0 < r) (hX : F.IsConnection X)
    (hX' : ∀ p, ‖p.2‖ < r → ∀ i j, F.curvature X i j (τ p) = 0)
    (h : F.HasTwist (τ '' {p | ‖p.2‖ < r}) X) : ∃ δ > 0, ∀ A, F.IsConnection A →
      (∀ y, ‖A y - X y‖ ≤ δ) → F.HasTwist (τ '' {p | ‖p.2‖ < r}) A := by
  have := TubeCover.simplyConnectedSpace hr
  let x₀ : TubeCover r := ⟨(0, 0), by simpa⟩
  obtain ⟨v, hv, hv0⟩ := h.exists_turn_ne hτ hX hX' x₀
  obtain ⟨D, hD, hD'⟩ := T.exists_abs_inner_sub_le (hτ.isLocalHomeomorph_tubeCover (b := r))
    ((finite_singleton x₀).insert (.turn 1 x₀)).isCompact
  set q := v (.turn 1 x₀) - v x₀
  set c := ‖v (.turn 1 x₀)‖
  have hq : 0 < ‖q‖ := norm_pos_iff.2 (sub_ne_zero.2 hv0)
  refine ⟨‖q‖ / (D * c + 1), by positivity, fun A hA hAX => by_contra fun h' => ?_⟩
  obtain ⟨g, hg, hgq⟩ := exists_parallel_of_not_hasTwist (y := tubeCover τ x₀) (hτ.isOpen_image r)
    (hτ.isPreconnected_image hr) hA h' ⟨_, x₀.2, rfl⟩ q
  have h1 := hD' F A X hA hX _ v _ (isParallelAlong_tubeCover hτ hA hg) hv (fun x => hAX _)
    (.turn 1 x₀) (by simp) x₀ (by simp)
  rw [Function.comp_apply, Function.comp_apply, TubeCover.tubeCover_turn, hgq, ← inner_sub_right,
    real_inner_self_eq_norm_sq, abs_of_nonneg (by positivity)] at h1
  have h2 : D * (‖q‖ / (D * c + 1) * (‖q‖ * c)) = ‖q‖ ^ 2 * (D * c / (D * c + 1)) := by ring
  have h3 : D * c / (D * c + 1) < 1 := (div_lt_one (by positivity)).2 (lt_add_one _)
  nlinarith [mul_lt_mul_of_pos_left h3 (sq_pos_of_pos hq)]

end FurtherProofs.InstantonKnot.QuaternionBundle
