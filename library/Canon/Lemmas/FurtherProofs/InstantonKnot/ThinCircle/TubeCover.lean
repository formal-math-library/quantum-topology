/-
The universal cover of a solid torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Attach
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Monodromy
import Mathlib.Analysis.Convex.Contractible

/-!
# The universal cover of a solid torus

A parallel section along the universal cover of a solid torus which has the period of the circle at
one point comes from a parallel section over the solid torus.

## Main definitions

* `FurtherProofs.InstantonKnot.TubeCover b`: the universal cover.
* `FurtherProofs.InstantonKnot.tubeCover τ`: the covering of the tube `τ`.

## Main results

* `FurtherProofs.InstantonKnot.IsTube.isLocalHomeomorph_tubeCover`
* `FurtherProofs.InstantonKnot.MetricBundle.IsParallelAlong.exists_section_tube`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The universal cover of a solid torus of radius `b`. -/
abbrev TubeCover (b : ℝ) : Type := {q : ℝ × ℂ // ‖q.2‖ < b}

variable {Y : Type} {τ : Circle × ℂ → Y} {b : ℝ}

/-- The covering of a solid torus in the tube `τ`. -/
def tubeCover (τ : Circle × ℂ → Y) (q : TubeCover b) : Y := τ (Circle.exp q.1.1, q.1.2)

variable (τ b) in
theorem range_tubeCover : range (tubeCover τ : TubeCover b → Y) = τ '' {p | ‖p.2‖ < b} := by
  refine Subset.antisymm (range_subset_iff.2 fun z => ⟨_, z.2, rfl⟩) ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
  exact ⟨⟨(t, p.2), hp⟩, congrArg (fun c => τ (c, p.2)) ht⟩

namespace TubeCover

/-- The deck transformations. -/
def turn (m : ℤ) (q : TubeCover b) : TubeCover b :=
  ⟨(q.1.1 + m * (2 * Real.pi), q.1.2), q.2⟩

theorem continuous_turn (m : ℤ) : Continuous (turn (b := b) m) := by
  unfold turn
  fun_prop

theorem tubeCover_turn (m : ℤ) (q : TubeCover b) : tubeCover τ (turn m q) = tubeCover τ q :=
  congrArg (fun c => τ (c, q.1.2)) (Circle.exp_eq_exp.2 ⟨m, rfl⟩)

theorem isOpen (b : ℝ) : IsOpen {q : ℝ × ℂ | ‖q.2‖ < b} :=
  isOpen_lt (by fun_prop) continuous_const

instance : LocallyPathConnectedSpace (TubeCover b) := (isOpen b).locallyPathConnectedSpace

theorem simplyConnectedSpace (hb : 0 < b) : SimplyConnectedSpace (TubeCover b) := by
  have h1 : Convex ℝ {q : ℝ × ℂ | ‖q.2‖ < b} := by
    simpa [Metric.ball, preimage] using (convex_ball (0 : ℂ) b).linear_preimage (.snd ℝ ℝ ℂ)
  have := Convex.contractibleSpace h1 ⟨(0, 0), by simpa⟩
  exact inferInstanceAs (SimplyConnectedSpace {q : ℝ × ℂ | ‖q.2‖ < b})

end TubeCover

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

theorem IsTube.isLocalHomeomorph_tubeCover (hτ : IsTube τ) :
    IsLocalHomeomorph (tubeCover τ : TubeCover b → Y) := by
  have h1 : IsLocalHomeomorph (Prod.map Circle.exp id : ℝ × ℂ → Circle × ℂ) := fun q =>
    let ⟨e, hq, he⟩ := isLocalHomeomorph_circleExp q.1
    ⟨e.prod (.refl ℂ), ⟨hq, mem_univ _⟩, by rw [he]; rfl⟩
  exact hτ.isLocalDiffeomorph.isLocalHomeomorph.comp
    (h1.comp (TubeCover.isOpen b).isOpenEmbedding_subtypeVal.isLocalHomeomorph)

theorem IsTube.isCompact_image (hτ : IsTube τ) (b : ℝ) : IsCompact (τ '' {p | ‖p.2‖ ≤ b}) := by
  have h1 : {p : Circle × ℂ | ‖p.2‖ ≤ b} = univ ×ˢ Metric.closedBall 0 b := by
    ext
    simp
  exact h1 ▸ (isCompact_univ.prod (isCompact_closedBall 0 b)).image
    hτ.isLocalDiffeomorph.isLocalHomeomorph.continuous

theorem IsTube.isOpen_image (hτ : IsTube τ) (b : ℝ) : IsOpen (τ '' {p | ‖p.2‖ < b}) :=
  range_tubeCover τ b ▸ hτ.isLocalHomeomorph_tubeCover.isOpenMap.isOpen_range

theorem IsTube.isPreconnected_image (hτ : IsTube τ) (hb : 0 < b) :
    IsPreconnected (τ '' {p | ‖p.2‖ < b}) :=
  have := TubeCover.simplyConnectedSpace hb
  range_tubeCover τ b ▸ isPreconnected_range hτ.isLocalHomeomorph_tubeCover.continuous

variable [IsManifold (𝓡 3) ∞ Y] {T : MetricFrame (𝓡 3) Y 3} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {u : TubeCover b → V}

/-- **Parallel sections with the period of the circle** at one point of the universal cover of a
solid torus come from parallel sections over the solid torus. -/
theorem MetricBundle.IsParallelAlong.exists_section_tube (hτ : IsTube τ)
    (hu : F.IsParallelAlong (tubeCover τ) u) {x₀ : TubeCover b}
    (h : u (.turn 1 x₀) = u x₀) :
    ∃ s, (∀ p, ‖p.2‖ < b → F.IsParallelAt s (τ p)) ∧ ∀ x, s (tubeCover τ x) = u x := by
  have := TubeCover.simplyConnectedSpace ((norm_nonneg _).trans_lt x₀.2)
  have hf := hτ.isLocalHomeomorph_tubeCover (b := b)
  have h1 : u ∘ TubeCover.turn 1 = u := by
    have h2 := hu.comp (TubeCover.continuous_turn 1)
    rw [show tubeCover τ ∘ TubeCover.turn 1 = tubeCover τ from
      funext (TubeCover.tubeCover_turn 1)] at h2
    exact h2.ext hu hf.continuous h
  obtain ⟨s, hs, hsu⟩ := hu.exists_section hf.isOpenMap fun x z hxz => by
    obtain ⟨⟨t, w⟩, hw⟩ := x
    obtain ⟨⟨t', w'⟩, hw'⟩ := z
    obtain ⟨h2, rfl⟩ := Prod.mk_inj.1 (hτ.injective hxz)
    obtain ⟨m, h3 : t = t' + m * (2 * Real.pi)⟩ := Circle.exp_eq_exp.1 h2
    subst h3
    have h3 : Function.Periodic (fun t => u ⟨(t, w), hw⟩) (2 * Real.pi) := fun t => by
      simpa [TubeCover.turn] using congrFun h1 ⟨(t, w), hw⟩
    exact h3.int_mul m t'
  refine ⟨s, fun p hp => ?_, hsu⟩
  obtain ⟨x, hx⟩ := (range_tubeCover τ b).symm.subset (mem_image_of_mem τ hp)
  exact hx ▸ hs x

end FurtherProofs.InstantonKnot
