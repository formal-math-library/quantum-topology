/-
Parallel sections over the universal cover of a solid torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Between
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeCover

/-!
# Parallel sections over the universal cover of a solid torus

The universal cover of an open solid torus is the product of a line and a disc.  If a connection is
flat on the solid torus and its parallel sections commute, then a parallel section over the cover
can change along one period.

## Main definition

* `FurtherProofs.InstantonKnot.torusCover`: the covering map with another period.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isParallelAlong_tubeCover`
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasTwist.exists_turn_ne`
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasTwist.exists_ne`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Y : Type} {τ : Circle × ℂ → Y} {ℓ b : ℝ}

/-- The universal cover of the part of the tube `τ` up to the radius `b`, with the period `ℓ`. -/
def torusCover (τ : Circle × ℂ → Y) (ℓ b : ℝ) (x : {x : ℝ × ℂ | ‖x.2‖ < b}) : Y :=
  tubeCover τ ⟨(2 * Real.pi / ℓ * x.1.1, x.1.2), x.2⟩

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {B : Y → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace QuaternionBundle

/-- **Parallel sections over the universal cover** for a connection which is flat on the solid
torus. -/
theorem exists_isParallelAlong_tubeCover (hτ : IsTube τ) (hB : F.IsConnection B)
    (h0 : ∀ p, ‖p.2‖ < b → ∀ i j, F.curvature B i j (τ p) = 0) (x : TubeCover b) (q : ℍ[ℝ]) :
    ∃ u, (F.between hB hB).IsParallelAlong (tubeCover τ) u ∧ u x = q := by
  have := TubeCover.simplyConnectedSpace ((norm_nonneg _).trans_lt x.2)
  have hf := hτ.isLocalHomeomorph_tubeCover (b := b)
  refine MetricBundle.exists_isParallelAlong hf.continuous (fun z => ?_) x q
  filter_upwards [hf.isOpenMap.range_mem_nhds z]
  rintro _ ⟨z, rfl⟩ i j
  refine ContinuousLinearMap.ext fun q => ?_
  rw [curvatureMap_between, tubeCover, h0 (_, _) z.2, zero_mul, mul_zero, sub_zero]
  rfl

/-- **Parallel sections change around the solid torus** if its parallel sections commute. -/
theorem HasTwist.exists_turn_ne (h : F.HasTwist (τ '' {p | ‖p.2‖ < b}) B) (hτ : IsTube τ)
    (hB : F.IsConnection B) (h0 : ∀ p, ‖p.2‖ < b → ∀ i j, F.curvature B i j (τ p) = 0)
    (x : TubeCover b) :
    ∃ u, (F.between hB hB).IsParallelAlong (tubeCover τ) u ∧ u (.turn 1 x) ≠ u x := by
  by_contra! H
  have hs (q : ℍ[ℝ]) : ∃ s : Y → ℍ[ℝ], s (tubeCover τ x) = q ∧
      ∀ y ∈ τ '' {p | ‖p.2‖ < b}, F.IsSmoothAt s y ∧
        ∀ i, F.deriv i s y + B y i * s y - s y * B y i = 0 := by
    obtain ⟨u, hu, rfl⟩ := exists_isParallelAlong_tubeCover hτ hB h0 x q
    obtain ⟨s, hs, hsu⟩ := hu.exists_section_tube hτ (H u hu)
    refine ⟨s, hsu x, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have h1 := (hs p hp).2
    rw [gradient_between] at h1
    exact ⟨(hs p hp).1, fun i => congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) h1⟩
  let p : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let q : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  obtain ⟨s, hs1, hs2⟩ := hs p
  obtain ⟨s', hs1', hs2'⟩ := hs q
  have h1 := h s s' hs2 hs2' (tubeCover τ x) ⟨_, x.2, rfl⟩
  rw [hs1, hs1'] at h1
  have h2 : (p * q).imK = (q * p).imK := congrArg _ h1
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at h2
  norm_num [p, q] at h2

/-- **Parallel sections change along a period** if the parallel sections of the solid torus
commute. -/
theorem HasTwist.exists_ne (h : F.HasTwist (τ '' {p | ‖p.2‖ < b}) B)
    (hτ : IsTube τ) (hℓ : 0 < ℓ) (hB : F.IsConnection B)
    (h0 : ∀ p, ‖p.2‖ < b → ∀ i j, F.curvature B i j (τ p) = 0) {x : ℝ × ℂ} (hx : ‖x.2‖ < b) :
    ∃ u, (F.between hB hB).IsParallelAlong (torusCover τ ℓ b) u ∧
      u ⟨(x.1 + ℓ, x.2), hx⟩ ≠ u ⟨x, hx⟩ := by
  let g (x : {x : ℝ × ℂ | ‖x.2‖ < b}) : TubeCover b := ⟨(2 * Real.pi / ℓ * x.1.1, x.1.2), x.2⟩
  obtain ⟨u, hu, hux⟩ := h.exists_turn_ne hτ hB h0 (g ⟨x, hx⟩)
  have h1 : g ⟨(x.1 + ℓ, x.2), hx⟩ = .turn 1 (g ⟨x, hx⟩) := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    simp only [g, TubeCover.turn, Int.cast_one, one_mul]
    field_simp
  exact ⟨u ∘ g, hu.comp (by fun_prop), fun h2 => hux (h1 ▸ h2)⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot
