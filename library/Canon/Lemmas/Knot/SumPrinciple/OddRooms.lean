/-
A knot through a surgered sphere is in three-room position.
-/
import Canon.Lemmas.Knot.SumPrinciple.OddPosition
import Canon.Lemmas.Knot.SumPrinciple.ThreeRooms
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlong

/-!
# The three rooms of a knot through a surgery

A knot with a framed chart at a surface is cut by the two sides of the surface, with the image
of the unit circle under the chart as closing circle (`Knot.IsFramedChart.isCutBy`).

A knot `j` that runs through a surgery of a surface `S` (`Knot.IsThroughSurgery`) meets each of
the two new surfaces twice.  Read in a parameter in which its two crossings with the first new
surface are at `π / 2` and `3π / 2`, and in a parameter in which its two crossings with the
second new surface are there, it has framed charts at the new surfaces; then the three
parametrisations, with the closing circles of the three charts, are in three-room position
(`Knot.IsThroughSurgery.isThreeRoomPosition`).
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Knot

variable {S S₁ S₂ N D WX WY A B A₁ B₁ A₂ B₂ : Set (EuclideanSpace ℝ (Fin 3))}
  {τ τ₁ τ₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **A framed chart cuts the curve.**  Let `τ` be a framed chart of the continuous curve `j` at
the surface `S` with sides `A`, `B`, and let `j` be in `A` at one parameter of its left half.
Then `j` is cut by `A`, `B`, with the image of the unit circle under `τ` as closing circle. -/
theorem IsFramedChart.isCutBy {j w : ℝ → EuclideanSpace ℝ (Fin 3)} (hτ : IsFramedChart S j τ)
    (hAB : IsSidePair S A B) (hj : Continuous j) {t₁ : ℝ} (ht₁ : Real.cos t₁ < 0)
    (hjt₁ : j t₁ ∈ A) (hw : ∀ t, w t = τ (unknotCurve t)) : IsCutBy A B j w := by
  have hsides := hτ.forall_mem_sides hj hAB.isOpen_left hAB.isOpen_right hAB.disjoint
    hAB.union_eq hAB.subset_closure_left hAB.subset_closure_right
  rcases hsides with ⟨h1, h2, h3, h4⟩ | ⟨-, -, h3, -⟩
  · obtain ⟨η, hη, hjτ⟩ := hτ.2.2.2.2.1
    refine ⟨fun t ht => ?_, h3, h4, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_⟩
    · have hopen : IsOpen {s : ℝ | |Real.cos s| < η} :=
        isOpen_lt (continuous_abs.comp Real.continuous_cos) continuous_const
      filter_upwards [hopen.mem_nhds (show |Real.cos t| < η by rw [ht, abs_zero]; exact hη)]
        with s hs
      rw [hjτ s hs, hw s]
    · exact fun hA => Set.disjoint_left.1 hAB.disjoint_left hA ((hτ.mem_iff t).2 ht)
    · exact fun hB => Set.disjoint_left.1 hAB.disjoint_right hB ((hτ.mem_iff t).2 ht)
    · rw [hw t]
      exact h1 ⟨unknotCurve t, by simpa [unknotCurve_apply_zero] using ht, rfl⟩
    · rw [hw t]
      exact h2 ⟨unknotCurve t, by simpa [unknotCurve_apply_zero] using ht, rfl⟩
  · exact absurd (h3 t₁ ht₁) (Set.disjoint_left.1 hAB.disjoint hjt₁)

/-- **The three rooms of a knot through a surgery.**  Let the knot `j` run through a surgery of
the surface `S` into `S₁` and `S₂`, with its second crossing of `S₁` at the parameter `s₁` and
its first crossing of `S₂` at the parameter `s₂`.  Let `j₁` be `j` in a parameter `θ₁` that puts
the crossings of `S₁` at `π / 2` and `3π / 2`, and `j₂` be `j` in a parameter `θ₂` that does the
same for `S₂`, and let `j`, `j₁`, `j₂` have framed charts at `S`, `S₁`, `S₂`.  Then the three
curves, with the closing circles of the three charts, are in three-room position. -/
theorem IsThroughSurgery.isThreeRoomPosition
    {j j₁ j₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {h θ₁ θ₂ ψ₁ ψ₂ : ℝ → ℝ}
    {w w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {u v ta t₀ s₁ s₂ : ℝ}
    (hp : IsThroughSurgery S S₁ S₂ N D WX WY A₁ B₁ A₂ B₂ (j 0) h u v ta t₀)
    (hs₁ : s₁ ∈ Ioo u v) (hh₁ : h s₁ = -t₀) (hs₂ : s₂ ∈ Ioo u v) (hh₂ : h s₂ = t₀)
    (hτ : IsFramedChart S (j 0) τ) (hw : ∀ t, w t = τ (unknotCurve t))
    (hθ₁ : IsCrossingReparam θ₁ (Real.pi / 2) s₁) (hj₁ : ∀ t, j₁ 0 t = j 0 (θ₁ t))
    (hτ₁ : IsFramedChart S₁ (j₁ 0) τ₁) (hw₁ : ∀ t, w₁ t = τ₁ (unknotCurve t))
    (hθ₂ : IsCrossingReparam θ₂ s₂ (3 * Real.pi / 2)) (hj₂ : ∀ t, j₂ 0 t = j 0 (θ₂ t))
    (hτ₂ : IsFramedChart S₂ (j₂ 0) τ₂) (hw₂ : ∀ t, w₂ t = τ₂ (unknotCurve t))
    (hψ₁ : ∀ t, θ₁ (ψ₁ t) = t) (hψ₂ : ∀ t, θ₂ (ψ₂ t) = t) :
    IsThreeRoomPosition WX WY A₁ B₁ A₂ B₂ θ₁ (fun t => ψ₁ (θ₂ t)) ψ₂ (j 0) (j₁ 0) (j₂ 0)
      w w₁ w₂ := by
  have hπ := Real.pi_pos
  have hcosπ : Real.cos Real.pi < 0 := by rw [Real.cos_pi]; norm_num
  -- the parameter `π` of the two new parametrisations lies in the rooms
  have h1 : j₁ 0 Real.pi ∈ A₁ := by
    rw [hj₁]
    refine hp.mem_room₁ hs₁ hh₁ ⟨?_, ?_⟩
    · have := hθ₁.strictMono (show Real.pi / 2 < Real.pi by linarith)
      rwa [hθ₁.apply_left] at this
    · have := hθ₁.strictMono (show Real.pi < 3 * Real.pi / 2 by linarith)
      rwa [hθ₁.apply_right] at this
  have h2 : j₂ 0 Real.pi ∈ A₂ := by
    rw [hj₂]
    refine hp.mem_room₂ hs₂ hh₂ ⟨?_, ?_⟩
    · have := hθ₂.strictMono (show Real.pi / 2 < Real.pi by linarith)
      rwa [hθ₂.apply_left] at this
    · have := hθ₂.strictMono (show Real.pi < 3 * Real.pi / 2 by linarith)
      rwa [hθ₂.apply_right] at this
  refine ⟨hτ.isCutBy hp.sides hp.continuous hcosπ (hp.mem_left _ hcosπ) hw,
    hτ₁.isCutBy hp.sides₁ (j₁.contDiff 0).continuous hcosπ h1 hw₁,
    hτ₂.isCutBy hp.sides₂ (j₂.contDiff 0).continuous hcosπ h2 hw₂, hj₁, fun t => ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_, fun t ht hY => ?_, fun t ht hY => ?_⟩
  · rw [hj₂, hj₁, hψ₁]
  · rw [hj₂, hψ₂]
  · exact hp.subset₁ ((hτ₁.mem_iff t).2 ht)
  · exact hp.subset₂ ((hτ₂.mem_iff t).2 ht)
  · exact Set.disjoint_left.1 hp.sides₁.disjoint_right (hp.right_subset₁ hY)
      ((hτ₁.mem_iff t).2 ht)
  · exact Set.disjoint_left.1 hp.sides₂.disjoint_right (hp.right_subset₂ hY)
      ((hτ₂.mem_iff t).2 ht)

end Knot
