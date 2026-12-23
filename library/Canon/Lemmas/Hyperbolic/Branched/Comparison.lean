/-
Comparison of two cone metrics through their covers.
-/
import Canon.Lemmas.Hyperbolic.Branched.Cover
import Canon.Lemmas.Hyperbolic.Branched.Volume

/-!
# Volumes of cone manifolds with the same developing map

A homeomorphism of the covers of two smooth parts that respects the fibres and the developing maps
descends to an isometry of the smooth parts near each point, so the first volume is at most the
second.

## Main result

* `Hyperbolic.Branched.hausdorffVolume_le_of_dev_eq`.
-/

open Set Metric Topology MeasureTheory Filter

noncomputable section

namespace Hyperbolic.Branched

variable {E Y₀ Y : Type*} [TopologicalSpace E] [MetricSpace Y₀] [MetricSpace Y] {π₀ : E → Y₀}
  {π : E → Y}

/-- **Equal developing maps give comparable volumes.** -/
theorem hausdorffVolume_le_of_dev_eq [SecondCountableTopology Y₀] (h₀ : IsLiftCover π₀)
    (h : IsLiftCover π) {S₀ : Set Y₀} {α : Y₀ → ℝ} (hrange : range π₀ = S₀ᶜ)
    (hcone : ∀ y ∈ S₀, ConeModel.HasConeChart Y₀ S₀ (α y) y) [Nonempty E] (F : E ≃ₜ E)
    (hF : ∀ a b, π₀ a = π₀ b ↔ π (F a) = π (F b)) {dev₀ dev : E → UpperHalfSpace}
    (hdev₀ : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev₀ q) (dev₀ q') = dist (π₀ q) (π₀ q'))
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q'))
    (heq : ∀ x, dev (F x) = dev₀ x) : hausdorffVolume 3 Y₀ ≤ hausdorffVolume 3 Y := by
  let _ : MeasurableSpace Y₀ := borel Y₀
  have : BorelSpace Y₀ := ⟨rfl⟩
  classical
  set f : Y₀ → Y := fun y => π (F (Function.invFun π₀ y)) with hfdef
  have hfπ : ∀ x, f (π₀ x) = π (F x) := fun x =>
    (hF _ _).1 (Function.invFun_eq ⟨x, rfl⟩)
  refine hausdorffVolume_le_of_injOn f (U := range π₀) ?_ ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    rw [hfπ, hfπ] at hab
    exact (hF a b).2 hab
  · rintro _ ⟨x, rfl⟩
    obtain ⟨U₀, hU₀, hd₀⟩ := hdev₀ x
    obtain ⟨U₁, hU₁, hd₁⟩ := hdev (F x)
    set W := U₀ ∩ F ⁻¹' U₁
    have hW : W ∈ 𝓝 x := inter_mem hU₀ (F.continuous.continuousAt.preimage_mem_nhds hU₁)
    have himg₀ : π₀ '' W ∈ 𝓝 (π₀ x) := by
      rw [← h₀.isCoveringMapOn.isLocalHomeomorphOn.map_nhds_eq (mem_range_self x)]
      exact image_mem_map hW
    have himg : π '' (F '' W) ∈ 𝓝 (π (F x)) := by
      rw [← h.isCoveringMapOn.isLocalHomeomorphOn.map_nhds_eq (mem_range_self (F x))]
      exact image_mem_map (F.isOpenMap.image_mem_nhds hW)
    obtain ⟨r₀, hr₀, hb₀⟩ := Metric.mem_nhds_iff.1 himg₀
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 himg
    have hiso : ∀ a ∈ W, ∀ b ∈ W, dist (π (F a)) (π (F b)) = dist (π₀ a) (π₀ b) :=
      fun a ha b hb => by rw [← hd₀ a ha.1 b hb.1, ← hd₁ _ ha.2 _ hb.2, heq, heq]
    have hxW : x ∈ W := mem_of_mem_nhds hW
    set r := min r₀ r₁
    have hr : 0 < r := lt_min hr₀ hr₁
    have hlift : ∀ y ∈ ball (π₀ x) r, ∃ a ∈ W, π₀ a = y := fun y hy =>
      hb₀ (ball_subset_ball (min_le_left _ _) hy)
    refine ⟨r, hr, fun y hy => ?_, fun y hy z hz => ?_, Subset.antisymm ?_ fun z hz => ?_⟩
    · obtain ⟨a, -, rfl⟩ := hlift y hy
      exact mem_range_self a
    · obtain ⟨a, ha, rfl⟩ := hlift y hy
      obtain ⟨b, hb, rfl⟩ := hlift z hz
      rw [hfπ, hfπ, hiso a ha b hb]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨a, ha, rfl⟩ := hlift y hy
      rw [hfπ, hfπ, mem_ball, hiso a ha x hxW]
      exact hy
    · rw [hfπ] at hz
      obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hb₁ (ball_subset_ball (min_le_right _ _) hz)
      rw [mem_ball, hiso a ha x hxW] at hz
      exact ⟨π₀ a, hz, hfπ a⟩
  · rw [hrange, compl_compl]
    exact measure_sing_eq_zero hcone

end Hyperbolic.Branched
