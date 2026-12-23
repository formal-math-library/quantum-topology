/-
The value of a filling with a diagram inserted into one of its balls.
-/
import Canon.Lemmas.Lasagna.TwoHandle.CabledOut
import Canon.Lemmas.Lasagna.TwoHandle.Isotopy
import Canon.Lemmas.Lasagna.TwoHandle.StandardPush

/-!
# Values and insertion

An isotopy through transverse fillings carries a filling with a diagram inserted into one of the
balls along, since the balls stay off the cocores.  So inserting a diagram has the same effect on
values as labelling the ball by the value of the diagram.

## Main results

* `Lasagna.HandleChart.HasValue.of_isInsertion`: the value of an inserted filling.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna.HandleChart

universe v w

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {H : HandleChart o g η T} {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N} {ι₁ ι₂ : Type}
  [Fintype ι₁] [Fintype ι₂] [LinearOrder ι₁] [LinearOrder ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink} {K : SphereLink}

/-- **The value of an inserted filling.**  Inserting a diagram into a ball has the same effect on
values as labelling the ball by the value of the diagram. -/
theorem HasValue.of_isInsertion (hm : IsHandleMaps o T g η) (D₁ : Diagram L₁ K)
    {F₂ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun i : Option ι₂ => i.elim K L₂}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (Sum.elim L₁ L₂)}
    (hins : IsInsertion D₁ F₂.ball F₂.surface F.ball F.surface) {d₁ : ι₁ → ℤ × ℤ}
    {d₂ : ι₂ → ℤ × ℤ} {v₁ : ∀ j, A.space (L₁ j) (d₁ j)} {v₂ : ∀ j, A.space (L₂ j) (d₂ j)} {x}
    (h : letI := optionOrder ι₂; H.HasValue A F₂ (fun i : Option ι₂ => i.elim (D₁.surface.degree N d₁) d₂)
      (insertLabel v₂ (A.evaluate D₁ d₁ v₁)) x) :
    letI := sumOrder ι₁ ι₂
    H.HasValue A F (Sum.elim d₁ d₂) (fun i => match i with
      | .inl j => v₁ j
      | .inr j => v₂ j) x := by
  let _ := sumOrder ι₁ ι₂
  let _ := optionOrder ι₂
  obtain ⟨k, r, D₂, G₂, ⟨ψ, hψ, htr⟩, hG₂, rfl⟩ := h
  obtain ⟨G, hG, -⟩ := F.exists_isIsotopyTo hψ.1 hψ.2.1 hψ.2.2.1
  obtain ⟨D, hD, hins'⟩ := hG₂.exists_insertion hm hins hψ hG
  obtain ⟨hi₁, hi₂, -, hif, -⟩ := hins
  have hFl : ∀ j, (F.ball (.inl j)).image ⊆ (F₂.ball none).image := fun j => by
    rintro _ ⟨p, hp, rfl⟩
    rw [hi₁ j p hp]
    exact mem_image_of_mem _ (ball_subset_closedBall (D₁.image_subset' j (mem_image_of_mem _ hp)))
  refine ⟨k, r, D, G, ⟨ψ, hG, fun u hu => ⟨fun i => ?_, ?_⟩⟩, hD, ?_⟩
  · rcases i with j | j
    · exact ((htr u hu).1 none).mono_left (image_mono (hFl j))
    · show Disjoint (ψ u '' (F.ball (.inr j)).image) _
      rw [show (F.ball (.inr j)).image = (F₂.ball (some j)).image from
        image_congr fun p hp => hi₂ j p hp]
      exact (htr u hu).1 (some j)
  · rintro _ ⟨q, hq, rfl⟩ i z hz e
    rw [hif] at hq
    rcases hq with hq | ⟨q₁, hq₁, rfl⟩
    · exact (htr u hu).2 _ ⟨q, hq, rfl⟩ i z hz e
    · have h1 : H i (0, z) ∈ ψ u '' (F₂.ball none).image := e ▸ mem_image_of_mem (ψ u)
        (mem_image_of_mem _ (D₁.carrier_subset'
          (D₁.surface.proj_mem_carrier_of_mem_frames hq₁).1))
      exact absurd (mem_iUnion.2 ⟨i, mem_image_of_mem _ (mem_ball_zero_iff.2 hz)⟩)
        (disjoint_left.1 ((htr u hu).1 none) h1)
  · refine Eq.trans ?_ ((cabledValue_comp D₁ D₂ D hins' d₁ d₂ v₁ v₂).symm.trans ?_)
    · congr 1
    · congr 1

end Lasagna.HandleChart

end
