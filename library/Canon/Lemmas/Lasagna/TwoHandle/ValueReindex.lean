/-
Values and the names of the balls.
-/
import Canon.Lemmas.Lasagna.DiagramReindex
import Canon.Lemmas.Lasagna.TwoHandle.ValueClass

/-!
# Values of fillings with renamed balls

Renaming the balls in their order keeps the values.

## Main results

* `Lasagna.HandleChart.HasValue.reindex`: the renamed filling has the same value.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set

noncomputable section

namespace Lasagna.HandleChart

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T} {A : Theory.{v} R N} {ι ι' : Type}
  [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι'] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls} {d : ι → ℤ × ℤ}
  {v : ∀ j, A.space (Ls j) (d j)} {x : ⨁ α : Fin m → ℤ, CabledHomology A T α}

/-- A renaming of the balls in their order keeps the values. -/
theorem HasValue.reindex (h : H.HasValue A F d v x) (e : ι' ≃ ι) (he : StrictMono e) :
    H.HasValue A (F.reindex e) (fun i => d (e i)) (fun i => v (e i)) x := by
  obtain ⟨k, r, D, G, ⟨ψ, hψ, htr⟩, hD, rfl⟩ := h
  refine ⟨k, r, D.reindex e, G.reindex e, ⟨ψ,
    ⟨hψ.1, hψ.2.1, hψ.2.2.1, fun j => hψ.2.2.2.1 (e j), hψ.2.2.2.2⟩,
    fun u hu => ⟨fun j => (htr u hu).1 (e j), (htr u hu).2⟩⟩,
    ⟨hD.1, fun j => hD.2.1 (e j), hD.2.2⟩, ?_⟩
  have hC : IsCarriedTo (Diffeomorph.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) e
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      (D.reindex e).ball (fun i => Ls (e i)) (D.reindex e).surface D.ball Ls D.surface := by
    refine ⟨by simp [Diagram.reindex], by simp [Diagram.reindex, Diffeomorph.coe_refl],
      by simp [Diagram.reindex, Diffeomorph.coe_refl], fun _ => by simp [Diagram.reindex],
      fun _ _ => rfl, fun _ => Manifold.Orientation.preserves_diffeomorph_refl _,
      fun _ => SphereLink.isMappedTo_refl _⟩
  rw [cabledValue_natural (D.reindex e) D _ e _ hC (Manifold.Orientation.preserves_diffeomorph_refl _)
    (image_id _) (fun _ => rfl) (fun i => d (e i)) d (fun i => v (e i)) v
    fun i => congrArg _ (A.transport_refl' _ _ _ _ _).symm,
    koszulSign_of_strictMono he, Units.val_one, one_smul]

end Lasagna.HandleChart

end
