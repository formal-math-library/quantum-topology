/-
The frame of a tube with tunnels over a given map to the circle.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SlideCircle
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TubeFrame

/-!
# A frame over a given map to the circle

Radial bands about the upper circles of a tube with tunnels and a map of the surface to the circle
that is `1` on the lower circles give a frame for winding diagrams.  The map of the frame can be
taken to be the given one: its degree along the longitude depends up to sign only on the parallel.

## Main results

* `FurtherProofs.ContactClass.exists_tubeFrame_map_eq`
-/

open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag FloerAnalysis.Surgery
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y 1} {d : ℕ} {T : Knot.Tube L}
  {φ : Fin d → E3 → Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

/-- **A frame from radial bands with a given map to the circle.** -/
theorem exists_tubeFrame_map_eq (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hS : _root_.Surface.IsOfType S (d + 1) 0 0)
    {a₀ δ θ₀ : ℝ} {α : Fin (d + 1) → Circle → S} {B : Fin (d + 1) → ℝ × ℝ → S}
    {c : Circle → S} {σ : ℝ × ℝ → ℝ}
    (R : IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B c δ σ)
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (α i))) (f : C(X, Circle)) (hf1 : ∀ i v, f (Φ (α i v)) = 1)
    (hfside : ∀ (i : Fin d) (k : C(Circle, X)),
      ⇑k = Φ ∘ graphCircle (B i.castSucc) 0 → Circle.degree (f.comp k) = 0)
    (hfμ : ∀ k : C(Circle, X),
      ⇑k = Φ ∘ graphCircle (B (Fin.last d)) 0 → Circle.degree (f.comp k) = 1)
    (hflong : ∀ (k : C(Circle, X)) (A : ℝ → ℝ), Continuous A →
      (∀ s, A (s + 2 * π) = A s + (-1) * (2 * π)) →
      (∀ s, level C (k (Circle.exp s)) = T 0 (A s, (Circle.exp θ₀ : ℂ))) →
      Circle.degree (f.comp k) = 0)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ F : WindingFrame S (d + 1),
      IsTubeFrame T φ (level C ∘ Φ) F a₀ (δ * w) (fun p => σ (p.1, w * p.2)) ∧
      F.lower = α ∧ F.s₀ = θ₀ ∧ F.band = (fun j p => B j (p.1, w * p.2)) ∧
      range F.long = range c ∧ ∀ p, F.map p = f (Φ p) := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  obtain ⟨F, hF, hlow, hs₀, hband, hlong⟩ :=
    h.exists_tubeFrame_of_radialBands_of_map hφ Φ hS R hαc hαD f hf1 hfside hfμ hflong hw hw1
  let u : C(S, Circle) := f.comp ⟨Φ, Φ.continuous⟩
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  -- the degree along the longitude
  have hdeg : Circle.degree (u.comp ⟨F.long,
      F.isRadius.isSmoothEmbedding.isEmbedding.continuous⟩) = 0 := by
    obtain ⟨G, -, hG⟩ := exists_band h hφ Φ R.pos
      (by linarith [Real.pi_gt_three, R.le_one]) R.notMem_feet
    obtain ⟨k, hk, hkr, A, hA, hA2, hkA⟩ :=
      exists_longitude h hφ Φ R.pos R.le_one hG R.parallel_notMem_feet
    have hkc := hk.isSmoothEmbedding.isEmbedding.continuous
    obtain ⟨s, -, hs⟩ := FloerTheory.TorsionNonvanishing.exists_sign_degree_comp (γ := ⟨k, hkc⟩)
      (δ := ⟨F.long, F.isRadius.isSmoothEmbedding.isEmbedding.continuous⟩)
      hk.isSmoothEmbedding.isEmbedding.injective F.isRadius.isSmoothEmbedding.isEmbedding.injective
      (hlong.trans (image_injective.2 hι (by
        rw [← range_comp, ← range_comp]
        exact R.level_long.trans hkr.symm)))
    rw [hs, show u.comp ⟨k, hkc⟩ = f.comp ⟨Φ ∘ k, Φ.continuous.comp hkc⟩ from rfl,
      hflong _ A hA (fun s => by rw [hA2]; ring) hkA, mul_zero]
  have hgraph : ∀ j, graphCircle (F.band j) 0 = graphCircle (B j) 0 := fun j =>
    graphCircle_zero_congr fun s => by simp [hband]
  refine ⟨{ F with
    map := u
    map_lower := fun i v => by rw [hlow]; exact hf1 i v
    degree_core := fun j H hH s => ?_
    degree_long := fun H hH s => ?_ }, ⟨hF.index_eq, hF.pos, hF.le_one, hF.band_notMem_feet,
      hF.parallel_notMem_feet, hF.contDiff_angle, hF.angle_add_two_pi, hF.angle_zero,
      hF.level_band, hF.level_long, hF.level_core, hF.lower_disc⟩, hlow, hs₀, hband, hlong,
      fun _ => rfl⟩
  · have hc := (F.isBand j).isSmoothEmbedding_graph (h := 0) contDiff_const (fun _ => rfl)
      fun _ => by simp
    rw [IsCircleLift.add_two_pi (f := u) (c := ⟨_, hc.isEmbedding.continuous⟩) hH s]
    rw [hF.index_eq]
    induction j using Fin.lastCases with
    | last =>
      rw [if_pos rfl, show u.comp ⟨graphCircle (F.band (Fin.last d)) 0, hc.isEmbedding.continuous⟩ =
        f.comp ⟨Φ ∘ graphCircle (F.band (Fin.last d)) 0,
          Φ.continuous.comp hc.isEmbedding.continuous⟩ from rfl,
        hfμ _ (congrArg (Φ ∘ ·) (hgraph _)), Int.cast_one, one_mul]
    | cast i =>
      rw [if_neg (Fin.castSucc_ne_last i),
        show u.comp ⟨graphCircle (F.band i.castSucc) 0, hc.isEmbedding.continuous⟩ =
        f.comp ⟨Φ ∘ graphCircle (F.band i.castSucc) 0,
          Φ.continuous.comp hc.isEmbedding.continuous⟩ from rfl,
        hfside i _ (congrArg (Φ ∘ ·) (hgraph _)), Int.cast_zero, zero_mul]
  · rw [IsCircleLift.add_two_pi (f := u)
      (c := ⟨F.long, F.isRadius.isSmoothEmbedding.isEmbedding.continuous⟩) hH s, hdeg]
    simp

end FurtherProofs.ContactClass

end
