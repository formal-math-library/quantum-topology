/-
The class of a filling by parallel cores.
-/
import Canon.Lemmas.Lasagna.CoreFilling.FramingMove
import Canon.Lemmas.Lasagna.CoreFilling.Position
import Canon.Lemmas.Lasagna.CoreFilling.Radius

/-!
# The class of a filling by parallel cores

Any two fillings by parallel cores of the same cable give, with the same label, the same class:
their balls are shrunk to a common one, their surfaces moved along the fibres of the handles to
flat discs, and their framings turned to those of the discs.

## Main results

* `Lasagna.IsHandleMaps.mk_coreFilling_eq`
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W}

/-- **One class for each cable.**  All fillings by parallel cores of a cable have, with the same
label, the same class. -/
theorem IsHandleMaps.mk_coreFilling_eq (h : IsHandleMaps o T g η)
    {F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hF : IsCoreFilling g η T F) (hF' : IsCoreFilling g η T F') {R : Type w} [CommRing R] {N : ℕ}
    {A : Theory.{v} R N} (d : Fin 1 → ℤ × ℤ) (v : ∀ i, A.space (cable T k) (d i)) :
    (SkeinModule.mk ⟨1, fun _ => cable T k, F, d, v⟩ : SkeinModule A o _) =
      SkeinModule.mk ⟨1, fun _ => cable T k, F', d, v⟩ := by
  obtain ⟨-, r₁, hr₁, hb₁, z₁, hz₁, hc₁⟩ := isCoreFilling_iff_of_empty.1 hF
  obtain ⟨-, r₂, hr₂, hb₂, z₂, hz₂, hc₂⟩ := isCoreFilling_iff_of_empty.1 hF'
  obtain ⟨r, hr, hle₁, hle₂⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, r ≤ r₁ ∧ r ≤ r₂ :=
    ⟨min r₁ r₂, ⟨lt_min hr₁.1 hr₂.1, (min_le_left _ _).trans_lt hr₁.2⟩, min_le_left _ _,
      min_le_right _ _⟩
  -- the flat cores
  obtain ⟨δ, hδ⟩ := Strand.exists_separation k
  obtain ⟨H, z, hz, he⟩ := h.exists_handleChart_isCoreProfile hδ
  obtain ⟨C, hC⟩ := H.exists_isCores h k hr
  have hCc : C.surface.carrier = profileCarrier g η T r z := by
    rw [hC.2.2.1, H.coreCarrier_eq hr, profileCarrier]
    congr 1
    ext x
    refine exists_congr fun a => ?_
    rw [he a]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩, fun ⟨w, hw, e⟩ => ⟨w, hw, e.symm⟩⟩
  -- a filling by cores has the class of the flat one
  have key : ∀ (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k)
      (s : ℝ) (y : Strand k → ℂ → ℂ), r ≤ s → s < 1 → IsCoreProfile k y →
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (G.ball 0).toFun p = g (s • p)) →
      G.surface.carrier = profileCarrier g η T s y →
      (SkeinModule.mk ⟨1, fun _ => cable T k, G, d, v⟩ : SkeinModule A o _) =
        SkeinModule.mk ⟨1, fun _ => cable T k, C, d, v⟩ := by
    intro G s y hrs hs hy hGb hGc
    obtain ⟨ψ, G₁, hψ, hb, hc⟩ := h.exists_isIsotopyTo_radius hr.1 hrs hs hGb hy hGc
    obtain ⟨φ, G₂, hφ, hb', hc'⟩ := h.exists_isIsotopyTo_carrier hr hb hC.2.1 hy hz hc hCc
    exact ((hψ.mk_eq d v).trans (hφ.mk_eq d v)).trans
      (hC.mk_eq_of_carrier h hb' (hc'.trans hC.2.2.1) d v)
  exact (key F r₁ z₁ hle₁ hr₁.2 hz₁ hb₁ hc₁).trans (key F' r₂ z₂ hle₂ hr₂.2 hz₂ hb₂ hc₂).symm

end Lasagna

end
