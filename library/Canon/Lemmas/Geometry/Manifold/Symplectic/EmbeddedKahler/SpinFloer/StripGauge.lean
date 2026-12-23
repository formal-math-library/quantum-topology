/-
Spin frames as gauges of strips.
-/
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Frames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Representative

/-!
# Spin frames as gauges

A frame along a strip that the spin structures carry is complex linear, real on the edges, and turns
with constant speeds at the ends.

## Main results

* `SpinFloer.Caps.isEndBasis`: the frames at the common points.
* `SpinFloer.IsSpinFrame.isStripGauge`: the frames along a strip.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open SeidelSmith.StripIndex (IsEndBasis IsStripGauge)
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} (c : Caps A₀ A₁)

namespace Caps

/-- The frame of the second submanifold at a common point. -/
abbrev base (z : ↥(T₀ ∩ T₁)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (A₁.complexFrame (c.snd z)).restrictScalars ℝ

/-- **The frames at the common points** are complex bases that turn from one tangent space to the
other, also with full turns more. -/
theorem isEndBasis (z : ↥(T₀ ∩ T₁)) (h : ∃ B θ, IsEndBasis (d := d) T₀ T₁ z B θ) (k : ℤ) :
    IsEndBasis (d := d) T₀ T₁ z (c.base z) (shiftEnd k (c.angle z)) := by
  obtain ⟨B, θ, hB⟩ := h
  have h0 := c.incl_fst z
  have h1 := c.incl_snd z
  refine ⟨ContinuousLinearMap.isUnit_iff_bijective.2
      (A₁.bijective_complexFrame_of_isUnit (c.snd z) hB.isUnit hB.commute (h1.symm ▸ hB.snd)),
    ContinuousLinearMap.ext fun v => map_smul (A₁.complexFrame (c.snd z)) Complex.I v,
    isGeneric_shiftEnd k (c.isGeneric z), fun v hv => ?_, fun v hv => ?_⟩
  · exact h1 ▸ A₁.image_complexFrame (c.snd z) ▸ mem_image_of_mem _ hv
  · rw [endRotation_shiftEnd_one]
    exact c.rotation z v ▸ h0 ▸ A₀.image_complexFrame (c.fst z) ▸ mem_image_of_mem _ hv

end Caps

variable {c} [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {x y : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {r : StripRep d M} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **A spin frame is a gauge of the strip.** -/
theorem IsSpinFrame.isStripGauge (h : IsSpinFrame c r x y k G) (hr : r.IsOver φ) :
    IsStripGauge r (x : M) y (c.base x) (c.base y) (c.angle x) (shiftEnd k (c.angle y)) G := by
  have hend {z : M} {ς : ℤˣ} (he : r.HasEnd z ς) {C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
      {θ : Fin d → ℝ} (hl : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
        (fun s => C.comp (TR.endRotation θ s)) ς) :
      EndLimit (fun p => r.frameInChart z p * G p) (fun s => C * TR.endRotation θ s) ς := by
    obtain ⟨R, l, hR, -⟩ := exists_rep_end hr he
    exact endLimit_of_convergesAtEnd (R := R) (fun p hp => ((contDiffWithinAt_frameInChart hr hp.1
      (hR p hp.1 hp.2.le)).1.clm_comp (h.contDiffOn p hp.1)).mono inter_subset_left)
      (contDiffOn_const.clm_comp (contDiffOn_rotation θ)) hl
  refine ⟨h.contDiffOn, fun p hp => ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective p hp),
    fun p hp => ContinuousLinearMap.ext fun v => h.map_smul_I p hp v, fun p hp he v => ?_,
    hend hr.2.2.2.2.2.1 h.left, hend hr.2.2.2.2.2.2 h.right⟩
  have hinj : Injective (r.frame p) := (ContinuousLinearMap.isUnit_iff_bijective.1
    ⟨⟨_, r.coframe p, (hr.2.1 p hp).1, (hr.2.1 p hp).2⟩, rfl⟩).1
  have key : (fun v => r.frame p (G p v)) '' realVectors d = r.frame p '' realVectors d := by
    obtain ⟨s, t⟩ := p
    rcases he with rfl | rfl
    · obtain ⟨γ, -, hγ⟩ := h.edge_snd
      rw [(hr.2.2.2.2.1 t).2, ← show _ = r.map (0, t) from (hγ t).1, ← A₁.image_complexFrame]
      exact image_congr fun v _ => (hγ t).2 v
    · obtain ⟨γ, -, hγ⟩ := h.edge_fst
      rw [(hr.2.2.2.2.1 t).1, ← show _ = r.map (1, t) from (hγ t).1, ← A₀.image_complexFrame]
      exact image_congr fun v _ => (hγ t).2 v
  constructor
  · intro hv
    obtain ⟨u, hu, e⟩ := key.symm.subset (mem_image_of_mem _ hv)
    rwa [← (h.bijective p hp).1 (hinj e)]
  · intro hv
    obtain ⟨u, hu, e⟩ := key.subset (mem_image_of_mem _ hv)
    rwa [← hinj e]

end SpinFloer
