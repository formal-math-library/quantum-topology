/-
Families of circles carried to a surface with a tube.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StabilisedFamilies
import Canon.Lemmas.FurtherNotions.KnotFloer.Knotification.TubeComponents

/-!
# Families on a surface with a tube

The circles of a diagram stay when a tube is put on its surface.  If the tube starts at a basepoint
and ends next to another one, they are the circles of a diagram with the other basepoints.

## Main results

* `FurtherNotions.KnotFloer.IsTube.isPointedFamily`: the carried family.
* `FurtherNotions.KnotFloer.IsTube.crosses`: crossing families stay crossing.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherNotions.KnotFloer

open FloerAnalysis FloerAnalysis.MOV

/-- A family is pointed for each numbering of its basepoints. -/
theorem isPointedFamily_of_range_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {k k' n : ℕ}
    {w : Fin k → S} {w' : Fin k' → S} {γ : Fin n → Circle → S} (h : INV.IsPointedFamily w γ)
    (hw' : Injective w') (hr : range w' = range w) : INV.IsPointedFamily w' γ where
  isSmoothEmbedding := h.isSmoothEmbedding
  disjoint := h.disjoint
  notMem m := by
    obtain ⟨m', hm'⟩ := hr.le (mem_range_self m)
    exact hm' ▸ h.notMem m'
  component p hp := by
    obtain ⟨m, hm, hu⟩ := h.component p hp
    obtain ⟨m', hm'⟩ := hr.ge (mem_range_self m)
    refine ⟨m', (congrArg (· ∈ _) hm').mpr hm, fun n hn => hw' ?_⟩
    obtain ⟨n', hn'⟩ := hr.le (mem_range_self n)
    rw [hm', ← hn', hu n' ((congrArg (· ∈ _) hn').mpr hn)]

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [CompactSpace S] [T2Space S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [IsManifold 𝓘(ℝ, ℂ) ∞ S']
  [T2Space S'] {f : OpenPartialHomeomorph S S'} {d : Bool → ℂ → S} {ν : ℝ × Circle → S'}

/-- A tube from one basepoint to the component of another one carries a pointed family to a pointed
family of the other basepoints. -/
theorem IsTube.isPointedFamily (h : IsTube f d ν) {k n : ℕ} {w : Fin (k + 1) → S}
    {γ : Fin n → Circle → S} (hγ : INV.IsPointedFamily w γ) (hd : ∀ c, d c 0 ∉ ⋃ i, range (γ i))
    {a b : Fin (k + 1)} (hw : Injective w) (ha : w a = d true 0) (hwd : ∀ m, w m ≠ d false 0)
    (hb : b ≠ a) (hbd : w b ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ (d false 0)) :
    INV.IsPointedFamily (fun m => f (w (a.succAbove m))) fun i => f ∘ γ i := by
  have hgs : ∀ i u, γ i u ∈ f.source := fun i u => by
    rw [h.source_eq]
    rintro ⟨c, hc⟩
    exact hd c (mem_iUnion.2 ⟨i, u, hc.symm⟩)
  have hws : ∀ m, w (a.succAbove m) ∈ f.source := fun m => by
    rw [h.source_eq]
    rintro ⟨c, hc⟩
    cases c
    · exact hwd _ hc.symm
    · exact a.succAbove_ne m (hw (hc.symm.trans ha.symm))
  have hU : ⋃ i, range (f ∘ γ i) = f '' ⋃ i, range (γ i) := by
    simp only [image_iUnion, range_comp]
  refine ⟨fun i => isSmoothEmbedding_comp_of_source h.contMDiffOn h.isOrientationPreservingOn
    (hγ.isSmoothEmbedding i) (hgs i), fun i j hij => ?_, fun m => ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro y ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (hγ.disjoint hij) (mem_range_self u) ⟨v, f.injOn (hgs j v) (hgs i u) hv⟩
  · rw [hU]
    rintro ⟨x, hx, e⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx
    exact hγ.notMem _ (f.injOn (hgs i u) (hws m) e ▸ hx)
  · rw [hU]
    exact h.existsUnique_component (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hγ.isSmoothEmbedding i).contMDiff.continuous).isClosed) hd hw ha hwd hb hbd
      hγ.component

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S'] [CompactSpace S] [T2Space S] [T2Space S'] in
/-- Crossing families off the ends of a tube stay crossing. -/
theorem IsTube.crosses (h : IsTube f d ν) {n : ℕ} {γ δ : Fin n → Circle → S}
    (hγ : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) (hδ : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ i))
    (hγs : ∀ i u, γ i u ∈ f.source) (hδs : ∀ i u, δ i u ∈ f.source)
    (hx : HeegaardFloer.CurveFamily.Crosses γ δ) :
    HeegaardFloer.CurveFamily.Crosses (fun i => f ∘ γ i) fun i => f ∘ δ i := by
  intro i j s t hst
  have hst' : γ i s = δ j t := f.injOn (hγs i s) (hδs j t) hst
  have hd : ∀ x ∈ f.source, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x := fun x hx =>
    (h.contMDiffOn.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  show ((starRingEnd ℂ) (HeegaardFloer.velocity (f ∘ γ i) s) *
    HeegaardFloer.velocity (f ∘ δ j) t).im ≠ 0
  rw [velocity_comp_at (hγ i) (hd _ (hγs i s)), velocity_comp_at (hδ j) (hd _ (hδs j t)), hst']
  exact (im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (δ j t) : ℂ →L[ℝ] ℂ)
    (HeegaardFloer.velocity (γ i) s) (HeegaardFloer.velocity (δ j) t)).trans_ne
    (mul_ne_zero (h.isOrientationPreservingOn _ (hδs j t)).ne' (hx i j s t hst'))

end FurtherNotions.KnotFloer
