/-
Cores of bands with their velocities and framing vectors under maps of the front boundary.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Drawn
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Map

/-!
# Frames under maps of the front boundary

The points of the cores of a family of bands, with their velocities and framing vectors, are read
through maps of space.  They are carried along by maps of the front boundary.

## Main results

* `FurtherNotions.RelativeHandlebody.Region.IsEmbedding.isFrame_comp_iff`
* `FurtherNotions.RelativeHandlebody.Region.IsFrame.apply`
-/

open Set Function Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Region

variable {R R' : Region} {f a a' : Space → Space} {n : ℕ} {g : Fin n → ℝ × ℝ → R.Front}
  {v τ ν : Space}

/-- Through maps that agree near a point, the same frames are read there. -/
theorem IsFrame.congr (h : R.IsFrame a g v τ ν) (ha : a =ᶠ[𝓝 v] a') : R.IsFrame a' g v τ ν := by
  obtain ⟨i, s, k, hk, hev, hv, hτ, hν⟩ := h
  refine ⟨i, s, k, hk, ?_, hv, hτ, hν⟩
  have hk' := hk.continuousAt
  rw [ContinuousAt, hv] at hk'
  filter_upwards [hev, hk' ha] with q h1 h2
  rwa [← show a (k q) = a' (k q) from h2]

/-- A frame that is read through a composite map is carried along by its first map. -/
theorem IsFrame.apply (h : R.IsFrame (a ∘ f) g v τ ν) (hf : ContDiff ℝ ∞ f) :
    R.IsFrame a g (f v) (fderiv ℝ f v τ) (fderiv ℝ f v ν) := by
  obtain ⟨i, s, k, hk, hev, rfl, rfl, rfl⟩ := h
  have hd : fderiv ℝ (f ∘ k) (s, 0) = (fderiv ℝ f (k (s, 0))).comp (fderiv ℝ k (s, 0)) :=
    fderiv_comp _ (hf.differentiable (by simp) _) (hk.differentiableAt (by simp))
  exact ⟨i, s, f ∘ k, hf.contDiffAt.comp _ hk, hev, rfl, by rw [hd]; rfl, by rw [hd]; rfl⟩

/-- An embedding of the front boundary carries the frames of a family of bands along. -/
theorem IsEmbedding.isFrame_comp_iff (e : R.IsEmbedding R' f) (hf : Injective f) :
    R'.IsFrame (f ∘ a) (fun i q => e.map (g i q)) v τ ν ↔ R.IsFrame a g v τ ν := by
  have key : ∀ (k : ℝ × ℝ → Space) i q, (f ∘ a) (k q) ∈ R'.trace {e.map (g i q)} ↔
      a (k q) ∈ R.trace {g i q} := fun k i q => by
    rw [← image_singleton, e.trace_image]
    exact hf.mem_set_image
  simp only [IsFrame, key]

end FurtherNotions.RelativeHandlebody.Region

end
