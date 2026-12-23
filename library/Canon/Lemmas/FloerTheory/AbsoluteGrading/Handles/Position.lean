/-
Systems of attaching circles carried by diffeomorphisms.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Carrier

/-!
# Systems carried by diffeomorphisms

A diffeomorphism that fixes the basepoint carries a system of attaching circles to one.

## Main results

* `FloerTheory.AbsoluteGrading.isAttachingFamily_of_diffeomorph`: the carried system.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {b c : Fin d → Circle → S}

/-- **Systems carried by a diffeomorphism** that fixes the basepoint. -/
theorem isAttachingFamily_of_diffeomorph [RiemannSurface S] {z : S} (hb : IsAttachingFamily b z)
    (hc : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c i))
    (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (he : ∀ i u, e (c i u) = b i u) (hez : e z = z) :
    IsAttachingFamily c z := by
  have hr : ∀ i, range (c i) = e.symm '' range (b i) := fun i => by
    rw [← range_comp]
    exact congrArg range (funext fun u => by simp [← he])
  have hset : Manifold3.circleSet c = e.symm '' Manifold3.circleSet b := by
    simp only [Manifold3.circleSet, image_iUnion, hr]
  refine ⟨hc, fun i j hij => ?_, ?_, ?_⟩
  · show Disjoint (range (c i)) (range (c j))
    rw [hr, hr]
    exact disjoint_image_of_injective e.symm.injective (hb.2.1 hij)
  · rw [hset, ← image_compl_eq (f := ⇑e.symm) e.symm.bijective]
    exact hb.2.2.1.image _ e.symm.continuous.continuousOn
  · rw [hset]
    rintro ⟨x, hx, rfl⟩
    exact hb.2.2.2 (by rw [← hez, e.apply_symm_apply]; exact hx)

end FloerTheory.AbsoluteGrading

end
