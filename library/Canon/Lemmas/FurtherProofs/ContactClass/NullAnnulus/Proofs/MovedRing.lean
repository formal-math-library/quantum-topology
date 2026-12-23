/-
The images of rings and inner pages under a diffeomorphism.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PageRing
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedBook
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.InnerPage

/-!
# Moved rings

A diffeomorphism carries an open book to another one, and the rings and inner pages of the one to
those of the other.

## Main results

* `FurtherProofs.ContactClass.IsPageRing.of_diffeomorph`: rings go to rings.
* `FurtherProofs.ContactClass.IsInnerPage.preimage`: inner pages come from inner pages.
-/

open Set Function Filter Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (arc)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {n d : ℕ} {L : Knot.Link (𝓡 3) M n}
  {ρ : M → ℂ} {F : Fin d → ℝ × ℝ → M}

/-- A diffeomorphism that carries a ring in a page to a null tube makes it a ring in the image of
the page. -/
theorem IsPageRing.of_diffeomorph {i : Fin d} {s₀ : ℝ} {Λ Λ' : ℝ × ℂ → M}
    (h : IsPageRing o L ρ F i s₀ Λ') (hΛ : IsNullTube o Λ) {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΦ : ∀ᶠ z : ℂ in 𝓝 0, ∀ β, Φ (Λ' (β, z)) = Λ (β, z)) :
    IsPageRing o (L.mapDiffeo Φ) (ρ ∘ Φ.symm) (fun j => Φ ∘ F j) i s₀ Λ := by
  have h0 := hΦ.self_of_nhds
  have hI : Tendsto (fun y : ℝ => (y : ℂ) * Complex.I) (𝓝 0) (𝓝 0) := by
    have : Continuous fun y : ℝ => (y : ℂ) * Complex.I := by fun_prop
    simpa using this.tendsto 0
  exact
    { hΛ with
      notMem := fun β => by
        rw [mem_iUnion_range_mapDiffeo, ← h0 β, Φ.symm_apply_apply]
        exact h.notMem β
      angle := by
        filter_upwards [hΦ, h.angle] with z hz hz' β
        rw [← hz β, comp_apply, Φ.symm_apply_apply]
        exact hz' β
      strip := by
        filter_upwards [hI.eventually hΦ, h.strip] with y hy hy' β hβ
        rw [← hy β, hy' β hβ, comp_apply]
      eq_of_mem := fun j p hp β e => h.eq_of_mem j p hp β (Φ.injective (e.trans (h0 β).symm)) }

variable {κ : Type*} {j : κ → Fin d} {σ : κ → ℝ → ℝ} {Q : Set M}

/-- An inner page of the image of an open book is the image of an inner page. -/
theorem IsInnerPage.preimage {Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (h : IsInnerPage (L.mapDiffeo Φ) (ρ ∘ Φ.symm) (fun i => Φ ∘ F i) j σ Q) :
    IsInnerPage L ρ F j σ (Φ ⁻¹' Q) := by
  have hL : ⋃ i, range (L i) = Φ ⁻¹' ⋃ i, range (L.mapDiffeo Φ i) := by
    ext x
    rw [mem_preimage, mem_iUnion_range_mapDiffeo, Φ.symm_apply_apply]
  have hρ : {q | ρ q = -1} = Φ ⁻¹' {q | (ρ ∘ Φ.symm) q = -1} := by
    ext x
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, comp_apply, Φ.symm_apply_apply]
  have hcl : closure (Φ ⁻¹' Q) = Φ ⁻¹' closure Q := (Φ.toHomeomorph.preimage_closure Q).symm
  have hpre : ∀ S : Set M, IsPreconnected S → IsPreconnected (Φ ⁻¹' S) := fun S hS =>
    Φ.toHomeomorph.isPreconnected_preimage.2 hS
  obtain ⟨O, hO, hQ⟩ := h.exists_isOpen
  constructor
  · exact ⟨Φ ⁻¹' O, hO.preimage Φ.continuous, by rw [hL, hρ, hQ]; rfl⟩
  · rw [hcl, hL, hρ]
    exact preimage_mono h.closure_subset
  · exact h.injective
  · exact h.isStripChange
  · exact h.mem_iff
  · rw [hcl]
    exact h.mem_of_mem_closure
  · rw [hcl]
    exact h.notMem_closure
  · have harc : ⋃ k, arc (F (j k)) = Φ ⁻¹' ⋃ k, arc (Φ ∘ F (j k)) := by
      rw [preimage_iUnion]
      refine iUnion_congr fun k => ?_
      rw [arc, arc, ← preimage_image_eq ((fun s => F (j k) (s, 0)) '' Icc 0 1) Φ.injective,
        image_image]
      rfl
    rw [harc]
    exact hpre _ h.isPreconnected
  · rw [hcl, hL, hρ]
    intro x hx
    obtain ⟨T, hT, hT', hxT, y, hy, hyL⟩ := h.exists_isPreconnected (Φ x) hx
    exact ⟨Φ ⁻¹' T, preimage_mono hT, hpre T hT', hxT, Φ.symm y, by
      simpa only [mem_preimage, Φ.apply_symm_apply] using hy, by
      simpa only [mem_preimage, Φ.apply_symm_apply] using hyL⟩

end FurtherProofs.ContactClass
