/-
Differentials with values in a line bundle, glued from differentials with simple poles.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.MarkPairing

/-!
# Gluing differentials with poles at marked points

Let `φ` be a map of a nodal curve to the sphere.  A frame of `φ^* O(l)` off a finite set turns
differentials with simple poles on the normalisation into differentials with values in `φ^* O(-l)`.

## Main result

* `GromovWitten.FixedMaps.IsLineFrame.exists_mem_markForms`: those that may have poles at marked
  points.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {s : Bool → Y → ℂ} {A Q : Finset Y} {D : Set Y}

/-- **The differentials with values in the line bundle and poles in `D`** among those with poles. -/
theorem IsLineFrame.exists_mem_markForms (hs : IsLineFrame φ l s Q)
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hQ : Disjoint (Q : Set Y) D) (hA : branches node ∪ D ∪ Q ⊆ A) {ω : simplePoleForms A}
    (h0 : ∀ x ∈ A, x ∉ branches node ∪ D → HasSimpleResidue
      (fun e z => (s (frameAt φ x) (e.1.symm z))⁻¹ * ω.1 e z) x 0)
    (hk : ∀ k, ∃ r, HasSimpleResidue
        (fun e z => (s (frameAt φ (node k).1) (e.1.symm z))⁻¹ * ω.1 e z) (node k).1 r ∧
      HasSimpleResidue
        (fun e z => (s (frameAt φ (node k).1) (e.1.symm z))⁻¹ * ω.1 e z) (node k).2 (-r)) :
    ∃ θ ∈ markForms node φ (-l) D, ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ A →
      φ (e.1.symm z) ≠ framePole b → θ b e z = (s b (e.1.symm z))⁻¹ * ω.1 e z := by
  obtain ⟨θ, hθ, hθc, hθr, hθv⟩ := hs.exists_forms hφ (subset_union_left.trans hA)
    (subset_union_right.trans hA) h0
  refine ⟨θ, ⟨hθ, hθc, fun b k hb => ?_, fun b x hx hb => ?_⟩, hθv⟩
  · obtain ⟨r, h1, h2⟩ := hk k
    have h3 := ne_framePole_frameAt φ (node k).1
    refine ⟨_, hθr hb h3 h1, ?_⟩
    have h4 := hθr (hn k ▸ hb) (hn k ▸ h3) h2
    rwa [mul_neg, ← hn k] at h4
  · obtain ⟨r, hr⟩ := ω.2.2.2 x (hA (.inl (.inr hx)))
    have h1 := hs.mdifferentiableAt b x (disjoint_right.1 hQ hx) hb
    have h2 := (h1.1.continuousAt.inv₀ h1.2).tendsto.comp
      ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds)
    exact ⟨_, hθr hb hb ((h2.mul hr).congr fun z => mul_left_comm _ _ _)⟩

end GromovWitten.FixedMaps
