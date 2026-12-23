/-
The discs of a cobordism stay in a ball.
-/
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Exists
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Confined

/-!
# The discs of a cobordism are confined

The targets of a cobordism are standard far away in space, so its discs stay in a ball.

## Main result

* `KnotContact.Cobordism.exists_isConfined`
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Cobordism

open Compactness

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- **The discs of a cobordism are confined** to a ball. -/
theorem exists_isConfined (hJ₀ : IsAdmissible J₀) (hJ₁ : IsAdmissible J₁) :
    ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ f κ, IsSetting (cobordismTargets C f κ)
      (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) →
        IsConfined (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
          (cobordismCylinders C κ) := by
  obtain ⟨R₀, h₀⟩ := hJ₀.2
  obtain ⟨R₁, h₁⟩ := hJ₁.2
  obtain ⟨R₂, h₂⟩ := C.far
  obtain ⟨R₃, h₃⟩ := exists_norm_fst_le K₀ p₀
  refine ⟨max 0 (max (max R₀ R₁) (max R₂ R₃)), fun R hR f κ h => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  obtain ⟨hR, ⟨hR₀, hR₁⟩, hR₂, hR₃⟩ := hR
  refine h.isConfined hR (fun x hx => (h₃ x hx).trans hR₃) ?_
  rintro T (hT | hT | ⟨c, hc, hT⟩) x hx hxR v
  · rw [hT.1 hx]
    exact h₀ x hx (hR₀.trans hxR.le) v
  · have h4 : C.map =ᶠ[𝓝 x.1] id := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hxR)] with q hq
      exact (h₂ (q, x.2) hx (hR₂.trans hq.le)).1
    rw [hT.1 hx]
    exact (congrArg (· v) (pullBack_cotangentLift_of_eventuallyEq h4)).trans
      (h₁ x hx (hR₁.trans hxR.le) v)
  · rw [hT.1 hx]
    have h4 := (h₂ (scaleFibre c x) (smul_ne_zero hc.ne' hx) (hR₂.trans hxR.le)).2
      (fibreScaling c v)
    change fibreScaling c⁻¹ (C.acs (scaleFibre c x) (fibreScaling c v)) = _
    rw [h4]
    simp [fibreScaling, scaleFibre, norm_smul, abs_of_pos hc, smul_smul, hc.ne']

end KnotContact.Cobordism

end
