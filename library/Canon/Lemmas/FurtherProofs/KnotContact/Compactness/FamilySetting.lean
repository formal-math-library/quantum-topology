/-
The setting of a family of cylindrical structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilyBounds

/-!
# The setting of a family of cylindrical structures

The laws of a setting for compactness are laws for each structure, except for the absence of drift:
there the constant depends on a bound of the contact part by the energy, which is uniform in a
family.

## Main results

* `KnotContact.Compactness.IsFamily.exists_isContactBound`: the bound.
* `KnotContact.Compactness.IsFamily.isSetting`: the setting.
-/

open Set Metric

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ}

/-- The energy bounds the contact part of vectors, uniformly for a family. -/
theorem IsFamily.exists_isContactBound (h𝒯 : IsFamily 𝒯) (R : ℝ) :
    ∃ c > 0, ∀ T ∈ 𝒯, ∀ J, IsCylindrical J → EqOn T.acs J punctured → IsContactBound J R c := by
  obtain ⟨a, ha, h⟩ := h𝒯.exists_le_liouvillePairing (K := closedBall 0 R ×ˢ sphere 0 1)
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))
    fun x hx => ne_of_mem_sphere hx.2 one_ne_zero
  refine ⟨a, ha, fun T hT J hJ hTJ x hx hxR v => ?_⟩
  have h1 : (x.1, ‖x.2‖⁻¹ • x.2) ∈ punctured :=
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hx)) hx
  rw [hJ.contactPart_map hx, ← hTJ h1]
  exact h T hT (x.1, ‖x.2‖⁻¹ • x.2) ⟨mem_closedBall_zero_iff.2 hxR, by simp [norm_smul, hx]⟩ _

/-- **The setting of a family of cylindrical structures.** -/
theorem IsFamily.isSetting (h𝒯 : IsFamily 𝒯)
    (hc : ∀ T ∈ 𝒯, IsCylindrical T.acs ∧ EqOn T.weight (fun x => ‖x.2‖⁻¹) punctured)
    (hne : 𝒯.Nonempty) (hL : IsLagrangianCone L) (hR : ∀ x ∈ L, ‖x.1‖ ≤ R)
    (hfin : Finite (Chord L)) (hnd : ∀ c : Chord L, c.IsNondegenerate) :
    IsSetting 𝒯 L R (chordCylinders L) := by
  have h1 (T : Target) (hT : T ∈ 𝒯) : T ∈ cylindricalTargets T.acs := ⟨fun _ _ => rfl, (hc T hT).2⟩
  have h2 (T : Target) (hT : T ∈ 𝒯) := isSetting_cylindricalTargets (hc T hT).1 hL hR hfin hnd
  obtain ⟨T₀, hT₀⟩ := hne
  exact {
    isFamily := h𝒯
    isLagrangianCone := hL
    finite := inferInstance
    action_ne_zero := (h2 T₀ hT₀).action_ne_zero
    isBoundedCurve := fun i => ⟨T₀, hT₀, isBoundedCurve_chordCylinders (hc T₀ hT₀).1 hL hR i
      (h1 T₀ hT₀), fun r hr => halfAction_flowStrip (h1 T₀ hT₀) (x := cylinderStart i)
        i.1.norm_start one_pos (fun z _ _ => chordCylinders_map i z) hr⟩
    map_mul := (h2 T₀ hT₀).map_mul
    eq_of_translate := (h2 T₀ hT₀).eq_of_translate
    exists_eq := fun T hT => (h2 T hT).exists_eq T (h1 T hT)
    exists_eq_or := fun T hT => (h2 T hT).exists_eq_or T (h1 T hT)
    stiff := fun i η hη => by
      obtain ⟨C, ε, hε, h⟩ := (hnd i.1).exists_isControlled hL
      obtain ⟨c, hc0, hcp⟩ := h𝒯.exists_isContactBound R
      obtain ⟨η', hη', h'⟩ := exists_isNearTranslate h.nonneg hε hc0 hη
      exact ⟨η', hη', fun T hT => h' T.acs L R (hc T hT).1
        (hcp T hT _ (hc T hT).1 fun _ _ => rfl) hL i h T (h1 T hT)⟩ }

end KnotContact.Compactness
