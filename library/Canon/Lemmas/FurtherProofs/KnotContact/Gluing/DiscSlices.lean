/-
Discs with one parameter have slices for the symmetries.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ScaledTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ArcOfCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CylinderSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.RegularDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SymmetryVelocity

/-!
# Slices of discs

The discs near a framed disc with as many equations as there are symmetries and one more form arcs,
up to the symmetries.

## Main result

* `KnotContact.Gluing.hasSlices_cylinderMaps`: discs with one parameter have slices.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsConfined IsEndDisc cylinderMaps)

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {ν : Type*} {V : Cylinders ν} {N : Phase → Phase}
  {k : ℕ} {c : ν} {e : Fin k → ν} {T : Target} {S : Subgroup ℝˣ}

/-- **Discs with one parameter have slices** for the symmetries. -/
theorem hasSlices_cylinderMaps (h : IsSetting 𝒯 L R V) (hR : IsConfined 𝒯 L R V)
    (hN : IsRetraction L N) {δ₀ : ℝ} (hr : HasRate 𝒯 L R V δ₀) (hT : T ∈ 𝒯)
    (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ ∧ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T)
    (hne : S ≠ ⊥ → k = 1 → ∑ i, V.action (e i) < V.action c)
    (hturn : ∀ i, ∀ s : ℝ, 0 < s → ∃ z ∈ upperHalf, z ≠ 0 ∧
      V.map c z ≠ scaleFibre s (V.map (e i) (-z⁻¹)))
    (hf : ∀ (b : Fin k → ℝ) (w : ℂ → Phase), StrictMono b → IsEndDisc T L R V b c e w →
      ∃ (n : ℕ) (ρ : ℝ) (f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)), (S = ⊥ ∧ n = 3 ∨ S ≠ ⊥ ∧ n = 4) ∧
        (⟨T, b, w, ρ, f⟩ : MarkedDisc k n).IsSpread ∧ ∃ δ ∈ Ioo 0 δ₀, ∃ m C M,
          (⟨T, b, w, ρ, f⟩ : MarkedDisc k n).closedPiece.IsFramed 𝒯 L N m C M
            (endWeight (⟨T, b, w, ρ, f⟩ : MarkedDisc k n).marks δ δ)) :
    HasSlices S (cylinderMaps T L R V c e) := by
  obtain ⟨h1, h2⟩ := eventually_near_cylinderMaps h hT hS hne hturn
  have hmove : ∀ (g : SL(2, ℝ)) (s : ℝˣ), s ∈ S → g 1 0 = 0 → ∀ u ∈ cylinderMaps T L R V c e,
      HalfMap.move g s u ∈ cylinderMaps T L R V c e := fun g s hs hg u hu => by
    obtain rfl | ⟨rfl, hT'⟩ := hS
    · rw [Subgroup.mem_bot.1 hs, Units.val_one]
      refine move_mem_cylinderMaps h hT hg one_pos ?_ hu
      rw [inv_one, Target.scale_one]
      exact .refl T
    · exact move_mem_cylinderMaps h hT hg hs (hT' _ (inv_pos.2 hs)) hu
  refine ⟨fun u hu => ?_, hmove, h1, h2⟩
  obtain ⟨b, w, hb, hw, huw⟩ := id hu
  obtain ⟨n, ρ, f, hn, hD, δ, hδ, m, C, M, hf⟩ := hf b w hb hw
  refine (MarkedDisc.hasCoordinates h hR hN hδ.1 hδ.2 hr (⟨T, b, w, ρ, f⟩ : MarkedDisc k n) hT hD hb
    hw hf huw).exists_arc (hn.imp_right fun h => ⟨(hS.resolve_left h.1).1, h.2⟩) hmove
      fun a₀ b₀ c₀ hc h0 => ?_
  refine eq_zero_of_symmetryVelocity h hT hw ?_ fun z hz => ?_
  · by_cases hS0 : S = ⊥
    · exact .inl (hc hS0)
    · exact .inr ⟨(hS.resolve_left hS0).2, hne hS0⟩
  · have h3 : u.toComplex =ᶠ[𝓝 z] w := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with y (hy : 0 < y.im)
      rw [HalfMap.toComplex, ofComplex_apply_of_im_pos hy, huw]
    have h4 := congrFun h0 ⟨z, hz⟩
    rw [HalfMap.symmetryField, huw, h3.fderiv_eq] at h4
    exact h4

end KnotContact.Gluing
