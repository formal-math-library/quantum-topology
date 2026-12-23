/-
The variations of a cylindrical almost complex structure fill the cokernel of the linearised
equation.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Cokernel
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.FillCokernel
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariationAlong
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedFamily

/-!
# Variations of cylindrical structures fill the cokernel

A cylindrical structure can be varied only in the contact planes, and in the same way at all heights
of the symplectisation.  Still the linearised equation of a holomorphic map is onto together with
the variations, if an open set of its points is apart from the others.

## Main results

* `KnotContact.IsCylindrical.congr`: the values off the zero section decide.
* `KnotContact.IsVariationFamily.exists_eq_operator_add`: the variations fill the cokernel.
-/

open MeasureTheory Set Topology

noncomputable section

namespace KnotContact

open Compactness (Target cylindricalTargets isFamily_cylindricalTargets)
open HolomorphicCurve (IsHolomorphicOn)
open ScaledHalfPlane (IsMarking IsWeight area operator scale sections)

variable {O L : Set Phase} {N : Phase → Phase} {J J' : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {T : Target} {X : Finset ℂ} {w : ℂ → ℝ} {C : ℝ}
  {F : ℝ → Submodule ℝ Vec} {u : ℂ → Phase} {t₀ : Parameters}

/-- A structure with the values of a cylindrical one is cylindrical. -/
theorem IsCylindrical.congr (hJ : IsCylindrical J) (h : EqOn J' J {x | x.2 ≠ 0}) :
    IsCylindrical J' where
  contDiffOn := hJ.contDiffOn.congr h
  apply_apply x hx := by
    rw [h hx]
    exact hJ.apply_apply x hx
  apply_radial x hx := by
    rw [h hx]
    exact hJ.apply_radial x hx
  mapsTo_contact x hx := by
    rw [h hx]
    exact hJ.mapsTo_contact x hx
  pairing_pos x hx := by
    rw [h hx]
    exact hJ.pairing_pos x hx
  pairing_map x hx := by
    rw [h hx]
    exact hJ.pairing_map x hx
  apply_scale x c hx hc := by
    rw [h hx, h (show ((x.1, c • x.2) : Phase).2 ≠ 0 from smul_ne_zero hc.ne' hx)]
    exact hJ.apply_scale x c hx hc

/-- **The variations fill the cokernel.**  A map that is holomorphic for one of the structures, with
an open set of points sent into `O` that no other point comes near, translations in the
symplectisation admitted, has a linearised equation that is onto together with the variations. -/
theorem IsVariationFamily.exists_eq_operator_add (hJ : IsCylindrical J)
    (h : IsVariationFamily J O μ) (ht₀ : ‖t₀‖ < 1)
    (hT : T ∈ cylindricalTargets (vary J (0 + combine μ t₀))) (hN : IsRetraction L N)
    (hX : IsMarking X) (hw : IsWeight X C w) (hu : IsBoundedMap L X C u)
    (hol : ∀ z ∈ upperHalf \ X, fderivWithin ℝ u upperHalf z 1 +
      T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0)
    (hfred : (operator X w F (linearTerm N T.acs u)).IsFredholm) {S : Set ℂ} (hS : IsOpen S)
    (hne : S.Nonempty)
    (hSu : ∀ z ∈ S, 0 < z.im ∧ u z ∈ O ∧ fderiv ℝ u z Complex.I ∉ reebPlane (u z) ∧
      ∀ A ∈ 𝓝 z, ∃ V ∈ 𝓝 (u z), ∀ z' ∈ upperHalf \ X, ∀ c > 0, scaleFibre c (u z') ∈ V → z' ∈ A)
    (g : Lp Vec 4 (area X w)) : ∃ (ξ : sections X w F) (s : Parameters),
      g =ᵐ[area X w] fun z => operator X w F (linearTerm N T.acs u) ξ z +
        scale X z • variationVector T.acs J (0 + combine μ t₀) (combine μ s) u z := by
  have hW : IsContactVariation J (0 + combine μ t₀) := by
    rw [zero_add]
    exact h.isContactVariation_combine hJ ht₀.le
  have hJT : IsCylindrical T.acs := (hW.isCylindrical_vary hJ).congr hT.1
  obtain ⟨z₀, hz₀⟩ := hne
  refine (h.isVariedFamily hJ).exists_eq_operator_add
    (isFamily_cylindricalTargets (hW.isCylindrical_vary hJ)) hT hN hX hw hu hol hfred
      (hSu z₀ hz₀).1 (fun Ω hΩ hΩc hz₀Ω hΩH l hl => ?_) g
  obtain ⟨c, hc0, hlc⟩ := hl.bound
  set H : Set ℂ := {z | 0 < z.im}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHX : H ⊆ upperHalf \ X := ScaledHalfPlane.subset_diff_of_pos hX subset_rfl
  have h0 : ∀ z ∈ H, (u z).2 ≠ 0 := fun z hz => hu.fibre_ne_zero z (hHX hz)
  have hhol : IsHolomorphicOn T.acs u H := ⟨hu.contDiffOn.mono hHX, fun z hz => by
    rw [← fderivWithin_of_mem_nhds (Filter.mem_of_superset (hHo.mem_nhds hz) fun y hy =>
      (hHX hy).1)]
    exact hol z (hHX hz)⟩
  refine eq_zero_of_annihilates_contact hJT hΩ hΩc (hhol.mono hΩH) (fun z hz => h0 z (hΩH hz))
    (q := 4) (by norm_num) hc0 hlc hl.linearised (hS.inter hΩ) ⟨z₀, hz₀, hz₀Ω⟩ inter_subset_right
    (fun z hz => (hSu z hz.1).2.2.1) fun z hz v hv => ?_
  obtain ⟨hzH, hzO, hzr, hzA⟩ := hSu z hz.1
  obtain ⟨f, hfc, hfz, hfA⟩ := h.exists_change hJ hW hHo hhol.1 h0 hzH hzO
    (hT.1 (h0 z hzH) ▸ hhol.2 z hzH) hzr (fun A hA => (hzA A hA).imp fun V hV =>
      ⟨hV.1, fun y hy => hV.2 y (hHX hy)⟩) hv
  refine ⟨f, hfc, hfz, fun A hA => ?_⟩
  obtain ⟨β, hβ, hβz, hc1, hc2, hs, t, ht⟩ := hfA A hA
  exact ⟨β, hβ, hβz, hc1, hc2, hs, fun φ hφ => hl.change t φ fun y hy =>
    (congrFun hφ y).trans (ht y hy)⟩

end KnotContact

end
