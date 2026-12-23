/-
Numbers for the discs of a cobordism near buildings with discs on top at both positive punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.BranchDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ProductRule
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TurnedSigns

/-!
# Discs on top at both positive punctures

The discs of a cobordism with two positive punctures run to buildings with discs on top at both.
Near such a building they are numbered by the length of the necks.

## Main results

* `KnotContact.Cobordism.IsGenericProduct.hasJoinedNumbers`: these numbers.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.Cobordism.IsGenericProduct

open Compactness Gluing DiscKind.Count

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)}
  {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}
  {F : (C.countKind M₁ M₀ τ).Count} {P₀ : (M₀.productKind cocap₀ J₀).Count}
  {a : LinkChord K₁ p₁ × LinkChord K₁ p₁}

/-- **The discs near a building with discs on top at both positive punctures are numbered.** -/
theorem hasJoinedNumbers (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀) (h₂ : a.2.IsFromKnot)
    (ha₀ : a.1.degree = 0) (ha' : a.2.degree = 1) :
    HasJoinedNumbers (cocap₁ := cocap₁) F P₀ a 1 := by
  intro k β e m f κ R δ N ρ L A hs hG hsl hdir hρ t
  have hT := mem_cobordismTargets C f κ
  have hT₀ : (⟨J₀, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cobordismTargets C f κ := .inl (.refl _)
  have hJ₀ := h.lower.isAdmissible.1
  have hp := h.lower.hasMorseLinkChords.notMem
  have h₁ := (CountData.IsGenericProduct.sorts t.1.centre).2.1
  obtain ⟨D, hD, hDs⟩ := h.isSigned hs.isRealised hG.isRetraction hT (eqOn_refl _ _) _ _
    (F.isRigid t.1.left) (F.hasSign t.1.left)
  obtain ⟨D₀, hD₀, hD₀s⟩ := h.lower_product.isSignedDouble hs.isRealisedDouble_lower
    hG.isRetraction hT₀ (eqOn_refl _ _) _ _ (P₀.isRigid t.1.centre) (P₀.hasSign t.1.centre)
  obtain ⟨k', hk⟩ : ∃ k', k' + 1 = (C.countKind M₁ M₀ τ).arity (F.disc t.1.right) :=
    ⟨_, Nat.succ_pred_eq_of_pos t.1.rightEnd.pos⟩
  have hl : t.1.rightEnd = Fin.cast hk 0 := Fin.ext t.1.rightEnd_eq
  obtain ⟨E, hE, hEs⟩ := h.exists_isSigned_turned hs.isFramedSetting.toIsSetting hs.isRealised
    (h.isFlip hs.pos) hG.isRetraction hT (eqOn_refl _ _) (F.isRigid t.1.right)
      (F.hasSign t.1.right) hk (hl ▸ h₁) ((F.top_eq t.1.right).symm ▸ h₂)
  have h2 := hs.isRealised
  rw [h.lower_product.exponent_eq] at h2
  refine DiscKind.Count.exists_isNumberedEnd_joinedNhd hs.isFramedSetting hG hT (h.isFlip hs.pos)
    hs.isRealisedDouble h2 rfl rfl hT₀ hs.isRealisedDouble_lower rfl hs.exists_eq.1 t
    (fun i hi => ?_) (fun i hi => ?_) hD hD₀ hE ?_ ((congrArg _ ?_).mp (isBranchDirection_joined
      (r := fun c => (M₀.chord c).radial J₀) (r₁ := fun c => (M₁.chord c).radial J₁)
      (cap := M₀.cap) (cap₁ := M₁.cap) (cocap := cocap₀) (cocap₁ := cocap₁) hG hT (h.isFlip hs.pos)
        h2 rfl hT₀ hs.isRealisedDouble_lower rfl hs.exists_eq.1 t hD hD₀ hE
          ⟨C.isTame_target h.isShort hJ₀ h.upper.isAdmissible.1 hp,
            C.spansVelocities_target h.isShort hp⟩
              ⟨isTame_linkTarget hJ₀ hp, spansVelocities_linkTarget J₀ hp⟩ (eqOn_refl _ _)
                (C.exists_matchesAt_lower hJ₀ hp) ?_ (fun b => (h.lower.isCap b).1) ?_ hDs hD₀s hEs
                  hsl hdir hρ))
  · rw [CountData.cylinder, h.lower_product.chord_eq]
    exact (h.isPure_chord_left ha₀ t hi).isPure_cylinder
  · rw [CountData.cylinder, h.lower_product.chord_eq]
    exact (h.isPure_chord_right ha' h₂ t hi).isPure_cylinder
  · rw [Units.val_one, one_mul]
    exact Int.isUnit_iff.1 (((Units.isUnit _).mul (Units.isUnit _)).mul (Units.isUnit _))
  · have h3 : (-1 : ℤˣ) ^ (∑ i with i ≠ t.1.leftEnd,
        (M₀.cap ((C.countKind M₁ M₀ τ).chord (F.disc t.1.left) i)).index) = 1 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_eq_one fun i _ => (h.lower.isCap _).2.trans ?_
      rw [CountData.degree, h.lower_product.chord_eq, h.degree_chord_left ha₀ t, pow_zero]
    rw [h3, one_mul]
    simp [Join.sign]
  · exact ⟨(h.upper.isCap a.1).1, _, (h.upper_product.isCocapping a.2 h₂).1.isCap
      h.upper.hasMorseLinkChords⟩
  · rw [h.lower_product.chord_eq]
    exact (h.lower_product.isCocapping _ h₁).1.isCap h.lower.hasMorseLinkChords

end KnotContact.Cobordism.IsGenericProduct

end
