/-
Numbers for the discs of a link with two positive punctures near buildings with a disc turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.BranchDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizRule
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TurnedSigns

/-!
# Discs on top at the second positive puncture

The discs of a link with two positive punctures run to buildings with a disc on top at the second
one.  Near such a building they are numbered by the length of the neck.

## Main results

* `KnotContact.CountData.IsGenericProduct.hasRightNumbers`: these numbers.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact.CountData.IsGenericProduct

open Compactness Gluing DiscKind.Count

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
  {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}
  {C : (M.kind J).Count} {P : (M.productKind cocap J).Count} {a : LinkChord K p × LinkChord K p}

/-- **Discs near a building with a disc on top at the second positive puncture are numbered.** -/
theorem hasRightNumbers (h : M.IsGenericProduct cocap J) (ha : a.1.degree + a.2.degree = 2)
    (h₂ : a.2.IsFromKnot) : HasRightNumbers C P a 1 := by
  intro k β e m R δ N κ L T 𝒟 A hs h𝒟 h𝒟₀ hG hsl hdir hκ t
  have hT : T ∈ cylindricalTargets J := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := h.hasMorseLinkChords.notMem
  have hF := And.intro (isTame_linkTarget h.isAdmissible.1 hp) (spansVelocities_linkTarget J hp)
  have hconic := isConic_linkTarget h.isAdmissible.1 hp
  have hcocap {c : LinkChord K p} (hc : c.IsFromKnot) : (cocap c).IsCap ((M.chord c).radial J) := by
    rw [h.chord_eq]
    exact (h.isCocapping c hc).1.isCap h.hasMorseLinkChords
  have h₁ := (sorts t.1.centre).2.1
  obtain ⟨D, hD, hDs⟩ := h.isSignedDouble h𝒟₀ hG.isRetraction hT (eqOn_refl _ _) _ _
    (P.isRigid t.1.centre) (P.hasSign t.1.centre)
  obtain ⟨k', hk⟩ : ∃ k', k' + 1 = (M.kind J).arity (C.disc t.1.top) :=
    ⟨_, Nat.succ_pred_eq_of_pos t.1.letter.pos⟩
  have hl : t.1.letter = Fin.cast hk 0 := Fin.ext t.1.letter_eq
  obtain ⟨E, hE, hEs⟩ := h.exists_isSigned_turned hs.toIsSetting h𝒟 M.isFlip hG.isRetraction hT
    (eqOn_refl _ _) (C.isRigid t.1.top) (C.hasSign t.1.top) hk (hl ▸ h₁)
      ((C.top_eq t.1.top).symm ▸ h₂)
  rw [h.exponent_eq] at h𝒟
  refine DiscKind.Count.exists_isNumberedEnd_rightNhd (ν := Empty) (k' := fun _ => 0)
    (l' := fun _ => 0) (E' := fun i => i.elim) (p := fun i => i.elim) hs hG hT M.isFlip h𝒟₀ rfl h𝒟
      rfl t (fun i hi => ?_) hD hE ?_ ((congrArg _ ?_).mp (isBranchDirection_right
        (r := fun c => (M.chord c).radial J) (cap := M.cap) (cocap := cocap)
        hG hT M.isFlip h𝒟₀ rfl h𝒟 t hD hE hF hconic (eqOn_refl _ _) (fun b => (h.isCap b).1)
          ⟨hcocap h₁, _, hcocap h₂⟩ hDs hEs hsl hdir hκ))
  · rw [CountData.cylinder, h.chord_eq]
    exact (h.isPure_chord_right ha h₂ t hi).isPure_cylinder
  · rw [Units.val_one, one_mul]
    exact Int.isUnit_iff.1 ((Units.isUnit _).mul (Units.isUnit _))
  · have h3 := (h.degree_chord_right ha t).1
    have h4 : ∑ j, ((M.kind J).chord (C.disc t.1.top) j).degree + 1 = a.2.degree :=
      (h.hasPathWords h.exponent_eq C _ t.1.top).2.1
    have h5 := Finset.single_le_sum (f := fun j => ((M.kind J).chord (C.disc t.1.top) j).degree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t.1.letter)
    have h6 : ((M.productKind cocap J).top (P.disc t.1.centre)).1.degree +
      ((M.productKind cocap J).top (P.disc t.1.centre)).2.degree =
        ∑ j, (𝒟.chord (P.disc t.1.centre) j).degree + 1 := P.isRigid t.1.centre
    rw [P.top_eq] at h6
    dsimp only at h5 h6
    have h7 : (-1 : ℤˣ) ^ (∑ i, (M.cap (𝒟.chord (P.disc t.1.centre) i)).index) = 1 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_eq_one fun i _ => (h.isCap _).2.trans ?_
      rw [CountData.degree, h.chord_eq, Finset.sum_eq_zero_iff.1 (by omega :
        ∑ j, (𝒟.chord (P.disc t.1.centre) j).degree = 0) i (Finset.mem_univ i), pow_zero]
    rw [h7, ← hl, h3, one_mul]
    simp [RightJoin.sign, mul_comm]

end KnotContact.CountData.IsGenericProduct

end
