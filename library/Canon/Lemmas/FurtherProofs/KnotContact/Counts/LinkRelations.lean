/-
The differential that counts the discs of a link squares to zero.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.BuildingSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DiscArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.EndMapsParts
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.FromNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.KindRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.NeckDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SignedKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.KindEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Links

/-!
# The differential of a link squares to zero

The discs of a link with one word and one parameter form arcs with directions, and the ends of
these arcs are the rigid discs with a rigid disc hanging at one puncture.  The necks of these
buildings get longer in the directions of their signs, so the differential that counts the rigid
discs squares to zero.

## Main results

* `KnotContact.CountData.IsGeneric.hasSignedEnds`: the ends of the arcs.
* `KnotContact.CountData.IsGeneric.wordDer_value_eq_zero`: the differential squares to zero.

Role: lemma.
-/

open Set Filter Topology UpperHalfPlane
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact.CountData

open Compactness Gluing DiscKind.Count

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {X : Type}
  {M : CountData K p X} {a : X} {w : ChordWord X} {m : ℤ}

namespace IsGeneric

variable (h : M.IsGeneric J) {C : (M.kind J).Count}

include h

/-- The caps stand at the radial vectors of the chords, and the parities of their indices are those
of the degrees. -/
theorem isCap (a : X) : (M.cap a).IsCap ((M.chord a).radial J) ∧
    (-1 : ℤˣ) ^ (M.cap a).index = (-1) ^ M.degree a := by
  refine ⟨(h.isCapping a).isCap h.hasMorseLinkChords, ?_⟩
  rw [(h.isCapping a).1, LinkChord.capIndex, pow_add]
  simp [degree]

/-- The discs of a link with one word and one parameter form arcs with directions. -/
theorem hasDiscArcs {k : ℕ} {e : Fin k → X} {R δ : ℝ} {P : Phase → Phase}
    (hdeg : M.degree a = ∑ i, M.degree (e i) + 2)
    (hG : IsGluingSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p)) P δ)
    (hdisc : ∀ x u, StrictMono x → (IsDisc (conormalCone K ∪ fibreCone p) J x u
        ((M.chord a).cylinder false) (fun i => (M.chord (e i)).cylinder false) ↔
      IsEndDisc ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _) x
        (M.cylinder a) (fun i => M.cylinder (e i)) u)) :
    (linkTarget K p J).HasDiscArcs (Units.posSubgroup ℝ) (cylindricalTargets J)
      ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R (chordCylinders _) P δ
      (M.cylinder a) (fun i => M.cylinder (e i)) ((M.chord a).cylinder false)
      (fun i => (M.chord (e i)).cylinder false) ((M.chord a).radial J) (M.cap a)
      (fun i => M.cap (e i))
      (fun e' => e'.elim ((M.chord a).growth false) fun i => (M.chord (e i)).growth false) 3 :=
  h.hasMorseLinkChords.hasDiscArcs h.isAdmissible (s := fun _ => false)
    (fun hu => (LinkDisc.isRegular_iff _).1 (h.isRegular
      ⟨.ofIsDisc h.isAdmissible.1 hu, (a, e), rfl, fun _ => ⟨rfl, rfl⟩⟩))
    (by
      rw [show (M.chord a).degree = _ from hdeg]
      simp [degree])
    nofun (h.isCapping a) (fun i => h.isCapping (e i)) hG hdisc

/-- **The signed ends of the spaces of discs of a link.** -/
theorem hasSignedEnds (hne : Nonempty (C.Hanging C a w m)) :
    HasSignedEnds (M := (M.kind J).Moduli a w m) (fun t : C.Hanging C a w m => hangingNhd t)
      (hangingSign M.degree) := by
  obtain ⟨R₁, hR₁⟩ := h.exists_isRealised
  obtain ⟨P, R₂, hR₂⟩ := h.isAdmissible.exists_isGluingSetting h.hasMorseLinkChords
  obtain ⟨R₃, hR₃⟩ := h.hasMorseLinkChords.exists_isDisc_iff h.isAdmissible
  obtain ⟨R, h1, h2, h3⟩ : ∃ R, R₁ ≤ R ∧ R₂ ≤ R ∧ R₃ ≤ R := ⟨max R₁ (max R₂ R₃), by simp⟩
  obtain ⟨hs, h𝒟⟩ := hR₁ R h1
  obtain ⟨δ, hG⟩ := hR₂ R h2
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  have hdeg : M.degree a = ∑ i, M.degree (e i) + 2 := by
    obtain ⟨t⟩ := hne
    have h4 := degree_eq t
    rw [toAdd_wordDegree_alternatingWord] at h4
    exact_mod_cast h4
  have hA := h.hasDiscArcs hdeg hG fun x u => (hR₃ R h3).2 x u _ _ _
  have hpart := hA.endMaps_eq ▸ h𝒟.isOpenPart hs hT β e (a := a) (m := m)
  refine hasSignedEnds_of_isNumberedEnd (.inr rfl) (hA.hasSlices.of_isOpenPart hpart)
    (hA.isDirection.mono hpart.subset) (h.t2Space hne) (fun t _ _ => hangingNhd_mono t)
    h.exists_notMem (fun t t' ht => h.exists_disjoint ht) (h.tendsto_or hne) fun t => ?_
  obtain ⟨D, hD, hDs⟩ := h.isSigned hs.toIsSetting h𝒟 hG.isRetraction hT (eqOn_refl _ _) _ _
    (C.isRigid t.1.1) (C.hasSign t.1.1)
  obtain ⟨E, hE, hEs⟩ := h.isSigned hs.toIsSetting h𝒟 hG.isRetraction hT (eqOn_refl _ _) _ _
    (C.isRigid t.1.2.2) (C.hasSign t.1.2.2)
  have hp := h.hasMorseLinkChords.notMem
  have hF := And.intro (isTame_linkTarget h.isAdmissible.1 hp) (spansVelocities_linkTarget J hp)
  have hconic := isConic_linkTarget h.isAdmissible.1 hp
  exact exists_isNumberedEnd_hangingNhd hs hG hT h𝒟 hT h𝒟 rfl (.inl ⟨rfl, .refl _⟩) t hD hE
    (hangingSign_eq_or t _) (isNeckDirection_hanging hG hT h𝒟 hT h𝒟 rfl (.inl ⟨rfl, .refl _⟩) t hD
      hE (r := fun c => (M.chord c).radial J) hF hF (eqOn_refl _ _) (fun _ => hconic)
        (.inl fun s hs y hy => hconic.matchesAt hs hy) (h.isCap a).1 (fun b => (h.isCap b).1)
          (fun b => (h.isCap b).2) hDs hEs (hA.hasSlices.of_isOpenPart hpart)
            (hA.isDirection.mono hpart.subset)
              (hA.directs hpart.subset fun x u hu => hA.isEndDisc hu))

/-- **The differential of a link squares to zero.** -/
theorem wordDer_value_eq_zero (a : X) :
    wordDer M.degree C.toDiscCount.value (C.toDiscCount.value a) = 0 :=
  C.wordDer_value_eq_zero M.degree (fun _ _ _ hne => ⟨1, by
    simpa only [Units.val_one, one_mul] using h.hasSignedEnds hne⟩) a

end IsGeneric

end KnotContact.CountData

end
