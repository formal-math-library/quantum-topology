/-
The product that counts the discs of a link obeys the Leibniz rule.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizNecks
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizRelations

/-!
# The Leibniz rule for the discs of a link

The discs of a link with two positive punctures, one word and one parameter form arcs with
directions, and the ends of these arcs are the buildings of the Leibniz rule.  So the product obeys
the Leibniz rule, if the discs near buildings with a disc on top at the second positive puncture are
numbered by the lengths of their necks.

## Main definition

* `KnotContact.CountData.HasRightNumbers`: these numbers.

## Main results

* `KnotContact.CountData.IsGenericProduct.hasSignedEnds`: the ends of the arcs.
* `KnotContact.CountData.IsGenericProduct.exists_wordDer_value_add_eq_zero`: the Leibniz rule.
-/

open Set Filter Topology UpperHalfPlane
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact.CountData

open Compactness Gluing DiscKind.Count

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
  {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}
  {C : (M.kind J).Count} {P : (M.productKind cocap J).Count} {a : LinkChord K p × LinkChord K p}
  {w : ChordWord (LinkChord K p)} {m : ℤ}

/-- The sign of a building of the Leibniz rule, up to `κ'` if the second positive puncture is on
top. -/
def leibnizSign (κ' : ℤˣ)
    (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m) : ℤ :=
  t.elim (fun t => hangingSign M.degree t) (Sum.elim (fun t => t.1.sign) fun t => κ' * t.1.sign)

/-- The neighbourhoods of a building shrink. -/
theorem leibnizNhd_mono
    (t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m) {ε ε' : ℝ} (hε : 0 < ε)
    (h : ε ≤ ε') : leibnizNhd secondPuncture t ε ⊆ leibnizNhd secondPuncture t ε' := by
  rcases t with t | t | t
  exacts [hangingNhd_mono t hε h, buildingNhd_mono subset_rfl subset_rfl hε h,
    buildingNhd_mono subset_rfl subset_rfl hε h]

variable (C P a) in
/-- The discs near buildings with a disc on top at the second positive puncture are numbered by the
lengths of their necks, which get longer in the directions of the signs of the buildings, by each
rule that the signs of the discs direct. -/
def HasRightNumbers (κ' : ℤˣ) : Prop :=
  ∀ {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {e : Fin k → LinkChord K p} {m : ℤ}
    {R δ : ℝ} {N : Phase → Phase} {κ : HalfMap → (ℍ → Phase) → ℤ},
    let L := conormalCone K ∪ fibreCone p
    let T : Target := ⟨J, fun x => ‖x.2‖⁻¹⟩
    let 𝒟 := M.productKind cocap J
    let A := 𝒟.maps a (alternatingWord β e) m
    IsFramedSetting (cylindricalTargets J) L R (chordCylinders L) M.cylinderFraming →
    (M.kind J).IsRealised id T L R (chordCylinders _) M.cylinderFraming M.exponent M.cylinder
      M.cylinder →
    𝒟.IsRealisedDouble secondPuncture id T L R (chordCylinders _) M.cylinderFraming flipCylinder
      M.cylinder M.cylinder →
    IsGluingSetting (cylindricalTargets J) L R (chordCylinders L) N δ →
    HasSlices 𝒟.scalings A → IsDirection 𝒟.scalings A κ →
    (linkTarget K p J).Directs 𝒟.scalings A
      (fun x u => IsEndDisc T L R (chordCylinders L) x (M.cylinder a.1)
        (Fin.snoc (fun i => M.cylinder (e i)) (flipCylinder (M.cylinder a.2)) :
          Fin (k + 1) → Chord L × Bool) u)
      ((M.chord a.1).radial J) 3 (M.cap a.1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => M.cap (e i)) (cocap a.2)) κ →
    ∀ t : RightJoined C P a (alternatingWord β e) m,
      ∃ G u, IsNumberedEnd 𝒟.scalings A κ (rightNhd secondPuncture t) G u (κ' * t.1.sign)

namespace IsGenericProduct

variable (h : M.IsGenericProduct cocap J) (ha : a.1.degree + a.2.degree = 2)
  (h₁ : a.1.IsToKnot) (h₂ : a.2.IsFromKnot) {κ' : ℤˣ} (hn : HasRightNumbers C P a κ')
include h ha h₁ h₂ hn

/-- **The signed ends of the spaces of discs of a link with two positive punctures.** -/
theorem hasSignedEnds
    (hne : Nonempty (P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m)) :
    HasSignedEnds (M := (M.productKind cocap J).Moduli a w m)
      (fun t : P.Hanging C a w m ⊕ LeftJoined C P a w m ⊕ RightJoined C P a w m =>
        leibnizNhd secondPuncture t) (leibnizSign κ') := by
  obtain ⟨R₁, hR₁⟩ := h.exists_isRealised
  obtain ⟨N, R₂, hR₂⟩ := h.isAdmissible.exists_isGluingSetting h.hasMorseLinkChords
  obtain ⟨R₃, hR₃⟩ := h.hasMorseLinkChords.exists_isDisc_iff h.isAdmissible
  obtain ⟨R, h1, h2, h3⟩ : ∃ R, R₁ ≤ R ∧ R₂ ≤ R ∧ R₃ ≤ R := ⟨max R₁ (max R₂ R₃), by simp⟩
  obtain ⟨hs, h𝒟⟩ := hR₁ R h1
  obtain ⟨δ, hG⟩ := hR₂ R h2
  have h𝒟₀ := h.isRealisedDouble hs (hR₃ R h3).2
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  obtain ⟨t₀⟩ := id hne
  have hdeg := h.degree_eq t₀
  rw [toAdd_wordDegree_alternatingWord] at hdeg
  obtain ⟨U, κ', hA⟩ := h.exists_hasDiscArcs h₁ h₂ (h.isPure ha h₂ t₀) hdeg hG (hR₃ R h3).2
  have hpart := hA.endMaps_eq ▸ h𝒟₀.isOpenPart hs hT M.coordinates.disjoint (a := a) (β := β)
    (c := e) (m := m)
  have hsl := hA.hasSlices.of_isOpenPart hpart
  have hdir := hA.isDirection.mono hpart.subset
  have hκ := hA.directs hpart.subset fun x u hu => hA.isEndDisc hu
  refine hasSignedEnds_of_isNumberedEnd (.inr rfl) hsl hdir (h.t2Space hne)
    (fun t _ _ => leibnizNhd_mono t) h.exists_notMem (fun t t' ht => h.exists_disjoint ht)
    (h.tendsto_or hne) ?_
  rintro (t | t | t)
  exacts [h.exists_isNumberedEnd_hangingNhd ha hs h𝒟 h𝒟₀ hG hsl hdir hκ t,
    h.exists_isNumberedEnd_leftNhd ha hs h𝒟 h𝒟₀ hG hsl hdir hκ t,
    hn hs h𝒟 h𝒟₀ hG hsl hdir hκ t]

/-- **The Leibniz rule** for the product that counts the discs of a link. -/
theorem exists_wordDer_value_add_eq_zero :
    ∃ κ κ' : ℤˣ, wordDer M.degree C.toDiscCount.value (P.toDiscCount.value a) +
      (κ : ℤ) • leftValue C P a + (κ' : ℤ) • rightValue C P a = 0 :=
  ⟨1, κ', wordDer_value_add_eq_zero C P secondPuncture M.degree 1 κ' a fun w m hne => ⟨1, by
    refine (congrArg₂ HasSignedEnds (funext ?_) (funext ?_)).mp (h.hasSignedEnds ha h₁ h₂ hn hne)
    · rintro (t | t | t) <;> rfl
    · rintro (t | t | t) <;> simp [leibnizSign]⟩⟩

end IsGenericProduct

end KnotContact.CountData

end
