/-
Numbers for the discs of a link with two positive punctures near buildings with one disc hanging.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleNeckDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LeibnizArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SignedDoubleKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DoubleEnds

/-!
# Necks of the Leibniz rule

The discs of a link with two positive punctures run to buildings where a disc with one positive
puncture hangs at a letter, or is on top at infinity.  Near such a building they are numbered by the
length of the neck, which gets longer in the direction of the sign of the building.

## Main results

* `KnotContact.CountData.IsGenericProduct.exists_isNumberedEnd_hangingNhd`,
  `KnotContact.CountData.IsGenericProduct.exists_isNumberedEnd_leftNhd`
-/

open Set Filter Topology UpperHalfPlane FreeMonoid

noncomputable section

namespace KnotContact

open Compactness Gluing DiscKind.Count

/-- The letters of a disc on top and of one with a last letter `none` that hangs at its last
letter. -/
private theorem prod_left_eq {Y : Type} {𝒟 : DiscKind Y Y} {𝒟₀ : DiscKind (Y × Y) Y} {C : 𝒟.Count}
    {P : 𝒟₀.Count} {a : Y × Y} {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {e : Fin k → Y}
    {m : ℤ} (t : LeftJoined C P a (alternatingWord β e) m) :
    (List.ofFn (Function.update (fun i => of (some (𝒟.chord (C.disc t.1.top) i))) t.1.letter
      (ofList (List.ofFn (Fin.snoc (fun i => some (𝒟₀.chord (P.disc t.1.centre) i)) none :
        Fin (𝒟₀.arity (P.disc t.1.centre) + 1) → Option Y))))).prod =
          ofList (List.ofFn (Fin.snoc (fun i => some (e i)) none : Fin (k + 1) → Option Y)) := by
  have h1 : (List.ofFn fun i => of (e i)).prod =
      ((List.ofFn fun i => of (𝒟.chord (C.disc t.1.top) i)).take t.1.letter).prod *
        (List.ofFn fun i => of (𝒟₀.chord (P.disc t.1.centre) i)).prod :=
    (snd_alternatingWord β e).symm.trans ((congrArg Monoid.Coprod.snd t.2.1.symm).trans
      ((map_mul _ _ _).trans (congrArg₂ (· * ·) (snd_wordBefore ..) (snd_alternatingWord ..))))
  rw [prod_ofFn_update_last t.1.letter_add_one, ofList_ofFn_snoc, ofList_ofFn_snoc, h1, map_mul,
    mul_assoc, map_list_prod _ (List.take _ _), List.map_take, List.map_ofFn]
  rfl

namespace CountData.IsGenericProduct

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
  {M : CountData K p (LinkChord K p)} {cocap : LinkChord K p → EndOperator}
  {C : (M.kind J).Count} {P : (M.productKind cocap J).Count} {a : LinkChord K p × LinkChord K p}
  {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {e : Fin k → LinkChord K p} {m : ℤ}
  {R δ : ℝ} {N : Phase → Phase} {κ : HalfMap → (ℍ → Phase) → ℤ}

variable (h : M.IsGenericProduct cocap J) (ha : a.1.degree + a.2.degree = 2)
  (hs : IsFramedSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R (chordCylinders _)
    M.cylinderFraming)
  (h𝒟 : (M.kind J).IsRealised id ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R
    (chordCylinders _) M.cylinderFraming M.exponent M.cylinder M.cylinder)
  (h𝒟₀ : (M.productKind cocap J).IsRealisedDouble secondPuncture id ⟨J, fun x => ‖x.2‖⁻¹⟩
    (conormalCone K ∪ fibreCone p) R (chordCylinders _) M.cylinderFraming flipCylinder M.cylinder
      M.cylinder)
  (hG : IsGluingSetting (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
    (chordCylinders (conormalCone K ∪ fibreCone p)) N δ)
  (hsl : HasSlices (Units.posSubgroup ℝ)
    ((M.productKind cocap J).maps a (alternatingWord β e) m))
  (hdir : IsDirection (Units.posSubgroup ℝ)
    ((M.productKind cocap J).maps a (alternatingWord β e) m) κ)
  (hκ : (linkTarget K p J).Directs (Units.posSubgroup ℝ)
    ((M.productKind cocap J).maps a (alternatingWord β e) m)
    (fun x u => IsEndDisc ⟨J, fun x => ‖x.2‖⁻¹⟩ (conormalCone K ∪ fibreCone p) R
      (chordCylinders _) x (M.cylinder a.1)
      (Fin.snoc (fun i => M.cylinder (e i)) (flipCylinder (M.cylinder a.2)) :
        Fin (k + 1) → Chord (conormalCone K ∪ fibreCone p) × Bool) u)
    ((M.chord a.1).radial J) 3 (M.cap a.1)
    (Fin.snoc (α := fun _ => EndOperator) (fun i => M.cap (e i)) (cocap a.2)) κ)
include h ha hs h𝒟 h𝒟₀ hG hsl hdir hκ

/-- **The discs near a building with a disc hanging at a letter are numbered.** -/
theorem exists_isNumberedEnd_hangingNhd (t : P.Hanging C a (alternatingWord β e) m) :
    ∃ G u, IsNumberedEnd (Units.posSubgroup ℝ)
      ((M.productKind cocap J).maps a (alternatingWord β e) m) κ (hangingNhd t) G u
        (hangingSign M.degree t) := by
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := h.hasMorseLinkChords.notMem
  have hF := And.intro (isTame_linkTarget h.isAdmissible.1 hp) (spansVelocities_linkTarget J hp)
  have hconic := isConic_linkTarget h.isAdmissible.1 hp
  obtain ⟨D, hD, hDs⟩ := h.isSignedDouble h𝒟₀ hG.isRetraction hT (eqOn_refl _ _) _ _
    (P.isRigid t.1.1) (P.hasSign t.1.1)
  obtain ⟨E, hE, hEs⟩ := h.isSigned hs.toIsSetting h𝒟 hG.isRetraction hT (eqOn_refl _ _) _ _
    (C.isRigid t.1.2.2) (C.hasSign t.1.2.2)
  rw [h.exponent_eq] at h𝒟
  refine exists_isNumberedEnd_hangingNhd_double hs hG hT h𝒟₀ hT h𝒟 rfl (.inl ⟨rfl, .refl _⟩) t
    (fun i => ?_) hD hE (hangingSign_eq_or t _) (isNeckDirection_hanging_double
      (r := fun c => (M.chord c).radial J) (cap := M.cap) hG hT h𝒟₀ hT h𝒟 rfl (.inl ⟨rfl, .refl _⟩)
        t hD hE hF hF (eqOn_refl _ _) (fun _ => hconic)
          (.inl fun s hs y hy => hconic.matchesAt hs hy)
            ⟨(h.isCap a.1).1, _, (h.isCocapping a.2 (sorts t.1.1).2.1).1.isCap
              h.hasMorseLinkChords⟩ (fun b => (h.isCap b).1) (fun b => (h.isCap b).2) hDs
                hEs hsl hdir hκ)
  rw [CountData.cylinder, h.chord_eq]
  exact (h.isPure_chord_hanging ha t i).isPure_cylinder

/-- **The discs near a building with a disc on top at infinity are numbered.** -/
theorem exists_isNumberedEnd_leftNhd (t : LeftJoined C P a (alternatingWord β e) m) :
    ∃ G u, IsNumberedEnd (Units.posSubgroup ℝ)
      ((M.productKind cocap J).maps a (alternatingWord β e) m) κ (leftNhd t) G u t.1.sign := by
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := h.hasMorseLinkChords.notMem
  have hF := And.intro (isTame_linkTarget h.isAdmissible.1 hp) (spansVelocities_linkTarget J hp)
  have hconic := isConic_linkTarget h.isAdmissible.1 hp
  have hinv := (h𝒟.hasScalings.resolve_right fun h1 => posSubgroup_ne_bot h1.1).2
  have hinf : (M.kind J).scalings ⊓ (M.productKind cocap J).scalings = Units.posSubgroup ℝ :=
    inf_idem _
  have hcocap := (h.isCocapping a.2 (sorts t.1.centre).2.1).1.isCap h.hasMorseLinkChords
  obtain ⟨D, hD, hDs⟩ := h.isSigned hs.toIsSetting h𝒟 hG.isRetraction hT (eqOn_refl _ _) _ _
    (C.isRigid t.1.top) (C.hasSign t.1.top)
  obtain ⟨E, hE, hEs⟩ := h.isSignedDouble h𝒟₀ hG.isRetraction hT (eqOn_refl _ _) _ _
    (P.isRigid t.1.centre) (P.hasSign t.1.centre)
  rw [C.top_eq] at hDs
  rw [P.top_eq] at hEs
  rw [h.exponent_eq] at h𝒟
  obtain ⟨δ', -, h1⟩ := exists_isStar_left hG hT h𝒟₀ rfl h𝒟 t hD hE (Fin 1)
  rw [snoc_eq_elim M.cylinder] at h1
  rw [snoc_eq_elim M.cap] at hEs
  simp only [snoc_eq_elim M.cylinder, snoc_eq_elim M.cap] at hκ
  have hstar : IsSignedStar (cylindricalTargets J) (conormalCone K ∪ fibreCone p) R
      (chordCylinders _) N δ' D (fun _ : Fin 1 => E) (fun _ => t.1.letter) (M.cylinder a.1) _ _ _
        (linkTarget K p J) (fun _ => linkTarget K p J) ((M.chord a.1).radial J)
          (fun i => (M.chord ((M.kind J).chord (C.disc t.1.top) i)).radial J) (M.cap a.1) _
            (fun _ => _) (C.sign t.1.top) fun _ => P.sign t.1.centre :=
    { h1 with
      isSetting := hG.toIsSetting
      isRetraction := hG.isRetraction
      strictMono := Subsingleton.strictMono _
      isTame := hF
      isTame_lower := fun _ => hF
      isCap := ⟨(h.isCap _).1, fun i => (h.isCap _).1, fun _ i => by
        cases (Fin.snoc (fun i => some ((M.productKind cocap J).chord (P.disc t.1.centre) i)) none :
          Fin ((M.productKind cocap J).arity (P.disc t.1.centre) + 1) → Option (LinkChord K p)) i
        exacts [⟨_, hcocap⟩, ⟨_, (h.isCap _).1⟩]⟩
      isSigned := ⟨by norm_num, hDs⟩
      isSigned_lower := fun _ => ⟨by norm_num, hEs⟩ }
  refine DiscKind.Count.exists_isNumberedEnd_leftNhd hs hG hT h𝒟₀ rfl h𝒟 rfl t (fun i hi => ?_) hD
    hE ?_ ((congrArg _ ?_).mp (hstar.isNeckDirection_of_letters (T₀ := ⟨J, fun x => ‖x.2‖⁻¹⟩)
      (z := fun b => b.elim (flipCylinder (M.cylinder a.2)) M.cylinder)
        (op := fun b => b.elim (cocap a.2) M.cap)
          (l := fun i => some ((M.kind J).chord (C.disc t.1.top) i)) hF hT (eqOn_refl _ _)
            (fun s b _ _ => (hinv _ (Real.exp_pos _)).symm) (.inr ⟨posSubgroup_ne_bot, rfl, hconic⟩)
              (.inl fun s hs y hy => hconic.matchesAt hs hy) (prod_left_eq t) ?_ ?_ ?_))
  · rw [CountData.cylinder, h.chord_eq]
    exact (h.isPure_chord_left ha t hi).isPure_cylinder
  · exact Int.isUnit_iff.1 ((Units.isUnit _).mul (Units.isUnit _))
  · have h2 : (-1 : ℤˣ) ^ (∑ i with i < t.1.letter, ((some ((M.kind J).chord (C.disc t.1.top)
        i)).elim (cocap a.2) M.cap).index) = 1 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_eq_one fun i _ => (h.isCap _).2.trans ?_
      rw [CountData.degree, h.chord_eq, h.degree_chord_left ha t, pow_zero]
    rw [h2, one_mul]
    rfl
  · exact hinf.symm ▸ hsl
  · exact hinf.symm ▸ hdir
  · exact hinf.symm ▸ hκ

end CountData.IsGenericProduct

end KnotContact

end
