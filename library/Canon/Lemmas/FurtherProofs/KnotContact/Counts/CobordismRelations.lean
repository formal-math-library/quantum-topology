/-
The counts of the discs of cobordisms are chain maps.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Cobordisms

/-!
# The discs of cobordisms give chain maps

The discs of a cobordism with one word and one parameter form arcs with directions.  Their ends
are the rigid discs of the cobordism with a rigid disc of the lower data hanging at one puncture,
and the rigid discs of the upper data with rigid discs of the cobordism at all punctures.  The
necks of the former get longer in the directions of their signs and those of the latter in the
opposite ones, so the count of the cobordism is a chain map.

## Main results

* `KnotContact.Cobordism.IsGeneric.hasSignedEnds`: the ends of the arcs.
* `KnotContact.Cobordism.IsGeneric.wordHom_value_eq`: the count is a chain map.

Role: lemma.
-/

open Set Filter Topology UpperHalfPlane
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact.Cobordism

open Compactness Gluing DiscKind.Count

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {X Y : Type} {M₁ : CountData K₁ p₁ X} {M₀ : CountData K₀ p₀ Y}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord} {a : X} {w : ChordWord Y} {m : ℤ}

/-- Near the zero section a cobordism is its lower end. -/
theorem exists_matchesAt_lower (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₀ : IsCylindrical J₀)
    (hp : ∀ s, K₀ 0 s ≠ p₀) : ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M →
      C.target.MatchesAt (conormalCone K₀ ∪ fibreCone p₀) (linkTarget K₀ p₀ J₀) s y := by
  refine ⟨1, one_pos, fun s hs y hy hy' =>
    C.agreesOn_lower.matchesAt (isConic_linkTarget hJ₀ hp) hs ?_ hy⟩
  filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hy,
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hy'] with z h1 h2 using ⟨h1, h2.le⟩

/-- Far from the zero section a cobordism is its upper end. -/
theorem exists_matchesAt_upper (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₁ : IsCylindrical J₁)
    (hp : ∀ s, K₀ 0 s ≠ p₀) : ∃ M, ∀ s > 0, ∀ y : Phase, M < ‖y.2‖ →
      C.target.MatchesAt (conormalCone K₀ ∪ fibreCone p₀)
        ((linkTarget K₁ p₁ J₁).pullBack (cotangentLift C.map)) s y := by
  obtain ⟨b, hb, hupper⟩ := C.exists_agreesOn_upper
  refine ⟨b⁻¹, fun s hs y hy => hupper.matchesAt (C.isTame_upper hJ₁ hp).2.1 hs ?_
    (norm_pos_iff.1 ((inv_pos.2 hb).trans hy))⟩
  filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hy] with z hz
  exact (inv_le_iff_one_le_mul₀' hb).1 (le_of_lt hz)

namespace IsGeneric

variable (h : C.IsGeneric M₁ M₀ τ) {C₁ : (M₁.kind J₁).Count} {F : (C.countKind M₁ M₀ τ).Count}
  {C₀ : (M₀.kind J₀).Count}

include h

/-- The discs of a cobordism with one word and one parameter form arcs with directions. -/
theorem hasDiscArcs {k : ℕ} {e : Fin k → Y} {R δ : ℝ} {P : Phase → Phase}
    {f : Phase → ℝ} {κ : ℝ} (hκ : 0 < κ) (hdeg : M₁.degree a = ∑ i, M₀.degree (e i) + 1)
    (hG : IsGluingSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) P δ)
    (hdisc : ∀ x u, StrictMono x → (IsDisc (conormalCone K₀ ∪ fibreCone p₀) C.acs x u
        (C.upperCylinder (M₁.chord a) false) (fun i => C.endCylinder (.inl (M₀.chord (e i)))) ↔
      IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) x
        (.inr (M₁.cylinder a)) (fun i => .inl (M₀.cylinder (e i))) u)) :
    C.target.HasDiscArcs ⊥ (cobordismTargets C f κ) ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) P δ (.inr (M₁.cylinder a)) (fun i => .inl (M₀.cylinder (e i)))
      (C.upperCylinder (M₁.chord a) false) (fun i => C.endCylinder (.inl (M₀.chord (e i))))
      ((M₁.chord a).radial J₁) (M₁.cap a) (fun i => M₀.cap (e i))
      (fun e' => e'.elim ((M₁.chord a).growth false) fun i => (M₀.chord (e i)).growth false) 2 :=
  C.hasDiscArcs h.isShort h.lower.isAdmissible h.upper.isAdmissible
    h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords
    (b := fun i => .inl (M₀.chord (e i)))
    (fun {x u} hu => h.isRegular ⟨⟨k, x, u, _, _, hu⟩, (a, e), rfl, fun _ => rfl⟩)
    (by
      rw [show (M₁.chord a).degree = _ from hdeg]
      simp [CountData.degree])
    (fun i c hi => absurd hi Sum.inl_ne_inr) (h.upper.isCapping a)
    (fun i => h.lower.isCapping (e i)) hκ hG hdisc

/-- **The signed ends of the spaces of discs of a cobordism.** -/
theorem hasSignedEnds
    (hne : Nonempty (F.Hanging C₀ a w m ⊕ C₁.Covered F a w m)) :
    HasSignedEnds (M := (C.countKind M₁ M₀ τ).Moduli a w m)
      (Sum.elim (fun t : F.Hanging C₀ a w m => hangingNhd t)
        fun t : C₁.Covered F a w m => coveredNhd C.back t)
      (Sum.elim (fun t => hangingSign M₀.degree t) fun t => -coveredSign t) := by
  obtain ⟨f, κ, R₁, hR₁⟩ := h.exists_isCountSetting
  obtain ⟨A₀, A₁, hf⟩ := (hR₁ R₁ le_rfl).exists_isTwoEnded
  obtain ⟨R₂, hR₂⟩ := exists_isDisc_iff_isEndDisc C h.lower.isAdmissible.1 h.upper.isAdmissible.1
    h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords hf
  obtain ⟨R, h1, h2⟩ : ∃ R, R₁ ≤ R ∧ R₂ ≤ R := ⟨max R₁ R₂, by simp⟩
  have hs := hR₁ R h1
  obtain ⟨P, δ, hG⟩ := hs.exists_isGluingSetting h
  have hT := mem_cobordismTargets C f κ
  have hκ := (one_pos.trans C.one_lt_ratio).trans hs.ratio_lt
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  have hdeg : M₁.degree a = ∑ i, M₀.degree (e i) + 1 := by
    obtain ⟨t⟩ := hne
    have h4 := degree_eq t
    rw [toAdd_wordDegree_alternatingWord] at h4
    exact_mod_cast h4
  have hA := h.hasDiscArcs hκ hdeg hG fun x u => hR₂ R h2 x u _ _
  have hpart := hA.endMaps_eq ▸ hs.isRealised.isOpenPart hs.isFramedSetting hT β e (a := a) (m := m)
  have hJ₀ := h.lower.isAdmissible.1
  have hJ₁ := h.upper.isAdmissible.1
  have hp := h.lower.hasMorseLinkChords.notMem
  have hF := And.intro (C.isTame_target h.isShort hJ₀ hJ₁ hp)
    (C.spansVelocities_target h.isShort hp)
  have hdir := hA.directs hpart.subset fun x u hu => hA.isEndDisc hu
  have hup := C.isTame_upper hJ₁ hp
  refine hasSignedEnds_of_isNumberedEnd (.inl rfl) (hA.hasSlices.of_isOpenPart hpart)
    (hA.isDirection.mono hpart.subset) (h.t2Space hne) ?_ h.exists_notMem
    (fun t t' ht => h.exists_disjoint ht) (h.tendsto_or hne) ?_
  · rintro (t | t) ε ε' hε hεε'
    exacts [hangingNhd_mono t hε hεε', coveredNhd_mono t C.back hε hεε']
  have hsigned := h.isSigned hs.isRealised hG.isRetraction hT (eqOn_refl _ _)
  rintro (t | t)
  · obtain ⟨D, hD, hDs⟩ := hsigned _ _ (F.isRigid t.1.1) (F.hasSign t.1.1)
    obtain ⟨E, hE, hEs⟩ := h.lower.isSigned hs.isFramedSetting.toIsSetting hs.isRealised_lower
      hG.isRetraction (.inl (.refl _)) (eqOn_refl _ _) _ _ (C₀.isRigid t.1.2.2) (C₀.hasSign t.1.2.2)
    exact exists_isNumberedEnd_hangingNhd hs.isFramedSetting hG hT hs.isRealised (.inl (.refl _))
      hs.isRealised_lower rfl (.inr ⟨rfl, hs.exists_eq.1⟩) t hD hE (hangingSign_eq_or t _)
      (isNeckDirection_hanging hG hT hs.isRealised (.inl (.refl _)) hs.isRealised_lower rfl
        (.inr ⟨rfl, hs.exists_eq.1⟩) t hD hE (r := fun a => (M₁.chord a).radial J₁) hF
          ⟨isTame_linkTarget hJ₀ hp, spansVelocities_linkTarget J₀ hp⟩ (eqOn_refl _ _)
            (fun h => (h rfl).elim) (.inr ⟨rfl, C.exists_matchesAt_lower hJ₀ hp⟩)
              (h.upper.isCap a).1 (fun b => (h.lower.isCap b).1) (fun b => (h.lower.isCap b).2) hDs
                hEs (hA.hasSlices.of_isOpenPart hpart) (hA.isDirection.mono hpart.subset) hdir)
  · obtain ⟨D, hD, hDs⟩ := h.isSigned_upper hs.isFramedSetting.toIsSetting hs.isRealised_upper
      hG.isRetraction (.inr (.inl (.refl _))) (eqOn_refl _ _) _ _ (C₁.isRigid t.1.1)
      (C₁.hasSign t.1.1)
    choose E hE hEs using fun i => hsigned _ _ (F.isRigid (t.1.2 i)) (F.hasSign (t.1.2 i))
    exact exists_isNumberedEnd_coveredNhd hs.isFramedSetting hG hT hs.isRealised rfl
      (.inr (.inl (.refl _))) hs.isRealised_upper rfl hs.exists_eq.2 t hD hE
      (by simpa [neg_eq_iff_eq_neg, or_comm] using coveredSign_eq_or t)
      (isNeckDirection_covered hG hT hs.isRealised rfl (.inr (.inl (.refl _))) hs.isRealised_upper
        rfl hs.exists_eq.2 t hD hE (r := fun a => (M₁.chord a).radial J₁) hF ⟨hup.1, hup.2.2⟩
          (eqOn_refl _ _) (C.exists_matchesAt_upper hJ₁ hp) (fun a => (h.upper.isCap a).1)
            (fun b => ⟨_, (h.lower.isCap b).1⟩) hDs hEs (hA.hasSlices.of_isOpenPart hpart)
              (hA.isDirection.mono hpart.subset) hdir)

/-- **The count of a cobordism is a chain map.** -/
theorem wordHom_value_eq (a : X) :
    wordHom F.toDiscCount.value (C₁.toDiscCount.value a) =
      wordDer M₀.degree C₀.toDiscCount.value (F.toDiscCount.value a) :=
  C₁.wordHom_value_eq F C₀ C.back M₀.degree (fun _ _ _ hne => ⟨1, by
    simpa only [Units.val_one, one_mul] using h.hasSignedEnds hne⟩) a

end IsGeneric

end KnotContact.Cobordism

end
