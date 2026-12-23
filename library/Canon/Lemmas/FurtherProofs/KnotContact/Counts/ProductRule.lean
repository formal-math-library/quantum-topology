/-
The counts of the discs of cobordisms carry products to products, up to a homotopy.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleNeckDirections
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ProductArcs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ProductRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SignedDoubleKinds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DoubleEnds

/-!
# The discs of cobordisms and the products

Take a chord of degree zero to the knot from the point and one of degree one to the point from the
knot.  The discs of a cobordism with these two positive punctures, one word and one parameter form
arcs with directions, and the ends of these arcs are buildings of three sorts.  So the count of the
cobordism carries the products of the upper data to those of the lower data, up to the count of the
discs with two positive punctures, if the discs near buildings with discs on top at both positive
punctures are numbered by the lengths of their necks.

## Main definition

* `KnotContact.Cobordism.HasJoinedNumbers`: these numbers.

## Main results

* `KnotContact.Cobordism.IsGenericProduct.hasSignedEnds`: the ends of the arcs.
* `KnotContact.Cobordism.IsGenericProduct.wordHom_value_eq_add_joinedValue`: the products.

Role: lemma.
-/

open Set Filter Topology UpperHalfPlane
open Multiplicative (toAdd)

noncomputable section

namespace KnotContact.Cobordism

open Compactness Gluing DiscKind.Count

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)}
  {M₀ : CountData K₀ p₀ (LinkChord K₀ p₀)}
  {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
  {cocap₁ : LinkChord K₁ p₁ → EndOperator} {cocap₀ : LinkChord K₀ p₀ → EndOperator}
  {F : (C.countKind M₁ M₀ τ).Count} {G : (C.countProductKind M₁ M₀ τ cocap₁).Count}
  {C₀ : (M₀.kind J₀).Count} {P₁ : (M₁.productKind cocap₁ J₁).Count}
  {P₀ : (M₀.productKind cocap₀ J₀).Count} {a : LinkChord K₁ p₁ × LinkChord K₁ p₁}
  {w : ChordWord (LinkChord K₀ p₀)} {m : ℤ}

/-- The sign of a building of a cobordism with two positive punctures, up to `κ'` if discs are on
top at both. -/
def productSign (κ' : ℤˣ) (t : G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m) : ℤ :=
  t.elim (fun t => hangingSign M₀.degree t)
    (Sum.elim (fun t => -coveredSign t) fun t => κ' * t.1.sign)

/-- The neighbourhoods of a building shrink. -/
theorem productNhd_mono (t : G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m)
    {ε ε' : ℝ} (hε : 0 < ε) (h : ε ≤ ε') : productNhd C.back KnotContact.secondPuncture t ε ⊆
      productNhd C.back KnotContact.secondPuncture t ε' := by
  rcases t with t | t | t
  exacts [hangingNhd_mono t hε h, coveredNhd_mono t C.back hε h, buildingNhd_mono
    (fun _ hb => ⟨hb.1, (inv_anti₀ hε h).trans_lt hb.2⟩) subset_rfl hε h]

variable (F P₀ a) in
/-- The discs near buildings with discs on top at both positive punctures are numbered by the
lengths of their necks, which get longer in the directions of the signs of the buildings, by each
rule that the signs of the discs direct. -/
def HasJoinedNumbers (κ' : ℤˣ) : Prop :=
  ∀ {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {e : Fin k → LinkChord K₀ p₀} {m : ℤ}
    {f : Phase → ℝ} {κ R δ : ℝ} {N : Phase → Phase} {ρ : HalfMap → (ℍ → Phase) → ℤ},
    let L := conormalCone K₀ ∪ fibreCone p₀
    let A := (C.countProductKind M₁ M₀ τ cocap₁).maps a (alternatingWord β e) m
    C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R →
    IsGluingSetting (cobordismTargets C f κ) L R (cobordismCylinders C κ) N δ →
    HasSlices ⊥ A → IsDirection ⊥ A ρ →
    C.target.Directs ⊥ A (fun x u => IsEndDisc ⟨C.acs, f⟩ L R (cobordismCylinders C κ) x
        (.inr (M₁.cylinder a.1)) (Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
          (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) : Fin (k + 1) → _ ⊕ _) u)
      ((M₁.chord a.1).radial J₁) 2 (M₁.cap a.1)
      (Fin.snoc (α := fun _ => EndOperator) (fun i => M₀.cap (e i)) (cocap₁ a.2)) ρ →
    ∀ t : Joined F P₀ a (alternatingWord β e) m,
      ∃ G u, IsNumberedEnd ⊥ A ρ (joinedNhd KnotContact.secondPuncture t) G u (κ' * t.1.sign)

namespace IsGenericProduct

variable (h : C.IsGenericProduct M₁ M₀ τ cocap₁ cocap₀)

section Necks

variable {k : ℕ} {β : Fin (k + 1) → Multiplicative (ℤ × ℤ)} {e : Fin k → LinkChord K₀ p₀}
  {f : Phase → ℝ} {κ R δ : ℝ} {N : Phase → Phase} {ρ : HalfMap → (ℍ → Phase) → ℤ}
  (ha : a.1.degree + a.2.degree = 1) (h₂ : a.2.IsFromKnot)
  (hs : C.IsProductSetting M₁ M₀ τ cocap₁ cocap₀ f κ R)
  (hG : IsGluingSetting (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
    (cobordismCylinders C κ) N δ)
  (hsl : HasSlices ⊥ ((C.countProductKind M₁ M₀ τ cocap₁).maps a (alternatingWord β e) m))
  (hdir : IsDirection ⊥ ((C.countProductKind M₁ M₀ τ cocap₁).maps a (alternatingWord β e) m) ρ)
  (hρ : C.target.Directs ⊥ ((C.countProductKind M₁ M₀ τ cocap₁).maps a (alternatingWord β e) m)
    (fun x u => IsEndDisc ⟨C.acs, f⟩ (conormalCone K₀ ∪ fibreCone p₀) R (cobordismCylinders C κ) x
      (.inr (M₁.cylinder a.1)) (Fin.snoc (fun i => .inl (M₀.cylinder (e i)))
        (Sum.map flipCylinder flipCylinder (.inr (M₁.cylinder a.2))) : Fin (k + 1) → _ ⊕ _) u)
    ((M₁.chord a.1).radial J₁) 2 (M₁.cap a.1)
    (Fin.snoc (α := fun _ => EndOperator) (fun i => M₀.cap (e i)) (cocap₁ a.2)) ρ)
include h ha h₂ hs hG hsl hdir hρ

/-- **The discs near a building with a disc of the lower link hanging are numbered.** -/
theorem exists_isNumberedEnd_hangingNhd (t : G.Hanging C₀ a (alternatingWord β e) m) :
    ∃ G u, IsNumberedEnd ⊥ ((C.countProductKind M₁ M₀ τ cocap₁).maps a (alternatingWord β e) m) ρ
      (hangingNhd t) G u (hangingSign M₀.degree t) := by
  have hT := mem_cobordismTargets C f κ
  have hJ₀ := h.lower.isAdmissible.1
  have hp := h.lower.hasMorseLinkChords.notMem
  obtain ⟨D, hD, hDs⟩ := h.isSignedDouble hs.isRealisedDouble hG.isRetraction hT (eqOn_refl _ _) _ _
    (G.isRigid t.1.1) (G.hasSign t.1.1)
  obtain ⟨E, hE, hEs⟩ := h.lower.isSigned hs.isFramedSetting.toIsSetting hs.isRealised_lower
    hG.isRetraction (.inl (.refl _)) (eqOn_refl _ _) _ _ (C₀.isRigid t.1.2.2) (C₀.hasSign t.1.2.2)
  have h1 := isNeckDirection_hanging_double hG hT hs.isRealisedDouble (.inl (.refl _))
    hs.isRealised_lower rfl (.inr ⟨rfl, hs.exists_eq.1⟩) t hD hE
    (r := fun a => (M₁.chord a).radial J₁)
    ⟨C.isTame_target h.isShort hJ₀ h.upper.isAdmissible.1 hp, C.spansVelocities_target h.isShort hp⟩
    ⟨isTame_linkTarget hJ₀ hp, spansVelocities_linkTarget J₀ hp⟩ (eqOn_refl _ _)
    (fun h => (h rfl).elim) (.inr ⟨rfl, C.exists_matchesAt_lower hJ₀ hp⟩)
    ⟨(h.upper.isCap a.1).1, _, (h.upper_product.isCocapping a.2 h₂).1.isCap
      h.upper.hasMorseLinkChords⟩
    (fun b => (h.lower.isCap b).1) (fun b => (h.lower.isCap b).2) hDs hEs hsl hdir hρ
  have h2 := hs.isRealised_lower
  rw [h.lower_product.exponent_eq] at h2
  refine exists_isNumberedEnd_hangingNhd_double hs.isFramedSetting hG hT hs.isRealisedDouble
    (.inl (.refl _)) h2 rfl (.inr ⟨rfl, hs.exists_eq.1⟩) t (fun i => ?_) hD hE
    (hangingSign_eq_or t _) h1
  rw [CountData.cylinder, h.lower_product.chord_eq]
  exact (h.isPure_chord_hanging ha t i).isPure_cylinder

/-- **The discs near a building with a disc of the upper link on top are numbered.** -/
theorem exists_isNumberedEnd_coveredNhd (t : P₁.Covered F a (alternatingWord β e) m) :
    ∃ G u, IsNumberedEnd ⊥ ((C.countProductKind M₁ M₀ τ cocap₁).maps a (alternatingWord β e) m) ρ
      (coveredNhd C.back t) G u (-coveredSign t) := by
  have hT := mem_cobordismTargets C f κ
  have hJ₀ := h.lower.isAdmissible.1
  have hJ₁ := h.upper.isAdmissible.1
  have hp := h.lower.hasMorseLinkChords.notMem
  have hup := C.isTame_upper hJ₁ hp
  obtain ⟨D, hD, hDs⟩ := h.isSignedDouble_upper (𝒯 := cobordismTargets C f κ)
    hs.isRealisedDouble_upper hG.isRetraction (.inr (.inl (.refl _))) (eqOn_refl _ _) _ _
    (P₁.isRigid t.1.1) (P₁.hasSign t.1.1)
  choose E hE hEs using fun i => h.isSigned hs.isRealised hG.isRetraction hT (eqOn_refl _ _) _ _
    (F.isRigid (t.1.2 i)) (F.hasSign (t.1.2 i))
  have h1 := isNeckDirection_covered_double hG hT rfl hs.isRealised rfl (.inr (.inl (.refl _)))
    hs.isRealisedDouble_upper rfl hs.exists_eq.2 t hD hE (r := fun a => (M₁.chord a).radial J₁)
    ⟨C.isTame_target h.isShort hJ₀ hJ₁ hp, C.spansVelocities_target h.isShort hp⟩ ⟨hup.1, hup.2.2⟩
    (eqOn_refl _ _) (C.exists_matchesAt_upper hJ₁ hp)
    ⟨fun a => (h.upper.isCap a).1, _, (h.upper_product.isCocapping a.2 h₂).1.isCap
      h.upper.hasMorseLinkChords⟩
    (fun b => ⟨_, (h.lower.isCap b).1⟩) hDs hEs hsl hdir hρ
  have h2 := hs.isRealised
  rw [h.lower_product.exponent_eq] at h2
  refine exists_isNumberedEnd_coveredNhd_double hs.isFramedSetting hG hT hs.isRealisedDouble h2 rfl
    rfl (.inr (.inl (.refl _))) hs.isRealisedDouble_upper rfl hs.exists_eq.2 t (fun i j => ?_) hD hE
    (by simpa [neg_eq_iff_eq_neg, or_comm] using coveredSign_eq_or t) h1
  rw [CountData.cylinder, h.lower_product.chord_eq]
  exact (h.isPure_chord_covered ha t i j).isPure_cylinder

end Necks

variable (h₁ : a.1.IsToKnot) (h₂ : a.2.IsFromKnot) (ha₀ : a.1.degree = 0) (ha' : a.2.degree = 1)
  {κ' : ℤˣ} (hn : HasJoinedNumbers (cocap₁ := cocap₁) F P₀ a κ')
include h h₁ h₂ ha₀ ha' hn

/-- **The signed ends of the spaces of discs of a cobordism with two positive punctures.** -/
theorem hasSignedEnds
    (hne : Nonempty (G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m)) :
    HasSignedEnds (M := (C.countProductKind M₁ M₀ τ cocap₁).Moduli a w m)
      (fun t : G.Hanging C₀ a w m ⊕ P₁.Covered F a w m ⊕ Joined F P₀ a w m =>
        productNhd C.back KnotContact.secondPuncture t) (productSign κ') := by
  obtain ⟨f, κ, R₁, hR₁⟩ := h.exists_isProductSetting
  obtain ⟨A₀, A₁, hf⟩ := (hR₁ R₁ le_rfl).exists_isTwoEnded
  obtain ⟨R₂, hR₂⟩ := exists_isDisc_iff_isEndDisc C h.lower.isAdmissible.1 h.upper.isAdmissible.1
    h.lower.hasMorseLinkChords h.upper.hasMorseLinkChords hf
  obtain ⟨R, h1, h2⟩ : ∃ R, R₁ ≤ R ∧ R₂ ≤ R := ⟨max R₁ R₂, by simp⟩
  have hs := hR₁ R h1
  obtain ⟨N, δ, hG⟩ := hs.exists_isGluingSetting h.toIsGeneric
  have hT := mem_cobordismTargets C f κ
  obtain ⟨k, β, e, rfl⟩ := exists_eq_alternatingWord w
  obtain ⟨t₀⟩ := id hne
  have hdeg := h.degree_eq t₀
  rw [toAdd_wordDegree_alternatingWord] at hdeg
  obtain ⟨U, ρ, hA⟩ := h.exists_hasDiscArcs h₁ h₂ (h.isPure ha₀ ha' h₂ t₀) hdeg hs.pos hG (hR₂ R h2)
  have hpart := hA.endMaps_eq ▸ hs.isRealisedDouble.isOpenPart hs.isFramedSetting hT
    M₀.coordinates.disjoint (a := a) (β := β) (c := e) (m := m)
  have hsl := hA.hasSlices.of_isOpenPart hpart
  have hdir := hA.isDirection.mono hpart.subset
  have hρ := hA.directs hpart.subset fun x u hu => hA.isEndDisc hu
  have ha : a.1.degree + a.2.degree = 1 := by rw [ha₀, ha']
  refine hasSignedEnds_of_isNumberedEnd (.inl rfl) hsl hdir (h.t2Space h₁ ha₀ ha' hne)
    (fun t _ _ => productNhd_mono t) (h.exists_notMem h₁ ha₀ ha')
    (fun t t' ht => h.exists_disjoint h₁ ha₀ ha' ht) (h.tendsto_or h₁ ha₀ ha' hne) ?_
  rintro (t | t | t)
  exacts [h.exists_isNumberedEnd_hangingNhd ha h₂ hs hG hsl hdir hρ t,
    h.exists_isNumberedEnd_coveredNhd ha h₂ hs hG hsl hdir hρ t, hn hs hG hsl hdir hρ t]

/-- **The count of a cobordism carries products to products**, up to the count of its discs with two
positive punctures. -/
theorem wordHom_value_eq_add_joinedValue :
    wordHom F.toDiscCount.value (P₁.toDiscCount.value a) =
      wordDer M₀.degree C₀.toDiscCount.value (G.toDiscCount.value a) +
        (κ' : ℤ) • joinedValue F P₀ a :=
  DiscKind.Count.wordHom_value_eq_add_joinedValue P₁ F P₀ G C₀ C.back KnotContact.secondPuncture
    M₀.degree κ' a fun w m hne => ⟨1, by
      refine (congrArg₂ HasSignedEnds (funext ?_) (funext ?_)).mp
        (h.hasSignedEnds h₁ h₂ ha₀ ha' hn hne)
      · rintro (t | t | t) <;> rfl
      · rintro (t | t | t) <;> simp [productSign]⟩

end IsGenericProduct

end KnotContact.Cobordism

end
