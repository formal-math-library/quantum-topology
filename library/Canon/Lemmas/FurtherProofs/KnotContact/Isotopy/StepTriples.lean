/-
Small steps between two knots give isomorphic triples.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.JoinedNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.CobordismTriples
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.FiniteCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LeadingTriples
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepAlgebras

/-!
# Small steps and enhanced knot contact homology

A small step is a generic cobordism with one strip at each chord that has a name on both sides, and
with letters of smaller rank otherwise.  So it gives an isomorphism of the triples of enhanced data
of the two knots.

## Main results

* `KnotContact.HasPairs.hasLeadingDisc`: the strip of a pair is counted once.
* `KnotContact.Cobordism.IsSmallStep.isomorphicFixingTorus`: the triples are isomorphic.
-/

open Set
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

section Link

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {I Q : Type*}
  {e : I ⊕ (Q ⊕ Q) ≃ LinkChord K p} {w : I ⊕ Q → ℕ} {M : CountData K p (LinkChord K p)}

/-- The letters of a counted disc have smaller ranks than the chord at infinity, or it is the strip
of a pair. -/
theorem HasShortLetters.lt_or_isStrip_disc (hs : HasShortLetters J e w) (h : HasPairs J e)
    (hM : ∀ c, M.chord c = c) (C : (M.kind J).Count) {a : LinkChord K p} (i : C.index a) :
    (∀ j, w (pairName e ((M.kind J).chord (C.disc i) j)) < w (pairName e a)) ∨
      ∃ q, a = e (.inr (.inl q)) ∧
        (C.disc i).1.IsStrip (e (.inr (.inl q))) (e (.inr (.inr q))) := by
  have ha : (C.disc i).1.top = a := (C.disc i).2.2.1.trans ((hM _).trans (C.top_eq i))
  have hc (j) : (C.disc i).1.chord j = (M.kind J).chord (C.disc i) j :=
    ((C.disc i).2.2.2 j).2.trans (hM _)
  have hr : (C.disc i).1.top.degree = ∑ j, ((C.disc i).1.chord j).degree + 1 := by
    have h1 := C.isRigid i
    change (M.chord _).degree = ∑ j, (M.chord _).degree + 1 at h1
    rw [← (C.disc i).2.2.1] at h1
    simpa only [← ((C.disc i).2.2.2 _).2] using h1
  obtain h1 | ⟨q, h1⟩ := hs.lt_or_isStrip h (fun j => ((C.disc i).2.2.2 j).1) hr
  · exact .inl fun j => (congrArg (fun c => w (pairName e c)) (hc j)).symm.trans_lt
      ((h1 j).trans_eq (congrArg (fun c => w (pairName e c)) ha))
  · exact .inr ⟨q, ha.symm.trans h1.1, h1⟩

/-- **The strip of a pair is counted once**, and the other discs at its first chord have letters of
smaller rank. -/
theorem HasPairs.hasLeadingDisc (h : HasPairs J e) (hs : HasShortLetters J e w)
    (hp : ∀ s, K 0 s ≠ p) (hM : ∀ c, M.chord c = c) (C : (M.kind J).Count) (q : Q) :
    C.HasLeadingDisc (fun c => w (pairName e c)) (e (.inr (.inl q))) (e (.inr (.inr q))) := by
  obtain ⟨D, hD⟩ := h.exists_isStrip q
  let t : (M.kind J).Disc := ⟨D, (e (.inr (.inl q)), fun _ => e (.inr (.inr q))),
    hD.1.trans (hM _).symm, fun j => ⟨(hD.2.2 j).2, (hD.2.2 j).1.trans (hM _).symm⟩⟩
  obtain ⟨k, hk⟩ := C.exists_isSame t (by
    change (M.chord (e (.inr (.inl q)))).degree =
      ∑ _ : Fin D.arity, (M.chord (e (.inr (.inr q)))).degree + 1
    simp [hM, hD.2.1, h.degree_eq])
  have hk' : (C.disc k).1.IsStrip (e (.inr (.inl q))) (e (.inr (.inr q))) := by
    obtain ⟨_, _, _, _, _, h1, h2, h3, -⟩ := (LinkDisc.isSame_iff hp
      (.inl ⟨fun j => ((C.disc k).2.2.2 j).1, fun j => (hD.2.2 j).2⟩)).2 hk
    exact ⟨h2.trans hD.1, h1.trans hD.2.1, fun j => ⟨(h3 j).1.symm.trans (hD.2.2 _).1,
      ((C.disc k).2.2.2 j).1⟩⟩
  refine ⟨k, ⟨hk'.2.1, fun j => ?_⟩, fun k' hne j => ?_⟩
  · exact ((((C.disc k).2.2.2 j).2.trans (hM _)).symm.trans (hk'.2.2 j).1)
  · obtain h1 | ⟨q', h1, h2⟩ := hs.lt_or_isStrip_disc h hM C k'
    · simpa [pairName] using h1 j
    · obtain rfl : q' = q := by simpa using h1.symm
      exact absurd (C.injective k' k (h.isMoved _ _ _ h2 hk')) hne

end Link

variable {K₀ K₁ : SpaceKnot} {D₀ : LinkChoices K₀} {D₁ : LinkChoices K₁}
  {C : Cobordism K₀ D₀.point D₀.acs K₁ D₁.point D₁.acs} {I Q₀ Q₁ : Type}
  {e₀ : I ⊕ (Q₀ ⊕ Q₀) ≃ LinkChord K₀ D₀.point} {e₁ : I ⊕ (Q₁ ⊕ Q₁) ≃ LinkChord K₁ D₁.point}
  {w₀ : I ⊕ Q₀ → ℕ} {w₁ : I ⊕ Q₁ → ℕ}

/-- **Small steps are generic cobordisms**, also for discs with two positive punctures. -/
theorem Cobordism.IsSmallStep.isGenericProduct {M₁ : CountData K₁ D₁.point (LinkChord K₁ D₁.point)}
    {M₀ : CountData K₀ D₀.point (LinkChord K₀ D₀.point)}
    {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
    (h : C.IsSmallStep e₀ e₁ w₀ w₁) (h₁ : D₁.IsChoice M₁) (h₀ : D₀.IsChoice M₀)
    (hτ : LinkCoordinates.IsPullBack C.map τ) :
    C.IsGenericProduct M₁ M₀ τ (insertedCocap D₁.cap D₁.cocap)
      (insertedCocap D₀.cap D₀.cocap) where
  toIsGeneric := h.isGeneric h₁.isGeneric.toIsGeneric h₀.isGeneric.toIsGeneric
    (h₁.exponent_eq.trans h₀.exponent_eq.symm)
    (iff_of_true (range_eq_univ.2 fun c => ⟨c, h₁.isGeneric.chord_eq c⟩)
      (range_eq_univ.2 fun c => ⟨c, h₀.isGeneric.chord_eq c⟩)) hτ
    fun E _ hE => D₁.isRegular.regular E (.inr hE)
  upper_product := h₁.isGeneric
  lower_product := h₀.isGeneric
  isRegular_product := by
    rintro ⟨D, n, ⟨a, c⟩, hn, ⟨ht, ha, -⟩, hl, hc⟩
    have h1 : (⟨D.arity - 1, by omega⟩ : Fin D.arity) = Fin.cast hn (Fin.last n) :=
      Fin.ext (by simp [← hn])
    refine h.isRegular D (.inr ⟨ht, by omega, ⟨a, ha, by rw [h1, hl]⟩, fun i hi => ?_⟩)
      fun E _ hE => D₁.isRegular.regular E (hE.imp (fun h2 i => (i.cast h2).elim0) And.right)
    rw [show i = Fin.cast hn (Fin.castSucc ⟨i, by omega⟩) from rfl, hc]
    rfl

/-- **Small steps give isomorphisms of the triples** of enhanced data. -/
theorem Cobordism.IsSmallStep.isomorphicFixingTorus (h : C.IsSmallStep e₀ e₁ w₀ w₁) :
    D₁.IsomorphicFixingTorus D₀ := by
  obtain ⟨M₁, hM₁⟩ := D₁.exists_isChoice
  obtain ⟨M₀, hM₀⟩ := D₀.exists_isChoice
  obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ := LinkCoordinates.exists_pullBack M₀.coordinates M₁.coordinates
    C.map_knot C.map_point h.norm_fderiv_sub_le
  have hC := h.isGenericProduct hM₁ hM₀ ⟨hτ₁, hτ₂, hτ₃⟩
  obtain ⟨C₁⟩ := hM₁.isGeneric.nonempty_count
  obtain ⟨C₀⟩ := hM₀.isGeneric.nonempty_count
  obtain ⟨P₁⟩ := hM₁.isGeneric.nonempty_productCount
  obtain ⟨P₀⟩ := hM₀.isGeneric.nonempty_productCount
  obtain ⟨F⟩ := hC.nonempty_count
  obtain ⟨G⟩ := hC.nonempty_productCount
  obtain ⟨hD₁, h₁⟩ := hM₁.exists_hasValues C₁ P₁ D₁.exists_hasSign_iff
  obtain ⟨hD₀, h₀⟩ := hM₀.exists_hasValues C₀ P₀ D₀.exists_hasSign_iff
  have hdeg : M₀.degree = LinkChord.degree :=
    funext fun c => congrArg LinkChord.degree (hM₀.isGeneric.chord_eq c)
  have hsq₀ := hM₀.isGeneric.toIsGeneric.wordDer_value_eq_zero (C := C₀)
  have hF := hC.toIsGeneric.wordHom_value_eq (C₁ := C₁) (F := F) (C₀ := C₀)
  have hκ (b : ToKnotChord K₁ D₁.point 0) (c : FromKnotChord K₁ D₁.point 1) :=
    hC.wordHom_value_eq_add_joinedValue (F := F) (C₀ := C₀) (P₁ := P₁) (P₀ := P₀) (G := G)
      b.2.1 c.2.1 b.2.2 c.2.2 (hC.hasJoinedNumbers (a := (b.1, c.1)) c.2.1 b.2.2 c.2.2)
  rw [hdeg] at hsq₀ hF hκ
  have hw₁ := hM₁.isGeneric.hasPathWords hM₁.exponent_eq C₁
  have hw₀ := hM₀.isGeneric.hasPathWords hM₀.exponent_eq C₀
  have hwF := hC.hasPathWords hM₀.exponent_eq F
  obtain ⟨V, hV, hT⟩ := LinkChoices.exists_isTripleMap h₁ h₀ hw₀ hwF hF hκ
  refine hT.isomorphicFixingTorus h₁ h₀ hw₁ hw₀ hsq₀ hwF hF hV D₀.isWellDefined e₁ e₀
    (w₁ := fun c => w₁ (pairName e₁ c)) (w₀ := fun c => w₀ (pairName e₀ c)) (fun i => ?_)
    (fun q => ?_) (fun i => ?_) (fun q i j => ?_)
    (h.lower.hasLeadingDisc h.lower_short D₀.isRegular.notMem hM₀.isGeneric.chord_eq C₀)
    (h.upper.hasLeadingDisc h.upper_short D₁.isRegular.notMem hM₁.isGeneric.chord_eq C₁)
    fun c i j => ?_
  · simp [pairName, h.rank_eq]
  · simp [pairName]
  · have h1 := h.hasLeadingDisc hM₀.isGeneric.injective F (hM₁.isGeneric.chord_eq (e₁ (.inl i)))
      (hM₀.isGeneric.chord_eq _)
    simp only [hM₀.isGeneric.chord_eq] at h1
    exact h1
  · have h1 := h.rank_lt F (hM₁.isGeneric.chord_eq (e₁ (.inr q))) i j
    simp only [hM₀.isGeneric.chord_eq, hM₁.isGeneric.chord_eq] at h1
    exact h1
  · obtain h1 | ⟨q, h1, -⟩ :=
      h.upper_short.lt_or_isStrip_disc h.upper hM₁.isGeneric.chord_eq C₁ i
    · exact h1 j
    · simp at h1

end KnotContact

end
