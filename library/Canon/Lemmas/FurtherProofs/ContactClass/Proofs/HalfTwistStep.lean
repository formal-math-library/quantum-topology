/-
Open books share their classes with the books after half twists.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.TwistedStrips
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwists
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.BookVertex
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.CommonPage
import Canon.Lemmas.FurtherProofs.ContactClass.SharedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.AnyMoves
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.OneSurface

/-!
# Half twists and the classes of open books

An open book with strips shares its classes with the book after a half twist in a box off the
strips: the diagrams of both books at one height have a common free page.  So the class of the old
book vanishes if that of the new one does.  A book without strips has diagrams with one generator,
and so has the twisted book.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.carriesClasses`: diagrams of one book at one height.
* `FurtherProofs.ContactClass.AddsStrip.shareClasses`: books with one strip more.
* `FurtherProofs.ContactClass.HalfTwists.shareClasses`: books after several half twists.
* `FurtherProofs.ContactClass.IsStripBook.exists_shareClasses`: the book after the half twist.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open HalfTwist

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n n' n'' d d' d'' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} {L' : Knot.Link (𝓡 3) M n'}
  {T' : Knot.Tube L'} {ρ' : M → ℂ} {δ' : ℝ} {F' : Fin d' → ℝ × ℝ → M} {L'' : Knot.Link (𝓡 3) M n''}
  {T'' : Knot.Tube L''} {ρ'' : M → ℂ} {δ'' : ℝ} {F'' : Fin d'' → ℝ × ℝ → M} {w : M} {c : ℝ}

/-- Open books with strips have vertices at almost every height, for some turn of the pages. -/
theorem IsStripBook.ae_exists_turn_vertex (hB : IsStripBook o T ρ δ F) (hw : w ∈ openPage L ρ)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∀ᵐ c : ℝ, |c| < 1 / 4 → ∀ s, ∃ (v : FloerVertex (reversedBased o w) Flavour.hat s)
      (H : ℝ → M ≃ₜ M) (x : v.diagram.Generator), IsPageTurn L ρ H ∧
        IsBookGenerator T ρ δ F H c v.diagram x := by
  obtain ⟨H, -, hadd, hH, hT⟩ := exists_pageTurn hB.isOpenBook.1 hB.apply_tube
  filter_upwards [hB.ae_exists_vertex hadd hH hT ⟨hw, fun h => by
    obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
    exact hwF i ⟨p, ⟨hp.1, Icc_subset_Icc (by norm_num) (by norm_num) hp.2⟩, he⟩⟩] with c hc hc4 s
  obtain ⟨v, x, h⟩ := hc hc4 s
  exact ⟨v, _, x, hH, h⟩

/-- Open books that share their classes with a third one share them. -/
theorem ShareClasses.trans (h : ShareClasses o w T ρ δ F T' ρ' δ' F')
    (h' : ShareClasses o w T' ρ' δ' F' T'' ρ'' δ'' F'') (hB : IsStripBook o T' ρ' δ' F')
    (hw : w ∈ openPage L' ρ') (hwF : ∀ i, w ∉ F' i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ShareClasses o w T ρ δ F T'' ρ'' δ'' F'' := by
  filter_upwards [h, h', hB.ae_exists_turn_vertex hw hwF] with c h1 h2 h3 hc
  intro s v v'' H H'' x x'' hH hH'' hx hx''
  obtain ⟨v', H', x', hH', hx'⟩ := h3 hc s
  have h4 := h1 hc hH hH' hx hx'
  have h5 := h2 hc hH' hH'' hx' hx''
  exact ⟨h4.1.trans h5.1, h5.2.trans h4.2⟩

/-- If an open book has a null class, so have the books that share their classes with it. -/
theorem HasNullClass.of_shareClasses (h : HasNullClass o T' ρ' δ' F' w)
    (hs : ShareClasses o w T ρ δ F T' ρ' δ' F') (hB : IsStripBook o T' ρ' δ' F')
    (hw : w ∈ openPage L' ρ') (hwF : ∀ i, w ∉ F' i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    HasNullClass o T ρ δ F w := by
  filter_upwards [h, hs, hB.ae_exists_turn_vertex hw hwF] with c h1 h2 h3 hc s v H x hH hx e he
  obtain ⟨v', H', x', hH', hx'⟩ := h3 hc s
  exact (h2 hc hH hH' hx hx').1.eq_zero (h1 hc s v' H' x' hH' hx') he

omit [CompactSpace M] [ConnectedSpace M] in
/-- With at most one strip, whose circles cross only once, there is only one generator. -/
theorem IsBookGenerator.eq_of_subsingleton [Subsingleton (Fin d)] {H : ℝ → M ≃ₜ M}
    {D : AnalyticDiagram (-o)} {x : D.Generator} (h : IsBookGenerator T ρ δ F H c D x)
    (hH : IsPageTurn L ρ H) (hadd : ∀ _ : Fin d, ∀ x, H (2 * π) x = H π (H π x))
    (hone : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      H (2 * π) (F i (s, climb s)) ≠ F i (t, stripHeight c)) (y : D.Generator) : y = x :=
  (h.middles_eq hH (j := Empty.elim) (fun i _ k _ => Subsingleton.elim i k) (fun i _ => hadd i)
    (fun i _ => hone i) (σ := Empty.elim) fun k => k.elim).subset fun k => k.elim

/-- **The diagrams of an open book at one height** carry the classes on their distinguished
generators to each other. -/
theorem IsStripBook.carriesClasses (hB : IsStripBook o T ρ δ F) (hw : w ∈ openPage L ρ)
    (hc : |c| < 1 / 4) {s : Manifold.VectorFieldClass (𝓡 3) M}
    {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {H H' : ℝ → M ≃ₜ M}
    {x : v.diagram.Generator} {x' : v'.diagram.Generator} (hH : IsPageTurn L ρ H)
    (hH' : IsPageTurn L ρ H') (hx : IsBookGenerator T ρ δ F H c v.diagram x)
    (hx' : IsBookGenerator T ρ δ F H' c v'.diagram x') : CarriesClasses v {x} v' {x'} := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact carriesClasses_of_forall_eq fun y _ =>
      hx'.eq_of_subsingleton hH' (fun i => i.elim0) (fun i => i.elim0) y
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨r, hr, hwr, β, -, hQ⟩ := hB.exists_isInnerPage hw
  obtain ⟨σ, hσ, -⟩ := hQ r (Or.inl rfl) c hc
  obtain ⟨σ₁, hσ₁, -⟩ := hQ (r / 2) (Or.inr rfl) c hc
  have hmid := fun {v : FloerVertex (reversedBased o w) Flavour.hat s} {H : ℝ → M ≃ₜ M}
      {x : v.diagram.Generator} (hH : IsPageTurn L ρ H)
      (hx : IsBookGenerator T ρ δ F H c v.diagram x) =>
    hx.middles_eq hH (j := id) (by simp) (fun i hi => absurd ⟨i, rfl⟩ hi)
      (fun i hi => absurd ⟨i, rfl⟩ hi) fun k => (hσ.isStripChange k).apply_half
  have h := hB.related_of_isInnerPage hB hr hwr hσ hσ (fun _ _ _ => rfl) hσ₁ hσ₁
    (Eventually.of_forall fun _ => rfl) followsPage hH hH' hx hx'
  rw [hmid hH hx, hmid hH' hx'] at h
  exact h.1

/-- An open book shares its classes with itself. -/
theorem IsStripBook.shareClasses_refl (hB : IsStripBook o T ρ δ F) (hw : w ∈ openPage L ρ) :
    ShareClasses o w T ρ δ F T ρ δ F :=
  Eventually.of_forall fun _ hc _ _ _ _ _ _ _ hH hH' hx hx' =>
    ⟨hB.carriesClasses hw hc hH hH' hx hx', hB.carriesClasses hw hc hH' hH hx' hx⟩

/-- **One strip more.**  Open books share their classes with the books that have one strip more. -/
theorem AddsStrip.shareClasses {F' : Fin (d + 1) → ℝ × ℝ → M} (h : AddsStrip o w T ρ F T' ρ' F')
    (hB : IsStripBook o T ρ δ F) (hB' : IsStripBook o T' ρ' δ' F') (hw' : w ∈ openPage L' ρ')
    (hwF' : ∀ i, w ∉ F' i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ShareClasses o w T ρ δ F T' ρ' δ' F' := by
  obtain ⟨r, hr, hwr, hρ, hQ⟩ := h.exists_isInnerPage
  obtain ⟨H₀, hH₀, hone⟩ := h.exists_isTurnedBook
  have hrange : ∀ i ∉ range (Fin.castSucc : Fin d → Fin (d + 1)), i = Fin.last d := fun i hi =>
    (Fin.eq_castSucc_or_eq_last i).resolve_left fun ⟨k, hk⟩ => hi ⟨k, hk.symm⟩
  filter_upwards [hB'.ae_exists_vertex hH₀.map_add hH₀.isPageTurn hH₀.turn_tube ⟨hw', fun h => by
    obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
    exact hwF' i ⟨p, ⟨hp.1, Icc_subset_Icc (by norm_num) (by norm_num) hp.2⟩, he⟩⟩] with c hc
  intro hc4 τ v v' H H' x x' hH hH' hx hx'
  obtain ⟨v₀, x₀, hx₀⟩ := hc hc4 τ
  have hadd : ∀ x, H₀ (2 * π) x = H₀ π (H₀ π x) := fun x => by rw [two_mul, hH₀.map_add]
  suffices h0 : CarriesClasses v {x} v₀ {x₀} ∧ CarriesClasses v₀ {x₀} v {x} from
    ⟨h0.1.trans (hB'.carriesClasses hw' hc4 hH₀.isPageTurn hH' hx₀ hx'),
      (hB'.carriesClasses hw' hc4 hH' hH₀.isPageTurn hx' hx₀).trans h0.2⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨carriesClasses_of_forall_eq fun y _ => hx₀.eq_of_subsingleton hH₀.isPageTurn
      (fun _ => hadd) (fun i => Subsingleton.elim (Fin.last 0) i ▸ hone c hc4) y,
      carriesClasses_of_forall_eq fun y _ =>
        hx.eq_of_subsingleton hH (fun i => i.elim0) (fun i => i.elim0) y⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨σ, hσ, hσ', hG⟩ := hQ r (Or.inl rfl) c hc4
  obtain ⟨σ₁, hσ₁, hσ₁', -⟩ := hQ (r / 2) (Or.inr rfl) c hc4
  have h0 := hB.related_of_isInnerPage hB' hr hwr hσ hσ' hG hσ₁ hσ₁' hρ followsPage hH
    hH₀.isPageTurn hx hx₀
  have h1 := hx.middles_eq hH (j := id) (by simp) (fun i hi => absurd ⟨i, rfl⟩ hi)
    (fun i hi => absurd ⟨i, rfl⟩ hi) fun k => (hσ.isStripChange k).apply_half
  have h2 := hx₀.middles_eq hH₀.isPageTurn (j := Fin.castSucc)
    (fun i hi k hk => (hrange i hi).trans (hrange k hk).symm) (fun _ _ => hadd)
    (fun i hi => hrange i hi ▸ hone c hc4) fun k => (hσ.isStripChange k).apply_half
  have hmid : (1 / 2 : ℂ) ∈ Contact.closedStrip := by norm_num [Contact.closedStrip]
  simp only [middles, hG _ hmid] at h2
  rwa [h1, show middles v₀.diagram (fun k => innerStrip (contactStrip c (F (id k))) (σ k)) = {x₀}
    from h2] at h0

/-- **Half twists** lead to an open book with the same classes. -/
theorem HalfTwists.shareClasses (h : HalfTwists o w T ρ δ F T' ρ' δ' F')
    (hB : IsStripBook o T ρ δ F) (hw : w ∈ openPage L ρ) :
    ShareClasses o w T ρ δ F T' ρ' δ' F' := by
  induction h with
  | refl => exact hB.shareClasses_refl hw
  | head h hB₁ hw₁ hwF₁ _ ih =>
    exact (h.shareClasses hB hB₁ hw₁ hwF₁).trans (ih hB₁ hw₁) hB₁ hw₁ hwF₁

/-- **Half twists and the classes of open books.**  After a half twist in a box off the strips and
off a closed part `A` of the page an open book has one strip more, and it shares its classes with
the old book. -/
theorem IsStripBook.exists_shareClasses (hB : IsStripBook o T ρ δ F) (hw : w ∈ openPage L ρ)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) :
    ∃ A ⊆ openPage L ρ, IsClosed A ∧ w ∈ A ∧ ∀ {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε θ : ℝ} {χ a : ℝ → ℝ},
      IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s → IsTwistBox o s Φ ε →
      IsTwist 1 ε χ a → |θ| + ε < Real.pi → Disjoint A (Φ '' box ε) →
      (∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∉ Φ '' box ε) →
      ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ) (δ' : ℝ)
        (F' : Fin (d + 1) → ℝ × ℝ → M), L'.carrier = {x | twist χ a s Φ ε x = 0} ∧
        ρ' = (pageFunction θ fun x => twist χ a s Φ ε x / (‖twist χ a s Φ ε x‖ : ℂ)) ∧
        IsStripBook o T' ρ' δ' F' ∧ w ∈ openPage L' ρ' ∧
        IsTwistStrip Φ ε θ a (F' (Fin.last d)) ∧ AddsStrip o w T ρ F T' ρ' F' ∧
        ShareClasses o w T ρ δ F T' ρ' δ' F' := by
  obtain ⟨r, hr, hwr, β, hβ, hQ⟩ := hB.exists_isInnerPage hw
  have hsub : tubePage T ρ r ⊆ tubePage T ρ (r / 2) :=
    sdiff_subset_sdiff_right (monotone_thickLink (by linarith [hr.1]))
  obtain ⟨σ₀, hσ₀, -⟩ := hQ (r / 2) (Or.inr rfl) 0 (by norm_num)
  refine ⟨closure (tubePage T ρ (r / 2)), hσ₀.closure_subset, isClosed_closure,
    subset_closure (hsub hwr), fun {s Φ ε θ χ a} hs hΦ h hθ hA hF => ?_⟩
  obtain ⟨n', L', T', ρ', H₀, F', q, hL', hρ', hB', hH₀, hq, hF', hlast, hone⟩ :=
    hB.exists_halfTwist hs hΦ h hθ hF hβ.1 hβ.2
  have hcore : ∀ x ∈ closure (tubePage T ρ (r / 2)), x ∉ Φ '' twistCore ε := fun x hx hx' =>
    disjoint_left.1 hA hx (image_mono (twistCore_subset_box hΦ.pos) hx')
  have hρA : ∀ x ∈ closure (tubePage T ρ (r / 2)), ρ' x = ρ x := fun x hx =>
    hρ' ▸ hΦ.angle_eq h hs (hcore x hx) (hσ₀.closure_subset hx).2
  have hwA := subset_closure (hsub hwr)
  have hw' : w ∈ openPage L' ρ' := by
    refine ⟨(hρA w hwA).trans hw.1, fun hwL => hw.2 ((hs.eq_zero_iff w).1 ?_)⟩
    rw [← hΦ.twist_of_notMem h (hcore w hwA)]
    exact hL'.le hwL
  have hρ : ∀ᶠ x in 𝓝ˢ (closure (tubePage T ρ (r / 2))), ρ' x = ρ x := by
    have hO := hΦ.isClosed_image_twistCore.isOpen_compl.inter L.isClosed_carrier.isOpen_compl
    exact Filter.mem_of_superset (hO.mem_nhdsSet.2 fun x hx => ⟨hcore x hx,
      (hσ₀.closure_subset hx).2⟩) fun x hx => hρ' ▸ hΦ.angle_eq h hs hx.1 hx.2
  have hadd : AddsStrip o w T ρ F T' ρ' F' := by
    refine ⟨fun i => ⟨q i, (hq i).1.continuous, (hq i).2.1, (hq i).2.2.1, (hq i).2.2.2.1,
      (hq i).2.2.2.2 _ ⟨by linarith [hβ.2], by linarith [hβ.2]⟩, hF' i⟩,
      ⟨r, hr, hwr, hρ, fun r' hr' c hc => ?_⟩, H₀, hH₀, hone⟩
    obtain ⟨σ, hσ, hσβ⟩ := hQ r' hr' c hc
    have hr'' : tubePage T ρ r' ⊆ tubePage T ρ (r / 2) := by
      rcases hr' with rfl | rfl
      exacts [hsub, Subset.rfl]
    exact ⟨σ, hσ, hρ' ▸ hσ.of_halfTwist hc hσβ hs hΦ h hθ (hA.mono_left (closure_mono hr'')) hL'
      (Fin.castSucc_injective d) (fun i => (hq i).2) (fun i p _ => hF' i p) fun i hi p hp => by
        obtain rfl : i = Fin.last d := (Fin.eq_castSucc_or_eq_last i).resolve_left
          fun ⟨k, hk⟩ => hi ⟨k, hk.symm⟩
        exact hlast.mem_image p hp⟩
  exact ⟨n', L', T', ρ', β / 2, F', hL', hρ', hB', hw', hlast, hadd, hadd.shareClasses hB hB' hw' <|
    Fin.lastCases (fun ⟨p, hp, he⟩ => disjoint_left.1 hA hwA (he ▸ hlast.mem_image p hp)) fun i =>
      hadd.image_castSucc i (Icc (-1) 1) ▸ hwF i⟩

end FurtherProofs.ContactClass
