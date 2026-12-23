/-
Half twists join the windows about the old strips over the integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SpannedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.HalfTwistStep
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.SingleMiddle

/-!
# Half twists and windows

An open book and the book after half twists have a common page.  So moves over the integers join the
families of generators with points at the middles of the old strips, at the same height.  If the
distinguished generator of the old book spans the homology on some of these windows, so does that of
the new book.

## Main results

* `FurtherProofs.ContactClass.HalfTwists.joinsWindows`: the windows are joined, and the
  distinguished generators span.
-/

open Set Function Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer OrderDual
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {n n' d d' : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
  {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'}
  {ρ' : M → ℂ} {δ' : ℝ} {F' : Fin d' → ℝ × ℝ → M} {w : M} {c : ℝ}
  {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- The middles of the strips at the height `c`, as sets with one point. -/
def stripMiddles {M κ : Type*} (F : κ → ℝ × ℝ → M) (c : ℝ) (k : κ) : Set M :=
  {F k (crossTime c, stripHeight c)}

omit [CompactSpace M] [ConnectedSpace M] in
/-- The distinguished generator has a point at the middle of each strip. -/
theorem IsBookGenerator.mem_meeting {H : ℝ → M ≃ₜ M} {D : AnalyticDiagram (-o)} {x : D.Generator}
    (h : IsBookGenerator T ρ δ F H c D x) :
    x ∈ meeting D (stripMiddles F c) := by
  obtain ⟨e, p, -, hx, hp⟩ := h
  refine fun i => ⟨p (e.symm i), ?_, by simp [hp, stripMiddles]⟩
  rw [← hx]
  exact SymmetricProductSpace.mem_points_mk.2 ⟨_, rfl⟩

omit [CompactSpace M] [ConnectedSpace M] in
/-- No other generator has a point at the middle of each strip, or of all but one whose circles
cross only once. -/
theorem IsBookGenerator.meeting_eq {κ : Type*} {H : ℝ → M ≃ₜ M} {D : AnalyticDiagram (-o)}
    {x : D.Generator} (h : IsBookGenerator T ρ δ F H c D x) (hH : IsPageTurn L ρ H)
    (hc : |c| < 1 / 4) {j : κ → Fin d} (hj : (range j)ᶜ.Subsingleton)
    (hadd : ∀ i ∉ range j, ∀ x, H (2 * π) x = H π (H π x))
    (hone : ∀ i ∉ range j, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1,
      H (2 * π) (F i (s, climb s)) ≠ F i (t, stripHeight c)) :
    meeting D (stripMiddles (F ∘ j) c) = {x} := by
  have h1 := h.middles_eq hH hj hadd hone (σ := fun _ => id) fun _ => rfl
  simp only [middles, innerStrip_half hc _ (σ := id) rfl] at h1
  exact h1

section Relation

variable (hpage : ∀ {s : Manifold.VectorFieldClass (𝓡 3) M} {κ : Type} [Nonempty κ] (Q : Set M)
    (G : κ → ℂ → M), FollowsPage Q G fun v v' : FloerVertex (reversedBased o w) Flavour.hat s =>
      JoinsWindows (windows (fun k => ({G k (1 / 2)} : Set M)) v)
        (windows (fun k => ({G k (1 / 2)} : Set M)) v'))
  (hfree : ∀ {s : Manifold.VectorFieldClass (𝓡 3) M}
    (v v' : FloerVertex (reversedBased o w) Flavour.hat s) (W W' : Fin 0 → Set M),
    JoinsWindows (windows W v) (windows W' v'))

include hpage hfree

/-- The diagrams of one open book at one height have joined windows. -/
theorem IsStripBook.joinsWindows (hB : IsStripBook o T ρ δ F) (hw : w ∈ openPage L ρ)
    (hc : |c| < 1 / 4) {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {H H' : ℝ → M ≃ₜ M}
    {x : v.diagram.Generator} {x' : v'.diagram.Generator} (hH : IsPageTurn L ρ H)
    (hH' : IsPageTurn L ρ H') (hx : IsBookGenerator T ρ δ F H c v.diagram x)
    (hx' : IsBookGenerator T ρ δ F H' c v'.diagram x') :
    JoinsWindows (windows (stripMiddles F c) v) (windows (stripMiddles F c) v') := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact hfree v v' _ _
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨r, hr, hwr, β, -, hQ⟩ := hB.exists_isInnerPage hw
  obtain ⟨σ, hσ, -⟩ := hQ r (Or.inl rfl) c hc
  obtain ⟨σ₁, hσ₁, -⟩ := hQ (r / 2) (Or.inr rfl) c hc
  have h := hB.related_of_isInnerPage hB hr hwr hσ hσ (fun _ _ _ => rfl) hσ₁ hσ₁
    (Eventually.of_forall fun _ => rfl) (hpage _ _) hH hH' hx hx'
  simp only [innerStrip_half hc _ (hσ.isStripChange _).apply_half] at h
  exact h

/-- **One strip more.**  The windows about the old strips are joined. -/
theorem AddsStrip.joinsWindows {F' : Fin (d + 1) → ℝ × ℝ → M} (h : AddsStrip o w T ρ F T' ρ' F')
    (hB : IsStripBook o T ρ δ F) (hB' : IsStripBook o T' ρ' δ' F') (hc : |c| < 1 / 4)
    {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {H H' : ℝ → M ≃ₜ M}
    {x : v.diagram.Generator} {x' : v'.diagram.Generator} (hH : IsPageTurn L ρ H)
    (hH' : IsPageTurn L' ρ' H') (hx : IsBookGenerator T ρ δ F H c v.diagram x)
    (hx' : IsBookGenerator T' ρ' δ' F' H' c v'.diagram x') :
    JoinsWindows (windows (stripMiddles F c) v) (windows (stripMiddles F c) v') := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact hfree v v' _ _
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨r, hr, hwr, hρ, hQ⟩ := h.exists_isInnerPage
  obtain ⟨σ, hσ, hσ', hG⟩ := hQ r (Or.inl rfl) c hc
  obtain ⟨σ₁, hσ₁, hσ₁', -⟩ := hQ (r / 2) (Or.inr rfl) c hc
  have h0 := hB.related_of_isInnerPage hB' hr hwr hσ hσ' hG hσ₁ hσ₁' hρ (hpage _ _) hH hH' hx hx'
  simp only [innerStrip_half hc _ (hσ.isStripChange _).apply_half] at h0
  exact h0

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] hpage hfree in
/-- The old strips have the same middles. -/
theorem AddsStrip.stripMiddles_eq {F' : Fin (d + 1) → ℝ × ℝ → M} (h : AddsStrip o w T ρ F T' ρ' F')
    (hc : |c| < 1 / 4) : stripMiddles (F' ∘ Fin.castSucc) c = stripMiddles F c := by
  obtain ⟨r, hr, -, -, hQ⟩ := h.exists_isInnerPage
  obtain ⟨σ, hσ, -, hG⟩ := hQ r (Or.inl rfl) c hc
  have hmid : (1 / 2 : ℂ) ∈ Contact.closedStrip := by norm_num [Contact.closedStrip]
  funext i
  have h1 := hG i hmid
  rw [innerStrip_half hc _ (hσ.isStripChange i).apply_half,
    innerStrip_half hc _ (hσ.isStripChange i).apply_half] at h1
  exact congrArg singleton h1

/-- **Half twists and windows.**  At almost every height the windows about the old strips are
joined, and the distinguished generator of the new book spans the homology on some of them if that
of the old book does. -/
theorem HalfTwists.joinsWindows (h : HalfTwists o w T ρ δ F T' ρ' δ' F')
    (hB : IsStripBook o T ρ δ F) (hw : w ∈ openPage L ρ) :
    ∀ᵐ c : ℝ, |c| < 1 / 4 → ∀ {s : Manifold.VectorFieldClass (𝓡 3) M}
      {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {H H' : ℝ → M ≃ₜ M}
      {x : v.diagram.Generator} {x' : v'.diagram.Generator}, IsPageTurn L ρ H →
      IsPageTurn L' ρ' H' → IsBookGenerator T ρ δ F H c v.diagram x →
      IsBookGenerator T' ρ' δ' F' H' c v'.diagram x' →
      JoinsWindows (windows (stripMiddles F c) v) (windows (stripMiddles F c) v') ∧
        ∀ {κ : Type} (j : κ → Fin d), SpansWindows (stripMiddles (F ∘ j) c) v x →
          SpansWindows (stripMiddles (F ∘ j) c) v' x' := by
  induction h with
  | refl T ρ δ F =>
    refine Eventually.of_forall fun c hc s v v' H H' x x' hH hH' hx hx' => ?_
    have h1 := hB.joinsWindows hpage hfree hw hc hH hH' hx hx'
    exact ⟨h1, fun j hj => h1.spansWindows (j := j) hj hx.mem_meeting
      (hx'.meeting_eq hH' hc (j := id) (by simp) (fun i hi => absurd ⟨i, rfl⟩ hi) fun i hi =>
        absurd ⟨i, rfl⟩ hi).subset⟩
  | @head n d n₁ n' d' L L₁ L' T ρ δ F T₁ ρ₁ δ₁ F₁ T' ρ' δ' F' h hB₁ hw₁ hwF₁ _ ih =>
    obtain ⟨H₀, hH₀, hone⟩ := h.exists_isTurnedBook
    have hrange : ∀ i ∉ range (Fin.castSucc : Fin d → Fin (d + 1)), i = Fin.last d := fun i hi =>
      (Fin.eq_castSucc_or_eq_last i).resolve_left fun ⟨k, hk⟩ => hi ⟨k, hk.symm⟩
    filter_upwards [ih hB₁ hw₁, hB₁.ae_exists_vertex hH₀.map_add hH₀.isPageTurn hH₀.turn_tube
      ⟨hw₁, fun h => by
        obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 h
        exact hwF₁ i ⟨p, ⟨hp.1, Icc_subset_Icc (by norm_num) (by norm_num) hp.2⟩, he⟩⟩]
      with c hc hc₀
    intro hc4 s v v' H H' x x' hH hH' hx hx'
    obtain ⟨v₀, x₀, hx₀⟩ := hc₀ hc4 s
    have h1 := h.joinsWindows hpage hfree hB hB₁ hc4 hH hH₀.isPageTurn hx hx₀
    obtain ⟨h2, h3⟩ := hc hc4 hH₀.isPageTurn hH' hx₀ hx'
    have hadd : ∀ x, H₀ (2 * π) x = H₀ π (H₀ π x) := fun x => by rw [two_mul, hH₀.map_add]
    have h4 := h.stripMiddles_eq hc4
    have h5 := h2.comp Fin.castSucc
    have h6 : ∀ {κ : Type} (j : κ → Fin d),
        stripMiddles (F₁ ∘ Fin.castSucc ∘ j) c = stripMiddles (F ∘ j) c := fun j =>
      funext fun k => congrFun h4 (j k)
    refine ⟨h1.trans (h4 ▸ h5), fun j hj => h6 j ▸ h3 (Fin.castSucc ∘ j) ?_⟩
    rw [h6 j]
    refine h1.spansWindows (j := j) hj hx.mem_meeting ?_
    rw [← h4]
    exact (hx₀.meeting_eq hH₀.isPageTurn hc4 (j := Fin.castSucc)
      (fun i hi k hk => (hrange i hi).trans (hrange k hk).symm)
      (fun _ _ => hadd) fun i hi => hrange i hi ▸ hone c hc4).subset

end Relation

end FurtherProofs.ContactClass

end
