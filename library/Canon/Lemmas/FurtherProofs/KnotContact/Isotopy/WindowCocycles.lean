/-
Cocycles on the mixed chords with lengths in a window.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LinearParts
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepTriples

/-!
# Windows of lengths

The differential does not lengthen chords.  If all pure chords are longer than `L₂`, then the mixed
chords with lengths from `L₁` to `L₂` have a differential of their own, that of the words with one
letter.  Whether its lowest cohomology vanishes does not change in a small step that moves no length
of a mixed chord over `L₁` or `L₂`.

## Main definitions

* `KnotContact.IsWindowCocycle C L₁ L₂ φ`: the function `φ` is a cocycle in the window.
* `KnotContact.LinkChoices.IsWindowTrivial D A L₁ L₂`: there are no other cocycles than zero.

## Main results

* `KnotContact.Cobordism.IsSmallStep.isWindowTrivial`: small steps keep windows trivial.
-/

open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

section Chords

variable {K : SpaceKnot} {p : Space}

/-- A mixed chord of the lowest degree: `0` to the knot, `1` from it. -/
def LinkChord.IsLowest (c : LinkChord K p) : Prop :=
  c.IsToKnot ∧ c.degree = 0 ∨ c.IsFromKnot ∧ c.degree = 1

/-- A mixed chord shorter than `L`. -/
def LinkChord.IsBelow (L : ℝ) (c : LinkChord K p) : Prop :=
  ¬ c.IsPure ∧ c.length < L

/-- The function `φ` of the mixed chords of lowest degree with lengths from `L₁` to `L₂` vanishes on
the differentials of shorter chords than `L₂`, up to products. -/
structure IsWindowCocycle {A : Type} [CommRing A] {𝒟 : DiscKind (LinkChord K p) (LinkChord K p)}
    (C : 𝒟.Count) (L₁ L₂ : ℝ) (φ : LinkChord K p → A) : Prop where
  support : ∀ c, φ c ≠ 0 → c.IsLowest ∧ c.IsBelow L₂ ∧ ¬ c.IsBelow L₁
  value : ∀ c, c.IsBelow L₂ → linearWords φ (C.toDiscCount.value c) = 0

/-- The mixed chords are those with just one end on the torus. -/
theorem LinkChord.isPure_iff_of_mem_iff {c : LinkChord K p} :
    c.IsPure ↔ (c.finish ∈ unitConormal K ↔ c.start ∈ unitConormal K) := by
  have := c.start_mem_or_finish_mem
  exact ⟨fun h => iff_of_true h.2 h.1, fun h => ⟨by tauto, by tauto⟩⟩

/-- The mixed chords of lowest degree, by their degrees and ends. -/
theorem LinkChord.isLowest_iff {c : LinkChord K p} (h : ¬ c.IsPure) :
    c.IsLowest ↔ c.degree = 0 ∨ c.degree = 1 ∧ c.finish ∉ unitConormal K := by
  refine ⟨fun h1 => h1.imp (·.2) fun h1 => ⟨h1.2, fun h2 => h ⟨h1.1.1, h2⟩⟩, fun h1 => ?_⟩
  refine h1.imp (fun h1 => ⟨?_, h1⟩) fun h1 => ⟨isFromKnot_of_notMem h1.2, h1.1⟩
  have h2 : c.finish ∈ unitConormal K := by
    by_contra h2
    exact (degree_pos_of_notMem h2).ne' h1
  exact isToKnot_of_notMem fun h3 => h ⟨h3, h2⟩

end Chords

/-- There are no cocycles in the window from `L₁` to `L₂`, for any choices. -/
def LinkChoices.IsWindowTrivial {K : SpaceKnot} (D : LinkChoices K) (A : Type) [CommRing A]
    (L₁ L₂ : ℝ) : Prop :=
  ∀ M, D.IsChoice M → ∀ (C : (M.kind D.acs).Count) (φ : LinkChord K D.point → A),
    IsWindowCocycle C L₁ L₂ φ → φ = 0

namespace DiscKind.Count.HasPathWords

variable {K : SpaceKnot} {p : Space} {X : Type} {𝒟 : DiscKind X (LinkChord K p)} {C : 𝒟.Count}
  {s t : X → Prop} {deg : X → ℕ} {n : ℕ} {a : X}

/-- The words between the two components have letters. -/
theorem arity_pos (h : C.HasPathWords s t deg n) (ha : ¬(s a ↔ t a)) (i : C.toDiscCount.disc a) :
    0 < C.toDiscCount.arity i := by
  by_cases hs : s a
  · obtain ⟨k, -⟩ := h.exists_last hs (by tauto) i
    exact k.pos
  · obtain ⟨k, -⟩ := h.exists_first hs (by tauto) i
    exact k.pos

/-- A word with one letter has a letter of its kind. -/
theorem of_arity_eq_one (h : C.HasPathWords s t deg n) {i : C.index a}
    (hi : 𝒟.arity (C.disc i) = 1) (j) : ((𝒟.chord (C.disc i) j).finish ∈ unitConormal K ↔ s a) ∧
      ((𝒟.chord (C.disc i) j).start ∈ unitConormal K ↔ t a) ∧
        (𝒟.chord (C.disc i) j).degree + n = deg a := by
  obtain ⟨h1, h2, -⟩ := h a i
  generalize C.arc i = β at h1
  generalize 𝒟.chord (C.disc i) = b at h1 h2 j
  generalize 𝒟.arity (C.disc i) = m at hi β b h1 h2 j
  subst hi
  obtain rfl := Subsingleton.elim j 0
  refine ⟨iff_of_eq (congrFun h1.1 0).symm, (h1.start_mem_iff 0).trans ?_, by simpa using h2⟩
  rw [show (Fin.succ 0 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]

end DiscKind.Count.HasPathWords

namespace Cobordism.IsSmallStep

variable {K₀ K₁ : SpaceKnot} {D₀ : LinkChoices K₀} {D₁ : LinkChoices K₁}
  {C : Cobordism K₀ D₀.point D₀.acs K₁ D₁.point D₁.acs} {I Q₀ Q₁ : Type}
  {e₀ : I ⊕ (Q₀ ⊕ Q₀) ≃ LinkChord K₀ D₀.point} {e₁ : I ⊕ (Q₁ ⊕ Q₁) ≃ LinkChord K₁ D₁.point}
  {w₀ : I ⊕ Q₀ → ℕ} {w₁ : I ⊕ Q₁ → ℕ} {A : Type} [CommRing A] {L₁ L₂ : ℝ}

/-- **Small steps keep windows trivial**, if the ranks see which mixed chords are shorter than the
two lengths. -/
theorem isWindowTrivial (h : C.IsSmallStep e₀ e₁ w₀ w₁)
    (hw : ∀ L, L = L₁ ∨ L = L₂ → ∀ x y : LinkChord K₀ D₀.point ⊕ LinkChord K₁ D₁.point,
      x.elim (fun c => w₀ (pairName e₀ c)) (fun c => w₁ (pairName e₁ c)) ≤
        y.elim (fun c => w₀ (pairName e₀ c)) (fun c => w₁ (pairName e₁ c)) →
      y.elim (LinkChord.IsBelow L) (LinkChord.IsBelow L) →
        x.elim (LinkChord.IsBelow L) (LinkChord.IsBelow L))
    (hD : D₁.IsWindowTrivial A L₁ L₂) : D₀.IsWindowTrivial A L₁ L₂ := by
  classical
  intro M₀ hM₀ C₀ φ hφ
  obtain ⟨M₁, hM₁⟩ := D₁.exists_isChoice
  obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ := LinkCoordinates.exists_pullBack M₀.coordinates M₁.coordinates
    C.map_knot C.map_point h.norm_fderiv_sub_le
  have hC := h.isGenericProduct hM₁ hM₀ ⟨hτ₁, hτ₂, hτ₃⟩
  obtain ⟨C₁⟩ := hM₁.isGeneric.nonempty_count
  obtain ⟨F⟩ := hC.nonempty_count
  have hF := hC.toIsGeneric.wordHom_value_eq (C₁ := C₁) (F := F) (C₀ := C₀)
  have hwF := hC.hasPathWords hM₀.exponent_eq F
  -- the letters are not longer
  have hlead (i : I) : F.HasLeadingDisc (fun c => w₀ (pairName e₀ c)) (e₁ (.inl i))
      (e₀ (.inl i)) := by
    have h1 := h.hasLeadingDisc hM₀.isGeneric.injective F (hM₁.isGeneric.chord_eq (e₁ (.inl i)))
      (hM₀.isGeneric.chord_eq _)
    simp only [hM₀.isGeneric.chord_eq] at h1
    exact h1
  have hlF (x) (k : F.index x) (j) : w₀ (pairName e₀ ((C.countKind M₁ M₀ τ).chord (F.disc k) j)) ≤
      w₁ (pairName e₁ x) := by
    obtain ⟨i | q, rfl⟩ := e₁.surjective x
    · have h2 : w₀ (pairName e₀ (e₀ (.inl i))) = w₁ (pairName e₁ (e₁ (.inl i))) := by
        simp [pairName, h.rank_eq]
      obtain ⟨k', ⟨-, h3⟩, h4⟩ := hlead i
      by_cases hk : k = k'
      · subst hk
        rw [h3 j, h2]
      · exact (h4 k hk j).le.trans_eq h2
    · have h1 := h.rank_lt F (hM₁.isGeneric.chord_eq (e₁ (.inr q))) k j
      simp only [hM₀.isGeneric.chord_eq, hM₁.isGeneric.chord_eq] at h1
      exact h1.le
  have hl₁ (x) (k : C₁.index x) (j) :
      w₁ (pairName e₁ ((M₁.kind D₁.acs).chord (C₁.disc k) j)) ≤ w₁ (pairName e₁ x) := by
    obtain h1 | ⟨q, h1, h2, h3, h4⟩ :=
      h.upper_short.lt_or_isStrip_disc h.upper hM₁.isGeneric.chord_eq C₁ k
    · exact (h1 j).le
    · have h5 : (C₁.disc k).1.chord j = (M₁.kind D₁.acs).chord (C₁.disc k) j :=
        ((C₁.disc k).2.2.2 j).2.trans (hM₁.isGeneric.chord_eq _)
      rw [← h5, (h4 j).1, h1]
      simp [pairName]
  have hw₀ {x y} (hxy : w₀ (pairName e₀ x) ≤ w₀ (pairName e₀ y)) {L} (hL : L = L₁ ∨ L = L₂)
      (hy : y.IsBelow L) : x.IsBelow L := hw L hL (.inl x) (.inl y) hxy hy
  have hw₁ {x y} (hxy : w₁ (pairName e₁ x) ≤ w₁ (pairName e₁ y)) {L} (hL : L = L₁ ∨ L = L₂)
      (hy : y.IsBelow L) : x.IsBelow L := hw L hL (.inr x) (.inr y) hxy hy
  have hw₀₁ {x y} (hxy : w₀ (pairName e₀ x) ≤ w₁ (pairName e₁ y)) {L} (hL : L = L₁ ∨ L = L₂)
      (hy : y.IsBelow L) : x.IsBelow L := hw L hL (.inl x) (.inr y) hxy hy
  have hw₁₀ {x y} (hxy : w₁ (pairName e₁ x) ≤ w₀ (pairName e₀ y)) {L} (hL : L = L₁ ∨ L = L₂)
      (hy : y.IsBelow L) : x.IsBelow L := hw L hL (.inr x) (.inl y) hxy hy
  let ψ (x : LinkChord K₁ D₁.point) : A :=
    if x.IsBelow L₂ then (linearWords φ (F.toDiscCount.value x)).snd else 0
  have hψ {x} (hx : x.IsBelow L₂) :
      linearWords φ (F.toDiscCount.value x) = TrivSqZeroExt.inr (ψ x) := by
    refine TrivSqZeroExt.ext ?_ (if_pos hx).symm
    exact DiscCount.fst_linearWords_value
      (hwF.arity_pos fun h1 => hx.1 (LinkChord.isPure_iff_of_mem_iff.2 h1))
  have hcoc : IsWindowCocycle C₁ L₁ L₂ ψ := by
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have hc₂ : c.IsBelow L₂ := by
        by_contra h1
        exact hc (if_neg h1)
      obtain ⟨k, hk : (C.countKind M₁ M₀ τ).arity (F.disc k) = 1, hk'⟩ :=
        DiscCount.exists_of_snd_linearWords_value
          (φ := φ) (C := F.toDiscCount) (a := c) (by rwa [← show ψ c = _ from if_pos hc₂])
      have hpos : 0 < (C.countKind M₁ M₀ τ).arity (F.disc k) := hk ▸ one_pos
      obtain ⟨h1, h2, h3⟩ := hφ.support _ (hk' ⟨0, hpos⟩)
      obtain ⟨h4, -, h6⟩ := hwF.of_arity_eq_one hk ⟨0, hpos⟩
      refine ⟨(LinkChord.isLowest_iff hc₂.1).2 ?_, hc₂, fun h7 =>
        h3 (hw₀₁ (hlF _ _ _) (.inl rfl) h7)⟩
      rw [← h4, ← h6]
      exact (LinkChord.isLowest_iff h2.1).1 h1
    · have h1 (k : C₁.toDiscCount.disc c) (j) :
          linearWords φ (F.toDiscCount.value (C₁.toDiscCount.chord k j)) =
            TrivSqZeroExt.inr (ψ (C₁.toDiscCount.chord k j)) :=
        hψ (hw₁ (hl₁ c k j) (.inr rfl) hc)
      refine (C₁.toDiscCount.evalWords_wordHom_value F.toDiscCount.value h1).symm.trans ?_
      rw [hF]
      exact F.toDiscCount.evalWords_wordDer_value _ _ fun k j =>
        hφ.value _ (hw₀₁ (hlF c k j) (.inr rfl) hc)
  have hψ0 := hD M₁ hM₁ C₁ ψ hcoc
  funext y
  induction hn : w₀ (pairName e₀ y) using Nat.strong_induction_on generalizing y with
  | _ n ih =>
  subst hn
  by_contra hy
  obtain ⟨h1, h2, h3⟩ := hφ.support y hy
  obtain ⟨i | q | q, rfl⟩ := e₀.surjective y
  · refine hy ((hlead i).eq_zero_of_linearWords (fun x hx => ih _ hx _ rfl) ?_)
    have h4 : (e₁ (.inl i)).IsBelow L₂ :=
      hw₁₀ (by simp [pairName, h.rank_eq]) (.inr rfl) h2
    rw [hψ h4, hψ0]
    rfl
  · obtain ⟨k, ⟨hk, hk'⟩, -⟩ := h.lower.hasLeadingDisc h.lower_short D₀.isRegular.notMem
      hM₀.isGeneric.chord_eq C₀ q
    obtain ⟨h4, -, h5⟩ := (hM₀.isGeneric.hasPathWords hM₀.exponent_eq C₀).of_arity_eq_one hk
      ⟨0, hk ▸ one_pos⟩
    rw [hk'] at h4 h5
    obtain h1 | h1 := (LinkChord.isLowest_iff h2.1).1 h1
    · omega
    · have := LinkChord.degree_pos_of_notMem fun h6 => h1.2 (h4.1 h6)
      omega
  · refine hy ((h.lower.hasLeadingDisc h.lower_short D₀.isRegular.notMem hM₀.isGeneric.chord_eq C₀
      q).eq_zero_of_linearWords (fun x hx => ih _ hx _ rfl) ?_)
    rw [hφ.value _ (hw₀ (by simp [pairName]) (.inr rfl) h2)]
    rfl

end Cobordism.IsSmallStep

end KnotContact

end
