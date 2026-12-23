/-
Seams in the hole of an interaction that their strand, direction and colour determine.
-/
import Canon.Lemmas.ClarkMorrisonWalker.TableLabels
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActColour
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActSeams
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActSpherical
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.HoleCurves
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SphericalColours

/-!
# Surfaces with minimal seams that are unique

A surface with minimal seams between two states with at most one circle in the hole can be
coloured, so each of its seams joins two marks of one colour in the checkerboards of the pictures,
one at which it starts and one at which it ends, on one strand.  If for no mark there are two such
partners, the surface is the only one with minimal seams between its states.

## Main results

* `FurtherTheory.eq_of_isSpannedWithMinimalSeams`.
-/

noncomputable section

namespace FurtherTheory

open BarNatan BarNatan.ArcDiagram Diagram Diagram.PD _root_.ClarkMorrisonWalker Relation Sum
open _root_.ClarkMorrisonWalker.TableLabels (startsAt_of_isSeamPairing stateSurface_congr)

section Marks

variable {s : List Bool} (L L' : OrientedTangleDiagram s)

/-- The colour of a mark in the hole is the sign of its crossing in the checkerboards. -/
def holeColour (χ : ArcEnd (Fin L.numCrossings) (fun _ => 4) s.length → Bool)
    (χ' : ArcEnd (Fin L'.numCrossings) (fun _ => 4) s.length → Bool) : HoleMark L L' → Bool :=
  Sum.elim (fun x => crossingColour L χ x.1) fun x => crossingColour L' χ' x.1

/-- No two marks on one strand of the two glued pictures have one colour and start both, or end
both, a seam. -/
def MarksDiffer (v : L.State) (w : L'.State) : Prop :=
  ∀ χ χ', Alternates L.arcs χ → Alternates L'.arcs χ' → (∀ q, χ (inl q) = χ' (inl q)) →
    ∀ m m' x x', LiesAtDart L L' v w m x → LiesAtDart L L' v w m' x' →
      EqvGen (_root_.ClarkMorrisonWalker.StrandStep L L' v w) x x' →
      markEnters L L' m = markEnters L L' m' →
      holeColour L L' χ χ' m = holeColour L L' χ χ' m' → m = m'

variable {L L'} {v : L.State} {w : L'.State}

/-- Marks that labels of the strands and colours, given up to a change of all, tell apart. -/
theorem marksDiffer_of_label (lab : DiskPoint L L' → ℕ)
    (hlab : ∀ x y, _root_.ClarkMorrisonWalker.StrandStep L L' v w x y → lab x = lab y)
    (col : HoleMark L L' → Bool)
    (hcol : ∀ χ χ', Alternates L.arcs χ → Alternates L'.arcs χ' → (∀ q, χ (inl q) = χ' (inl q)) →
      ∃ e : Bool, ∀ m, holeColour L L' χ χ' m = (e ^^ col m))
    (hdiff : ∀ m m' x x', m ≠ m' → LiesAtDart L L' v w m x → LiesAtDart L L' v w m' x' →
      markEnters L L' m = markEnters L L' m' → col m = col m' → lab x ≠ lab x') :
    MarksDiffer L L' v w := by
  intro χ χ' hχ hχ' hends m m' x x' hx hx' hxx' hs hc
  have key : ∀ x y, EqvGen (_root_.ClarkMorrisonWalker.StrandStep L L' v w) x y →
      lab x = lab y := fun x y h => by
    induction h with
    | rel _ _ h => exact hlab _ _ h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨e, he⟩ := hcol χ χ' hχ hχ' hends
  rw [he, he] at hc
  by_contra hne
  exact hdiff m m' x x' hne hx hx' hs (Bool.xor_right_inj.1 hc) (key _ _ hxx')

end Marks

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}
  {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'}
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

/-- A function of the marks of the diagrams that is read off in the hole has at the other end of a
seam there the value of the mark there. -/
theorem apply_actMate {β : Type*}
    {Φ : RecordMark (D.composite (withActive L T) J ν hJ) a ⊕
      RecordMark (D.composite (withActive L' T) J' ν' hJ') a' → β} {φ : HoleMark L L' → β}
    (hlow : ∀ x c, x.1.1 = (holeCrossing L T).symm (inl c) → Φ (inl x) = φ (inl (c, x.2)))
    (hup : ∀ x c, x.1.1 = (holeCrossing L' T).symm (inl c) → Φ (inr x) = φ (inr (c, x.2)))
    {mate : HoleMark L L' → HoleMark L L'} {n : HoleMark L L'}
    (hn : IsPresentMark L L' (holeState L T a) (holeState L' T a') n)
    (hn' : IsPresentMark L L' (holeState L T a) (holeState L' T a') (mate n)) :
    ∃ y, Φ y = φ n ∧ Φ (actMate D T J ν hJ J' ν' hJ' mate y) = φ (mate n) := by
  have read : ∀ y k, IsPresentMark L L' (holeState L T a) (holeState L' T a') k →
      Φ (holeMarkOr D T J ν hJ J' ν' hJ' y k) = φ k := by
    rintro y (⟨c, t⟩ | ⟨c, t⟩) hk
    · rw [holeMarkOr, markAt_eq_some ((isDisorientedAt_holeCrossing D T J ν hJ c).2 hk)]
      exact hlow _ c rfl
    · rw [holeMarkOr, markAt_eq_some ((isDisorientedAt_holeCrossing D T J' ν' hJ' c).2 hk)]
      exact hup _ c rfl
  rcases n with ⟨c, t⟩ | ⟨c, t⟩
  · refine ⟨inl (⟨_, (isDisorientedAt_holeCrossing D T J ν hJ c).2 hn⟩, t), hlow _ c rfl, ?_⟩
    simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inl]
    exact read _ _ hn'
  · refine ⟨inr (⟨_, (isDisorientedAt_holeCrossing D T J' ν' hJ' c).2 hn⟩, t), hup _ c rfl, ?_⟩
    simp only [actMate, Equiv.apply_symm_apply, Sum.elim_inl]
    exact read _ _ hn'

/-- The partner of a mark in the hole, if the surface has Euler characteristic zero and the hole at
most one circle: it is on the same strand and of the same colour, and the seam ends there if it
starts at the mark. -/
theorem exists_liesAtDart_mate
    (hc : Nat.card (L.smoothing (holeState L T a)).Loop +
      Nat.card (L'.smoothing (holeState L' T a')).Loop ≤ 1) :
    ∃ χ χ', Alternates L.arcs χ ∧ Alternates L'.arcs χ' ∧ (∀ q, χ (inl q) = χ' (inl q)) ∧
      ∀ mate, StaysOnStrands L L' (holeState L T a) (holeState L' T a') mate →
        ∀ hm : IsSeamPairing (stateMate (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))),
        (stateSurface hm (ActJoin D T J ν hJ J' ν' hJ' fun _ _ => False)).eulerChar = 0 →
        ∀ n x, LiesAtDart L L' (holeState L T a) (holeState L' T a') n x →
          ∃ y, LiesAtDart L L' (holeState L T a) (holeState L' T a') (mate n) y ∧
            EqvGen (_root_.ClarkMorrisonWalker.StrandStep L L' (holeState L T a)
              (holeState L' T a')) x y ∧
            markEnters L L' (mate n) = !markEnters L L' n ∧
            holeColour L L' χ χ' (mate n) = holeColour L L' χ χ' n := by
  obtain ⟨χ, χ', τ, g, g', hL, hL', hends, hg, hg', hjoin⟩ :=
    exists_isAlternate_act D (L := L) (L' := L') T J ν hJ J' ν' hJ'
  refine ⟨χ, χ', hL, hL', hends, fun mate hs hm hχ n x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hs n x hx
  have hS := exists_markPotential _ (D.composite (withActive L T) J ν hJ).toCode.2 a
  have hT := exists_markPotential _ (D.composite (withActive L' T) J' ν' hJ').toCode.2 a'
  have hn := isPresentMark_of_liesAtDart hx
  have hn' := isPresentMark_of_liesAtDart hy
  refine ⟨y, hy, hxy, ?_, ?_⟩
  · obtain ⟨z, h₁, h₂⟩ := apply_actMate (D := D) (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
      (hJ' := hJ') (Φ := _root_.ClarkMorrisonWalker.TableLabels.startsAt)
      (φ := markEnters L L') (fun _ _ _ => rfl) (fun _ _ _ => rfl) hn hn'
    rw [← h₁, ← h₂]
    exact (startsAt_of_isSeamPairing hm).2 z
  · have low : ∀ (x : RecordMark (D.composite (withActive L T) J ν hJ) a) c,
        x.1.1 = (holeCrossing L T).symm (inl c) →
        Sum.elim (crossingColour L χ) τ (holeCrossing L T x.1.1) = crossingColour L χ c :=
      fun x c h => congrArg (Sum.elim _ τ) ((Equiv.eq_symm_apply _).1 h)
    have up : ∀ (x : RecordMark (D.composite (withActive L' T) J' ν' hJ') a') c,
        x.1.1 = (holeCrossing L' T).symm (inl c) →
        Sum.elim (crossingColour L' χ') τ (holeCrossing L' T x.1.1) = crossingColour L' χ' c :=
      fun x c h => congrArg (Sum.elim _ τ) ((Equiv.eq_symm_apply _).1 h)
    obtain ⟨z, h₁, h₂⟩ := apply_actMate (D := D) (J := J) (ν := ν) (hJ := hJ) (J' := J') (ν' := ν')
      (hJ' := hJ') (Φ := Sum.elim
        (fun x => Sum.elim (crossingColour L χ) τ (holeCrossing L T x.1.1))
        fun x => Sum.elim (crossingColour L' χ') τ (holeCrossing L' T x.1.1))
      (φ := holeColour L L' χ χ') low up hn hn'
    rw [← h₁, ← h₂]
    have hcol := (isSpherical_actSurface hm hχ hc).nonempty_colouring hS hT
    have h : Sum.elim g g' (markPoint _ true) = Sum.elim g g' (markPoint z true) :=
      congrArg (Quot.lift (Sum.elim g g') fun _ _ =>
        (staysOnPictures_actMate hs).apply_eq_of_isAlternate hm hg hg' hjoin hcol)
        (mk_markPoint_mate _ z true)
    exact Bool.xor_left_inj.1
      ((apply_markPoint hg hg' _ true).symm.trans (h.trans (apply_markPoint hg hg' z true)))

/-- **The surface with minimal seams between two states is unique** if they have at most one circle
in the hole and any two marks there on one strand differ in colour or direction. -/
theorem eq_of_isSpannedWithMinimalSeams {R : Type} [CommRing R] {ω : Rˣ}
    (hc : Nat.card (L.smoothing (holeState L T a)).Loop +
      Nat.card (L'.smoothing (holeState L' T a')).Loop ≤ 1)
    (hdiff : MarksDiffer L L' (holeState L T a) (holeState L' T a'))
    {y y' : stateObject R ω (D.composite (withActive L T) J ν hJ) a ⟶
      stateObject R ω (D.composite (withActive L' T) J' ν' hJ') a'}
    (hy : IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y)
    (hy' : IsSpannedWithMinimalSeams D T J ν hJ J' ν' hJ' a a' y') : y = y' := by
  obtain ⟨-, mate, ⟨hs, hm, hχ⟩, -, rfl⟩ := hy
  obtain ⟨-, mate', ⟨hs', hm', hχ'⟩, -, rfl⟩ := hy'
  obtain ⟨χ, χ', hL, hL', hends, key⟩ := exists_liesAtDart_mate (D := D) (J := J) (ν := ν)
    (hJ := hJ) (J' := J') (ν' := ν') (hJ' := hJ') hc
  have e : ∀ n, IsPresentMark L L' (holeState L T a) (holeState L' T a') n → mate n = mate' n := by
    intro n hn
    obtain ⟨x, hx, -⟩ := exists_liesAtDart_side hn true
    obtain ⟨z, hz, hxz, h₁, h₂⟩ := key mate hs hm hχ n x hx
    obtain ⟨z', hz', hxz', h₁', h₂'⟩ := key mate' hs' hm' hχ' n x hx
    exact hdiff χ χ' hL hL' hends _ _ z z' hz hz' (.trans _ _ _ (.symm _ _ hxz) hxz')
      (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
  have : actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a') =
      actMate D T J ν hJ J' ν' hJ' mate' := by
    funext n
    rcases n with x | x
    · rcases hh : holeCrossing L T x.1.1 with c | y <;>
        simp only [actMate, hh, Sum.elim_inl, Sum.elim_inr]
      rw [e]
      exact (isDisorientedAt_holeCrossing D T J ν hJ c).1
        (((holeCrossing L T).symm_apply_eq.2 hh.symm) ▸ x.1.2)
    · rcases hh : holeCrossing L' T x.1.1 with c | y <;>
        simp only [actMate, hh, Sum.elim_inl, Sum.elim_inr]
      rw [e]
      exact (isDisorientedAt_holeCrossing D T J' ν' hJ' c).1
        (((holeCrossing L' T).symm_apply_eq.2 hh.symm) ▸ x.1.2)
  exact congrArg DisCob.ofSurface (stateSurface_congr this hm hm' _)

end Act

end FurtherTheory
