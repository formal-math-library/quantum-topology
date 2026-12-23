/-
Plats of four strands under nested maxima and plat closures.
-/
import Canon.Bridge.Proofs.Braid.Pure
import Canon.Lemmas.Checks.CodeMoves.Reidemeister
import Canon.Lemmas.Checks.PlatPicture
import Canon.Lemmas.Links3.Proofs.Tangle.SlicedCode
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandReversal
import Canon.Published3.Braid.PlatClosureOf

/-!
# Plats of four strands

`Canon.SlicedTangle.IsPlatOf` draws a plat of a braid on four strands under two nested maxima, and
above two minima that are nested or side by side. The official plat closure joins neighbouring
strands, so its maxima and minima are side by side. Two nested arcs are two arcs side by side and
two crossings, hence a knot has a plat of the first kind exactly when it is the official plat
closure of the braid with these crossings.

## Main results

* `Published3.Links.FourStrandPlat.exists_isDiagramOf_platClosure_iff`: the plat closure of a word
  on four strands as a sliced word.
* `Published3.Links.FourStrandPlat.isPlatOf_iff`
-/

open Canon Canon.SlicedTangle Canon.UnorientedWord Diagram Diagram.Sliced Checks.PlatPicture
open scoped Manifold

namespace Published3.Links.FourStrandPlat

open SlicedCode Generator

variable {K : Canon.Knot}

/-- The slices of the picture of a plat closure, from the bottom. -/
theorem slices_platRows (w : BraidWord 4) :
    (wordPieces 0 (platRows 2 w)).flatMap pieceSlices =
      [⟨0, .cup, 0⟩, ⟨0, .cup, 2⟩] ++ (letters w ++ [⟨2, .cap, 0⟩, ⟨0, .cap, 0⟩]) := by
  have key : ∀ (w : BraidWord 4) (j : ℕ),
      (wordPieces j (w.map (letterRow 2) ++ [List.replicate 2 .min])).flatMap pieceSlices =
        [⟨0, .cup, 0⟩, ⟨0, .cup, 2⟩] ++ letters w := by
    intro w
    induction w with
    | nil => exact fun j => rfl
    | cons x w ih =>
      intro j
      rw [List.map_cons, List.cons_append, wordPieces, List.flatMap_append, ih, letterRow,
        FoamCat.sliceRow, slices_rowPieces, letters, List.append_assoc]
      obtain ⟨i, _ | _⟩ := x <;>
        simp [pieceSlices, FoamCat.crossPiece, Piece.leftPoints, Piece.rightPoints, simpleEnds,
          Elementary.ends]
  rw [platRows, wordPieces, List.flatMap_append, key, List.append_assoc]
  rfl

/-- The order of two minima, and of two maxima, side by side does not matter. -/
theorem samePicture_closeWord (w : BraidWord 4) :
    SamePicture ([⟨0, .cup, 0⟩, ⟨0, .cup, 2⟩] ++ (letters w ++ [⟨2, .cap, 0⟩, ⟨0, .cap, 0⟩]))
      (closeWord (platOf w)) := by
  refine SamePicture.of_threads (by simp [closeWord, closeCaps, platOf, sideCups, flags]) ?_
  intro K _ _ C hC
  have hC' : C.length = (flags (letters w)).length := by simpa [flags] using hC
  have caps : ∀ M : List K, M.length = 4 → threads [⟨2, .cap, 0⟩, ⟨0, .cap, 0⟩] [] M =
      threads closeCaps [] M := fun M hM => by
    match M, hM with
    | [a, b, c, d], _ =>
      rw [threads_closeCaps]
      simp only [threads]
      by_cases h₁ : d = c
      · subst h₁
        by_cases h₂ : b = a
        · subst h₂
          simp
        · simp [h₂, Ne.symm h₂]
      · simp [h₁, Ne.symm h₁]
  have mid : ∀ M : List K, M.length = 4 →
      threads (letters w ++ [⟨2, .cap, 0⟩, ⟨0, .cap, 0⟩]) C M =
        threads (letters w ++ closeCaps) C M := fun M hM => by
    rw [← List.append_nil C, threads_append _ _ _ _ _ hC', threads_append _ _ _ _ _ hC']
    exact Multiset.bind_congr fun N hN => caps N (length_of_mem_threads (isPath_letters w) hN hM)
  rw [closeWord, platOf, List.append_assoc]
  simp only [sideCups, List.cons_append, List.nil_append, threads]
  simp
  rw [Multiset.bind_bind]
  exact Multiset.bind_congr fun x _ => Multiset.bind_congr fun y _ => mid _ rfl

/-- **The plat closure of a word on four strands**, with some directions, is a diagram of a link
exactly when the link is drawn by the word between minima and maxima side by side. -/
theorem exists_isDiagramOf_platClosure_iff {k : ℕ} (w : BraidWord 4)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k) :
    (∃ o : (_root_.Braid.platClosure 2 w).Orientation,
      (_root_.Braid.platClosure 2 w).IsDiagramOf o L) ↔
        Draws (closeWord (platOf w)) L.toPeriodOne := by
  have hs := isSliced_platRows (n := 2) w
  refine (Checks.CodeMoves.exists_isDiagramOf_iff_of_iso (iso_platClosure 2 w)).symm.trans
    ((draws_iff hs).symm.trans ?_)
  rw [slices_platRows]
  exact (same_of_samePicture
    (slices_platRows w ▸ isPath_slices (isPieceChain_wordPieces _ 0 0 0 hs))
    (isPath_closeWord (isPath_platOf w)) (samePicture_closeWord w)).draws _

/-- Reversing all strands of a closed sliced diagram reverses its code. -/
theorem isIso_reverse_redirect (d : SlicedTangle Unit (NoCoupon Unit) [] []) :
    d.linkDiagram.reverse.IsIso (d.redirect id fun _ => true).linkDiagram := by
  obtain ⟨e, -, hfree, hsign, hedge⟩ := linkDiagram_redirect id (fun _ => true) d (fun _ => ())
    (fun _ => ()) fun c => List.getElem?_eq_getElem (by rw [d.length_crossingLabels]; exact c.2)
  refine ⟨hfree, e, fun c => (hsign c).trans (by simp; rfl), fun x => ?_⟩
  have h := hedge (x.1, x.2 + 2)
  simp only [if_true, show ∀ s : Fin 4, s + 2 + 2 = s by decide] at h
  refine Eq.trans ?_ h.symm
  erw [UnorientedDiagram.rotate_edge]
  exact Prod.ext rfl ((by decide : ∀ s : Fin 4, s - 2 = s + 2) _)

/-- A closed word draws a knot exactly when it is a word of the knot for some directions. -/
theorem draws_iff_exists_hasWord {w : List UnorientedSlice} :
    Draws w K.1 ↔ ∃ v, IsPath [] v [] ∧ forget v = w ∧ K.HasWord v := by
  constructor
  · rintro ⟨d, L, rfl, hd, hL⟩
    have h : d.linkDiagram.toUnorientedDiagram.Represents K.1 :=
      (UnorientedDiagram.Represents.of_linkDiagram hd
        (UnorientedDiagram.isIso_refl _)).of_isIsotopicUnoriented hL.symm
    have key : ∀ d' : SlicedTangle Unit (NoCoupon Unit) [] [], forget d'.slices = forget d.slices →
        d'.linkDiagram.Represents K.1 → ∃ v, IsPath [] v [] ∧ forget v = forget d.slices ∧
          K.HasWord v := fun d' hd' hr =>
      let ⟨v, hv, hiso⟩ := d'.exists_hasValue_linkDiagram
      ⟨d'.slices, d'.isPath, hd', _, v, hr, hv, hiso⟩
    rcases h.represents_or_represents_reverse K.2 (UnorientedDiagram.isIso_refl _) with h | h
    · exact key d rfl h
    · refine key (d.redirect id fun _ => true) (forgetDirections_redirect _ _ d) ?_
      have := h.reverse.of_isIso (isIso_reverse_redirect d)
      rwa [Link.reverse_reverse] at this
  · rintro ⟨v, hp, rfl, D, u, hD, hu, hiso⟩
    let d : SlicedTangle Unit (NoCoupon Unit) [] [] := ⟨v, hp⟩
    obtain ⟨L, hL⟩ := LinkDiagram.IsPlanar.exists_represents (isPlanar_linkDiagram d)
    obtain ⟨v', hv', hiso'⟩ := d.exists_hasValue_linkDiagram
    exact ⟨d, L, rfl, hL,
      (hD.isIsotopic_of_plainIsotopic hL hu hv' (hiso.trans hiso'.symm)).isIsotopicUnoriented⟩

/-- Two maxima side by side. -/
def sideCaps (a c : TangleEnd Unit) : CodeValue.Word :=
  [⟨[], cap a, [c, c.flip]⟩, ⟨[], cap c, []⟩]

/-- A choice of directions for two maxima side by side. -/
theorem eq_sideCaps {v : Oriented} {s : List (TangleEnd Unit)} (hp : IsPath s v [])
    (hv : forget v = closeCaps) : ∃ a c, s = [a, a.flip, c, c.flip] ∧ v = sideCaps a c := by
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = [x, y] := List.length_eq_two.1 (by
    simpa [closeCaps] using congrArg List.length hv)
  obtain ⟨rfl, hy⟩ : x.src = s ∧ y.src = x.tgt := ⟨hp.1, hp.2.1⟩
  obtain ⟨l, x, r⟩ := x
  obtain ⟨l', y, r'⟩ := y
  cases x with
  | coupon box => exact box.elim
  | crossing a b o => simp [closeCaps, Slice.forgetDirections, Generator.forgetDirections] at hv
  | cup a => simp [closeCaps, Slice.forgetDirections, Generator.forgetDirections] at hv
  | cap a =>
    cases y with
    | coupon box => exact box.elim
    | crossing b c o => simp [closeCaps, Slice.forgetDirections, Generator.forgetDirections] at hv
    | cup b => simp [closeCaps, Slice.forgetDirections, Generator.forgetDirections] at hv
    | cap c =>
      obtain ⟨⟨rfl, -⟩, rfl, rfl⟩ : (l = [] ∧ r.length = 2) ∧ l' = [] ∧ r' = [] := by
        simpa [closeCaps, Slice.forgetDirections, Generator.forgetDirections] using hv
      obtain rfl : [c, c.flip] = r := by
        simpa [Slice.src, Slice.tgt, Generator.src, Generator.tgt] using hy
      exact ⟨a, c, by simp [Slice.src, Generator.src], rfl⟩

/-- Two maxima side by side are nested ones above two crossings. -/
theorem plainIsotopic_sideCaps (a c : TangleEnd Unit) :
    PlainIsotopic [a, a.flip, c, c.flip] [] (sideCaps a c)
      (braidSlices [a, a.flip, c, c.flip] ([(0, false), (1, false)] : BraidWord 4) ++
        platCaps c a) := by
  have pc : IsPath (Coupon := NoCoupon Unit) [c, c.flip] [⟨[], cap c, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have pa : IsPath (Coupon := NoCoupon Unit) [a, a.flip] [⟨[], cap a, []⟩] [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h := ((wordIsotopic_braidWord_natural_left false [c] pa).whisker [] [c.flip]).plain
  simp [braidWord, passRight, Slice.whisker] at h
  simpa [sideCaps, braidSlices, braidEnds, swapAt, crossingAt, Slice.whisker, platCaps] using
    h.append (PlainIsotopic.refl pc)

/-- A knot is drawn by a word between minima and maxima side by side exactly when it is a plat of
the word with two more crossings, on minima side by side. -/
theorem isPlatOf_iff_draws (w : BraidWord 4) :
    IsPlatOf K (BraidGroup.ofWord ((0, false) :: (1, false) :: w : BraidWord 4)) false ↔
      Draws (closeWord (platOf w)) K.1 := by
  rw [draws_iff_exists_hasWord]
  constructor
  · intro h
    obtain ⟨a, b, a', b', he, hK⟩ := h.exists_word rfl
    have hs : (braidEnds (platEnds false a b) w).length = 4 := by simp
    simp only [braidEnds] at he
    match hd : braidEnds (platEnds false a b) w, hs with
    | [p, q, r, t], _ =>
      rw [hd] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ : r = a' ∧ p = b' ∧ q = b'.flip ∧ t = a'.flip := by
        simpa [swapAt, platEnds] using he
      have hw := isPath_braidSlices (Coupon := NoCoupon Unit) (platEnds false a b) w
      rw [hd] at hw
      have hc := plainIsotopic_sideCaps p r
      refine ⟨platCups false a b ++ (braidSlices (platEnds false a b) w ++ sideCaps p r),
        (isPath_platCups false a b).append (hw.append hc.1), ?_, hK.congr ?_⟩
      · simp only [forget, List.map_append]
        rw [show List.map _ (braidSlices _ w) = letters w from
          forget_braidSlices (length_platEnds false a b) w, closeWord, platOf, List.append_assoc]
        rfl
      · refine (PlainIsotopic.refl (isPath_platCups false a b)).append ?_
        have := (PlainIsotopic.refl hw).append hc.symm
        simpa [braidSlices, hd, braidEnds] using this
  · rintro ⟨v, hp, hv, hK⟩
    rw [closeWord, platOf, List.append_assoc] at hv
    obtain ⟨v₀, v₁₂, rfl, h₀, h₁₂⟩ := List.map_eq_append_iff.1 hv
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 h₁₂
    obtain ⟨s, p₀, hp⟩ := isPath_append_iff.1 hp
    obtain ⟨u, p₁, p₂⟩ := isPath_append_iff.1 hp
    obtain ⟨a, b, rfl, rfl⟩ := eq_platCups (h := false) p₀ h₀
    obtain ⟨rfl, rfl⟩ := eq_braidSlices (length_platEnds false a b) h₁ p₁
    obtain ⟨p, r, hs, rfl⟩ := eq_sideCaps p₂ h₂
    refine ⟨_, a, b, r, p, rfl, ?_, hK.congr ?_⟩
    · simp only [braidEnds, hs]
      rfl
    · refine (PlainIsotopic.refl (isPath_platCups false a b)).append ?_
      have := (PlainIsotopic.refl p₁).append (hs ▸ plainIsotopic_sideCaps p r)
      simpa [braidSlices, hs, braidEnds] using this

open _root_.Braid.BraidGroup (σ) in
/-- **Plats of four strands.** A knot has a plat of the braid `β` under nested maxima exactly when
it is the official plat closure of `β` with two more crossings on top and, if the minima are nested
as well, two more at the bottom. -/
theorem isPlatOf_iff {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (β : _root_.Braid.BraidGroup 4) (h : Bool) :
    IsPlatOf L.toPeriodOneKnot (Bridge.Braid.groupEquiv 4 β) h ↔
      Published3.Braid.IsPlatClosure (n := 2) (σ 1 * σ 0 * β * if h then σ 0 * σ 1 else 1) L := by
  have key : ∀ γ : _root_.Braid.BraidGroup 4, IsPlatOf L.toPeriodOneKnot
      (Bridge.Braid.groupEquiv 4 γ) false ↔
        Published3.Braid.IsPlatClosure (n := 2) (σ 1 * σ 0 * γ) L := by
    intro γ
    have hw : ∀ w : BraidWord 4, _root_.Braid.BraidGroup.mk 4 (FreeGroup.mk w) = σ 1 * σ 0 * γ →
        BraidGroup.ofWord ((0, false) :: (1, false) :: w : BraidWord 4) =
          Bridge.Braid.groupEquiv 4 γ := fun w e => by
      rw [BraidGroup.ofWord_cons, BraidGroup.ofWord_cons, ← Braid.groupEquiv_mk, e, map_mul,
        map_mul, Bridge.Braid.groupEquiv_σ, Bridge.Braid.groupEquiv_σ]
      simp only [cond_false]
      group
    constructor
    · intro hγ
      obtain ⟨w, e⟩ := BraidGroup.ofWord_surjective
        (Bridge.Braid.groupEquiv 4 (σ 1 * σ 0 * γ))
      have e' := (Bridge.Braid.groupEquiv 4).injective ((Braid.groupEquiv_mk w).trans e)
      exact ⟨w, e', (exists_isDiagramOf_platClosure_iff w L).2
        ((isPlatOf_iff_draws (K := L.toPeriodOneKnot) w).1 (hw w e' ▸ hγ))⟩
    · rintro ⟨w, e, ho⟩
      exact hw w e ▸ (isPlatOf_iff_draws (K := L.toPeriodOneKnot) w).2
        ((exists_isDiagramOf_platClosure_iff w L).1 ho)
  cases h
  · simpa using key β
  · have h := platBottomEquiv_swap_nested false L.toPeriodOneKnot
      (Bridge.Braid.groupEquiv 4 (β * σ 0))
    have e := key (β * σ 0 * σ 1)
    simp only [map_mul, Bridge.Braid.groupEquiv_σ, cond_false, mul_inv_cancel_right] at h e
    simpa [mul_assoc] using h.trans e

end Published3.Links.FourStrandPlat
