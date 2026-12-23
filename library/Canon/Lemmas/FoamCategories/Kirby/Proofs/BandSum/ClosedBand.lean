/-
Framed band sums of closed words of crossings.
-/
import Canon.Lemmas.FoamCategories.Kirby.Proofs.BandSum.ClosedCable
import Canon.Lemmas.FoamCategories.Kirby.Proofs.BandSum.ShortBand
import Canon.Lyubashenko.Proofs.Contraction.LinkValue
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Trace

/-!
# Band sums at a crossing of a closed word

A closed word of crossings has a positive crossing of a strand `a` over a strand `b` of the
component `i`.  The diagram in which `i` is doubled, one letter of the grid of this crossing is left
out, and the component of `a` gets one framing turn more, is a framed band sum.

## Main results

* `FoamCat.isFramedBandSum_of_closedWord`
-/

open Canon (TangleEnd)
open Canon.SlicedTangle Canon.BraidLine
open Published2.Links.SlicedTangle (layerEquiv noCouponEquiv)

namespace FoamCat

variable {r : ℕ}

/-- A word that is isotopic to that of a framed tangle is the word of an isotopic framed tangle. -/
theorem exists_framedTangle_of_wordIsotopic {T : FramedTangle r [] []}
    {w w' : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r))))}
    (hT : T.layers = w.map (layerEquiv (.refl _) (noCouponEquiv _)))
    (h : WordIsotopic [] [] w w') : ∃ T' : FramedTangle r [] [],
      T'.layers = w'.map (layerEquiv (.refl _) (noCouponEquiv _)) ∧ T.IsFramedIsotopic T' := by
  obtain ⟨hp, hp', e⟩ := h
  obtain ⟨T', hT'⟩ := Published2.Links.SlicedTangle.exists_framedTangle (u := []) (v := []) T
    (A := w'.map (layerEquiv (.refl _) (noCouponEquiv _))) (by
      rw [hT]
      exact (Published2.Links.SlicedTangle.equivalent_iff_generated ⟨w, hp⟩ ⟨w', hp'⟩).1 e)
  refine ⟨T', hT', (Published2.Links.SlicedTangle.isFramedIsotopic_iff T T').2 ?_⟩
  have key : ∀ {T : FramedTangle r [] []}
      {w : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r))))} (hp : IsPath [] w []),
      T.layers = w.map (layerEquiv (.refl _) (noCouponEquiv _)) →
        (Published2.Links.SlicedTangle.framedTangleEquiv [] [] T).1 = ⟨w, hp⟩ := by
    intro T w hp h
    refine Canon.SlicedTangle.ext ?_
    show T.layers.map (layerEquiv (.refl _) (noCouponEquiv _)).symm = w
    simp [h, Function.comp_def]
  rw [key hp hT, key hp' hT']
  exact e

/-- The parallels when the component `i` is doubled by a strand with the end `a`: to the right of
its strand `b` if `d` holds, and to the left otherwise. -/
abbrev doubleBeside (i : Fin r) (a b : TangleStrand r) (d : Bool) :
    TangleStrand r → List (TangleStrand r) :=
  bif d then doubleRight i a b else doubleLeft i a b

variable {i : Fin r} {a b : TangleEnd (Option (Fin r))} {L l q : List (TangleEnd (Option (Fin r)))}
  {u v : List (ℕ × Bool)} {w w' : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r))))}

theorem flip_doubleBeside (d : Bool) (x : TangleEnd (Option (Fin r))) :
    doubleBeside i a b d x.flip = dualEnds (doubleBeside i a b d x) := by
  have h : ∀ c side flip, pushOffStrands i c side flip x.flip =
      dualEnds (pushOffStrands i c side flip x) := fun c side flip =>
    (isDoubling_pushOffStrands i c side flip x).1
  cases d
  · exact h _ _ _
  · exact h _ _ _

/-- At a crossing of `a` over `b` one of the two short bands leaves one letter of the grid and gives
`a` one turn more. -/
theorem exists_bandWord (d : Bool) (ha : a.1 ≠ some i) (hb : b.1 = some i) :
    ∃ m : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r)))),
      PlainIsotopic (doubleBeside i a b d a ++ doubleBeside i a b d b)
        (doubleBeside i a b d b ++ doubleBeside i a b d a) m
        (natSlices (doubleBeside i a b d a ++ doubleBeside i a b d b) [slideLetter d]) ∧
      (∀ k, selfWrithe k m = selfWrithe k (natSlices (doubleBeside i a b d a ++
        doubleBeside i a b d b) [slideLetter d]) + if a.1 = k then 1 else 0) ∧
      ∀ (A B : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r)))))
        (l q : List (TangleEnd (Option (Fin r)))) (T T' : FramedTangle r [] []),
        T.layers = (A ++ ((turnedCrossing a b true).map (Slice.whisker · l q) ++ B)).map
          (layerEquiv (.refl _) (noCouponEquiv _)) →
        T'.layers = (A.flatMap (Slice.cable (doubleBeside i a b d)) ++
          (m.map (Slice.whisker · (l.flatMap (doubleBeside i a b d))
            (q.flatMap (doubleBeside i a b d))) ++
              B.flatMap (Slice.cable (doubleBeside i a b d)))).map
          (layerEquiv (.refl _) (noCouponEquiv _)) → IsShortBandSum T T' i a.1 := by
  have hab : a.1 ≠ b.1 := hb ▸ ha
  cases d
  · have h₁ : doubleBeside i a b false a = [a] := doubleLeft_of_ne ha
    have h₂ : doubleBeside i a b false b = [a, b] := doubleLeft_self hb
    refine ⟨bandAbove a b true, ?_, fun k => ?_, fun A B l q T T' hT hT' =>
      isShortBandSum_bandAbove ha hb hT hT'⟩
    · rw [h₁, h₂]
      exact plainIsotopic_bandAbove a b true
    · rw [h₁, h₂, selfWrithe_bandAbove true hab]
      simp [natSlices, slideLetter, selfWrithe_crossing true hab]
  · have h₁ : doubleBeside i a b true a = [a] := doubleRight_of_ne ha
    have h₂ : doubleBeside i a b true b = [b, a] := doubleRight_self hb
    refine ⟨bandBelow a b true, ?_, fun k => ?_, fun A B l q T T' hT hT' =>
      isShortBandSum_bandBelow ha hb hT hT'⟩
    · rw [h₁, h₂]
      exact plainIsotopic_bandBelow a b true
    · rw [h₁, h₂, selfWrithe_bandBelow true hab]
      simp [natSlices, slideLetter, selfWrithe_crossing true hab]

/-- **A framed band sum at a crossing of a closed word.**  A diagram is isotopic to a closed word of
crossings in which `a` crosses over a strand `b` of the component `i`.  Another diagram is, without
its framing, isotopic to the closed word in which `i` is doubled by a strand that has the end `a`
next to `b` and in which one letter of the grid of that crossing is left.  If the component of `a`
has one framing turn more, then this diagram is a framed band sum of the first one. -/
theorem isFramedBandSum_of_closedWord {T T' : FramedTangle r [] []} (d : Bool)
    (ha : a.1 ≠ some i) (hb : b.1 = some i) (hu : ∀ y ∈ u, y.1 + 1 < L.length)
    (hv : ∀ y ∈ v, y.1 + 1 < (l ++ b :: a :: q).length) (hL : natEnds L u = l ++ a :: b :: q)
    (hL' : natEnds (l ++ b :: a :: q) v = L)
    (hT : T.layers = w.map (layerEquiv (.refl _) (noCouponEquiv _)))
    (hT' : T'.layers = w'.map (layerEquiv (.refl _) (noCouponEquiv _)))
    (hw : WordIsotopic [] [] w (rightClosure L (natSlices L (u ++ (l.length, true) :: v))))
    (hw' : PlainIsotopic [] [] w'
      (cabledClosure (doubleBeside i a b d) L u l a b q v [slideLetter d]))
    (hc : ColourConnected w')
    (hf : ∀ k, selfWrithe k w' =
      selfWrithe k (cabledClosure (doubleBeside i a b d) L u l a b q v [slideLetter d]) +
        if a.1 = k then 1 else 0) :
    IsFramedBandSum T T' i a.1 := by
  obtain ⟨m, hm, hmf, hS⟩ := exists_bandWord d ha hb
  have hD := flip_doubleBeside (i := i) (a := a) (b := b) d
  have hpair : doubleBeside i a b d a = [a] ∧
      doubleBeside i a b d b = bif d then [b, a] else [a, b] := by
    cases d
    exacts [⟨doubleLeft_of_ne ha, doubleLeft_self hb⟩, ⟨doubleRight_of_ne ha, doubleRight_self hb⟩]
  have hlen : ∀ y ∈ [slideLetter d], y.1 + 2 ≤
      (doubleBeside i a b d a ++ doubleBeside i a b d b).length := by
    rw [hpair.1, hpair.2]
    cases d <;> simp [slideLetter]
  have hend : natEnds (doubleBeside i a b d a ++ doubleBeside i a b d b) [slideLetter d] =
      doubleBeside i a b d b ++ doubleBeside i a b d a := by
    rw [hpair.1, hpair.2]
    cases d <;> rfl
  have hcab := wordIsotopic_cabledAt (D := doubleBeside i a b d) hu hv hL hL' hlen hend
  clear hpair
  generalize doubleBeside i a b d = D at *
  -- the two diagrams cut at the crossing
  let A : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r)))) :=
    cupsWord L ++ (natSlices L u).map (Slice.whisker · [] (dualEnds L))
  let B : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r)))) :=
    (natSlices (l ++ b :: a :: q) v).map (Slice.whisker · [] (dualEnds L)) ++ capsWord L
  have pu : IsPath (Coupon := NoCoupon (Option (Fin r))) L (natSlices L u) (l ++ a :: b :: q) :=
    hL ▸ isPath_natSlices L u
  have pv : IsPath (Coupon := NoCoupon (Option (Fin r))) (l ++ b :: a :: q)
    (natSlices (l ++ b :: a :: q) v) L := by
    simpa only [hL'] using isPath_natSlices (l ++ b :: a :: q) v
  have h₁ : WordIsotopic [] [] (rightClosure L (natSlices L (u ++ (l.length, true) :: v)))
      (A ++ ((turnedCrossing a b true).map (Slice.whisker · l (q ++ dualEnds L)) ++ B)) := by
    have h := (((wordIsotopic_turnedCrossing a b true).whisker l q).symm.cast
      (s' := l ++ a :: b :: q) (t' := l ++ b :: a :: q) (by simp) (by simp)).appendRight pv
        |>.appendLeft pu |>.rightClosure
    refine (WordIsotopic.of_eq h.isPath_left ?_).symm.trans (h.trans (.of_eq h.isPath_right ?_))
    · rw [natSlices_append, hL]
      simp [natSlices, Slice.whisker]
    · simp [rightClosure, A, B, Slice.whisker]
  have key : ∀ m : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r)))),
      A.flatMap (Slice.cable D) ++
        (m.map (Slice.whisker · (l.flatMap D) ((q ++ dualEnds L).flatMap D)) ++
          B.flatMap (Slice.cable D)) =
        rightClosure (L.flatMap D) ((natSlices L u).flatMap (Slice.cable D) ++
          (m.map (Slice.whisker · (l.flatMap D) (q.flatMap D)) ++
            (natSlices (l ++ b :: a :: q) v).flatMap (Slice.cable D))) := by
    intro m
    simp only [A, B, rightClosure, List.flatMap_append, flatMap_cable_cupsWord hD,
      flatMap_cable_capsWord hD, flatMap_cable_whisker, dualEnds_flatMap hD, List.flatMap_nil,
      List.map_append, map_whisker_map_whisker, List.append_assoc, List.nil_append]
  have h₂ : PlainIsotopic [] [] w' (A.flatMap (Slice.cable D) ++
      (m.map (Slice.whisker · (l.flatMap D) ((q ++ dualEnds L).flatMap D)) ++
        B.flatMap (Slice.cable D))) := by
    rw [key]
    refine (hw'.trans hcab.symm.plain).trans (PlainIsotopic.rightClosure ?_)
    refine (PlainIsotopic.refl (pu.cable hD)).append
      (((hm.symm.whisker (l.flatMap D) (q.flatMap D)).cast ?_ ?_).append (.refl (pv.cable hD))) <;>
      simp
  have h₃ : ∀ k, selfWrithe k w' = selfWrithe k (A.flatMap (Slice.cable D) ++
      (m.map (Slice.whisker · (l.flatMap D) ((q ++ dualEnds L).flatMap D)) ++
        B.flatMap (Slice.cable D))) := by
    intro k
    rw [key, hf k, ← hcab.selfWrithe_eq k]
    simp only [rightClosure, selfWrithe_append, selfWrithe_whisker, List.map_append, hmf k]
    ring
  obtain ⟨T₀, hT₀, hi₀⟩ := exists_framedTangle_of_wordIsotopic hT (hw.trans h₁)
  obtain ⟨T₁, hT₁, hi₁⟩ := exists_framedTangle_of_wordIsotopic hT'
    (wordIsotopic_of_plainIsotopic h₂ hc h₃)
  exact ⟨ha, T₀, T₁, hi₀, hS A B l (q ++ dualEnds L) T₀ T₁ hT₀ hT₁, .symm _ _ hi₁⟩

end FoamCat
