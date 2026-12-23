/-
A crossing next to a new minimum, and short bands on either side of it.
-/
import Canon.Lemmas.Links3.Proofs.Braid.PairTwists

/-!
# Turned crossings

A crossing of two strands can be drawn with the strand from the lower left going up, back down
through the crossing, and up again.  In this picture the two strands run next to each other in
opposite directions, below the crossing and above it.

## Main results

* `Canon.SlicedTangle.wordIsotopic_turnedCrossing`: the turned crossing is the crossing.
-/

namespace Canon.SlicedTangle

variable {κ : Type} (a b : TangleEnd κ) (o : Bool)

open Generator

/-- The crossing of `a` from the lower left with `b`, drawn with a minimum on the right and a
maximum on the left of it. -/
def turnedCrossing : List (Slice κ (NoCoupon κ)) :=
  [⟨[a, b], cup a.flip, []⟩, ⟨[a], crossing b a.flip !o, [a]⟩, ⟨[], cap a, [b, a]⟩]

/-- The crossing slides over the new minimum, passes the maximum, and the strand is pulled
straight. -/
theorem wordIsotopic_turnedCrossing :
    WordIsotopic [a, b] [b, a] (turnedCrossing a b o) [⟨[], crossing a b o, []⟩] := by
  have hslide : WordIsotopic (Coupon := NoCoupon κ) [a, b] [a, a.flip, b, a]
      [⟨[a, b], cup a.flip, []⟩, ⟨[a], crossing b a.flip !o, [a]⟩]
      [⟨[a], cup a.flip, [b]⟩, ⟨[a, a.flip], crossing a b o, []⟩] := by
    simpa [Slice.whisker] using (wordIsotopic_cup_crossing b a.flip !o).whisker [a] []
  have hpass : WordIsotopic (Coupon := NoCoupon κ) [a, a.flip, a, b] [b, a]
      [⟨[a, a.flip], crossing a b o, []⟩, ⟨[], cap a, [b, a]⟩]
      [⟨[], cap a, [a, b]⟩, ⟨[], crossing a b o, []⟩] := by
    simpa [Slice.whisker, Slice.src, Slice.tgt, Generator.src, Generator.tgt] using
      (wordIsotopic_slice_comm (⟨[], cap a, []⟩ : Slice κ (NoCoupon κ))
        ⟨[], crossing a b o, []⟩ []).symm
  have hpull := wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) a [] [b]
  exact (hslide.append (.refl (w := [⟨[], cap a, [b, a]⟩]) ⟨rfl, rfl⟩)).trans
    ((hpass.appendLeft (v := [⟨[a], cup a.flip, [b]⟩])
      ⟨rfl, by simp [Slice.tgt, Generator.tgt, IsPath]⟩).trans (hpull.append (.refl ⟨rfl, rfl⟩)))

/-- The word of a band between the two strands below the turned crossing, when the strand `b` is
doubled on its right by a strand with the end `a`. -/
def bandBelow : List (Slice κ (NoCoupon κ)) :=
  [⟨[a, b, a], cup a.flip, []⟩, ⟨[a, b], cap a, [a]⟩, ⟨[a, b], cup a, [a]⟩,
    ⟨[a, b], crossing a a.flip !o, [a]⟩, ⟨[a], crossing b a.flip !o, [a, a]⟩,
    ⟨[], cap a, [b, a, a]⟩]

/-- The word of a band between the two strands above the turned crossing, when the strand `b` is
doubled on its left by a strand with the end `a`. -/
def bandAbove : List (Slice κ (NoCoupon κ)) :=
  [⟨[a, a, b], cup a.flip, []⟩, ⟨[a, a], crossing b a.flip !o, [a]⟩,
    ⟨[a], crossing a a.flip !o, [b, a]⟩, ⟨[a], cap a.flip, [b, a]⟩, ⟨[a], cup a.flip, [b, a]⟩,
    ⟨[], cap a, [a, b, a]⟩]

/-- A band below the turned crossing leaves the crossing of `a` with `b`. -/
theorem plainIsotopic_bandBelow :
    PlainIsotopic [a, b, a] [b, a, a] (bandBelow a b o) [⟨[], crossing a b o, [a]⟩] := by
  have p : IsPath (Coupon := NoCoupon κ) [a, b, a.flip, a, a] [⟨[a], crossing b a.flip !o, [a, a]⟩,
      ⟨[], cap a, [b, a, a]⟩] [b, a, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) a [a, b] []).plain.append
    ((PlainIsotopic.refl (s := [a, b, a]) (t := [a, b, a.flip, a, a]) (w := [⟨[a, b], cup a, [a]⟩,
      ⟨[a, b], crossing a a.flip !o, [a]⟩]) (by
        simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).append (.refl p))
  have h₂ := (((Marked.plainIsotopic_cup_turn a !o).whisker [a, b] [a]).cast (s' := [a, b, a])
    (t' := [a, b, a.flip, a, a]) rfl rfl).append (.refl p)
  have h₃ := ((wordIsotopic_turnedCrossing a b o).whisker [] [a]).plain
  simp only [turnedCrossing, List.map_cons, List.map_nil, Slice.whisker, List.nil_append,
    List.cons_append] at h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃)

/-- A band above the turned crossing leaves the crossing of `a` with `b`. -/
theorem plainIsotopic_bandAbove :
    PlainIsotopic [a, a, b] [a, b, a] (bandAbove a b o) [⟨[a], crossing a b o, []⟩] := by
  have p : IsPath (Coupon := NoCoupon κ) [a, a, b] [⟨[a, a, b], cup a.flip, []⟩,
      ⟨[a, a], crossing b a.flip !o, [a]⟩] [a, a, a.flip, b, a] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have h₁ := (PlainIsotopic.refl p).append ((PlainIsotopic.refl (s := [a, a, a.flip, b, a])
    (t := [a, b, a]) (w := [⟨[a], crossing a a.flip !o, [b, a]⟩, ⟨[a], cap a.flip, [b, a]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).append
    (wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) a [] [b, a]).plain)
  have h₂ := (PlainIsotopic.refl p).append (((CodeValue.plainIsotopic_crossing_cap a.flip
    !o).whisker [a] [b, a]).cast (s' := [a, a, a.flip, b, a]) (t' := [a, b, a])
    (by simp) (by simp))
  have h₃ := ((wordIsotopic_turnedCrossing a b o).whisker [a] []).plain
  simp only [turnedCrossing, List.map_cons, List.map_nil, Slice.whisker, List.append_nil,
    List.nil_append, List.cons_append, TangleEnd.flip_flip] at h₁ h₂ h₃
  exact h₁.trans (h₂.trans h₃)

variable {a b} [DecidableEq κ]

theorem selfWrithe_crossing (h : a.1 ≠ b.1) (k : κ) (l r : List (TangleEnd κ)) :
    selfWrithe k [⟨l, crossing a b o, r⟩] = 0 := by
  simp [selfWrithe, selfWeight, Slice.selfFactor, h]

/-- The band below the turned crossing brings in one crossing of `a` with itself. -/
theorem selfWrithe_bandBelow (h : a.1 ≠ b.1) (k : κ) :
    selfWrithe k (bandBelow a b o) = if a.1 = k then (if o then 1 else -1) else 0 := by
  simp [selfWrithe, selfWeight, bandBelow, Slice.selfFactor, h.symm, crossingIsPositive,
    TangleEnd.flip, colourWeight]
  split_ifs <;> simp

/-- The band above the turned crossing brings in one crossing of `a` with itself. -/
theorem selfWrithe_bandAbove (h : a.1 ≠ b.1) (k : κ) :
    selfWrithe k (bandAbove a b o) = if a.1 = k then (if o then 1 else -1) else 0 := by
  simp [selfWrithe, selfWeight, bandAbove, Slice.selfFactor, h.symm, crossingIsPositive,
    TangleEnd.flip, colourWeight]
  split_ifs <;> simp

end Canon.SlicedTangle
