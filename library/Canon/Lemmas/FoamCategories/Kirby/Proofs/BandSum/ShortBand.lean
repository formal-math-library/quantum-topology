/-
Short band sums at a turned crossing.
-/
import Canon.Lemmas.FoamCategories.Kirby.Proofs.BandSum.PushedSlices
import Canon.Lemmas.FoamCategories.Kirby.Proofs.BandSum.TurnedCrossing

/-!
# Short bands at a turned crossing

A diagram with a turned crossing of a component `J` with the component `i` has a short band sum
below the crossing, with the push-off of `i` on one side, and one above it, with the push-off on the
other side.

## Main results

* `FoamCat.isShortBandSum_bandBelow`, `FoamCat.isShortBandSum_bandAbove`
-/

open Canon (TangleEnd)
open Canon.SlicedTangle
open Published2.Links.SlicedTangle (layerEquiv pieceEquiv noCouponEquiv layerEquiv_whisker)
open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {T T' : FramedTangle r [] []} {i : Fin r} {a b : TangleEnd (Option (Fin r))}
  {l q : List (TangleEnd (Option (Fin r)))}
  {A B : List (Slice (Option (Fin r)) (NoCoupon (Option (Fin r))))}
  {o : Bool}

/-- The parallels when the component `i` is doubled to the right of its strand `b` by a strand with
the end `a`. -/
abbrev doubleRight (i : Fin r) (a b : TangleStrand r) :
    TangleStrand r → List (TangleStrand r) :=
  pushOffStrands i a.1 (!b.2) (b.2 == !a.2)

/-- The parallels when the component `i` is doubled to the left of its strand `b` by a strand with
the end `a`. -/
abbrev doubleLeft (i : Fin r) (a b : TangleStrand r) :
    TangleStrand r → List (TangleStrand r) :=
  pushOffStrands i a.1 b.2 (b.2 == !a.2)

theorem doubleRight_of_ne {x : TangleStrand r} (h : x.1 ≠ some i) : doubleRight i a b x = [x] := by
  simp [pushOffStrands, h]

theorem doubleLeft_of_ne {x : TangleStrand r} (h : x.1 ≠ some i) : doubleLeft i a b x = [x] := by
  simp [pushOffStrands, h]

theorem doubleRight_self (h : b.1 = some i) : doubleRight i a b b = [b, a] := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  cases x <;> cases y <;> simp_all [pushOffStrands]

theorem doubleLeft_self (h : b.1 = some i) : doubleLeft i a b b = [a, b] := by
  obtain ⟨a, x⟩ := a
  obtain ⟨b, y⟩ := b
  cases x <;> cases y <;> simp_all [pushOffStrands]

/-- The short band sum below a turned crossing. -/
theorem isShortBandSum_bandBelow (ha : a.1 ≠ some i) (hb : b.1 = some i)
    (hT : T.layers = (A ++ ((turnedCrossing a b o).map (Slice.whisker · l q) ++ B)).map
      (layerEquiv (.refl _) (noCouponEquiv _)))
    (hT' : T'.layers = (A.flatMap (Slice.cable (doubleRight i a b)) ++
      ((bandBelow a b o).map (Slice.whisker · (l.flatMap (doubleRight i a b))
        (q.flatMap (doubleRight i a b))) ++ B.flatMap (Slice.cable (doubleRight i a b)))).map
      (layerEquiv (.refl _) (noCouponEquiv _))) : IsShortBandSum T T' i a.1 := by
  have h₁ : doubleRight i a b a = [a] := doubleRight_of_ne ha
  have h₂ : doubleRight i a b a.flip = [a.flip] := doubleRight_of_ne ha
  have h₃ : doubleRight i a b b = [b, a] := doubleRight_self hb
  refine ⟨A.length + 1, l ++ [a], a :: q, TangleEnd.flip a, b, hb, ha, rfl, .inr ⟨?_, ?_⟩⟩
  · rw [levelWord, hT, List.getElem?_map, List.getElem?_append_right le_rfl]
    simp [turnedCrossing, layerEquiv, pieceEquiv, Piece.cup, Slice.whisker, Layer.cod, Piece.cod]
    exact TangleEnd.flip_flip a
  · have ht : T.layers.take (A.length + 1) =
        (A ++ [(⟨l ++ [a, b], .cup a.flip, q⟩ : Slice (Option (Fin r)) (NoCoupon _))]).map
          (layerEquiv (.refl _) (noCouponEquiv _)) := by
      rw [hT, ← List.map_take, List.take_length_add_append]
      simp [turnedCrossing, Slice.whisker]
    have hd : T.layers.drop (A.length + 1) =
        (([⟨l ++ [a], .crossing b a.flip !o, a :: q⟩, ⟨l, .cap a, b :: a :: q⟩] :
          List (Slice (Option (Fin r)) (NoCoupon _))) ++ B).map
            (layerEquiv (.refl _) (noCouponEquiv _)) := by
      rw [hT, ← List.map_drop, List.drop_length_add_append]
      simp [turnedCrossing, Slice.whisker]
    have hr : TangleStrand.reverse a.flip = a := TangleEnd.flip_flip a
    simp only [ht, hd, show pushOffStrands i a.flip.1 (!b.2) (b.2 == a.flip.2) =
      doubleRight i a b from rfl]
    rw [pushOffLayers_map_layerEquiv, pushOffLayers_map_layerEquiv, hT',
      show pushOffStrands i a.flip.1 (!b.2) (b.2 == a.flip.2) = doubleRight i a b from rfl]
    generalize doubleRight i a b = D at *
    simp [Slice.cable, Generator.cable, h₁, h₂, h₃, hr, bandBelow, braidWord, passRight, cupsWord,
      capsWord, Slice.whisker, layerEquiv, pieceEquiv]

/-- The short band sum above a turned crossing. -/
theorem isShortBandSum_bandAbove (ha : a.1 ≠ some i) (hb : b.1 = some i)
    (hT : T.layers = (A ++ ((turnedCrossing a b o).map (Slice.whisker · l q) ++ B)).map
      (layerEquiv (.refl _) (noCouponEquiv _)))
    (hT' : T'.layers = (A.flatMap (Slice.cable (doubleLeft i a b)) ++
      ((bandAbove a b o).map (Slice.whisker · (l.flatMap (doubleLeft i a b))
        (q.flatMap (doubleLeft i a b))) ++ B.flatMap (Slice.cable (doubleLeft i a b)))).map
      (layerEquiv (.refl _) (noCouponEquiv _))) : IsShortBandSum T T' i a.1 := by
  have h₁ : doubleLeft i a b a = [a] := doubleLeft_of_ne ha
  have h₂ : doubleLeft i a b a.flip = [a.flip] := doubleLeft_of_ne ha
  have h₃ : doubleLeft i a b b = [a, b] := doubleLeft_self hb
  refine ⟨A.length + 2, l ++ [a], a :: q, TangleEnd.flip a, b, hb, ha, rfl, .inl ⟨?_, ?_⟩⟩
  · rw [levelWord, hT, List.getElem?_map, List.getElem?_append_right (Nat.le_succ _)]
    simp [turnedCrossing, layerEquiv, pieceEquiv, Piece.cross, Slice.whisker, Layer.cod, Piece.cod]
  · have ht : T.layers.take (A.length + 2) =
        (A ++ [(⟨l ++ [a, b], .cup a.flip, q⟩ : Slice (Option (Fin r)) (NoCoupon _)),
          ⟨l ++ [a], .crossing b a.flip !o, a :: q⟩]).map
            (layerEquiv (.refl _) (noCouponEquiv _)) := by
      rw [hT, ← List.map_take, List.take_length_add_append]
      simp [turnedCrossing, Slice.whisker]
    have hd : T.layers.drop (A.length + 2) =
        (([⟨l, .cap a, b :: a :: q⟩] : List (Slice (Option (Fin r)) (NoCoupon _))) ++ B).map
          (layerEquiv (.refl _) (noCouponEquiv _)) := by
      rw [hT, ← List.map_drop, List.drop_length_add_append]
      simp [turnedCrossing, Slice.whisker]
    have hr : TangleStrand.reverse a.flip = a := TangleEnd.flip_flip a
    simp only [ht, hd, show pushOffStrands i a.flip.1 b.2 (b.2 == a.flip.2) =
      doubleLeft i a b from rfl]
    rw [pushOffLayers_map_layerEquiv, pushOffLayers_map_layerEquiv, hT',
      show pushOffStrands i a.flip.1 b.2 (b.2 == a.flip.2) = doubleLeft i a b from rfl]
    generalize doubleLeft i a b = D at *
    simp [Slice.cable, Generator.cable, h₁, h₂, h₃, hr, bandAbove, braidWord, passRight, cupsWord,
      capsWord, Slice.whisker, layerEquiv, pieceEquiv]

end FoamCat
