/-
A band with the component slid over run the other way.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedMarking
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedComponent
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BlockLifts

/-!
# A band read in the reversed diagrams

A band sum in which the push-off runs along the component slid over is, in the two diagrams with
that component run the other way, one in which it runs against it.  The layers, the band and the
places are the same, only the strands of that component are turned round.

## Main results

* `FoamCat.pushOffStrands_reverseOn`: the doubling read in the reversed diagrams.
* `FoamCat.Joins.reverseLayers`: chains in a reversed diagram.
* `FoamCat.IsPushedLanes.map_reverseOn`: the chains of a doubling into a reversed diagram.
* `FoamCat.blockBottom_pushOff_reverse`, `FoamCat.lanePlace_pushOff_reverse`: blocks and places.
* `FoamCat.BandFrame.reverseComponent`: **the band in the reversed diagrams**.
-/

open BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {i : Fin r} {J : Option (Fin r)} {side flip : Bool}

/-- **The doubling read in the reversed diagrams**: sides and directions are exchanged. -/
theorem pushOffStrands_reverseOn (hJ : J ≠ some i) (side flip : Bool) (x : TangleStrand r) :
    pushOffStrands i J (!side) (!flip) x =
      (pushOffStrands i J side flip (reverseOn i x)).map (reverseOn i) := by
  obtain ⟨c, b⟩ := x
  by_cases h : c = some i
  · subst h
    cases b <;> cases side <;> cases flip <;>
      simp [pushOffStrands, reverseOn, TangleStrand.reverse, hJ]
  · simp [pushOffStrands, reverseOn, h]

/-- A chain of a reversed diagram: the same segments, read against the reversed component. -/
theorem Joins.reverseLayers {ls : List (TangleLayer r)} {c : Option (Fin r)} {d : Bool}
    {q : List (ℕ × ℕ)} {A B : ℕ × ℕ} (h : Joins ls c d q A B) :
    Joins (ls.map (reverseLayerOn i)) c (reverseOn i (c, d)).2 q A B := by
  by_cases hc : c = some i
  · subst hc
    cases d <;>
      simpa [Joins, reverseOn, TangleStrand.reverse] using
        IsSegmentRun.reverseLayers (i := i) h
  · cases d <;>
      simpa [Joins, reverseOn, hc] using IsSegmentRun.reverseLayers (i := i) h

variable {E : TangleStrand r → List (TangleStrand r)}

/-- The blocks of a doubling with reversed strands. -/
theorem laneBlock_map_reverseOn (l : TangleLayer r) :
    laneBlock (fun x => (E x).map (reverseOn i)) l =
      (laneBlock E l).map (reverseLayerOn i) := by
  refine Eq.symm ((map_mapLayer_cableLayer (reverseOn_reverse i) (e := fun s =>
    ((layerSegments l 0)[s]?).elim [] fun σ => (E σ.strand).map (reverseOn i))
    fun s _ => ?_).trans ?_)
  · cases (layerSegments l 0)[s]? <;> simp
  · obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals simp [laneBlock, cableLayer, mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross]

theorem blockBottom_map_reverseOn (ls : List (TangleLayer r)) (j : ℕ) :
    blockBottom (fun x => (E x).map (reverseOn i)) ls j = blockBottom E ls j := by
  simp [blockBottom, laneBlock_map_reverseOn, List.length_flatMap]

theorem lanePlace_map_reverseOn (w : List (TangleStrand r)) (t a : ℕ) :
    lanePlace (fun x => (E x).map (reverseOn i)) w t a = lanePlace E w t a := by
  simp [lanePlace, flatPlace]

/-- **The chains of a doubling into a reversed diagram.** -/
theorem IsPushedLanes.map_reverseOn {ls ls' : List (TangleLayer r)} {j₀ δ : ℕ}
    {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} (h : IsPushedLanes E u ls ls' j₀ δ path) :
    IsPushedLanes (fun x => (E x).map (reverseOn i)) u ls (ls'.map (reverseLayerOn i)) j₀ δ
      path where
  joins s σ hs a z ha hz := by
    simp only [List.length_map, List.getElem?_map, Option.map_eq_some_iff] at ha hz
    obtain ⟨z, hz, rfl⟩ := hz
    have hj := (h.joins s σ hs a z ha hz).reverseLayers (i := i)
    simp only [lanePoint, blockBottom_map_reverseOn, lanePlace_map_reverseOn] at hj ⊢
    rw [reverseOn_fst]
    convert hj using 1
    obtain ⟨c, b⟩ := z
    by_cases hc : c = some i <;> cases b <;> cases σ.strand.2 <;>
      simp [reverseOn, TangleStrand.reverse, hc]
  nodup s σ a hs ha := h.nodup s σ a hs (by simpa using ha)
  unique s σ a s' σ' a' hs ha hs' ha' :=
    h.unique s σ a s' σ' a' hs (by simpa using ha) hs' (by simpa using ha')
  level s σ a hs ha := by
    simp only [blockBottom_map_reverseOn]
    exact h.level s σ a hs (by simpa using ha)
  cover t ht := by
    rw [segmentAt_reverseLayerOn, Option.isSome_map] at ht
    rcases h.cover t ht with hb | ⟨s, σ, a, hs, ha, hta⟩
    · exact Or.inl (by simpa only [blockBottom_map_reverseOn] using hb)
    · exact Or.inr ⟨s, σ, a, hs, by simpa using ha, hta⟩

variable (hJ : J ≠ some i)

include hJ

/-- **The blocks of the reversed band sum.** -/
theorem laneBlock_pushOff_reverse (l : TangleLayer r) :
    laneBlock (pushOffStrands i J (!side) (!flip)) (reverseLayerOn i l) =
      (laneBlock (pushOffStrands i J side flip) l).map (reverseLayerOn i) := by
  rw [show pushOffStrands i J (!side) (!flip) = fun x =>
      (pushOffStrands i J side flip (reverseOn i x)).map (reverseOn i) from
    funext (pushOffStrands_reverseOn hJ side flip), laneBlock_map_reverseOn, laneBlock_reverseOn]

theorem blockBottom_pushOff_reverse (ls : List (TangleLayer r)) (j : ℕ) :
    blockBottom (pushOffStrands i J (!side) (!flip)) (ls.map (reverseLayerOn i)) j =
      blockBottom (pushOffStrands i J side flip) ls j := by
  simp [blockBottom, List.flatMap_map, ← List.map_take, laneBlock_pushOff_reverse hJ,
    List.length_flatMap]

/-- The doubled strands of a reversed word. -/
theorem flatMap_pushOff_reverse (L : List (TangleStrand r)) :
    (L.map (reverseOn i)).flatMap (pushOffStrands i J (!side) (!flip)) =
      (L.flatMap (pushOffStrands i J side flip)).map (reverseOn i) := by
  simp [List.flatMap_map, List.map_flatMap, pushOffStrands_reverseOn hJ side flip]

/-- The places of the parallels: on the component reversed they are counted from the other
end. -/
theorem lanePlace_pushOff_reverse {w : List (TangleStrand r)} {P : ℕ} {x : TangleStrand r}
    (hx : w[P]? = some x) {a : ℕ} (ha : a < (pushOffStrands i J side flip x).length) :
    lanePlace (pushOffStrands i J (!side) (!flip)) (w.map (reverseOn i)) P a =
      lanePlace (pushOffStrands i J side flip) w P
        (if x.1 = some i then (pushOffStrands i J side flip x).length - 1 - a else a) := by
  simp only [lanePlace, List.getElem?_map, hx, Option.map_some, Option.elim_some, flatPlace,
    ← List.map_take, List.map_map, Function.comp_def, pushOffStrands_reverseOn hJ side flip,
    reverseOn_reverseOn, List.length_map]
  congr 1
  by_cases hi : x.1 = some i
  · rw [reverseOn_of_eq i hi, if_pos hi]
    rcases x with ⟨c, _ | _⟩ <;> simp only [TangleStrand.reverse, laneIndex] <;> simp
    omega
  · rw [reverseOn_of_ne i hi, if_neg hi]

omit hJ

namespace BandFrame

variable {T T' : FramedTangle r u v} {j₀ d : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)}
  {z w : TangleStrand r} {posZ posW placeZ placeY : ℕ}

/-- **The band in the reversed diagrams.** -/
theorem reverseComponent
    (F : BandFrame T T' i J side flip j₀ d path z w posZ posW placeZ placeY) :
    BandFrame (T.reverseComponent i) (T'.reverseComponent i) i J (!side) (!flip) j₀ d
      (reversedLanes i (pushOffStrands i J side flip) T.layers path) z w.reverse posZ posW
      placeZ placeY := by
  have hJ := F.slid_ne
  have hB := blockBottom_pushOff_reverse (side := side) (flip := flip) hJ T.layers j₀
  have hz : reverseOn i z = z := reverseOn_of_ne i (F.z_eq ▸ hJ)
  have hwR : reverseOn i w = w.reverse := reverseOn_of_eq i F.w_eq
  have hzJ : (reverseOn i (J, z.2)).2 = z.2 := by rw [reverseOn_of_ne i (x := (J, z.2)) hJ]
  constructor
  · have h := (F.lanes.comp_reverseOn i (isDoubling_pushOffStrands i J side flip)).map_reverseOn
      (i := i)
    rw [show (fun x => (pushOffStrands i J side flip (reverseOn i x)).map (reverseOn i)) =
      pushOffStrands i J (!side) (!flip) from
        funext fun x => (pushOffStrands_reverseOn hJ side flip x).symm] at h
    exact h
  · obtain ⟨mid, hmid, heven, hls⟩ := F.layers
    refine ⟨mid.map (reverseLayerOn i), by simpa, fun β => by
      rw [oddCrossings_reverseLayerOn]; exact heven β, ?_⟩
    simp [FramedTangle.reverseComponent, hls, ← List.map_take, ← List.map_drop,
      List.flatMap_map, List.map_flatMap, laneBlock_pushOff_reverse hJ]
  · exact hJ
  · exact F.z_eq
  · exact F.w_eq
  · rw [F.flip_eq]
    rcases w with ⟨c, _ | _⟩ <;> rcases z with ⟨c', _ | _⟩ <;> simp [TangleStrand.reverse]
  · simp [FramedTangle.reverseComponent, levelWord_reverseLayerOn, F.z_at, hz]
  · simp [FramedTangle.reverseComponent, levelWord_reverseLayerOn, F.w_at, hwR]
  · simp only [FramedTangle.reverseComponent, levelWord_reverseLayerOn]
    rw [lanePlace_pushOff_reverse hJ F.z_at (pushOff_other hJ F.z_eq).1,
      if_neg (F.z_eq ▸ hJ), F.placeZ_eq]
  · have hlen : (pushOffStrands i J side flip w).length = 2 := by
      simp [pushOffStrands, F.w_eq]
      split <;> simp
    simp only [FramedTangle.reverseComponent, levelWord_reverseLayerOn]
    rw [lanePlace_pushOff_reverse hJ F.w_at (by rw [hlen]; cases side <;> simp), if_pos F.w_eq,
      hlen, ← F.placeY_eq]
    cases side <;> simp
  · exact F.places
  · intro n x hx hn hn'
    simp only [FramedTangle.reverseComponent, levelWord_reverseLayerOn] at hx ⊢
    rw [flatMap_pushOff_reverse hJ, List.getElem?_map, Option.map_eq_some_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hB, reverseOn_fst]
    exact (F.columns n y hy hn hn').reverseLayers
  · have h := F.cap.reverseLayers (i := i)
    simp only [FramedTangle.reverseComponent, hzJ, hB] at h ⊢
    exact h
  · have h := F.cup.reverseLayers (i := i)
    simp only [FramedTangle.reverseComponent, hzJ, hB] at h ⊢
    exact h

end BandFrame

end FoamCat

end
