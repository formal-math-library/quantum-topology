/-
Motions of the parallels of a cable on its towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionSegments
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableComparison
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CommonMaps
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.MovedComparison
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PairStages
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.PlaceValues
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnSigns

/-!
# Cables whose parallels move and their towers

The towers of a cable are compared with the drawn cables with the parallels at any places.  When the
parallels move to other places, all crossings and arcs keep their names in the word of the cable.
So the motion is, up to a scalar, the identity of the towers.

## Main results

* `FoamCat.isPlace_parallel`: the places of the parallels in the word.
* `FoamCat.CableComparison.exists_relabelling`: the names.
* `FoamCat.CableComparison.hasCommonValue_placeMotion`: the motion on labelled states.
-/

open BarNatan CategoryTheory Diagram Diagram.Layered Filter
open Canon.LinkHomology
open FoamCat.KirbyColour KhRTwo
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)
open scoped Manifold Topology

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- **The places of the parallels at a level** are places of the word of the cable. -/
theorem isPlace_parallel (T : FramedTangle r [] []) (m : Fin r → ℕ) {j s : ℕ} {i : Fin r}
    {up : Bool} {a : ℕ} (hj : j ≤ T.layers.length)
    (hs : (levelWord [] T.layers j)[s]? = some (some i, up)) (ha : a < m i) :
    IsPlace 0 (cableWord T.layers (segmentBase T.layers m))
      (cableLevel T.layers (segmentBase T.layers m) j,
        (((levelWord [] T.layers j).take s).map fun x => cableBase m x.1).sum +
          laneIndex (m i) up a) := by
  have hw : cableWord T.layers (segmentBase T.layers m) =
      cabledWord (cableBase m) (T.layers.take j) ++ cabledWord (cableBase m) (T.layers.drop j) := by
    rw [cableWord_segmentBase, ← cabledWord_append, List.take_append_drop]
  have hl : cableLevel T.layers (segmentBase T.layers m) j =
      (cabledWord (cableBase m) (T.layers.take j)).length := by
    rw [cableLevel_eq, blockLevel, ← List.map_take, ← cableWord_eq, cableWord_segmentBase]
  obtain ⟨b, h1, -⟩ := exists_isPath_split ((List.take_append_drop j T.layers).symm ▸ T.isPath)
  have hb : levelWord [] T.layers j = b := by
    have h := (regionWord_eq h1).2
    rw [List.length_take_of_le hj] at h
    rw [← h]
    cases j with
    | zero => rfl
    | succ j => simp [levelWord, regionWord]
  have h2 := (fits_cabledWord (cableBase m) h1).2
  refine ⟨by rw [hw, hl, List.length_append]; exact Nat.le_add_right _ _, ?_⟩
  rw [hw, hl, List.take_left]
  refine lt_of_lt_of_eq ?_ h2.symm
  rw [← hb, cabledWidth]
  have h3 := congrArg (fun l : List (TangleStrand r) => (l.map fun x => cableBase m x.1).sum)
    (List.take_append_drop (s + 1) (levelWord [] T.layers j))
  simp only [List.take_add_one, hs, Option.toList_some, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at h3
  have h4 : laneIndex (m i) up a < cableBase m (some i) := laneIndex_lt up ha
  omega

variable {T : FramedTangle r [] []} {k : Type} [Field k] {S : CableSetting T} {m : Fin r → ℕ}
  {x x' : Parallel m → ℝ} {hx : ArePlaces x} {hx' : ArePlaces x'} (C : CableComparison k S hx)
  (C' : CableComparison k S hx')
  {E : Knot.LinkCobordism (S.cable hx).link (S.cable hx').link}

namespace CableComparison

/-- **The parallels keep their names when they move** to other places. -/
theorem exists_relabelling (hE : IsPlaceMotion S.tube (hx := hx) (hx' := hx') E) :
    ∃ M : (S.code hx).Relabelling (S.code hx'),
      (mirrorCobordism E).toSlab.IsPlanarIsotopyPiece 0 1 (mirrorDrawn (S.cable hx)).drawing
        (mirrorDrawn (S.cable hx')).drawing M ∧
      (∀ c, C'.reading.piece (M.crossing c) = C.reading.piece c) ∧
      ∀ q, ∃ s, IsPlace 0 (cableWord T.layers (segmentBase T.layers m)) s ∧
        C.reading.LiesOn s q ∧ C'.reading.LiesOn s (M.point q) := by
  obtain ⟨γ, hγ, hγ', hc, h0, h1⟩ := hE.exists_paths
  obtain ⟨M, hM, harc, hcross⟩ := exists_relabelling_of_places (X := S.cable hx) (Y := S.cable hx')
    S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le hγ hγ' hc
  simp only [fun a => h0 a 0 le_rfl, fun a => h1 a 1 le_rfl] at harc hcross
  have hpic := isParallelPicture_placedCable S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le
    hx (X := S.cable hx) rfl
  have hpic' := isParallelPicture_placedCable S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le
    hx' (X := S.cable hx') rfl
  have hw := (fits_cableWord T m).1
  have hpt := planePoint_ribbonPoint_eq S.isProjectionOf S.isRibbon
  have key : ∀ c, C'.reading.piece (M.crossing c) = C.reading.piece c ∧ ∀ j : Fin 4,
      (S.code hx').SamePlace (.inl (M.crossing c, C'.reading.slot (M.crossing c) + j))
        (M.point (.inl (c, C.reading.slot c + j))) := by
    intro c
    obtain ⟨j, i, i', up, up', a, b, θ, θ', ha, hb, hc⟩ :=
      hpic.exists_isTubeCrossing (S := S.strands) S.isProjectionOf S.isRibbon c
    rw [placeAt_of_lt ha, placeAt_of_lt hb] at hc
    obtain ⟨p, q, o, hl⟩ := hc.exists_layer
    obtain ⟨_, _, e, e', hcr, -⟩ := S.strands.crossing j _ _ _ _ _ hl
    obtain rfl := Option.some_injective _ e
    obtain rfl := Option.some_injective _ e'
    obtain ⟨⟨θ₁, θ₁'⟩, ⟨h2, h3, h4⟩, -⟩ := S.isFamilyGrid.existsUnique _ _ _ _ hcr _ _
      (hpic'.abs_le i a ha) (hpic'.abs_le i' b hb)
    have h5 := (planePoint_ribbonPoint_eq_iff (z := fun i t => S.link i t 2)).2 h4
    rw [hpt, hpt, placeAt_of_lt ha, placeAt_of_lt hb] at h5
    obtain ⟨h6, h7⟩ := hcross ⟨i, a, ha⟩ ⟨i', b, hb⟩ _ _ θ θ' θ₁ θ₁' c hcr hc.abs_left hc.abs_right
      h2 h3 hc.meets h5 hc.crossingPoint_eq
    obtain ⟨-, h8⟩ := hcross ⟨i', b, hb⟩ ⟨i, a, ha⟩ _ _ θ' θ θ₁' θ₁ c hcr.symm hc.abs_right
      hc.abs_left h3 h2 hc.meets.symm h5.symm (hc.crossingPoint_eq.trans hc.meets)
    have hc' : IsTubeCrossing S.strands S.tube (mirrorDrawn (S.cable hx')) j i i' up up'
        (x' ⟨i, a, ha⟩) (x' ⟨i', b, hb⟩) θ₁ θ₁' (M.crossing c) := ⟨⟨p, q, o, hl⟩, h2, h3, h5, h6⟩
    obtain ⟨h9, h10⟩ := C.piece_eq j i i' up up' ⟨a, ha⟩ ⟨b, hb⟩ θ θ' c hc
    obtain ⟨h11, h12⟩ := C'.piece_eq j i i' up up' ⟨a, ha⟩ ⟨b, hb⟩ θ₁ θ₁' _ hc'
    refine ⟨h11.trans h9.symm, fun n => ?_⟩
    have hsign : ∀ b : Bool, upSign b = 1 ∨ upSign b = -1 := fun b => by cases b <;> simp [upSign]
    have hsign' : ∀ b : Bool, -upSign b = 1 ∨ -upSign b = -1 := fun b => by
      cases b <;> simp [upSign]
    obtain ⟨t, ⟨u0, u1, u2, u3⟩, ⟨v0, v1, v2, v3⟩, w0, w1, w2, w3⟩ :=
      (h10.and (h12.and ((h7 _ (hsign' up)).and ((h8 _ (hsign' up')).and
        ((h7 _ (hsign up)).and (h8 _ (hsign up'))))))).exists
    simp only [neg_mul, ← mul_neg] at w0 w1
    fin_cases n
    · simp only [Fin.zero_eta, add_zero]
      exact v0.samePlace (w0 _ (by simpa using u0))
    · exact v1.samePlace (w1 _ u1)
    · exact v2.samePlace (w2 _ u2)
    · exact v3.samePlace (w3 _ u3)
  refine ⟨M, hM, fun c => (key c).1, fun q => ?_⟩
  rcases q with ⟨c, n⟩ | l
  · have h := C'.reading.liesOn_cornerAt
      (M.crossing c, C'.reading.slot (M.crossing c) + (n - C.reading.slot c))
    have h' := C'.reading.isPlace_cornerAt hw
      (M.crossing c, C'.reading.slot (M.crossing c) + (n - C.reading.slot c))
    have e : C'.reading.cornerAt
        (M.crossing c, C'.reading.slot (M.crossing c) + (n - C.reading.slot c)) =
          C.reading.cornerAt (c, n) := by
      obtain ⟨o, ho, -⟩ := C.reading.piece_eq c
      obtain ⟨o', ho', -⟩ := C'.reading.piece_eq (M.crossing c)
      rw [(key c).1] at ho'
      obtain ⟨h1, -⟩ : C'.reading.left (M.crossing c) = C.reading.left c ∧ o' = o := by
        simpa using ho'.symm.trans ho
      simp only [WordReading.cornerAt, (key c).1, h1, add_sub_cancel_left]
    have h1 := (key c).2 (n - C.reading.slot c)
    rw [add_sub_cancel] at h1
    rw [e] at h h'
    exact ⟨_, h', C.reading.liesOn_cornerAt (c, n), (C'.reading.liesOn_iff _ _ _ h' h).2 h1⟩
  · obtain ⟨i, a, ha, _, θ, hP, rfl | ⟨-, -, hθ⟩⟩ := hpic.exists_level
      ((mirrorDrawn (S.cable hx)).link.curve ((mirrorDrawn (S.cable hx)).drawing.freeCircle l).1 0)
      (Set.mem_iUnion.2 ⟨_, 0, rfl⟩)
    · obtain ⟨j, s, up, hj, hs⟩ := T.exists_place i
      have h2 : IsOver (mirrorDrawn (S.cable hx)) (.inr l) (planePoint (ribbonPoint S.diagram
          (fun i t => S.link i t 2) i (-(S.width * Real.arctan (placeAt x i a)))
            (S.strands.place (j, s)))) :=
        isOver_freeCircle (isPreconnected_range
          (contDiff_ribbonPoint (hpic.contDiff i) _).continuous) (by
            rintro _ ⟨u, rfl⟩
            exact hpic.mem i a ha u (Set.notMem_empty u)) ⟨θ, hP⟩ ⟨_, rfl⟩
      rw [hpt, placeAt_of_lt ha] at h2
      refine ⟨_, isPlace_parallel T m hj hs ha, (C.liesOn_iff j s i up ⟨a, ha⟩ hj hs _).2 h2,
        (C'.liesOn_iff j s i up ⟨a, ha⟩ hj hs _).2 (harc ⟨i, a, ha⟩ _ _ (fun _ _ _ hcd => ?_) h2)⟩
      exact S.strands.le_abs_sub S.isFamilyGrid.δ_pos.le hs hcd
    · exact absurd hθ.1 (Set.notMem_empty θ)

/-- **A motion of the parallels** of a cable is, up to a scalar, the identity of its towers. -/
theorem hasCommonValue_placeMotion [CharZero k]
    (hE : IsPlaceMotion S.tube (hx := hx) (hx' := hx') E) (t : Fin r → ℤ) :
    HasCommonValue E (C.isStateComparison t) (C'.states t) (𝟙 (S.tower t m k).1) := by
  obtain ⟨M, hM, hpiece, hpoint⟩ := C.exists_relabelling C' hE
  have h' := C'.isStateComparison t
  rw [(S.writhe_code hx').trans (S.writhe_code hx).symm] at h'
  have hne : S.stages t m ≠ [] := fun h => by
    have e := congrArg (fun S => (S.map TowerStage.word).length) h
    rw [TangleMarking.map_word_colourTower] at e
    simp at e
  have hlen : (stagesWord (S.stages t m)) = cableWord T.layers (segmentBase T.layers m) :=
    S.marking.stagesWord_colourTower t m _
  refine ⟨_, hasMirrorValue_relabel hM, areProportional_relabelStates M _ h' (fun c => ?_)
    fun q => ?_⟩
  · obtain ⟨o, ho, -⟩ := C.reading.piece_eq c
    obtain ⟨p, hp⟩ := exists_stagePlace hne (x := .inl (C.reading.piece c)) (by
      rw [hlen]
      exact (List.getElem?_eq_some_iff.1 ho).1)
    have h1 := C.isUnder t p
    have h2 := C'.isUnder t p
    rw [hp] at h1 h2
    revert h1 h2
    generalize (towerSpot k 0 (S.stages t m) p.1.1 p.1.2).castTop (S.towerAfter_stages t m) = A
    rcases A with A | A
    · exact fun h1 h2 => ⟨A, h1 c rfl, h2 _ (hpiece c)⟩
    · exact fun h1 => h1.elim
  · obtain ⟨s, hs, h3, h4⟩ := hpoint q
    obtain ⟨p, hp⟩ := exists_stagePlace hne (x := .inr s) (by
      rw [hlen]
      exact hs.1)
    have h1 := C.isUnder t p
    have h2 := C'.isUnder t p
    rw [hp] at h1 h2
    revert h1 h2
    generalize (towerSpot k 0 (S.stages t m) p.1.1 p.1.2).castTop (S.towerAfter_stages t m) = A
    rcases A with A | A
    · exact fun h1 => h1.elim
    · exact fun h1 h2 => ⟨A, h1 hs q h3, h2 hs _ h4⟩

end CableComparison

end FoamCat

end
