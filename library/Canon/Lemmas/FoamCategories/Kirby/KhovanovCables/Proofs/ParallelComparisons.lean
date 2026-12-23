/-
The names of old parallels under the comparisons of a cable.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableComparison
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ParallelReadings
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.ShownParallels
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedComparison
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedPart

/-!
# Old parallels under comparisons

In the movie of an annulus a chain map of towers keeps the crossings and the points of the old
parallels.  The drawn links at its ends have common places at every crossing and on every arc, and
there the map of labelled states keeps what lies over the plane.

## Main results

* `FoamCat.TurnedComparison.exists_oldPlaces`: the birth or death of a circle.
* `FoamCat.TurnedComparison.exists_allPlaces`: the saddle.
-/

open BarNatan CategoryTheory Diagram Diagram.Layered Filter KhRTwo Set
open FoamCat.KirbyColour
open scoped Manifold Topology

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {r : ℕ} {T : FramedTangle r [] []} {S : CableSetting T}
  {m : Fin r → ℕ} {i : Fin r} {a : ℕ} {t : Fin r → ℤ}

/-- The reading of a cable names its parallels. -/
theorem CableComparison.readsParallels {x : Parallel m → ℝ} {hx : ArePlaces x}
    (C : CableComparison k S hx) (t : Fin r → ℤ) (P : ℕ × ℕ) :
    ReadsParallels S.strands S.tube P m (placeAt x) (S.stages t m) C.reading where
  tower := S.marking.isCableTower_colourTower t _ m
  word := (S.marking.stagesWord_colourTower t m _).symm
  crossing j l l' b b' n n' θ θ' c hn hn' h := by
    rw [placeAt_of_lt hn, placeAt_of_lt hn'] at h ⊢
    obtain ⟨p, q, o, hl⟩ := h.exists_layer
    rw [S.marking.stageOffset_colourTower t m _ (List.getElem?_eq_some_iff.1 hl).1.le le_rfl]
    exact C.piece_eq j l l' b b' ⟨n, hn⟩ ⟨n', hn'⟩ θ θ' c h
  point j s l b n hn hs _ q hq := by
    rw [placeAt_of_lt hn] at hq
    have hj := le_length_of_getElem?_levelWord hs
    have e := S.marking.stageOffset_colourTower t m (some fun w => (0, w)) hj (Nat.zero_le 1)
    rw [add_zero] at e
    rw [e]
    exact (C.liesOn_iff j s l b ⟨n, hn⟩ hj hs q).2 hq

/-- The reading of a cable with a turn names its parallels, away from the turn. -/
theorem TurnedComparison.readsParallels {ha : a ≤ m i} {δ : ℤ} {x : Parallel (addPair m i) → ℝ}
    {Z : Canon.DrawnDiagram} (D : TurnedComparison k S t ha δ x Z) :
    ReadsParallels S.strands S.tube (S.marking.point i) (addPair m i) (placeAt x)
      (S.turnedStages t m i a δ) D.reading where
  tower := S.marking.isCableTower_movieTower t _ δ ha (addPair_eq_update m i)
  word := (S.marking.stagesWord_movieTower t δ _ (addPair_eq_update m i) ha D.getElem?_eq).symm
  crossing j l l' b b' n n' θ θ' c hn hn' h := by
    rw [placeAt_of_lt hn, placeAt_of_lt hn'] at h ⊢
    obtain ⟨p, q, o, hl⟩ := h.exists_layer
    rw [(S.marking.stageOffset_movieTower t δ _ (addPair_eq_update m i)
      (List.getElem?_eq_some_iff.1 hl).1.le).2]
    exact D.piece_eq j l l' b b' ⟨n, hn⟩ ⟨n', hn'⟩ θ θ' c h
  point j s l b n hn hs hP q hq := by
    rw [placeAt_of_lt hn] at hq
    have hj := le_length_of_getElem?_levelWord hs
    obtain ⟨h₁, h₂⟩ := D.liesOn_iff j s l b ⟨n, hn⟩ hs q
    rw [(S.marking.stageOffset_movieTower t δ _ (addPair_eq_update m i) hj).1]
    split_ifs with h
    · refine (h₁ h).2 ?_
      rwa [turnPlace, if_neg fun h => hP h.1]
    · refine (h₂ (by omega) hj).2 ?_
      rwa [turnPlace, if_neg fun h => hP h.1]

/-! ### Names -/

/-- The spots of the tower of a cable name its parallels. -/
theorem CableComparison.namesParallels {x : Parallel m → ℝ} {hx : ArePlaces x}
    (C : CableComparison k S hx) (t : Fin r → ℤ) (P : ℕ × ℕ) (a : ℕ) :
    NamesParallels S.strands S.tube P m (placeAt x) (C.states t)
      fun c => towerSpotAt k (S.towerAfter_stages t m) (c.place a (segmentBase T.layers m)) :=
  (C.readsParallels t P).namesParallels (C.isUnder t) (g := fun _ n => n)
    (fun _ _ _ hn => ⟨hn, oldPlace_self _ _ _ _⟩) fun _ _ _ => rfl

section Turned

variable {ha : a ≤ m i} {δ : ℤ} {x : Parallel (addPair m i) → ℝ} {Z : Canon.DrawnDiagram}
  (D : TurnedComparison k S t ha δ x Z)

/-- The spots of the tower of a cable with a turn name its parallels. -/
theorem TurnedComparison.namesParallels :
    NamesParallels S.strands S.tube (S.marking.point i) (addPair m i) (placeAt x) D.states
      fun c => towerSpotAt k (S.towerAfter_turnedStages t ha δ)
        (c.place a (segmentBase T.layers (addPair m i))) :=
  D.readsParallels.namesParallels D.isUnder (g := fun _ n => n)
    (fun _ _ _ hn => ⟨hn, oldPlace_self _ _ _ _⟩) fun _ _ _ => rfl

/-- They name the old parallels among these. -/
theorem TurnedComparison.namesOldParallels {y : Parallel m → ℝ}
    (hxy : ∀ b, x (newParallel i a b) = y b) :
    NamesParallels S.strands S.tube (S.marking.point i) m (placeAt y) D.states
      fun c => towerSpotAt k (S.towerAfter_turnedStages t ha δ)
        (c.place a (segmentBase T.layers (addPair m i))) := by
  have h := fun j up n (hn : n < m j) => oldPlace_laneIndex ha (addPair_eq_update m i) j up hn
  refine D.readsParallels.namesParallels D.isUnder h fun j n hn => ?_
  rw [placeAt_of_lt hn, ← hxy, placeAt_of_lt (h j true n hn).1]
  rfl

/-! ### Kept places -/

/-- The drawn cable runs along its parallels. -/
theorem CableSetting.isParallelPicture_cable (S : CableSetting T) {x : Parallel m → ℝ}
    (hx : ArePlaces x) : IsParallelPicture (mirrorDrawn (S.cable hx)) S.diagram
      (fun i t => S.link i t 2) S.level S.window m
      (fun i a => -(S.width * Real.arctan (placeAt x i a))) fun _ _ => ∅ :=
  isParallelPicture_placedCable S.isProjectionOf S.isFamilyGrid S.isRibbon S.width_le hx
    (X := S.cable hx) rfl

/-- It consists of them. -/
theorem CableSetting.consistsOf_cable (S : CableSetting T) {x : Parallel m → ℝ} (hx : ArePlaces x)
    (i : Fin r) : ConsistsOf S.strands S.tube (S.marking.point i) m (placeAt x)
      (mirrorDrawn (S.cable hx)) :=
  (S.isParallelPicture_cable hx).consistsOf S.isProjectionOf S.isRibbon
    (S.marking.exists_place_ne i)

variable (hZ : IsTurnedPicture Z S.diagram (fun i t => S.link i t 2) S.level S.window (addPair m i)
  (fun i a => -(S.width * Real.arctan (placeAt x i a))) i a (S.strands.place (S.marking.point i)))
include hZ

/-- **In the birth or death of a circle** the drawn cable keeps its crossings and all its arcs
somewhere in each part of the plane around the crossings that contains the points of its parallels
at the parameters of the strands. -/
theorem TurnedComparison.exists_oldPlaces {y : Parallel m → ℝ} {hy : ArePlaces y}
    (C : CableComparison k S hy) (hxy : ∀ b, x (newParallel i a b) = y b) {B : Set (ℝ × ℝ)}
    (hB : ∀ c, B ∈ 𝓝 ((mirrorDrawn (S.cable hy)).drawing.crossingPoint c))
    (hB' : ∀ (j s : ℕ) (l : Fin r) (up : Bool) (b : Fin (m l)),
      (levelWord [] T.layers j)[s]? = some (some l, up) → (j, s) ≠ S.marking.point i →
        planePoint (S.tube l (S.strands.place (j, s), (y ⟨l, b⟩ : ℂ))) ∈ B) :
    ∃ Ω ⊆ B, (∀ c, (mirrorDrawn (S.cable hy)).drawing.crossingPoint c ∈ Ω) ∧
      (∀ q, ∃ p ∈ Ω, IsOver (mirrorDrawn (S.cable hy)) q p) ∧
      (∀ F : (S.tower t m k).1 ⟶ (S.turnedTower t ha δ k).1, (∀ c : OldSpot T (cableBase m),
        Keeps F (towerSpotAt k (S.towerAfter_stages t m) (c.place a (segmentBase T.layers m)))
          (towerSpotAt k (S.towerAfter_turnedStages t ha δ)
            (c.place a (segmentBase T.layers (addPair m i))))) →
              Ω ⊆ carriedPlaces (C.states t) D.states F) ∧
      ∀ F : (S.turnedTower t ha δ k).1 ⟶ (S.tower t m k).1, (∀ c : OldSpot T (cableBase m),
        Keeps F (towerSpotAt k (S.towerAfter_turnedStages t ha δ)
            (c.place a (segmentBase T.layers (addPair m i))))
          (towerSpotAt k (S.towerAfter_stages t m) (c.place a (segmentBase T.layers m)))) →
              Ω ⊆ carriedPlaces D.states (C.states t) F := by
  have hn : ∀ l, ∀ n < m l, ∃ n' < addPair m i l, placeAt x l n' = placeAt y l n :=
    fun l n hn => ⟨_, (newParallel i a ⟨l, n, hn⟩).2.2, by
      rw [placeAt_of_lt hn, ← hxy]
      exact placeAt_of_lt (newParallel i a ⟨l, n, hn⟩).2.2⟩
  obtain ⟨h₁, h₂⟩ := (C.namesParallels t (S.marking.point i) a).exists_commonPlace
    (D.namesOldParallels hxy) (S.consistsOf_cable hy i)
    ((S.isParallelPicture_cable hy).exists_crossingPoint_eq S.strands hZ.toIsParallelPicture
      fun l n h => (hn l n h).imp fun n' h => ⟨h.1, by rw [h.2]⟩) hB
    fun j s l up n h hs hP => by
      rw [placeAt_of_lt h]
      exact hB' j s l up ⟨n, h⟩ hs hP
  exact ⟨_, inter_subset_left, h₁, h₂, fun F hF => inter_subset_right.trans
    (commonPlaces_subset hF), fun F hF => inter_subset_right.trans
      (commonPlaces_comm.trans_subset (commonPlaces_subset hF))⟩

/-- **In the saddle** both drawn links keep their crossings and all their arcs in a part of the
plane where they pass the same points. -/
theorem TurnedComparison.exists_allPlaces {hx : ArePlaces x} (C : CableComparison k S hx) :
    ∃ Ω : Set (ℝ × ℝ), (∀ c, Z.drawing.crossingPoint c ∈ Ω) ∧
      (∀ c, (mirrorDrawn (S.cable hx)).drawing.crossingPoint c ∈ Ω) ∧
      (∀ q, ∃ p ∈ Ω, IsOver Z q p) ∧ (∀ q, ∃ p ∈ Ω, IsOver (mirrorDrawn (S.cable hx)) q p) ∧
      (∀ p ∈ Ω, (∃ q, IsOver Z q p) ↔ ∃ q, IsOver (mirrorDrawn (S.cable hx)) q p) ∧
      (∀ F : (S.turnedTower t ha δ k).1 ⟶ (S.tower t (addPair m i) k).1,
        (∀ c : OldSpot T (cableBase (addPair m i)), Keeps F
          (towerSpotAt k (S.towerAfter_turnedStages t ha δ)
            (c.place a (segmentBase T.layers (addPair m i))))
          (towerSpotAt k (S.towerAfter_stages t (addPair m i))
            (c.place a (segmentBase T.layers (addPair m i))))) →
              Ω ⊆ carriedPlaces D.states (C.states t) F) ∧
      ∀ F : (S.tower t (addPair m i) k).1 ⟶ (S.turnedTower t ha δ k).1,
        (∀ c : OldSpot T (cableBase (addPair m i)), Keeps F
          (towerSpotAt k (S.towerAfter_stages t (addPair m i))
            (c.place a (segmentBase T.layers (addPair m i))))
          (towerSpotAt k (S.towerAfter_turnedStages t ha δ)
            (c.place a (segmentBase T.layers (addPair m i))))) →
              Ω ⊆ carriedPlaces (C.states t) D.states F := by
  obtain ⟨B, hB, hB', hBZ⟩ := hZ.exists_commonPart (S.isParallelPicture_cable hx) (S.marked i)
    D.getElem?_eq
  have h := S.isParallelPicture_cable hx
  have e₁ := hZ.toIsParallelPicture.exists_crossingPoint_eq S.strands h fun l n hn => ⟨n, hn, rfl⟩
  have e₂ := h.exists_crossingPoint_eq S.strands hZ.toIsParallelPicture fun l n hn => ⟨n, hn, rfl⟩
  have hB₁ : ∀ (j s : ℕ) (l : Fin r) (up : Bool) (n : ℕ), n < addPair m i l →
      (levelWord [] T.layers j)[s]? = some (some l, up) → (j, s) ≠ S.marking.point i →
        planePoint (S.tube l (S.strands.place (j, s), (placeAt x l n : ℂ))) ∈ B :=
    fun j s l up n hn hs hP =>
      planePoint_ribbonPoint_eq S.isProjectionOf S.isRibbon l (placeAt x l n) _ ▸
        hB' j s l up n hn hs hP
  have hn := D.namesParallels
  have hn' := C.namesParallels t (S.marking.point i) a
  obtain ⟨h₁, h₂⟩ := hn.exists_commonPlace hn' (hZ.consistsOf S.isProjectionOf S.isRibbon
    (S.marking.exists_place_ne i) (S.marked i) D.getElem?_eq) e₁ hB hB₁
  obtain ⟨h₃, h₄⟩ := hn'.exists_commonPlace hn (S.consistsOf_cable hx i) e₂
    (fun c => by obtain ⟨c', hc⟩ := e₂ c; exact hc ▸ hB c') hB₁
  rw [commonPlaces_comm] at h₃ h₄
  exact ⟨_, h₁, h₃, h₂, h₄, fun p hp => hBZ p hp.1, fun F hF => inter_subset_right.trans
    (commonPlaces_subset hF), fun F hF => inter_subset_right.trans
      (commonPlaces_comm.trans_subset (commonPlaces_subset hF))⟩

end Turned

end FoamCat

end
