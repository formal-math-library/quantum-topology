/-
A framed tangle with one component run the other way.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionTowers
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedCircuits
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteWindows

/-!
# A component run the other way

A band may meet the component slid over against its direction.  Then one works in the diagram
with that component run the other way, its marking with the way read backwards from the same
point.  Neither the cables nor the towers at a band see directions, and a doubling of the new
diagram composed with the reversal is a doubling of the old one with the same layers.

## Main definitions

* `FoamCat.reverseOn`: strands of one component reversed.
* `FoamCat.FramedTangle.reverseComponent`: the diagram.
* `FoamCat.TangleMarking.reverseComponent`: the marking.

## Main results

* `FoamCat.TangleMarking.colourTower_reverseComponent`,
  `FoamCat.TangleMarking.turnbackTower_reverseComponent`: the towers of the cable.
* `FoamCat.TangleMarking.IsBandSite.reverseComponent`,
  `FoamCat.TangleMarking.siteTower_reverseComponent`: the band site and its towers.
* `FoamCat.laneBlock_reverseOn`, `FoamCat.IsPushedLanes.comp_reverseOn`: the doublings.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} (i : Fin r)

/-- The strand, run the other way if it belongs to the component `i`. -/
def reverseOn (x : TangleStrand r) : TangleStrand r := if x.1 = some i then x.reverse else x

/-- The layer with the strands of the component `i` run the other way. -/
def reverseLayerOn (l : TangleLayer r) : TangleLayer r :=
  mapLayer (reverseOn i) l

/-- The segment, run the other way if it belongs to the component `i`. -/
def reverseSegmentOn (σ : Segment r) : Segment r :=
  if σ.strand.1 = some i then (σ.strand.reverse, σ.head, σ.tail) else σ

@[simp] theorem reverseOn_fst (x : TangleStrand r) : (reverseOn i x).1 = x.1 := by
  unfold reverseOn
  split_ifs <;> rfl

@[simp] theorem reverseOn_reverseOn (x : TangleStrand r) : reverseOn i (reverseOn i x) = x := by
  obtain ⟨c, d⟩ := x
  by_cases h : c = some i <;> simp [reverseOn, TangleStrand.reverse, h]

theorem reverseOn_reverse (x : TangleStrand r) :
    reverseOn i x.reverse = (reverseOn i x).reverse := by
  unfold reverseOn
  by_cases h : x.1 = some i <;> simp [h, TangleStrand.reverse]

theorem reverseOn_of_eq {x : TangleStrand r} (h : x.1 = some i) :
    reverseOn i x = x.reverse :=
  if_pos h

theorem reverseOn_of_ne {x : TangleStrand r} (h : x.1 ≠ some i) : reverseOn i x = x :=
  if_neg h

theorem cod_reverseLayerOn (l : TangleLayer r) :
    (reverseLayerOn i l).cod TangleStrand.reverse PEmpty.elim =
      (l.cod TangleStrand.reverse PEmpty.elim).map (reverseOn i) :=
  cod_mapLayer (reverseOn_reverse i) l

theorem isPath_reverseLayerOn {L : List (TangleLayer r)} {P Q : List (TangleStrand r)}
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim P L Q) :
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (P.map (reverseOn i))
      (L.map (reverseLayerOn i)) (Q.map (reverseOn i)) :=
  isPath_mapLayer (reverseOn_reverse i) h

theorem map_reverseOn_ends (u : List Bool) :
    (u.map fun b => ((none : Option (Fin r)), b)).map (reverseOn i) =
      u.map fun b => (none, b) := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => reverseOn_of_ne i (by simp)

theorem reverseSegmentOn_ofUpward (x : TangleStrand r) (A B : ℕ × ℕ) :
    reverseSegmentOn i (Segment.ofUpward x A B) = Segment.ofUpward (reverseOn i x) A B := by
  obtain ⟨c, d⟩ := x
  by_cases h : c = some i <;> cases d <;>
    simp [reverseSegmentOn, Segment.ofUpward, reverseOn, TangleStrand.reverse, h]

theorem layerSegments_reverseLayerOn (l : TangleLayer r) (j : ℕ) :
    layerSegments (reverseLayerOn i l) j = (layerSegments l j).map (reverseSegmentOn i) := by
  have key : ∀ (L : List (TangleStrand r)) (F : ℕ → TangleStrand r → Segment r),
      (∀ n x, F n (reverseOn i x) = reverseSegmentOn i (F n x)) →
      (L.map (reverseOn i)).mapIdx F = (L.mapIdx F).map (reverseSegmentOn i) := by
    intro L F hF
    refine List.ext_getElem? fun n => ?_
    simp only [List.getElem?_mapIdx, List.getElem?_map, Option.map_map]
    exact congrArg (fun g => Option.map g L[n]?) (funext fun x => hF n x)
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals simp [layerSegments, reverseLayerOn, mapLayer, mapPiece, Piece.cap, Piece.cup,
    Piece.cross,
    Piece.dom, Piece.cod, key, reverseSegmentOn_ofUpward]

theorem segmentAt_reverseLayerOn (ls : List (TangleLayer r)) (s : ℕ × ℕ) :
    segmentAt (ls.map (reverseLayerOn i)) s = (segmentAt ls s).map (reverseSegmentOn i) := by
  simp only [segmentAt, List.getElem?_map]
  cases ls[s.1]? <;> simp [layerSegments_reverseLayerOn]

theorem bottomSlots_reverseLayerOn (l : TangleLayer r) :
    bottomSlots (reverseLayerOn i l) = bottomSlots l :=
  bottomSlots_mapLayer _ l

theorem topSlots_reverseLayerOn (l : TangleLayer r) :
    topSlots (reverseLayerOn i l) = topSlots l :=
  topSlots_mapLayer _ l

theorem oddCrossings_reverseLayerOn (base : Option (Fin r) → ℕ) (ls : List (TangleLayer r)) :
    oddCrossings base (ls.map (reverseLayerOn i)) = oddCrossings base ls := by
  simp only [oddCrossings, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals simp [reverseLayerOn, mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross]

theorem levelWord_reverseLayerOn (u : List Bool) (ls : List (TangleLayer r)) : ∀ j : ℕ,
    levelWord u (ls.map (reverseLayerOn i)) j = (levelWord u ls j).map (reverseOn i)
  | 0 => (map_reverseOn_ends i u).symm
  | j + 1 => by
    simp only [levelWord, List.getElem?_map]
    cases ls[j]? <;> simp [cod_reverseLayerOn]

theorem segmentBase_reverseLayerOn (ls : List (TangleLayer r)) (m : Fin r → ℕ) :
    segmentBase (ls.map (reverseLayerOn i)) m = segmentBase ls m := by
  funext s
  simp only [segmentBase, segmentAt_reverseLayerOn]
  cases segmentAt ls s with
  | none => rfl
  | some σ =>
    simp only [Option.map_some, Option.elim_some, reverseSegmentOn]
    split_ifs <;> rfl

theorem belowMultiplicities_reverseLayerOn (u : List Bool) (ls : List (TangleLayer r))
    (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) : ∀ j : ℕ,
    belowMultiplicities u (ls.map (reverseLayerOn i)) base μ j =
      belowMultiplicities u ls base μ j
  | 0 => by simp [belowMultiplicities, levelWord]
  | j + 1 => by
    simp only [belowMultiplicities, List.getElem?_map]
    cases ls[j]? <;> simp [topSlots_reverseLayerOn]

theorem aboveMultiplicities_reverseLayerOn (u : List Bool) (ls : List (TangleLayer r))
    (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (j : ℕ) :
    aboveMultiplicities u (ls.map (reverseLayerOn i)) base μ j =
      aboveMultiplicities u ls base μ j := by
  simp only [aboveMultiplicities, List.getElem?_map, levelWord_reverseLayerOn]
  cases ls[j]? <;> simp [bottomSlots_reverseLayerOn]

/-- The cabled words of a layer do not see directions. -/
theorem layerStage_reverseLayerOn (μ : ℕ × ℕ → ℕ) (l : TangleLayer r) (j : ℕ) :
    layerStage μ (reverseLayerOn i l) j = layerStage μ l j :=
  layerStage_mapLayer _ μ l j

/-! ### Runs and circuits -/

section Runs

variable {i} {ls : List (TangleLayer r)} {c : Option (Fin r)} {path : List (ℕ × ℕ)}
  {A B : ℕ × ℕ} {d : Bool}

theorem IsSegmentRun.reverseLayers (h : IsSegmentRun ls c path A B) :
    IsSegmentRun (ls.map (reverseLayerOn i)) c (if c = some i then path.reverse else path)
      (if c = some i then B else A) (if c = some i then A else B) := by
  by_cases hc : c = some i
  · subst hc
    simp only [if_true]
    induction h with
    | @single s σ hs hn =>
      have := IsSegmentRun.single (ls := ls.map (reverseLayerOn i)) (c := some i)
        (s := s) (σ := reverseSegmentOn i σ) (by simp [segmentAt_reverseLayerOn, hs])
        (by simp [reverseSegmentOn, hn, TangleStrand.reverse])
      simpa [reverseSegmentOn, hn] using this
    | @cons s σ q B hs hn _ ih =>
      have := IsSegmentRun.single (ls := ls.map (reverseLayerOn i)) (c := some i)
        (s := s) (σ := reverseSegmentOn i σ) (by simp [segmentAt_reverseLayerOn, hs])
        (by simp [reverseSegmentOn, hn, TangleStrand.reverse])
      simp only [reverseSegmentOn, hn, if_true] at this
      rw [List.reverse_cons]
      exact ih.append this
  · simp only [if_neg hc]
    induction h with
    | @single s σ hs hn =>
      exact .single (by simp [segmentAt_reverseLayerOn, hs, reverseSegmentOn,
        show σ.strand.1 ≠ some i from hn ▸ hc]) hn
    | @cons s σ q B hs hn _ ih =>
      exact .cons (by simp [segmentAt_reverseLayerOn, hs, reverseSegmentOn,
        show σ.strand.1 ≠ some i from hn ▸ hc]) hn ih

theorem IsCycle.reverseLayers (h : IsCycle ls c path) :
    IsCycle (ls.map (reverseLayerOn i)) c (if c = some i then path.reverse else path) := by
  obtain ⟨s, σ, -, -, hrun⟩ := exists_run_path h
  have h' := hrun.reverseLayers (i := i)
  simp only [ite_self] at h'
  refine h'.isCycle ?_
  split_ifs
  exacts [List.nodup_reverse.2 h.2.1, h.2.1]

theorem IsCircuit.reverseLayers {j : Fin r} (h : IsCircuit ls j path) :
    IsCircuit (ls.map (reverseLayerOn i)) j (if j = i then path.reverse else path) := by
  refine ⟨by simpa using IsCycle.reverseLayers (i := i) h.1, fun s σ hs hn => ?_⟩
  rw [segmentAt_reverseLayerOn, Option.map_eq_some_iff] at hs
  obtain ⟨τ, hτ, rfl⟩ := hs
  have : τ.strand.1 = some j := by
    unfold reverseSegmentOn at hn
    split_ifs at hn <;> simpa [TangleStrand.reverse] using hn
  split_ifs
  exacts [List.mem_reverse.2 (h.2 s τ hτ this), h.2 s τ hτ this]

theorem map_reverseLayerOn_self (ls : List (TangleLayer r)) :
    (ls.map (reverseLayerOn i)).map (reverseLayerOn i) = ls := by
  rw [List.map_map]
  refine (List.map_congr_left fun l _ => ?_).trans (List.map_id ls)
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals simp [reverseLayerOn, mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross,
    Function.comp_def]

end Runs

variable {u v : List Bool}

/-- **The diagram with the component `i` run the other way.** -/
def FramedTangle.reverseComponent (T : FramedTangle r u v) (i : Fin r) : FramedTangle r u v where
  layers := T.layers.map (reverseLayerOn i)
  isPath := by
    simpa only [map_reverseOn_ends] using isPath_reverseLayerOn i T.isPath
  exists_circuit j := let ⟨_, h⟩ := T.exists_circuit j; ⟨_, h.reverseLayers⟩
  not_isCycle_none path h := by
    have h' := IsCycle.reverseLayers (i := i) h
    rw [map_reverseLayerOn_self, if_neg (by simp)] at h'
    exact T.not_isCycle_none path h'

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T)

/-- **The marking of the diagram with `i` run the other way**: the way of `i` backwards. -/
def reverseComponent : TangleMarking (T.reverseComponent i) :=
  ⟨fun j => if j = i then (M.path j).reverse else M.path j, fun j => (M.isCircuit j).reverseLayers⟩

theorem path_reverseComponent (j : Fin r) :
    (M.reverseComponent i).path j = if j = i then (M.path j).reverse else M.path j :=
  rfl

theorem point_reverseComponent (j : Fin r) :
    (M.reverseComponent i).point j = M.point j := by
  have hL := M.one_lt_length_path j
  by_cases hj : j = i
  · subst hj
    obtain ⟨σ, hσ, hc, -, hh⟩ := M.exists_pathSegment j (x := (M.path j).length - 1) (by omega)
    rw [show (M.path j).length - 1 + 1 = (M.path j).length by omega, pathPoint_length,
      pathPoint_zero] at hh
    simp [point, path_reverseComponent, List.head?_reverse, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (show (M.path j).length - 1 < (M.path j).length by omega),
      FramedTangle.reverseComponent, segmentAt_reverseLayerOn, hσ, reverseSegmentOn, hc, hh]
  · obtain ⟨σ, hσ, hc, -, -⟩ := M.exists_pathSegment j (x := 0) (by omega)
    simp [point, path_reverseComponent, hj, List.head?_eq_getElem?,
      List.getElem?_eq_getElem (show 0 < (M.path j).length by omega),
      FramedTangle.reverseComponent, segmentAt_reverseLayerOn, hσ, reverseSegmentOn, hc]

theorem levelShift_reverseComponent (q : Fin r → ℤ) :
    (M.reverseComponent i).levelShift q = M.levelShift q := by
  funext j
  simp [levelShift, point_reverseComponent]

theorem runsUp_reverseComponent (j : Fin r) :
    (M.reverseComponent i).runsUp ((M.reverseComponent i).point j) =
      if j = i then !M.runsUp (M.point j) else M.runsUp (M.point j) := by
  obtain ⟨y, hy, hc, hr⟩ := M.exists_markStrand j
  rw [hr, point_reverseComponent]
  simp only [runsUp, FramedTangle.reverseComponent, levelWord_reverseLayerOn, List.getElem?_map,
    hy, Option.map_some, Option.elim_some]
  by_cases hj : j = i
  · simp [hj, reverseOn_of_eq i (hj ▸ hc), TangleStrand.reverse]
  · simp [hj, reverseOn_of_ne i (x := y) (by simpa [hc] using hj)]

end TangleMarking

/-! ### The towers -/

/-- A cable with turnbacks at the other components only. -/
theorem levelTower_reverseLayerOn (T : FramedTangle r u v) (base : Option (Fin r) → ℕ)
    (μ : ℕ × ℕ → ℕ) (a : ℕ) (q : ℕ → ℤ)
    (hμ : ∀ s σ, segmentAt T.layers s = some σ → σ.strand.1 = some i → μ s = base (some i)) :
    levelTower u (T.reverseComponent i).layers base μ a q = levelTower u T.layers base μ a q := by
  rw [levelTower, levelTower]
  simp only [FramedTangle.reverseComponent, List.length_map]
  refine List.flatMap_congr fun j hj => ?_
  have hj' : j ≤ T.layers.length := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
  simp only [levelStages, List.getElem?_map]
  congr 1
  · simp only [junctionStage, junctionBalance, oddCrossings_reverseLayerOn,
      belowMultiplicities_reverseLayerOn, aboveMultiplicities_reverseLayerOn,
      levelWord_reverseLayerOn, List.zip_map_left]
    congr 2
    have key : ∀ (R : List (TangleStrand r × ℕ × ℕ)) (off : ℕ),
        (∀ z ∈ R, z.1.1 = some i → z.2.2 = z.2.1) →
        junctionWord a off (R.map fun z => (reverseOn i z.1, z.2)) = junctionWord a off R := by
      intro R
      induction R with
      | nil => intro _ _; rfl
      | cons z R ih =>
        obtain ⟨x, A, B⟩ := z
        intro off h
        simp only [List.map_cons, junctionWord, ih _ fun z hz => h z (List.mem_cons_of_mem _ hz)]
        by_cases hx : x.1 = some i
        · obtain rfl : B = A := h (x, A, B) List.mem_cons_self hx
          simp
        · rw [reverseOn_of_ne i hx]
    refine key _ _ fun z hz hzi => ?_
    obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hz
    simp only [List.getElem?_zip_eq_some] at hP
    obtain ⟨x, A, B⟩ := z
    obtain ⟨hx, hA, hB⟩ := hP
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · obtain ⟨b, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
      obtain rfl : (none, b) = x := e
      simp at hzi
    rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
    · rw [(levelWord_eq T.isPath).2] at hx
      obtain ⟨b, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
      obtain rfl : (none, b) = x := e
      simp at hzi
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨t, t', σ, σ', g, g', c₁, c₂, -, -, -, -, hν⟩ := exists_pointSegments T.isPath hlt hx
    rw [(hν base μ).1] at hA
    rw [(hν base μ).2] at hB
    rw [← Option.some_injective _ hA, ← Option.some_injective _ hB,
      hμ _ σ g (c₁.trans hzi), hμ _ σ' g' (c₂.trans hzi)]
  · cases T.layers[j]? <;> simp [layerStage_reverseLayerOn]

/-- The pieces without turnbacks at the points of a level do not see directions. -/
theorem levelPieces_reverseOn (w : List (TangleStrand r)) (A B : List ℕ) (l : ℕ) :
    levelPieces (w.map (reverseOn i)) A B (fun _ => []) l =
      levelPieces w A B (fun _ => []) l := by
  simp only [levelPieces, List.zip_map_left]
  refine List.ext_getElem? fun P => ?_
  simp only [List.getElem?_mapIdx, List.getElem?_map]
  cases (w.zip (A.zip B))[P]? with
  | none => rfl
  | some z =>
    simp only [Option.map_some, Prod.map_fst, Prod.map_snd, id_eq]
    cases (reverseOn i z.1).2 <;> cases z.1.2 <;> simp [pointPiece, turnWord]

/-- The junctions without turnbacks below a cut do not see directions. -/
theorem lowerPieces_reverseLayerOn (u : List Bool) (ls : List (TangleLayer r))
    (base : Option (Fin r) → ℕ) (ν : ℕ × ℕ → ℕ) (L : List ℕ) (j : ℕ) :
    lowerPieces u (ls.map (reverseLayerOn i)) base ν (fun _ => []) L j =
      lowerPieces u ls base ν (fun _ => []) L j := by
  funext l
  simp only [lowerPieces, belowMultiplicities_reverseLayerOn, aboveMultiplicities_reverseLayerOn,
    levelWord_reverseLayerOn, levelPieces_reverseOn]

/-- The junctions without turnbacks above a cut do not see directions. -/
theorem upperPieces_reverseLayerOn (u : List Bool) (ls : List (TangleLayer r))
    (base : Option (Fin r) → ℕ) (ν : ℕ × ℕ → ℕ) (L : List ℕ) (j : ℕ) :
    upperPieces u (ls.map (reverseLayerOn i)) base ν (fun _ => []) L j =
      upperPieces u ls base ν (fun _ => []) L j := by
  funext l
  simp only [upperPieces, belowMultiplicities_reverseLayerOn, aboveMultiplicities_reverseLayerOn,
    levelWord_reverseLayerOn, levelPieces_reverseOn]

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T) (t : Fin r → ℤ) (m : Fin r → ℕ)

/-- **The cables are the same.** -/
theorem colourTower_reverseComponent :
    (M.reverseComponent i).colourTower t m = M.colourTower t m := by
  simp only [colourTower_eq, levelShift_reverseComponent]
  rw [show segmentBase (T.reverseComponent i).layers m = segmentBase T.layers m from
    segmentBase_reverseLayerOn i _ _]
  exact levelTower_reverseLayerOn i T _ _ _ _ fun s σ hs hc => by
    simp [segmentBase, hs, hc]

/-- **The towers of annuli on the other components are the same.** -/
theorem turnbackTower_reverseComponent {c : Fin r} (hc : c ≠ i) (p a : ℕ) (δ : ℤ) :
    (M.reverseComponent i).turnbackTower t m c (((M.reverseComponent i).path c).take p) a δ =
      M.turnbackTower t m c ((M.path c).take p) a δ := by
  simp only [turnbackTower_eq, levelShift_reverseComponent, path_reverseComponent, if_neg hc]
  rw [show segmentBase (T.reverseComponent i).layers m = segmentBase T.layers m from
    segmentBase_reverseLayerOn i _ _]
  refine levelTower_reverseLayerOn i T _ _ _ _ fun s σ hs hσ => ?_
  have : s ∉ (M.path c).take p := fun hm => by
    obtain ⟨σ', hσ', hc'⟩ := (M.isCircuit c).1.2.2.1 s (List.mem_of_mem_take hm)
    obtain rfl : σ = σ' := Option.some_injective _ (hs.symm.trans hσ')
    exact hc (Option.some_injective _ (hc'.symm.trans hσ))
  simp [segmentBase, hs, hσ, this]

/-- The movies of annuli born on the other components are the same. -/
theorem birthTower_reverseComponent (t' : Fin r → ℤ) (m' : Fin r → ℕ) {c : Fin r} (hc : c ≠ i)
    (a p : ℕ) :
    (M.reverseComponent i).birthTower t t' m m' c a p = M.birthTower t t' m m' c a p := by
  simp only [birthTower, colourTower_reverseComponent, turnbackTower_reverseComponent i M t m hc]
  rw [path_reverseComponent, if_neg hc]

/-- The movies of annuli dying on the other components are the same. -/
theorem deathTower_reverseComponent (t' : Fin r → ℤ) (m' : Fin r → ℕ) {c : Fin r} (hc : c ≠ i)
    (a p : ℕ) :
    (M.reverseComponent i).deathTower t' t m' m c a p = M.deathTower t' t m' m c a p := by
  simp only [deathTower, colourTower_reverseComponent, turnbackTower_reverseComponent i M t m hc]
  rw [path_reverseComponent, if_neg hc]

/-- **The band site**, the places numbered from the other side. -/
theorem IsBandSite.reverseComponent {M : TangleMarking T} {m : Fin r → ℕ} {i : Fin r} {a P₀ : ℕ}
    (h : M.IsBandSite m i a P₀) :
    (M.reverseComponent i).IsBandSite m i (m i - a) P₀ where
  place_le := Nat.sub_le _ _
  pos := by simpa [point_reverseComponent] using h.pos
  lt := by
    rw [point_reverseComponent]
    simpa [FramedTangle.reverseComponent] using h.lt
  inRange := by
    rw [point_reverseComponent]
    simpa [FramedTangle.reverseComponent, levelWord_reverseLayerOn] using h.inRange
  mark := by simpa [point_reverseComponent] using h.mark
  off P y hP hne hy := by
    rw [point_reverseComponent] at hy hne
    simp only [FramedTangle.reverseComponent, levelWord_reverseLayerOn, List.getElem?_map,
      Option.map_eq_some_iff] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa using h.off P x hP hne hx

theorem siteOffset_reverseComponent (c : Fin r) (P : ℕ) :
    (M.reverseComponent i).siteOffset m c P = M.siteOffset m c P := by
  simp only [siteOffset, point_reverseComponent]
  simp only [FramedTangle.reverseComponent, levelWord_reverseLayerOn, ← List.map_take,
    List.map_map, Function.comp_def, reverseOn_fst]

theorem siteLevel_reverseComponent (c : Fin r) :
    (M.reverseComponent i).siteLevel m c = M.siteLevel m c := by
  simp only [siteLevel, point_reverseComponent]
  simp only [FramedTangle.reverseComponent, levelWord_reverseLayerOn, List.map_map,
    Function.comp_def, reverseOn_fst]

/-- **The towers at the band are the same.** -/
theorem siteTower_reverseComponent (c : Fin r) (P₀ : ℕ) (q q' : ℕ → ℤ) (g : ℤ)
    (β : List PlanarPiece) :
    (M.reverseComponent i).siteTower m c P₀ q q' g β = M.siteTower m c P₀ q q' g β := by
  have level : ∀ (P : ℕ → List (ℕ × List PlanarPiece)) (q : ℕ → ℤ),
      stateTower (T.reverseComponent i).layers (cableBase m) (segmentBase T.layers m) P q =
        stateTower T.layers (cableBase m) (segmentBase T.layers m) P q := by
    intro P q
    simp only [stateTower, FramedTangle.reverseComponent, List.length_map]
    refine List.flatMap_congr fun l _ => ?_
    simp only [stateLevel, stateStage, junctionBalance, oddCrossings_reverseLayerOn,
      List.getElem?_map]
    congr 1
    cases T.layers[l]? <;> simp [layerStage_reverseLayerOn]
  simp only [siteTower, siteOffset_reverseComponent, siteLevel_reverseComponent,
    point_reverseComponent, middleTower]
  rw [show segmentBase (T.reverseComponent i).layers m = segmentBase T.layers m from
    segmentBase_reverseLayerOn i _ _, level, level]
  simp only [FramedTangle.reverseComponent, lowerPieces_reverseLayerOn,
    upperPieces_reverseLayerOn]

end TangleMarking

/-! ### The doublings -/

variable {D : TangleStrand r → List (TangleStrand r)}

theorem IsDoubling.comp_reverseOn (hD : IsDoubling D) :
    IsDoubling fun x => D (reverseOn i x) := fun x =>
  ⟨by simp only [reverseOn_reverse]; exact (hD _).1, (hD _).2⟩

/-- **The blocks are the same.** -/
theorem laneBlock_reverseOn (l : TangleLayer r) :
    laneBlock (fun x => D (reverseOn i x)) (reverseLayerOn i l) = laneBlock D l := by
  have e : (fun s => ((layerSegments (reverseLayerOn i l) 0)[s]?).elim [] fun σ : Segment r =>
      (fun x => D (reverseOn i x)) σ.strand) =
      fun s => ((layerSegments l 0)[s]?).elim [] fun σ : Segment r => D σ.strand :=
    funext fun s => by
    rw [layerSegments_reverseLayerOn, List.getElem?_map]
    cases (layerSegments l 0)[s]? with
    | none => rfl
    | some σ =>
      obtain ⟨⟨c, d⟩, X⟩ := σ
      by_cases h : c = some i
      · simp [reverseSegmentOn, h, reverseOn, TangleStrand.reverse]
      · simp [reverseSegmentOn, h, reverseOn]
  unfold laneBlock
  rw [e]
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  all_goals simp [cableLayer, reverseLayerOn, mapLayer, mapPiece, Piece.cap, Piece.cup, Piece.cross]

theorem flatMap_laneBlock_reverseOn (ls : List (TangleLayer r)) :
    (ls.map (reverseLayerOn i)).flatMap (laneBlock fun x => D (reverseOn i x)) =
      ls.flatMap (laneBlock D) := by
  simp only [List.flatMap_map, laneBlock_reverseOn]

theorem blockBottom_reverseOn (ls : List (TangleLayer r)) (j : ℕ) :
    blockBottom (fun x => D (reverseOn i x)) (ls.map (reverseLayerOn i)) j =
      blockBottom D ls j := by
  simp only [blockBottom, ← List.map_take, flatMap_laneBlock_reverseOn]

/-- The chains of a doubling, read in the diagram with `i` run the other way. -/
def reversedLanes (D : TangleStrand r → List (TangleStrand r)) (ls : List (TangleLayer r))
    (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (s : ℕ × ℕ) (a : ℕ) : List (ℕ × ℕ) :=
  match segmentAt ls s with
  | none => path s a
  | some σ => if σ.strand.1 = some i then (path s ((D σ.strand).length - 1 - a)).reverse
    else path s a

/-- **The chains of the doubling composed with the reversal.** -/
theorem IsPushedLanes.comp_reverseOn {T : FramedTangle r u v} {ls' : List (TangleLayer r)}
    {j₀ δ : ℕ} {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} (hD : IsDoubling D)
    (h : IsPushedLanes D u T.layers ls' j₀ δ path) :
    IsPushedLanes (fun x => D (reverseOn i x)) u (T.reverseComponent i).layers ls' j₀ δ
      (reversedLanes i D T.layers path) := by
  have hseg : ∀ s σ', segmentAt (T.reverseComponent i).layers s = some σ' →
      ∃ σ, segmentAt T.layers s = some σ ∧ σ' = reverseSegmentOn i σ ∧
        reverseOn i σ'.strand = σ.strand := by
    intro s σ' hs
    simp only [FramedTangle.reverseComponent, segmentAt_reverseLayerOn,
      Option.map_eq_some_iff] at hs
    obtain ⟨σ, hσ, rfl⟩ := hs
    refine ⟨σ, hσ, rfl, ?_⟩
    obtain ⟨⟨c, d⟩, X⟩ := σ
    by_cases hi : c = some i
    · simp [reverseSegmentOn, hi, reverseOn, TangleStrand.reverse]
    · simp [reverseSegmentOn, hi, reverseOn]
  have hlane : ∀ s σ, segmentAt T.layers s = some σ → ∀ a < (D σ.strand).length,
      ∃ a' < (D σ.strand).length, (σ.strand.1 = some i → a' = (D σ.strand).length - 1 - a) ∧
        (σ.strand.1 ≠ some i → a' = a) ∧ reversedLanes i D T.layers path s a =
          if σ.strand.1 = some i then (path s a').reverse else path s a' := by
    intro s σ hs a ha
    by_cases hi : σ.strand.1 = some i
    · exact ⟨_, by omega, fun _ => rfl, fun e => absurd hi e, by simp [reversedLanes, hs, hi]⟩
    · exact ⟨a, ha, fun e => absurd e hi, fun _ => rfl, by simp [reversedLanes, hs, hi]⟩
  have hmem : ∀ s σ, segmentAt T.layers s = some σ → ∀ a < (D σ.strand).length, ∀ t,
      (t ∈ reversedLanes i D T.layers path s a ↔
        t ∈ path s (if σ.strand.1 = some i then (D σ.strand).length - 1 - a else a)) := by
    intro s σ hs a _ t
    by_cases hi : σ.strand.1 = some i <;> simp [reversedLanes, hs, hi]
  constructor
  · intro s σ' hs a z ha hz
    obtain ⟨σ, hσ, e, ed⟩ := hseg s σ' hs
    simp only [ed] at ha hz
    obtain ⟨a', ha', h₁, h₂, hp⟩ := hlane s σ hσ a ha
    have place : ∀ Q : ℕ × ℕ, ((∃ d, (levelWord u T.layers Q.1)[Q.2]? =
          some (σ.strand.1, d)) →
        lanePoint (fun x => D (reverseOn i x)) u (T.reverseComponent i).layers j₀ δ s.1
          Q a = lanePoint D u T.layers j₀ δ s.1 Q a') := by
      rintro ⟨j, P⟩ ⟨d, hd⟩
      simp only [lanePoint, FramedTangle.reverseComponent, blockBottom_reverseOn,
        levelWord_reverseLayerOn]
      congr 1
      simp only [lanePlace, List.getElem?_map, hd, Option.map_some, Option.elim_some]
      simp only [reverseOn_reverseOn, flatPlace, ← List.map_take, List.map_map,
        Function.comp_def]
      congr 1
      have hn : (D (σ.strand.1, d)).length = (D σ.strand).length := by
        obtain ⟨c, b⟩ := σ.strand
        by_cases hb : d = b
        · rw [hb]
        · obtain rfl : d = !b := by cases d <;> cases b <;> simp_all
          exact (congrArg List.length (hD (c, b)).1).trans (by simp)
      by_cases hi : σ.strand.1 = some i
      · rw [reverseOn_of_eq i (x := (σ.strand.1, d)) hi, h₁ hi]
        simp only [TangleStrand.reverse, laneIndex, hn]
        cases d <;> simp
        omega
      · rw [reverseOn_of_ne i (x := (σ.strand.1, d)) hi, h₂ hi]
    obtain ⟨⟨d, hd, -⟩, ⟨d', hd', -⟩⟩ := endStrand_level T.isPath hσ
    have pt := place σ.tail ⟨d, hd⟩
    have ph := place σ.head ⟨d', hd'⟩
    by_cases hi : σ.strand.1 = some i
    · have ez : laneIndex (D σ.strand).length σ'.strand.2 a =
          laneIndex (D σ.strand).length σ.strand.2 a' := by
        rw [h₁ hi, e]
        simp only [reverseSegmentOn, hi, if_true, TangleStrand.reverse, laneIndex]
        cases σ.strand.2 <;> simp
        omega
      rw [ez] at hz
      have hj := (h.joins s σ hσ a' z ha' hz).reverse
      rw [hp, if_pos hi]
      subst e
      simp only [reverseSegmentOn, hi, if_true, Segment.tail, Segment.head,
        TangleStrand.reverse] at pt ph ⊢
      rw [pt, ph]
      convert hj using 1
      cases z.2 <;> cases σ.strand.2 <;> simp
    · have ee : σ' = σ := by simp [e, reverseSegmentOn, hi]
      subst ee
      rw [h₂ hi] at pt ph
      rw [hp, if_neg hi, h₂ hi, pt, ph]
      exact h.joins s σ' hσ a z ha hz
  · intro s σ' a hs ha
    obtain ⟨σ, hσ, -, ed⟩ := hseg s σ' hs
    simp only [ed] at ha
    obtain ⟨a', ha', -, -, hp⟩ := hlane s σ hσ a ha
    rw [hp]
    split_ifs
    exacts [List.nodup_reverse.2 (h.nodup s σ a' hσ ha'), h.nodup s σ a' hσ ha']
  · intro s σ₁ a s' σ₂ a' hs ha hs' ha' t ht ht'
    obtain ⟨σ, hσ, -, ed⟩ := hseg s σ₁ hs
    obtain ⟨τ, hτ, -, ed'⟩ := hseg s' σ₂ hs'
    simp only [ed] at ha
    simp only [ed'] at ha'
    rw [hmem s σ hσ a ha] at ht
    rw [hmem s' τ hτ a' ha'] at ht'
    obtain ⟨rfl, e⟩ := h.unique s σ _ s' τ _ hσ (by split_ifs <;> omega) hτ
      (by split_ifs <;> omega) t ht ht'
    obtain rfl : σ = τ := Option.some_injective _ (hσ.symm.trans hτ)
    exact ⟨rfl, by split_ifs at e <;> omega⟩
  · intro s σ' a hs ha t ht
    obtain ⟨σ, hσ, -, ed⟩ := hseg s σ' hs
    simp only [ed] at ha
    rw [hmem s σ hσ a ha] at ht
    simp only [FramedTangle.reverseComponent, blockBottom_reverseOn]
    exact h.level s σ _ hσ (by split_ifs <;> omega) t ht
  · intro t ht
    rcases h.cover t ht with hb | ⟨s, σ, a, hσ, ha, hta⟩
    · exact Or.inl (by simpa [FramedTangle.reverseComponent, blockBottom_reverseOn] using hb)
    refine Or.inr ⟨s, reverseSegmentOn i σ, if σ.strand.1 = some i then
      (D σ.strand).length - 1 - a else a, ?_, ?_, ?_⟩
    · simp [FramedTangle.reverseComponent, segmentAt_reverseLayerOn, hσ]
    · obtain ⟨⟨c, d⟩, X⟩ := σ
      simp only [Segment.strand] at ha ⊢
      by_cases hi : c = some i
      · subst hi
        simp [reverseSegmentOn, reverseOn, TangleStrand.reverse]
        omega
      · simpa [reverseSegmentOn, hi, reverseOn] using ha
    · rw [hmem s σ hσ _ (by split_ifs <;> omega)]
      split_ifs
      · rwa [show (D σ.strand).length - 1 - ((D σ.strand).length - 1 - a) = a by omega]
      · exact hta

end FoamCat
