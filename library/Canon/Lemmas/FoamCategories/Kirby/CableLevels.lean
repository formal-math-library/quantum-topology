/-
The tower of a cable, level by level.
-/
import Canon.Lemmas.FoamCategories.Kirby.TurnbackTower
import Canon.Lemmas.FoamCategories.Kirby.CrossingParity

/-!
# The tower of a cable, level by level

The lowest junction of a renormalized cable tower has the shifts of Khovanov's complex for the
directed cable, less half of its writhe and less the shifts of the other stages.  Positive and
negative crossings count alike in it: it takes half of all crossings, rounded down, and the stages
of the layers have already taken half of theirs.  What is left comes from the layers with an odd
number of crossings, the crossings of two strands of odd multiplicity.

## Main definitions

* `FoamCat.junctionStage`, `FoamCat.layerStage`: the stages of a cable tower.
* `FoamCat.levelTower`: the tower of these stages.

## Main results

* `FoamCat.layerCrossings_cableLayer`: the crossings in the cable of a layer.
* `FoamCat.multiplicities_straight`: a cable has no turnbacks.
* `FoamCat.normalizedTower_cableTower`, `FoamCat.TangleMarking.colourTower_eq`,
  `FoamCat.TangleMarking.turnbackTower_eq`: the towers of a satellite have these stages.
-/

open Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- The number of crossings in a sequence of layers. -/
def layerCrossings (ls : List (TangleLayer r)) : ℕ :=
  ((ls.map PlanarPiece.ofLayer).map PlanarPiece.crossings).sum

/-- Every crossing is positive or negative. -/
theorem crossingCount_add (ls : List (TangleLayer r)) :
    crossingCount 1 ls + crossingCount (-1) ls = layerCrossings ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [crossingCount, layerCrossings, List.countP_cons, List.map_cons, List.sum_cons]
      at ih ⊢
    rw [← ih]
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    · simp [PlanarPiece.ofLayer, PlanarPiece.crossings]
    · simp [PlanarPiece.ofLayer, PlanarPiece.crossings]
    · have h : crossingSign x y o = 1 ∨ crossingSign x y o = -1 := by
        unfold crossingSign
        split_ifs <;> simp
      rcases h with h | h <;> simp [PlanarPiece.ofLayer, PlanarPiece.crossings, h] <;> omega

/-- The crossings of two sequences of layers, one after the other. -/
theorem layerCrossings_append (ls ls' : List (TangleLayer r)) :
    layerCrossings (ls ++ ls') = layerCrossings ls + layerCrossings ls' := by
  simp [layerCrossings]

/-- The crossings of several sequences of layers. -/
theorem layerCrossings_flatten : ∀ L : List (List (TangleLayer r)),
    layerCrossings L.flatten = (L.map layerCrossings).sum
  | [] => rfl
  | ls :: L => by
    rw [List.flatten_cons, layerCrossings_append, layerCrossings_flatten L, List.map_cons,
      List.sum_cons]

/-- A strand that passes others crosses each of them once. -/
theorem layerCrossings_pass (z : TangleStrand r) (o : Bool) (a b : List (TangleStrand r)) :
    ∀ p ws, layerCrossings ((Layer.pass z o p ws).map (Layer.whisker a b)) = ws.length
  | _, [] => rfl
  | p, x :: ws => by
    have h := layerCrossings_pass z o a b (p ++ [x]) ws
    rw [Layer.pass, List.map_cons, List.length_cons, ← h, add_comm]
    rfl

/-- **The crossings in the cable of a layer**: every parallel of the one strand of a crossing
meets every parallel of the other. -/
theorem layerCrossings_cableLayer (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) :
    layerCrossings (cableLayer e l) = match l.2.1 with
      | .inr (.inr (.inr _)) => (e l.1.length).length * (e (l.1.length + 1)).length
      | _ => 0 := by
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  · refine List.sum_eq_zero fun c hc => ?_
    simp only [cableLayer, List.mem_map, List.mem_mapIdx] at hc
    obtain ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩ := hc
    rfl
  · refine List.sum_eq_zero fun c hc => ?_
    simp only [cableLayer, List.mem_map, List.mem_mapIdx] at hc
    obtain ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩ := hc
    rfl
  · simp only [cableLayer]
    rw [layerCrossings_flatten, List.sum_eq_card_nsmul _ (e (p.length + 1)).length,
      List.length_map, List.length_reverse, List.length_mapIdx, smul_eq_mul]
    intro c hc
    simp only [List.mem_map, List.mem_reverse, List.mem_mapIdx] at hc
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hc
    exact layerCrossings_pass _ _ _ _ _ _

/-- The number of parallels. -/
theorem length_parallelStrands (n : ℕ) (x : TangleStrand r) :
    (parallelStrands n x).length = n := by
  simp only [parallelStrands]
  split <;> simp

/-- The strands of a piece, one for each of its segments. -/
theorem map_strand_layerSegments (l : TangleLayer r) (j : ℕ) :
    (layerSegments l j).map Segment.strand = l.1 ++ (match l.2.1 with
      | .inl f => f.elim
      | .inr (.inl x) => [x]
      | .inr (.inr (.inl x)) => [x]
      | .inr (.inr (.inr (x, y, _))) => [x, y]) ++ l.2.2 := by
  obtain ⟨p, piece, q⟩ := l
  simp only [layerSegments, List.map_append]
  congr 1
  · congr 1
    · exact List.ext_getElem (by simp) (by simp [strand_ofUpward])
    · rcases piece with f | x | x | ⟨x, y, o⟩
      · exact f.elim
      all_goals simp [strand_ofUpward]
  · exact List.ext_getElem (by simp) (by simp [strand_ofUpward])

/-- The number of crossings of two strands with odd multiplicities. -/
def oddCrossings (base : Option (Fin r) → ℕ) (ls : List (TangleLayer r)) : ℕ :=
  (ls.map fun l => match l.2.1 with
    | .inr (.inr (.inr (x, y, _))) => if Odd (base x.1) ∧ Odd (base y.1) then 1 else 0
    | _ => 0).sum

section Levels

variable (u : List Bool) (ls : List (TangleLayer r))

/-- The shift of the lowest junction that balances a pair of odd multiplicities. -/
def junctionBalance (base : Option (Fin r) → ℕ) (j : ℕ) : ℤ :=
  if j = 0 then -((oddCrossings base ls / 2 : ℕ) : ℤ) else 0

/-- The stage of a cable tower at a level. -/
def junctionStage (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (a : ℕ) (q : ℕ → ℤ) (j : ℕ) :
    TowerStage :=
  ⟨junctionBalance ls base j, junctionBalance ls base j + q j,
    junctionWord a 0 ((levelWord u ls j).zip
      ((belowMultiplicities u ls base μ j).zip (aboveMultiplicities u ls base μ j)))⟩

/-- The stage of a cable tower for a layer. -/
def layerStage (μ : ℕ × ℕ → ℕ) (l : TangleLayer r) (j : ℕ) : TowerStage :=
  .balanced ((cableLayer
    (fun s => ((layerSegments l j)[s]?).elim [] fun σ => parallelStrands (μ (j, s)) σ.strand)
    l).map PlanarPiece.ofLayer)

/-- The stages that a level contributes to a cable tower. -/
def levelStages (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (a : ℕ) (q : ℕ → ℤ) (j : ℕ) :
    List TowerStage :=
  junctionStage u ls base μ a q j :: (ls[j]?).elim [] fun l => [layerStage μ l j]

/-- The tower of these stages: the segment `s` has the multiplicity `μ s`, and `base` gives the
multiplicities at the ends and up to parity. -/
def levelTower (base : Option (Fin r) → ℕ) (μ : ℕ × ℕ → ℕ) (a : ℕ) (q : ℕ → ℤ) :
    List TowerStage :=
  (List.range (ls.length + 1)).flatMap (levelStages u ls base μ a q)

end Levels

variable {u v : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
  {μ : ℕ × ℕ → ℕ}

/-- In a cable, the crossings of two strands with odd multiplicities become layers with an odd
number of crossings. -/
theorem layerCrossings_cabled_mod_two
    (hμ : ∀ s σ, segmentAt ls s = some σ → μ s % 2 = base σ.strand.1 % 2) {j : ℕ}
    {l : TangleLayer r} (hl : ls[j]? = some l) :
    (layerStage μ l j).crossings % 2 = oddCrossings base [l] := by
  change layerCrossings (cableLayer _ _) % 2 = _
  rw [layerCrossings_cableLayer]
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  · rfl
  · rfl
  · obtain ⟨⟨σ, h1, h2⟩, τ, h3, h4⟩ := segmentAt_cross hl
    have h5 := hμ _ _ h1
    have h6 := hμ _ _ h3
    rw [h2] at h5
    rw [h4] at h6
    simp only [segmentAt, hl, Option.bind_some] at h1 h3
    simp only [h1, h3, Option.elim_some, length_parallelStrands, oddCrossings, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.odd_iff, ← h5, ← h6]
    rcases Nat.mod_two_eq_zero_or_one (μ (j, p.length)) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one (μ (j, p.length + 1)) with h' | h' <;>
      simp [Nat.mul_mod, h, h']

/-- The parallels of a segment depend only on its strand, so the number of the layer does not
matter. -/
theorem balanced_cabledLayer (l : TangleLayer r) (j : ℕ) :
    TowerStage.balanced ((cabledLayer l fun s => μ (j, s)).map PlanarPiece.ofLayer) =
      layerStage μ l j := by
  have h (i s : ℕ) : ((layerSegments l i)[s]?).elim []
      (fun σ => parallelStrands (μ (j, s)) σ.strand) =
        (((layerSegments l i).map Segment.strand)[s]?).elim [] (parallelStrands (μ (j, s))) := by
    rw [List.getElem?_map]
    cases (layerSegments l i)[s]? <;> rfl
  simp only [cabledLayer, layerStage, h, map_strand_layerSegments]

/-- The stages of these layers, with half of their crossings off both degrees. -/
abbrev cabledStages (ls : List (TangleLayer r)) (μ : ℕ × ℕ → ℕ) : List TowerStage :=
  (cabledLayers ls μ).map fun L => TowerStage.balanced (L.map PlanarPiece.ofLayer)

/-- The stage of one layer. -/
theorem toList_getElem?_cabledStages (ls : List (TangleLayer r)) (μ : ℕ × ℕ → ℕ) (j : ℕ) :
    (cabledStages ls μ)[j]?.toList = (ls[j]?).elim [] fun l => [layerStage μ l j] := by
  rw [List.getElem?_map, List.getElem?_zipWith]
  rcases lt_or_ge j ls.length with hj | hj
  · simp [hj, balanced_cabledLayer]
  · simp [hj]

/-- The crossings of a tower of layers, in terms of the heights of its stages. -/
theorem layerCrossings_flatten_eq : ∀ D : List (List (TangleLayer r)),
    (layerCrossings D.flatten : ℤ) = ((D.map fun L => layerCrossings L % 2).sum : ℕ) -
      2 * ((D.map fun L => TowerStage.balanced (L.map PlanarPiece.ofLayer)).map
        TowerStage.hShift).sum
  | [] => rfl
  | L :: D => by
    have h := layerCrossings_flatten_eq D
    have h1 : (TowerStage.balanced (L.map PlanarPiece.ofLayer)).hShift =
      -((layerCrossings L / 2 : ℕ) : ℤ) := rfl
    rw [List.flatten_cons, layerCrossings_append]
    simp only [List.map_cons, List.sum_cons, h1]
    omega

/-- **The shift of the lowest junction.**  Half of the writhe off Khovanov's height takes half of
all crossings, and the stages of the layers leave of it half of the crossings of two strands with
odd multiplicities. -/
theorem balance_eq (hμ : ∀ s σ, segmentAt ls s = some σ → μ s % 2 = base σ.strand.1 % 2) :
    -(crossingCount (-1) (cabledLayers ls μ).flatten : ℤ) -
        ((crossingCount 1 (cabledLayers ls μ).flatten : ℤ) -
          crossingCount (-1) (cabledLayers ls μ).flatten) / 2 -
        ((cabledStages ls μ).map TowerStage.hShift).sum =
      -((oddCrossings base ls / 2 : ℕ) : ℤ) := by
  have h1 : ((cabledLayers ls μ).map fun L => layerCrossings L % 2).sum = oddCrossings base ls := by
    refine congrArg List.sum (List.ext_getElem (by simp) fun j hj hj' => ?_)
    have hl := List.getElem?_eq_getElem (l := ls) (i := j) (by simpa using hj')
    simp only [List.getElem_map, List.getElem_zipWith, List.getElem_range]
    have h := layerCrossings_cabled_mod_two hμ hl
    rw [← balanced_cabledLayer] at h
    exact h.trans (List.sum_singleton)
  have h2 : _ = _ - 2 * ((cabledStages ls μ).map TowerStage.hShift).sum :=
    layerCrossings_flatten_eq (cabledLayers ls μ)
  have h3 := crossingCount_add (cabledLayers ls μ).flatten
  omega

/-- The rows of slots in a list cut into three parts. -/
theorem map_slots {α β : Type} (f : α → β) (A B C : List α) :
    (List.range A.length).map (fun s => ((A ++ B ++ C)[s]?).map f) = A.map (fun x => some (f x)) ∧
    (List.range' (A.length + B.length) C.length).map (fun s => ((A ++ B ++ C)[s]?).map f) =
      C.map (fun x => some (f x)) := by
  refine ⟨List.ext_getElem (by simp) fun i h h' => ?_, List.ext_getElem (by simp) fun i h h' => ?_⟩
  · simp [List.getElem?_append, (by simpa using h : i < A.length)]
  · simp [Nat.add_assoc, (by simpa using h' : i < C.length)]

/-- The components of the segments at the points below a layer are those of its lower word. -/
theorem map_bottomSlots (l : TangleLayer r) (j : ℕ) :
    (bottomSlots l).map (fun s => ((layerSegments l j)[s]?).map fun σ => σ.strand.1) =
      (l.dom TangleStrand.reverse PEmpty.elim).map fun x => some x.1 := by
  have h := map_strand_layerSegments l j
  have hget : ∀ s, ((layerSegments l j)[s]?).map (fun σ : Segment r => σ.strand.1) =
      (((layerSegments l j).map Segment.strand)[s]?).map Prod.fst := fun s => by
    rw [List.getElem?_map, Option.map_map]; rfl
  simp only [hget, h]
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · obtain ⟨hA, hC⟩ := map_slots Prod.fst p [x] q
    simp [bottomSlots, Layer.dom, Piece.dom, TangleStrand.reverse] at hA hC ⊢
    simp [hA, hC]
  · obtain ⟨hA, hC⟩ := map_slots Prod.fst p [x] q
    simp [bottomSlots, Layer.dom, Piece.dom] at hA hC ⊢
    simp [hA, hC]
  · obtain ⟨hA, hC⟩ := map_slots Prod.fst p [x, y] q
    simp [bottomSlots, Layer.dom, Piece.dom] at hA hC ⊢
    simp [hA, hC]

/-- The components of the segments at the points above a layer are those of its upper word. -/
theorem map_topSlots (l : TangleLayer r) (j : ℕ) :
    (topSlots l).map (fun s => ((layerSegments l j)[s]?).map fun σ => σ.strand.1) =
      (l.cod TangleStrand.reverse PEmpty.elim).map fun x => some x.1 := by
  have h := map_strand_layerSegments l j
  have hget : ∀ s, ((layerSegments l j)[s]?).map (fun σ : Segment r => σ.strand.1) =
      (((layerSegments l j).map Segment.strand)[s]?).map Prod.fst := fun s => by
    rw [List.getElem?_map, Option.map_map]; rfl
  simp only [hget, h]
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · obtain ⟨hA, hC⟩ := map_slots Prod.fst p [x] q
    simp [topSlots, Layer.cod, Piece.cod] at hA hC ⊢
    simp [hA, hC]
  · obtain ⟨hA, hC⟩ := map_slots Prod.fst p [x] q
    simp [topSlots, Layer.cod, Piece.cod, TangleStrand.reverse] at hA hC ⊢
    simp [hA, hC]
  · obtain ⟨hA, hC⟩ := map_slots Prod.fst p [x, y] q
    simp [topSlots, Layer.cod, Piece.cod] at hA hC ⊢
    simp [hA, hC]

/-- The word at a level is the lower word of the layer above it, and the last one is the top. -/
theorem levelWord_eq
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) :
    (∀ j l, ls[j]? = some l → levelWord u ls j = l.dom TangleStrand.reverse PEmpty.elim) ∧
      levelWord u ls ls.length = v.map fun b => (none, b) := by
  suffices ∀ (ls : List (TangleLayer r)) (w : List (TangleStrand r)),
      IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim w ls (v.map fun b => (none, b)) →
      ∀ j ≤ ls.length,
        ((j.casesOn w fun i => (ls[i]?).elim [] (Layer.cod TangleStrand.reverse PEmpty.elim)) :
          List (TangleStrand r)) =
        (ls[j]?).elim (v.map fun b => (none, b)) (Layer.dom TangleStrand.reverse PEmpty.elim) by
    have hlev : ∀ j, levelWord u ls j = ((j.casesOn (u.map fun b => (none, b)) fun i =>
        (ls[i]?).elim [] (Layer.cod TangleStrand.reverse PEmpty.elim)) : List (TangleStrand r)) :=
      fun j => by cases j <;> rfl
    refine ⟨fun j l hl => ?_, ?_⟩
    · rw [hlev, this ls _ h j (List.getElem?_eq_some_iff.1 hl).1.le, hl]; rfl
    · rw [hlev, this ls _ h _ le_rfl, List.getElem?_eq_none le_rfl]; rfl
  intro ls
  induction ls with
  | nil =>
    intro w hw j hj
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    exact hw
  | cons l ls ih =>
    intro w hw j hj
    obtain ⟨hw, htail⟩ := hw
    cases j with
    | zero => exact hw
    | succ i =>
      have := ih _ htail i (Nat.le_of_succ_le_succ hj)
      cases i <;> simpa using this

/-- A junction whose multiplicities agree below and above is straight. -/
theorem junctionWord_eq_nil : ∀ (R : List (TangleStrand r × ℕ × ℕ)) (a off : ℕ),
    (∀ z ∈ R, z.2.2 = z.2.1) → junctionWord a off R = []
  | [], _, _, _ => rfl
  | (x, A, B) :: R, a, off, h => by
    have h0 : B = A := h (x, A, B) List.mem_cons_self
    rw [junctionWord, if_neg (by omega), if_neg (by omega), List.nil_append,
      junctionWord_eq_nil R a _ fun z hz => h z (List.mem_cons_of_mem _ hz)]

/-- Equal multiplicities below and above a level. -/
theorem eq_of_mem_zip_zip {α : Type} : ∀ {w : List α} {m : List ℕ} {z : α × ℕ × ℕ},
    z ∈ w.zip (m.zip m) → z.2.2 = z.2.1
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: w, _ :: m, z, h => by
    rcases List.mem_cons.1 h with rfl | h
    · rfl
    · exact eq_of_mem_zip_zip h

/-- **A cable with the colours of the components carries them at every level**, below and above,
for any multiplicities that give open ends one strand. -/
theorem multiplicities_straight (T : FramedTangle r u v) {base : Option (Fin r) → ℕ}
    (hbase : base none = 1) (m : Fin r → ℕ) {j : ℕ} (hj : j ≤ T.layers.length) :
    belowMultiplicities u T.layers base (segmentBase T.layers m) j =
        (levelWord u T.layers j).map (fun y => cableBase m y.1) ∧
      aboveMultiplicities u T.layers base (segmentBase T.layers m) j =
        (levelWord u T.layers j).map fun y => cableBase m y.1 := by
  have key : ∀ {slots : List ℕ} {w : List (TangleStrand r)} {j : ℕ} {l : TangleLayer r},
      T.layers[j]? = some l → slots.map (fun s => ((layerSegments l j)[s]?).map fun σ =>
        σ.strand.1) = w.map (fun x => some x.1) →
      slots.map (fun s => segmentBase T.layers m (j, s)) = w.map fun y => cableBase m y.1 := by
    intro slots w j l hl h
    have h' := congrArg (List.map fun c : Option (Option (Fin r)) => c.elim 0 (cableBase m)) h
    simp only [List.map_map, Function.comp_def, Option.elim_map, Option.elim_some] at h'
    simpa only [segmentBase, segmentAt, hl, Option.bind_some] using h'
  constructor
  · rcases j with _ | j
    · simp [belowMultiplicities, levelWord, hbase, cableBase, Function.comp_def]
    · have hl := List.getElem?_eq_getElem (show j < T.layers.length from hj)
      simpa [belowMultiplicities, levelWord, hl] using key hl (map_topSlots _ j)
  · rcases hj.lt_or_eq with hlt | rfl
    · have hl := List.getElem?_eq_getElem hlt
      rw [(levelWord_eq T.isPath).1 j _ hl]
      simpa [aboveMultiplicities, hl] using key hl (map_bottomSlots _ j)
    · simp [aboveMultiplicities, (levelWord_eq T.isPath).2, hbase, cableBase, Function.comp_def]

/-- Numbering the members of a list in which the blocks `x j`, `S j` of two follow each other, up to
the last of one. -/
theorem mapIdx_flatMap_range {α β : Type} (f : ℕ → α → β) (x : ℕ → α) (S : List α) :
    ((List.range (S.length + 1)).flatMap fun j => x j :: S[j]?.toList).mapIdx f =
      (List.range (S.length + 1)).flatMap fun j =>
        f (2 * j) (x j) :: (S[j]?.map (f (2 * j + 1))).toList := by
  have h : ∀ n ≤ S.length, ((List.range n).flatMap fun j => x j :: S[j]?.toList).mapIdx f =
      ((List.range n).flatMap fun j => f (2 * j) (x j) :: (S[j]?.map (f (2 * j + 1))).toList) ∧
      ((List.range n).flatMap fun j => x j :: S[j]?.toList).length = 2 * n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hn)
      have hS : S[n]? = some S[n] := List.getElem?_eq_getElem hn
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.mapIdx_append,
        List.length_append, h₁, h₂, hS, Option.toList_some, List.mapIdx_cons, List.mapIdx_nil,
        Option.map_some, List.length_cons, List.length_nil]
      refine ⟨?_, by ring⟩
      congr 3
      · ring_nf
      · ring_nf
  obtain ⟨h₁, h₂⟩ := h _ le_rfl
  simp [List.range_succ, List.mapIdx_append, h₁, h₂]

/-- A change of the first of several blocks, none of which is empty. -/
theorem modifyHead_flatMap_range {α : Type} (f : α → α) (x : ℕ → α) (S : ℕ → List α) (n : ℕ) :
    ((List.range (n + 1)).flatMap fun j => x j :: S j).modifyHead f =
      (List.range (n + 1)).flatMap fun j => (if j = 0 then f (x j) else x j) :: S j := by
  simp only [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.cons_append,
    List.modifyHead_cons, if_true, Nat.succ_ne_zero, if_false]

/-- A sum over blocks of two, in which only the first block has a share besides the list `S`. -/
theorem sum_map_flatMap_range {α β : Type} [AddCommMonoid β] (f : α → β) (x : ℕ → α) (S : List α)
    (hx : ∀ j, j ≠ 0 → f (x j) = 0) :
    (((List.range (S.length + 1)).flatMap fun j => x j :: S[j]?.toList).map f).sum =
      f (x 0) + (S.map f).sum := by
  induction S using List.reverseRecOn with
  | nil => simp
  | append_singleton S y ih =>
    have h : ((List.range (S.length + 1)).flatMap fun j => x j :: (S ++ [y])[j]?.toList) =
        ((List.range (S.length + 1)).flatMap fun j => x j :: S[j]?.toList) ++ [y] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_append, List.append_assoc]
      refine congrArg₂ _ (List.flatMap_congr fun j hj => ?_) (by simp)
      rw [List.getElem?_append_left (List.mem_range.1 hj)]
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append, h]
    simp [ih, hx, add_assoc]

/-- **A renormalized tower of cabled layers, level by level.** -/
theorem normalizedTower_blockTower (J : ℕ → List PlanarPiece)
    (hμ : ∀ s σ, segmentAt ls s = some σ → μ s % 2 = base σ.strand.1 % 2) :
    normalizedTower none (blockTower (cabledLayers ls μ) J) =
      (List.range ((cabledStages ls μ).length + 1)).flatMap fun j =>
        (junctionBalance ls base j, junctionBalance ls base j, J j) ::
          (cabledStages ls μ)[j]?.toList := by
  have h := balance_eq hμ
  have hq : ((cabledStages ls μ).map TowerStage.qShift).sum =
      ((cabledStages ls μ).map TowerStage.hShift).sum := by
    rw [List.map_map, List.map_map]
    rfl
  have e : (cabledLayers ls μ).length = (cabledStages ls μ).length := by simp
  rw [blockTower, e, normalizedTower, Option.elim_none,
    sum_map_flatMap_range _ _ _ fun j hj => if_neg hj,
    sum_map_flatMap_range _ _ _ fun j hj => if_neg hj, modifyHead_flatMap_range]
  refine List.flatMap_congr fun j _ => congrArg (· :: _) ?_
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [cabledStages] at h hq
    simp only [TowerStage.addShift, TowerStage.hShift, TowerStage.qShift, junctionBalance, if_true,
      Prod.mk.injEq, and_true]
    omega
  · simp [hj, junctionBalance]

variable {T : FramedTangle r u v} (M : TangleMarking T)

/-- The renormalized tower of a cable, level by level. -/
theorem normalizedTower_cableTower (m : Fin r → ℕ) :
    normalizedTower none (cableTower T m) =
      levelTower u T.layers (cableBase m) (segmentBase T.layers m) 0 0 := by
  have e : (cabledStages T.layers (segmentBase T.layers m)).length = T.layers.length := by simp
  rw [cableTower, normalizedTower_blockTower (base := cableBase m) _
    fun s σ hs => by simp [segmentBase, hs], e]
  refine List.flatMap_congr fun j hj => ?_
  obtain ⟨hb, ha⟩ := multiplicities_straight T (base := cableBase m) rfl m
    (Nat.lt_succ_iff.1 (List.mem_range.1 hj))
  rw [levelStages, junctionStage, hb, ha, toList_getElem?_cabledStages,
    junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz, Pi.zero_apply, add_zero]

/-- The quantum shifts of the junctions: `q i` at the marked level of the component `i`. -/
def TangleMarking.levelShift (q : Fin r → ℤ) (j : ℕ) : ℤ :=
  ∑ i, if (M.point i).1 = j then q i else 0

/-- The shifts of colours are added level by level. -/
theorem TangleMarking.addShifts_flatMap (q : Fin r → ℤ) (x : ℕ → TowerStage)
    (S : List TowerStage) :
    M.addShifts q ((List.range (S.length + 1)).flatMap fun j => x j :: S[j]?.toList) =
      (List.range (S.length + 1)).flatMap fun j =>
        ((x j).1, (x j).2.1 + M.levelShift q j, (x j).2.2) :: S[j]?.toList := by
  rw [addShifts, mapIdx_flatMap_range]
  refine List.flatMap_congr fun j _ => List.cons_eq_cons.2 ⟨Prod.ext rfl (Prod.ext ?_ rfl), ?_⟩
  · exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
      if_congr (mul_right_inj' two_ne_zero) rfl rfl)
  · cases S[j]? with
    | none => rfl
    | some y =>
      refine congrArg (fun y => [y]) (Prod.ext rfl (Prod.ext ?_ rfl))
      exact (congrArg (y.2.1 + ·) (Finset.sum_eq_zero fun i _ =>
        if_neg (show 2 * (M.point i).1 ≠ 2 * j + 1 by omega))).trans (add_zero _)

/-- The tower of colours, level by level. -/
theorem TangleMarking.colourTower_eq (t : Fin r → ℤ) (m : Fin r → ℕ) :
    M.colourTower t m = levelTower u T.layers (cableBase m) (segmentBase T.layers m) 0
      (M.levelShift fun j => -t j) := by
  have e : (cabledStages T.layers (segmentBase T.layers m)).length = T.layers.length := by simp
  rw [colourTower, cableTower, normalizedTower_blockTower (base := cableBase m) _
    fun s σ hs => by simp [segmentBase, hs], addShifts_flatMap, e]
  refine List.flatMap_congr fun j hj => ?_
  obtain ⟨hb, ha⟩ := multiplicities_straight T (base := cableBase m) rfl m
    (Nat.lt_succ_iff.1 (List.mem_range.1 hj))
  rw [levelStages, junctionStage, hb, ha, toList_getElem?_cabledStages,
    junctionWord_eq_nil _ _ _ fun z hz => eq_of_mem_zip_zip hz]

/-- The tower of a travelling turnback, level by level. -/
theorem TangleMarking.turnbackTower_eq (t : Fin r → ℤ) (m : Fin r → ℕ) (i : Fin r)
    (J : List (ℕ × ℕ)) (a : ℕ) (δ : ℤ) : M.turnbackTower t m i J a δ =
      levelTower u T.layers (cableBase m)
        (fun s => segmentBase T.layers m s + if s ∈ J then 2 else 0) a
        (M.levelShift fun j => -t j + if j = i then δ else 0) := by
  have e : (cabledStages T.layers (grownMultiplicity T.layers m J)).length = T.layers.length := by
    simp
  rw [turnbackTower, normalizedTower_blockTower (base := cableBase m) _ fun s σ hs => ?_,
    addShifts_flatMap, e]
  · refine List.flatMap_congr fun j _ => ?_
    rw [toList_getElem?_cabledStages]
    cases j <;> rfl
  · simp only [grownMultiplicity, segmentBase, hs, Option.elim_some]
    split_ifs <;> simp

end FoamCat
