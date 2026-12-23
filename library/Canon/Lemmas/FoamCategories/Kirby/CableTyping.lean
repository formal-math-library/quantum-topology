/-
The towers of cables begin and end on the ends of the diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.CableLevels
import Canon.Lemmas.FoamCategories.Kirby.TurnbackMovies

/-!
# Cable towers are well typed

When every segment carries the multiplicity of its component or two strands more, the junctions
and cabled layers of a diagram fit together: the tower begins on one strand for each bottom end of
the diagram and ends on one for each top end.  So the towers of colours, and of annuli being born
and dying, are objects between these ends.

## Main results

* `FoamCat.towerAfter_levelTower`: the strands above a cable tower.
* `FoamCat.TangleMarking.towerAfter_colourTower`, `towerAfter_turnbackTower`,
  `towerAfter_birthTower`, `towerAfter_deathTower`: those of the towers of a satellite.
* `FoamCat.FramedTangle.nonempty_marking`: every framed tangle has a marking.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ}

/-- Two words one after the other. -/
theorem wordAfter_append : ∀ (n : ℕ) (v w : List PlanarPiece),
    wordAfter n (v ++ w) = wordAfter (wordAfter n v) w
  | _, [], _ => rfl
  | _, p :: v, w => wordAfter_append (p.after _) v w

/-- Each cap takes off two strands. -/
theorem wordAfter_of_caps : ∀ (n : ℕ) (w : List PlanarPiece), (∀ p ∈ w, ∃ i, p = .cap i) →
    wordAfter n w = n - 2 * w.length
  | _, [], _ => rfl
  | n, p :: w, h => by
    obtain ⟨i, rfl⟩ := h p List.mem_cons_self
    rw [wordAfter, wordAfter_of_caps _ w fun q hq => h q (List.mem_cons_of_mem _ hq),
      PlanarPiece.after, List.length_cons]
    omega

/-- Each cup adds two strands. -/
theorem wordAfter_of_cups : ∀ (n : ℕ) (w : List PlanarPiece), (∀ p ∈ w, ∃ i, p = .cup i) →
    wordAfter n w = n + 2 * w.length
  | _, [], _ => rfl
  | n, p :: w, h => by
    obtain ⟨i, rfl⟩ := h p List.mem_cons_self
    rw [wordAfter, wordAfter_of_cups _ w fun q hq => h q (List.mem_cons_of_mem _ hq),
      PlanarPiece.after, List.length_cons]
    omega

/-- Crossings keep the number of strands. -/
theorem wordAfter_of_crossings : ∀ (n : ℕ) (w : List PlanarPiece),
    (∀ p ∈ w, ∃ i o, p = .cross i o) → wordAfter n w = n
  | _, [], _ => rfl
  | n, p :: w, h => by
    obtain ⟨i, o, rfl⟩ := h p List.mem_cons_self
    exact wordAfter_of_crossings _ w fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- The multiplicities at a row of points: those of the components there or two more. -/
theorem forall₂_multiplicity {base : Option (Fin r) → ℕ} (l : TangleLayer r) (j : ℕ)
    (μ : ℕ → ℕ) (hμ : ∀ s σ, (layerSegments l j)[s]? = some σ →
      μ s = base σ.strand.1 ∨ μ s = base σ.strand.1 + 2)
    (slots : List ℕ) (w : List (TangleStrand r))
    (h : slots.map (fun s => ((layerSegments l j)[s]?).map fun σ => σ.strand.1) =
      w.map fun x => some x.1) :
    List.Forall₂ (fun x A => A = base x.1 ∨ A = base x.1 + 2) w (slots.map μ) := by
  induction slots generalizing w with
  | nil =>
    cases w with
    | nil => exact .nil
    | cons x w => simp at h
  | cons s slots ih =>
    cases w with
    | nil => simp at h
    | cons x w =>
      simp only [List.map_cons, List.cons.injEq, Option.map_eq_some_iff] at h
      obtain ⟨⟨σ, hσ, hx⟩, hrest⟩ := h
      exact .cons (hx ▸ hμ s σ hσ) (ih w hrest)

/-- **A junction** joins multiplicities that differ by nothing or two. -/
theorem wordAfter_junctionWord (a : ℕ) : ∀ (R : List (TangleStrand r × ℕ × ℕ)) (off : ℕ),
    (∀ z ∈ R, z.2.2 = z.2.1 ∨ z.2.2 = z.2.1 + 2 ∨ z.2.1 = z.2.2 + 2) →
    wordAfter (off + (R.map fun z => z.2.1).sum) (junctionWord a off R) =
      off + (R.map fun z => z.2.2).sum
  | [], _, _ => rfl
  | (x, A, B) :: R, off, h => by
    have ih := wordAfter_junctionWord a R (off + B) fun z hz => h z (List.mem_cons_of_mem _ hz)
    have hz := h (x, A, B) List.mem_cons_self
    simp only [junctionWord, List.map_cons, List.sum_cons, wordAfter_append] at ih hz ⊢
    rw [← Nat.add_assoc off B, ← ih]
    congr 1
    split_ifs <;> simp only [wordAfter, PlanarPiece.after] <;> omega

/-- Two rows of multiplicities over one word differ by nothing or two, place by place. -/
theorem junction_bound {base : Option (Fin r) → ℕ} :
    ∀ {w : List (TangleStrand r)} {below above : List ℕ},
    List.Forall₂ (fun x A => A = base x.1 ∨ A = base x.1 + 2) w below →
    List.Forall₂ (fun x A => A = base x.1 ∨ A = base x.1 + 2) w above →
    (∀ z ∈ w.zip (below.zip above),
        z.2.2 = z.2.1 ∨ z.2.2 = z.2.1 + 2 ∨ z.2.1 = z.2.2 + 2) ∧
      ((w.zip (below.zip above)).map fun z => z.2.1) = below ∧
      ((w.zip (below.zip above)).map fun z => z.2.2) = above
  | [], [], [], _, _ => by simp
  | x :: w, A :: below, B :: above, .cons hA ha, .cons hB hb => by
    obtain ⟨h₁, h₂, h₃⟩ := junction_bound ha hb
    refine ⟨fun z hz => ?_, by simp [h₂], by simp [h₃]⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · show B = A ∨ B = A + 2 ∨ A = B + 2
      omega
    · exact h₁ z hz

/-- The strands above a cabled layer. -/
theorem wordAfter_cableLayer (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) :
    wordAfter ((bottomSlots l).map fun s => (e s).length).sum
        ((cableLayer e l).map PlanarPiece.ofLayer) =
      ((topSlots l).map fun s => (e s).length).sum := by
  obtain ⟨p, piece, q⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · rw [wordAfter_of_caps]
    · simp [bottomSlots, topSlots, cableLayer]
      omega
    · intro P hP
      obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hP
      simp only [cableLayer, List.mem_mapIdx] at hL
      obtain ⟨i, hi, rfl⟩ := hL
      exact ⟨_, rfl⟩
  · rw [wordAfter_of_cups]
    · simp [bottomSlots, topSlots, cableLayer]
      omega
    · intro P hP
      obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hP
      simp only [cableLayer, List.mem_mapIdx] at hL
      obtain ⟨i, hi, rfl⟩ := hL
      exact ⟨_, rfl⟩
  · rw [wordAfter_of_crossings]
    · simp [bottomSlots, topSlots]
      omega
    · intro P hP
      obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hP
      simp only [cableLayer, List.mem_flatten, List.mem_reverse, List.mem_mapIdx] at hL
      obtain ⟨_, ⟨i, hi, rfl⟩, hL⟩ := hL
      obtain ⟨L', hL', rfl⟩ := List.mem_map.1 hL
      suffices ∀ (z : TangleStrand r) (ws p' : List (TangleStrand r)) (L' : TangleLayer r),
          L' ∈ Layer.pass z o p' ws → ∃ a b, L'.2.1 = Piece.cross a b o by
        obtain ⟨a, b, hab⟩ := this _ _ _ L' hL'
        exact ⟨_, o, by simp only [PlanarPiece.ofLayer, Layer.whisker, hab]; rfl⟩
      intro z ws
      induction ws with
      | nil => simp [Layer.pass]
      | cons b ws ih =>
        intro p' L' hL'
        rcases List.mem_cons.1 hL' with rfl | hL'
        · exact ⟨z, b, rfl⟩
        · exact ih _ L' hL'

variable {u v : List Bool} {ls : List (TangleLayer r)}

/-- **The strands above a cable tower.** -/
theorem towerAfter_levelTower
    (h : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b)))
    {base : Option (Fin r) → ℕ} (hbase : base none = 1) {μ : ℕ × ℕ → ℕ}
    (hμ : ∀ s σ, segmentAt ls s = some σ → μ s = base σ.strand.1 ∨ μ s = base σ.strand.1 + 2)
    (a : ℕ) (q : ℕ → ℤ) :
    towerAfter u.length (levelTower u ls base μ a q) = v.length := by
  obtain ⟨hdom, htop⟩ := levelWord_eq h
  let below : ℕ → List ℕ := fun j => match j with
    | 0 => (levelWord u ls 0).map fun x => base x.1
    | i + 1 => (ls[i]?).elim [] fun l => (topSlots l).map fun s => μ (i, s)
  let above : ℕ → List ℕ := fun j =>
    (ls[j]?).elim ((levelWord u ls j).map fun x => base x.1) fun l =>
      (bottomSlots l).map fun s => μ (j, s)
  let jn : ℕ → TowerStage := fun j =>
    ⟨if j = 0 then -((oddCrossings base ls / 2 : ℕ) : ℤ) else 0,
      (if j = 0 then -((oddCrossings base ls / 2 : ℕ) : ℤ) else 0) + q j,
      junctionWord a 0 ((levelWord u ls j).zip ((below j).zip (above j)))⟩
  have hslot : ∀ j l, ls[j]? = some l → ∀ s σ, (layerSegments l j)[s]? = some σ →
      μ (j, s) = base σ.strand.1 ∨ μ (j, s) = base σ.strand.1 + 2 := fun j l hl s σ hs =>
    hμ (j, s) σ (by simp [segmentAt, hl, hs])
  have hbaseRow : ∀ w : List (TangleStrand r), List.Forall₂
      (fun x A => A = base x.1 ∨ A = base x.1 + 2) w (w.map fun x => base x.1) := fun w => by
    induction w with
    | nil => exact .nil
    | cons x w ih => exact .cons (.inl rfl) ih
  have hb : ∀ j ≤ ls.length, List.Forall₂ (fun x A => A = base x.1 ∨ A = base x.1 + 2)
      (levelWord u ls j) (below j) := by
    intro j hj
    cases j with
    | zero => exact hbaseRow _
    | succ i =>
      have hl : ls[i]? = some ls[i] := List.getElem?_eq_getElem _
      simp only [below, levelWord, hl, Option.elim_some]
      exact forall₂_multiplicity _ i _ (hslot i _ hl) _ _ (map_topSlots _ i)
  have ha : ∀ j ≤ ls.length, List.Forall₂ (fun x A => A = base x.1 ∨ A = base x.1 + 2)
      (levelWord u ls j) (above j) := by
    intro j _
    cases hl : ls[j]? with
    | none =>
      simp only [above, hl, Option.elim_none]
      exact hbaseRow _
    | some l =>
      simp only [above, hl, Option.elim_some, hdom j l hl]
      exact forall₂_multiplicity _ j _ (hslot j l hl) _ _ (map_bottomSlots _ j)
  have hjn : ∀ j ≤ ls.length, wordAfter (below j).sum (jn j).word = (above j).sum := by
    intro j hj
    obtain ⟨h₁, h₂, h₃⟩ := junction_bound (hb j hj) (ha j hj)
    have := wordAfter_junctionWord a _ 0 h₁
    rwa [h₂, h₃, Nat.zero_add, Nat.zero_add] at this
  let F : ℕ → List TowerStage := fun j => jn j :: (ls[j]?).elim [] fun l =>
    [.balanced ((cableLayer
      (fun s => ((layerSegments l j)[s]?).elim [] fun σ => parallelStrands (μ (j, s)) σ.strand)
      l).map PlanarPiece.ofLayer)]
  have key : ∀ j ≤ ls.length,
      towerAfter u.length ((List.range j).flatMap F) = (below j).sum := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [towerAfter, below, levelWord, Function.comp_def, hbase]
    | succ i ih =>
      intro hi
      have hl : ls[i]? = some ls[i] := List.getElem?_eq_getElem _
      have hlen : ∀ slots : List ℕ, ∀ w : List (TangleStrand r),
          slots.map (fun s => ((layerSegments ls[i] i)[s]?).map fun σ => σ.strand.1) =
            w.map (fun x => some x.1) →
          (slots.map fun s => (((layerSegments ls[i] i)[s]?).elim [] fun σ =>
            parallelStrands (μ (i, s)) σ.strand).length).sum =
            (slots.map fun s => μ (i, s)).sum := fun slots w hw => by
        congr 1
        refine List.map_congr_left fun s hs => ?_
        obtain ⟨x, -, hx⟩ := List.mem_map.1 (hw ▸ List.mem_map_of_mem hs)
        obtain ⟨σ, hσ, -⟩ := Option.map_eq_some_iff.1 hx.symm
        simp [hσ, length_parallelStrands]
      rw [List.range_succ, List.flatMap_append, towerAfter_append, ih (by omega)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, F, hl, Option.elim_some,
        towerAfter, TowerStage.balanced]
      rw [hjn i (by omega)]
      simp only [above, below, hl, Option.elim_some]
      rw [← hlen _ _ (map_bottomSlots _ i), ← hlen _ _ (map_topSlots _ i)]
      exact wordAfter_cableLayer _ _
  have hF : levelTower u ls base μ a q = (List.range (ls.length + 1)).flatMap F := by
    refine List.flatMap_congr fun j _ => ?_
    cases j <;> rfl
  rw [hF, List.range_succ, List.flatMap_append, towerAfter_append, key _ le_rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, F,
    List.getElem?_eq_none (le_refl ls.length), Option.elim_none, towerAfter]
  rw [hjn _ le_rfl]
  simp [above, htop, Function.comp_def, hbase]

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T)

/-- The tower of the cable of colours ends on the top ends. -/
theorem towerAfter_colourTower (tX : Fin r → ℤ) (mX : Fin r → ℕ) :
    towerAfter u.length (M.colourTower tX mX) = v.length :=
  M.colourTower_eq tX mX ▸ towerAfter_levelTower T.isPath rfl
    (fun _ _ hs => .inl (by simp [segmentBase, hs])) _ _

/-- The towers of a travelling turnback end on the top ends. -/
theorem towerAfter_turnbackTower (tX : Fin r → ℤ) (mX : Fin r → ℕ) (i : Fin r)
    (J : List (ℕ × ℕ)) (a : ℕ) (δ : ℤ) :
    towerAfter u.length (M.turnbackTower tX mX i J a δ) = v.length :=
  M.turnbackTower_eq tX mX i J a δ ▸ towerAfter_levelTower T.isPath rfl
    (fun s _ hs => by by_cases hJ : s ∈ J <;> simp [segmentBase, hs, hJ]) _ _

/-- The towers of a birth end on the top ends. -/
theorem towerAfter_birthTower (tX tY : Fin r → ℤ) (mX mY : Fin r → ℕ) (i : Fin r) (a t : ℕ) :
    towerAfter u.length (M.birthTower tX tY mX mY i a t) = v.length := by
  unfold birthTower
  split_ifs
  exacts [M.towerAfter_colourTower tX mX, M.towerAfter_colourTower tY mY,
    M.towerAfter_turnbackTower tX mX i _ a _]

/-- The towers of a death end on the top ends. -/
theorem towerAfter_deathTower (tY tX : Fin r → ℤ) (mY mX : Fin r → ℕ) (i : Fin r) (a t : ℕ) :
    towerAfter u.length (M.deathTower tY tX mY mX i a t) = v.length := by
  unfold deathTower
  split_ifs
  exacts [M.towerAfter_colourTower tY mY, M.towerAfter_colourTower tX mX,
    M.towerAfter_turnbackTower tX mX i _ a _]

end TangleMarking

/-- Every framed tangle has a marking. -/
theorem FramedTangle.nonempty_marking (T : FramedTangle r u v) : Nonempty (TangleMarking T) :=
  ⟨⟨fun i => (T.exists_circuit i).choose, fun i => (T.exists_circuit i).choose_spec⟩⟩

end FoamCat
