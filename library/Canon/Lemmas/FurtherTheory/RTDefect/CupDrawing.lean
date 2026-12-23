/-
The sphere around a point in a wall with both marks in one row.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SymmetricFrobeniusImage
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius
import Canon.Lemmas.FurtherTheory.RTDefect.Equator
import Canon.Lemmas.FurtherTheory.RTDefect.FrobeniusPairing
import Canon.Lemmas.FurtherTheory.RTDefect.WallDrawing

/-!
# A wall that turns back

The sphere around a point in a wall may also be drawn with both marks in one row, so that the circle
through the rows leaves the region of the ends at one mark and comes back at the other.

## Main definitions

* `FurtherTheory.RTDefect.cupDrawing E w b row`: the drawing with both marks in the row `row` and
  the ends in the region `b`.
* `FurtherTheory.RTDefect.cupHom`: the copairing or the pairing with an endomorphism.
-/

open CategoryTheory MonoidalCategory TensorCat MonObj ComonObj Finset DefectTQFT.StratifiedComplex

noncomputable section

universe v

namespace FurtherTheory.RTDefect

open DefectTQFT DefectTQFT.RTDefect

/-- The shade of a simplex: the wall is the circle `0, 4, 2, 6`, and `b` tells the region of `8` and
`10`. -/
def cupShade (b : Bool) (s : Finset ℕ) : Option (Σ i, Shade i) :=
  if s.Nonempty ∧ s ⊆ ({0, 2, 4, 6, 8, 10} : Finset ℕ) ∧ ¬ ({0, 10} : Finset ℕ) ⊆ s ∧
      ¬ ({2, 8} : Finset ℕ) ⊆ s ∧ ¬ ({4, 6} : Finset ℕ) ⊆ s then
    if Disjoint s ({8, 10} : Finset ℕ) then
      if ({0, 2} : Finset ℕ) ⊆ s then some (regionShade (!b)) else some wallShade
    else some (regionShade b)
  else none

/-- The signs. -/
def cupSign (b : Bool) (s : Finset ℕ) : ℤˣ :=
  (if 6 ∈ s then -1 else 1) * if s.card = 2 then if b = decide (2 ∈ s) then 1 else -1
    else if 10 ∈ s then -1 else 1

/-- Where there is a simplex. -/
theorem isSome_cupShade {b : Bool} {s : Finset ℕ} :
    (cupShade b s).isSome ↔ s.Nonempty ∧ s ⊆ ({0, 2, 4, 6, 8, 10} : Finset ℕ) ∧
      ¬ ({0, 10} : Finset ℕ) ⊆ s ∧ ¬ ({2, 8} : Finset ℕ) ⊆ s ∧ ¬ ({4, 6} : Finset ℕ) ⊆ s := by
  unfold cupShade
  split_ifs with h <;> simp [h]

/-- The octahedron whose wall joins the vertices `0` and `2` on both sides of their edge. -/
def octahedron (b : Bool) : StratifiedComplex Shade 1 where
  label := cupShade b
  label_empty := by simp [cupShade]
  finite_faces := (({0, 2, 4, 6, 8, 10} : Finset ℕ).powerset.finite_toSet).subset fun s hs =>
    mem_powerset.2 (isSome_cupShade.1 hs).2.1
  isSome_of_subset s t hs hts ht :=
    have h := isSome_cupShade.1 hs
    isSome_cupShade.2 ⟨ht, hts.trans h.2.1, fun h' => h.2.2.1 (h'.trans hts),
      fun h' => h.2.2.2.1 (h'.trans hts), fun h' => h.2.2.2.2 (h'.trans hts)⟩
  card_le s x hx := by
    have key : ∀ b : Bool, ∀ s ∈ ({0, 2, 4, 6, 8, 10} : Finset ℕ).powerset,
        ((cupShade b s).all fun x => decide (s.card + 1 ≤ (x.1 : ℕ) + 1)) = true := by
      decide +kernel
    have h := key b s (mem_powerset.2 (isSome_cupShade.1 (by rw [hx]; rfl)).2.1)
    rw [hx] at h
    simpa using h
  orient := topOrient (cupShade b) 1 (cupSign b)
  orient_eq_one := topOrient_eq_one _ _ _

/-- Its signs. -/
theorem hasSigns_octahedron (b : Bool) : HasSigns (octahedron b) (cupSign b) :=
  fun _ ⟨x, hx, hc⟩ => if_pos ⟨x, hx, hc⟩

/-- Its vertices. -/
theorem liesIn_octahedron (b : Bool) : LiesIn (octahedron b) {0, 2, 4, 6, 8, 10} :=
  fun _ hs => (isSome_cupShade.1 hs).2.1

/-- Up to cuts of edges it is the double cone over the circle of wall. -/
theorem equivalent_octahedron (b : Bool) :
    Equivalent (octahedron b) bipyramid := by
  refine equivalence_equivalent.trans
    (equivalent_starEdge (p := 0) (q := 2) (w := 12) (by cases b <;> decide +kernel)) ?_
  have h₁ : Equivalent bipyramid (bipyramid.starEdge 0 2 10) :=
    equivalent_starEdge (by decide +kernel)
  have h₂ : Equivalent (bipyramid.starEdge 0 2 10)
      ((bipyramid.starEdge 0 2 10).starEdge (if b then 6 else 8) 10 12) :=
    equivalent_starEdge (by cases b <;> decide +kernel)
  refine equivalence_equivalent.trans ?_ (equivalence_equivalent.symm
    (equivalence_equivalent.trans h₁ h₂))
  refine equivalent_of_table ((hasSigns_octahedron b).starEdge 0 2 12)
    ((hasSigns_bipyramid.starEdge 0 2 10).starEdge (if b then 6 else 8) 10 12)
    ((liesIn_octahedron b).starEdge 0 2 12)
    ((liesIn_bipyramid.starEdge 0 2 10).starEdge (if b then 6 else 8) 10 12)
    (f := fun w => (if b then [10, 4, 0, 2, 12, 6, 8]
      else [10, 4, 2, 0, 12, 8, 6] : List ℕ).getD (w / 2) 0) ?_ ?_ ?_
  all_goals cases b <;> decide +kernel

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- The octahedron with the wall `w` and its two regions. -/
abbrev cupSphere (w : WallLabel P) (b : Bool) : StratifiedComplex (HigherLabel P E) 1 :=
  withWall E (octahedron b) w

/-- The octahedron triangulates a smooth surface. -/
theorem isRealisable_cupSphere (w : WallLabel P) (b : Bool) :
    Supplements.IsRealisable (cupSphere E w b) :=
  (Supplements.isRealisable_of_table (hasSigns_octahedron b) (liesIn_octahedron b) 0 10
    (fun i => [2, 4, 8, 6].getD i 0) (m := 3) (by norm_num)
    (by cases b <;> decide +kernel)).mapLabel _

/-- Both marks are in the row `row`. -/
abbrev cupMarks (row r : Bool) : List ℕ :=
  if r = row then [0, 2] else []

/-- The marks are at `0` and at `2`. -/
theorem mem_cupMarks (row : Bool) (v : ℕ) :
    v ∈ {v | ∃ r : Bool, v ∈ cupMarks row r} ↔ v ∈ ([0, 2] : List ℕ) := by
  rw [Set.mem_ofPred_eq]
  refine ⟨fun ⟨r, h⟩ => ?_, fun h => ⟨row, by rwa [cupMarks, if_pos rfl]⟩⟩
  unfold cupMarks at h
  split_ifs at h with e
  exacts [h, absurd h (List.not_mem_nil)]

/-- A row with a mark is the row `row`. -/
theorem eq_of_cupMarks : ∀ {row r : Bool}, Fin (cupMarks row r).length → r = row := by
  decide

/-- The marks in their order. -/
theorem cupMarks_getElem : ∀ {row r : Bool} {i i' : Fin (cupMarks row r).length}, i < i' →
    (cupMarks row r)[i] = 0 ∧ (cupMarks row r)[i'] = 2 ∧ (i : ℕ) = 0 ∧ (i' : ℕ) = 1 := by
  decide

/-- The sign of the end of the wall behind or in front of the place `i`. -/
def cupEndSign (b behind : Bool) (i : ℕ) : ℤˣ :=
  if behind = b ↔ i = 0 then 1 else -1

/-- The vertex after the place `i` of the row. -/
abbrev cupTangent (i : ℕ) : ℕ :=
  if i = 0 then 2 else 10

/-- The order around a mark: the next mark, the wall behind the row, the mark before and the wall in
front of the row. -/
theorem isAround_cupSphere (w : WallLabel P) (b row : Bool) (i : Fin 2) :
    ∃ l : ℕ, [l, [0, 2][i], cupTangent i] <:+: [8, 0, 2, 10] ∧
      (∃ c, (cupSphere E w b).label {[0, 2][i], cupTangent i} = some ⟨3, c⟩) ∧
      ∀ m ∈ [[l], []], IsAround (cupSphere E w b) [0, 2][i] (if row then 1 else -1)
        (cupTangent i :: [if true = row then 4 else 6] ++ m ++ [if false = row then 4 else 6]) := by
  match i with
  | 0 =>
    refine ⟨8, ⟨[], [10], rfl⟩, (exists_label_mapLabel _).2 ?_, fun m hm => isAround_of_table _
      (hasSigns_octahedron b) (liesIn_octahedron b) 2
        [if true = row then 4 else 6, 8, if false = row then 4 else 6] ?_⟩
    · revert b
      decide +kernel
    · revert m b row
      decide +kernel
  | 1 =>
    refine ⟨0, ⟨[8], [], rfl⟩, (exists_label_mapLabel _).2 ?_, fun m hm => isAround_of_table _
      (hasSigns_octahedron b) (liesIn_octahedron b) 10
        [if true = row then 4 else 6, 0, if false = row then 4 else 6] ?_⟩
    · revert b
      decide +kernel
    · revert m b row
      decide +kernel

/-- The ends of the wall at a mark. -/
theorem label_cupEnd (w : WallLabel P) (b row behind : Bool) (i : Fin 2) :
    (cupSphere E w b).label {[0, 2][i], if behind = row then 4 else 6} = some ⟨2, w⟩ ∧
      (IsInward (cupSphere E w b) [0, 2][i] (if behind = row then 4 else 6) ↔
        cupEndSign b behind i = if row then 1 else -1) := by
  have key : ∀ (b row behind : Bool) (i : Fin 2),
      let v := ([0, 2] : List ℕ)[i]
      let u := if behind = row then 4 else 6
      cupShade b {v, u} = some wallShade ∧ ({v, u} : Finset ℕ).card = 2 ∧
        (cupSign b {v, u} = shuffleSign {u} {v} ↔
          cupEndSign b behind i = if row then 1 else -1) := by
    decide +kernel
  obtain ⟨h₁, h₂, h₃⟩ := key b row behind i
  exact ⟨label_withWall_wall E h₁, (isInward_iff_of_table _ (hasSigns_octahedron b)
    ⟨congrArg (Option.map Sigma.fst) h₁, h₂⟩).trans h₃⟩

/-- The end behind the row has the other sign than the end in front of it. -/
theorem neg_cupEndSign (b : Bool) (i : ℕ) : -cupEndSign b false i = cupEndSign b true i := by
  cases b <;> by_cases hi : i = 0 <;> simp [cupEndSign, hi]

/-- The marks are punctures of the wall. -/
theorem isPuncture_cupSphere (w : WallLabel P) (b row : Bool) (i : Fin 2) :
    IsPuncture (cupSphere E w b) {q | q.1 ∈ cupMarks row (decide (q.2 = 1))} [0, 2][i]
      (.inr (ownWall w, cupEndSign b false i)) (cupTangent i) (if row then 1 else -1)
      ([if true = row then 4 else 6] ++ [if false = row then 4 else 6]) := by
  obtain ⟨l, -, hr, ha⟩ := isAround_cupSphere E w b row i
  have h₁ : ∀ (b : Bool) (i : Fin 2), cupShade b {([0, 2] : List ℕ)[i]} = some wallShade := by
    decide +kernel
  have h₂ : ∀ (row : Bool) (i : Fin 2),
      ([0, 2] : List ℕ)[i] ∈ cupMarks row (decide ((if row then 1 else -1 : ℤˣ) = 1)) := by
    decide
  refine ⟨⟨label_withWall_wall E (h₁ b i), h₂ row i⟩, hr, ha [] (by simp), ?_⟩
  have h := label_cupEnd E w b row true i
  rw [← neg_cupEndSign] at h
  exact .cons h (.cons (label_cupEnd E w b row false i) .nil)

open Classical in
/-- The sphere of a point in the wall `w`, with both marks in the row `row`. -/
def cupDrawing (w : WallLabel P) (b row : Bool) : EquatorialSphere P E where
  sphere := cupSphere E w b
  mem_defectSpheres := ⟨wallSphere E w,
    (class_mk_eq_mk_iff.2 ((equivalent_octahedron b).mapLabel _)).symm,
    isDefectSphere_bipyramid (D := higherData P E) rfl⟩
  regions := ownRegions w
  mem_regions := mem_ownRegions_iff E
    (fun c => ⟨if b = c then {8} else {0, 2}, by revert b c; decide +kernel⟩) w
  marks := cupMarks row
  nodup_marks := by cases row <;> decide
  mem_marks _ _ h := (label_withWall_ne_line E _ h).elim
  exists_mark u w h := exists_mark_of_piece (exists_piece_of_table _ (liesIn_octahedron b)
    (mem_cupMarks row) [[0, 4, 2], [2, 4, 0], [0, 6, 2], [2, 6, 0]]
    (by cases b <;> decide +kernel) h)
  strand _ i := .inr (ownWall w, cupEndSign b false i)
  tangent _ i := cupTangent i
  around _ _ := [if true = row then 4 else 6, if false = row then 4 else 6]
  isPuncture r i := by
    cases r <;> cases row
    exacts [isPuncture_cupSphere E w b false i, i.elim0, i.elim0, isPuncture_cupSphere E w b true i]
  surface := (isRealisable_cupSphere E w b).punctured (marks := cupMarks row)
    (by cases row <;> decide) (fun _ i => StrandLabel.obj (.inr (ownWall w, cupEndSign b false i)))
    fun _ i => cupTangent i
  isPunctured := Supplements.IsRealisable.isPunctured_punctured ..
  left := 8
  right := 10
  left_ne_right := by decide
  label_ends v hv := by
    refine (exists_label_mapLabel _).2 ?_
    revert v b
    decide +kernel
  chain_circle := by
    refine (Cycle.chain_coe_cons _ _ _).2 ?_
    have h : ∀ b row : Bool, List.IsChain
        (fun u w : ℕ => ((octahedron b).label {u, w}).map Sigma.fst = some 3)
        (8 :: ((if true = row then [0, 2] else []) ++
          10 :: (if false = row then [0, 2] else []).reverse ++ [8])) := by decide +kernel
    exact (h b row).imp fun _ _ => (exists_label_mapLabel _).2
  next _ _ behind := [if behind = row then 4 else 6]
  next_append _ _ := rfl
  isAround r i := by
    cases r <;> cases row
    · exact (isAround_cupSphere E w b false i).imp fun l h => ⟨h.1, h.2.2 [l] (by simp)⟩
    · exact i.elim0
    · exact i.elim0
    · exact (isAround_cupSphere E w b true i).imp fun l h => ⟨h.1, h.2.2 [l] (by simp)⟩

/-- The wall consists of two arcs between the marks. -/
theorem hasArcs_cupDrawing (w : WallLabel P) (b row : Bool) : (cupDrawing E w b row).HasArcs :=
  fun _ _ => exists_piece_of_table _ (liesIn_octahedron b) (mem_cupMarks row)
    [[0, 4, 2], [2, 4, 0], [0, 6, 2], [2, 6, 0]] (by cases b <;> decide +kernel)

/-- The walls at a mark. -/
theorem ends_cupDrawing (w : WallLabel P) (b row r : Bool) (i : Fin (cupMarks row r).length)
    (behind : Bool) : (cupDrawing E w b row).ends r i behind =
      [(if behind = row then 4 else 6, ⟨ownWall w, cupEndSign b behind i,
        regularAct (regionProduct E _).twist behind (cupEndSign b behind i) _⟩)] := by
  cases behind
  · rfl
  · rw [← neg_cupEndSign]
    rfl

/-- The two pieces of wall join the two marks. -/
theorem isArc_cupSphere (w : WallLabel P) (b row behind : Bool) :
    IsArc (cupSphere E w b) {v | ∃ r : Bool, v ∈ cupMarks row r}
      [0, if behind = row then 4 else 6, 2] := by
  refine isArc_of_table _ (mem_cupMarks row) ?_
  revert b row behind
  decide +kernel

/-- The algebra of the wall in the product of its two regions. -/
abbrev ownAlgebra (w : WallLabel P) (h : IsRibbon (regionProduct E (ownRegions w)).twist) :=
  (ownWall w).algebra E h

attribute [local instance] regionPivotal

/-- The morphism between the rows given by an endomorphism of the algebra: the copairing into the
upper row or the pairing of the lower row, with the endomorphism on the first factor. -/
def cupHom (w : WallLabel P) (h : IsRibbon (regionProduct E (ownRegions w)).twist) (b : Bool)
    (g : (ownAlgebra E w h).obj ⟶ (ownAlgebra E w h).obj) :
    ∀ row, orderedTensor ((cupDrawing E w b row).obj false) ⟶
      orderedTensor ((cupDrawing E w b row).obj true)
  | false => pairingWith (A := (ownAlgebra E w h).obj) g
  | true => copairingWith (A := (ownAlgebra E w h).obj) g

end FurtherTheory.RTDefect

end
