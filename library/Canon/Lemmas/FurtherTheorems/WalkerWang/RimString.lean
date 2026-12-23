/-
A string round the rim of a disc, through the squares along it.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.RimCellulation
import Canon.FurtherNotions.BoundaryStrings.StringPath
import Canon.FurtherNotions.BoundaryStrings.Subsystem
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# A string round the rim

In the lattice of `Canon.Lemmas.FurtherTheorems.WalkerWang.RimLattice` a string winds round the rim of
the disc. It comes up outside the rim, goes through a square to the inside and passes below the rim
to the next row.

## Main definitions

* `FurtherTheorems.WalkerWang.Rim.path`: the path of a string through `l + 1` squares.

## Main results

* `FurtherTheorems.WalkerWang.Rim.steps_path`: the points over which it steps.
* `FurtherTheorems.WalkerWang.Rim.notMem_loop_of_mem_path`: it runs along no two-cell.
* `FurtherTheorems.WalkerWang.Rim.existsUnique_step`: it goes once through each square, and those but
  the last one do not pass its ends.
-/

namespace FurtherTheorems.WalkerWang.Rim

open CombinatorialMapB LatticeConjectures FurtherNotions.BoundaryStrings

/-- The points of the string in one row: it comes from inside the rim, goes down, passes below the
rim and comes up on the other side. -/
def winding (r : ℕ) : Point true := (step^[r] (0, guideStart)).2

/-- A point on the rim in the row after that of the edge. -/
def rimSide (i : Fin 4) : Point true := ⟨(false, 2), false, true, i⟩

variable (n : ℕ)

/-- The points of the string in order, three in every row. -/
def pathPoint (i : ℕ) : (skeleton n).SidePoint (cellsAndGuide n).mid (cellsAndGuide n).corner :=
  place (i / 3 : ℕ) (winding (i % 3))

variable {n}

/-- A point of the string is on the rim or on a corner. -/
theorem pathPoint_three_mul (m : ℕ) : pathPoint n (3 * m) = place m (rimSide 2) := by
  rw [pathPoint, show 3 * m / 3 = m by omega, show 3 * m % 3 = 0 by omega]
  rfl

/-- Between two rows the string is on corners. -/
theorem exists_pathPoint_eq (i : ℕ) : (∃ m, i = 3 * m) ∨ (pathPoint n i).2.1 = true := by
  by_cases h : i % 3 = 0
  · exact Or.inl ⟨i / 3, by omega⟩
  · refine Or.inr ((by decide +kernel : ∀ r < 3, r ≠ 0 → (winding r).2.1 = true) (i % 3) ?_ h)
    omega

/-- Between two rows the string follows the guide curve. -/
theorem next_pathPoint {i : ℕ} (h : i % 3 ≠ 2) :
    (cellsAndGuide n).next (pathPoint n i) = pathPoint n (i + 1) := by
  refine (next_eq_spot _).trans ?_
  have hs : ∀ r < 3, r ≠ 2 → step (0, winding r) = (0, winding (r + 1)) := by
    intro r hr
    interval_cases r <;> decide +kernel
  refine (congrArg (spot _) (hs (i % 3) (Nat.mod_lt _ (by decide)) h)).trans ?_
  rw [spot_zero]
  show place ((i / 3 : ℕ) : ZMod (n + 3)) _ = place ((i + 1) / 3 : ℕ) (winding ((i + 1) % 3))
  rw [show (i + 1) / 3 = i / 3 by omega, show (i + 1) % 3 = i % 3 + 1 by omega]

/-- At the end of a row the guide curve comes to the rim outside the square. -/
theorem next_pathPoint_last (m : ℕ) : (cellsAndGuide n).next (pathPoint n (3 * m + 2)) =
    place ((m + 1 : ℕ) : ZMod (n + 3)) (rimSide 0) := by
  refine (next_eq_spot _).trans ?_
  rw [pathPoint, show (3 * m + 2) / 3 = m by omega, show (3 * m + 2) % 3 = 2 by omega]
  refine (congrArg (spot _) (by decide +kernel : step (0, winding 2) = (1, rimSide 0))).trans ?_
  show place ((m : ZMod (n + 3)) + ((1 : ℤ) : ZMod (n + 3))) _ = _
  rw [Int.cast_one, ← Nat.cast_succ]

/-- The edges on the rim along which the string runs. -/
theorem edge_pathPoint {i : ℕ} (h : (pathPoint n i).2.1 = false) : i % 3 = 0 ∧
    (skeleton n).edge (pathPoint n i).1 = (((i / 3 : ℕ) : ZMod (n + 3)) - 1, 1) := by
  have h₀ : i % 3 = 0 := by
    rcases exists_pathPoint_eq (n := n) i with ⟨m, rfl⟩ | h'
    · omega
    · exact absurd (h'.symm.trans h) (by decide)
  refine ⟨h₀, ?_⟩
  rw [pathPoint, h₀]
  refine Prod.ext ?_ rfl
  show ((i / 3 : ℕ) : ZMod (n + 3)) + ((-1 : ℤ) : ZMod (n + 3)) = ((i / 3 : ℕ) : ZMod (n + 3)) - 1
  rw [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg]

/-- The string passes the vertices on the rim. -/
theorem vert_pathPoint (i : ℕ) :
    (skeleton n).vert (pathPoint n i).1 = (((i / 3 : ℕ) : ZMod (n + 3)), false) := by
  refine Prod.ext rfl ?_
  exact (by decide +kernel : ∀ r < 3, (winding r).1.1 = false) (i % 3) (Nat.mod_lt _ (by decide))

/-- The rows that the string passes are different. -/
theorem natCast_injOn {l i j : ℕ} (hi : i < l + 4) (hj : j < l + 4)
    (h : (i : ZMod (l + 1 + 3)) = j) : i = j := by
  have := (ZMod.natCast_eq_natCast_iff' i j _).1 h
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this

/-- The points of the string in order. -/
theorem pathPoints_eq (l : ℕ) : pathPoint n 0 ::
    ((List.range (3 * l + 2)).map (fun i => pathPoint n (i + 1)) ++ [pathPoint n (3 * (l + 1))]) =
      (List.range (3 * (l + 1) + 1)).map (pathPoint n) := by
  rw [List.range_succ (n := 3 * (l + 1)), List.map_append, show 3 * (l + 1) = 3 * l + 2 + 1 by ring,
    List.range_succ_eq_map (n := 3 * l + 2), List.map_cons, List.map_map, List.cons_append]
  rfl

/-- The points at which the string enters a hexagon. -/
theorem cons_inner_eq (l : ℕ) : pathPoint n 0 ::
    (List.range (3 * l + 2)).map (fun i => pathPoint n (i + 1)) =
      (List.range (3 * l + 3)).map (pathPoint n) := by
  rw [List.range_succ_eq_map (n := 3 * l + 2), List.map_cons, List.map_map]
  rfl

/-- The string that winds round the rim, through `l + 1` squares. -/
def path (l : ℕ) : StringPath (cellsAndGuide (l + 1)) where
  start := pathPoint (l + 1) 0
  inner := (List.range (3 * l + 2)).map fun i => pathPoint (l + 1) (i + 1)
  stop := pathPoint (l + 1) (3 * (l + 1))
  source := (-1, false)
  target := ((l + 1 : ℕ), false)
  ends_mid := ⟨rfl, by rw [pathPoint_three_mul]; rfl⟩
  source_eq := by
    refine Prod.ext ?_ rfl
    show _ = ((0 / 3 : ℕ) : ZMod (l + 1 + 3)) + ((-1 : ℤ) : ZMod (l + 1 + 3))
    simp
  target_eq := by rw [pathPoint_three_mul]; rfl
  isChain := by
    rw [pathPoints_eq, List.isChain_map, List.isChain_range_succ]
    intro m _
    by_cases h : m % 3 = 2
    · obtain ⟨q, rfl⟩ : ∃ q, m = 3 * q + 2 := ⟨m / 3, by omega⟩
      exact Or.inr ⟨((q + 1 : ℕ), false, 2), true, (0 : Fin 4), (2 : Fin 4), next_pathPoint_last q,
        pathPoint_three_mul (q + 1)⟩
    · exact Or.inl (next_pathPoint h).symm
  once := by
    rw [cons_inner_eq, List.pairwise_map]
    refine List.pairwise_lt_range.imp_of_mem fun hi hj hij hi₀ hj₀ he => ?_
    rw [List.mem_range] at hi hj
    obtain ⟨hi₁, hi₂⟩ := edge_pathPoint hi₀
    obtain ⟨hj₁, hj₂⟩ := edge_pathPoint hj₀
    rw [hi₂, hj₂] at he
    have := natCast_injOn (by omega) (by omega) (sub_left_injective (congrArg Prod.fst he))
    omega
  closed_or_open := by
    refine Or.inr fun x hx => ?_
    rw [cons_inner_eq] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hi
    refine ⟨fun h₀ he => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨h₁, h₂⟩ := edge_pathPoint h₀
      obtain ⟨h₃, h₄⟩ := edge_pathPoint (n := l + 1) (i := 3 * (l + 1))
        (by rw [pathPoint_three_mul]; rfl)
      rw [h₂, h₄] at he
      have := natCast_injOn (by omega) (by omega) (sub_left_injective (congrArg Prod.fst he))
      omega
    · rw [vert_pathPoint] at h
      have h₁ : ((i / 3 : ℕ) : ZMod (l + 1 + 3)) = -1 := congrArg Prod.fst h
      have h' : ((i / 3 + 1 : ℕ) : ZMod (l + 1 + 3)) = (0 : ℕ) := by
        rw [Nat.cast_succ, h₁, neg_add_cancel, Nat.cast_zero]
      exact absurd (natCast_injOn (by omega) (by omega) h') (Nat.succ_ne_zero _)
    · rw [vert_pathPoint] at h
      have := natCast_injOn (by omega) (by omega) (congrArg Prod.fst h)
      omega

/-! ### The two-cells among all curves -/

/-- The number of a point on an edge when the guide curve is there. -/
def keepIndex (d : Leg) (c top : Bool) :
    Fin (bif c then cornerOf false d else pointsOn false (edgeOf d) top) ↪o
      Fin (bif c then cornerOf true d else pointsOn true (edgeOf d) top) :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨if edgeOf d = 1 then if d.2 = 2 then 1 else 2 else i, by
      revert d c top; decide +kernel⟩)
    (by
      unfold StrictMono
      revert d c top
      decide +kernel)

/-- A point of the two-cells when the guide curve is there. -/
abbrev keep (x : Point false) : Point true := ⟨x.1, x.2.1, x.2.2.1, keepIndex _ _ _ x.2.2.2⟩

/-- The chords stay the same. -/
theorem keep_partner : ∀ x, keep (partner false x) = partner true (keep x) := by
  decide +kernel

/-- The other sides stay the same. -/
theorem keep_join : ∀ x, keep (join x) = join (keep x) := by
  decide +kernel

/-- The curves of the two-cells are among all curves. -/
theorem isSubsystem_cells : IsSubsystem Sum.inl (cells n) (cellsAndGuide n)
    fun d c top => keepIndex d.2 c top := by
  refine ⟨fun x => ?_, fun x => ?_, fun p => ?_⟩
  · exact congrArg (place x.1.1) (keep_partner (inRow x))
  · refine Eq.trans ?_ ((congrArg (place _) (keep_join (inRow x))).trans
      (joinPoint_place x.1.1 (keep (inRow x))).symm)
    exact congrArg (fun y => place y.1.1 (keep (inRow y))) (joinPoint_place x.1.1 (inRow x))
  · rcases p with _ | j
    · exact congrArg (place 0) (by decide +kernel : keep (polygonStart false) = polygonStart true)
    · exact congrArg (place j) (by decide +kernel : keep (squareStart false) = squareStart true)

/-- The points of a two-cell belong to it. -/
theorem label_of_mem_loop {p : Option (ZMod (n + 3))} {x : Side n true}
    (hx : x ∈ (cellsAndGuide n).loop (Sum.inl p)) : label x = some p := by
  obtain ⟨m, h⟩ := (cellsAndGuide n).mem_loop_iff_iterate.1 hx
  exact (label_eq_of_iterate (Or.inl h)).trans (label_start p)

/-- A chord is on a two-cell if and only if its points belong to it. -/
theorem mem_loop_iff_label {p : Option (ZMod (n + 3))} {x : Side n true} :
    (x ∈ (cellsAndGuide n).loop (Sum.inl p) ∨
      (cellsAndGuide n).chord x ∈ (cellsAndGuide n).loop (Sum.inl p)) ↔ label x = some p := by
  constructor
  · rintro (h | h)
    · exact label_of_mem_loop h
    · exact (label_chords x).symm.trans (label_of_mem_loop h)
  · intro h
    obtain ⟨m, h⟩ := exists_iterate h
    exact h.imp (fun h => (cellsAndGuide n).mem_loop_iff_iterate.2 ⟨m, h⟩)
      fun h => (cellsAndGuide n).mem_loop_iff_iterate.2 ⟨m, h⟩

/-- The string belongs to the guide curve. -/
theorem label_pathPoint (i : ℕ) : label (pathPoint n i) = none := by
  have h := (by decide +kernel : ∀ r < 3, colour (winding r) = 2) (i % 3)
    (Nat.mod_lt _ (by decide))
  have h' : colour (inRow (pathPoint n i)) = 2 := h
  exact (if_neg (by rw [h']; decide)).trans (if_neg (by rw [h']; decide))

/-- Between the points `0` and `2` on the rim there is one point. -/
theorem eq_rimSide_one {j : ZMod (n + 3)} {d : Dart n} {top : Bool}
    {i₀ i₁ i₂ : Fin ((skeleton n).sidePoints (mid n true) (corner n true) d false top)}
    (h₀ : place j (rimSide 0) = ⟨d, false, top, i₀⟩)
    (h₂ : place j (rimSide 2) = ⟨d, false, top, i₂⟩) (h₁ : i₁ ∈ Set.uIoo i₀ i₂) :
    (⟨d, false, top, i₁⟩ : Side n true) = place j (rimSide 1) := by
  obtain rfl : (j, false, 2) = d := congrArg (fun x => x.1) h₀
  obtain rfl : true = top := congrArg (fun x => x.2.2.1) h₀
  have e₀ : 0 = (i₀ : ℕ) := congrArg (fun x => (x.2.2.2 : ℕ)) h₀
  have e₂ : 2 = (i₂ : ℕ) := congrArg (fun x => (x.2.2.2 : ℕ)) h₂
  have h₃ : i₀ < i₂ := by rw [Fin.lt_def]; omega
  rw [Set.uIoo_of_le h₃.le, Set.mem_Ioo, Fin.lt_def, Fin.lt_def] at h₁
  obtain rfl : i₁ = (1 : Fin 4) := Fin.ext (by show (i₁ : ℕ) = 1; omega)
  rfl

/-- The string steps over one point in every row. -/
theorem steps_path {l : ℕ} {w : (skeleton (l + 1)).SidePoint (cellsAndGuide (l + 1)).mid
    (cellsAndGuide (l + 1)).corner} :
    (∃ x y, [x, y] <:+: (path l).start :: ((path l).inner ++ [(path l).stop]) ∧ ∃ d top i j,
      ∃ k ∈ Set.uIoo i j, (cellsAndGuide (l + 1)).next x = ⟨d, false, top, i⟩ ∧
        y = ⟨d, false, top, j⟩ ∧ w = ⟨d, false, top, k⟩) ↔
      ∃ q < l + 1, w = place ((q + 1 : ℕ) : ZMod (l + 1 + 3)) (rimSide 1) := by
  have hl : (path l).start :: ((path l).inner ++ [(path l).stop]) = _ := pathPoints_eq l
  constructor
  · rintro ⟨x, y, hxy, d, top, i, j, k, hk, hx, hy, rfl⟩
    rw [hl] at hxy
    have hc : ((List.range (3 * (l + 1) + 1)).map (pathPoint (l + 1))).IsChain fun x y =>
        ∃ m < 3 * (l + 1), x = pathPoint (l + 1) m ∧ y = pathPoint (l + 1) (m + 1) := by
      rw [List.isChain_map, List.isChain_range_succ]
      exact fun m hm => ⟨m, hm, rfl, rfl⟩
    obtain ⟨m, hm, rfl, hy'⟩ := List.isChain_pair.1 (hc.infix hxy)
    by_cases h : m % 3 = 2
    · obtain ⟨q, rfl⟩ : ∃ q, m = 3 * q + 2 := ⟨m / 3, by omega⟩
      exact ⟨q, by omega, eq_rimSide_one ((next_pathPoint_last q).symm.trans hx)
        ((pathPoint_three_mul (q + 1)).symm.trans (hy'.symm.trans hy)) hk⟩
    · rw [next_pathPoint h, ← hy', hy] at hx
      obtain rfl : j = i := by simpa using hx
      rw [Set.uIoo_self] at hk
      exact hk.elim
  · rintro ⟨q, hq, rfl⟩
    refine ⟨pathPoint (l + 1) (3 * q + 2), pathPoint (l + 1) (3 * (q + 1)), ?_,
      ((q + 1 : ℕ), false, 2), true, (0 : Fin 4), (2 : Fin 4), (1 : Fin 4),
      Set.mem_uIoo_of_lt (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 2 by decide),
      next_pathPoint_last q,
      pathPoint_three_mul (q + 1), rfl⟩
    rw [hl]
    obtain ⟨c, hc⟩ : ∃ c, 3 * (l + 1) + 1 = 3 * q + 2 + (2 + c) := ⟨3 * (l - q), by omega⟩
    rw [hc, List.range_add (n := 3 * q + 2), List.range_add (n := 2), List.map_append,
      List.map_append]
    exact ⟨_, _, List.append_assoc ..⟩

/-- The string runs along no two-cell. -/
theorem notMem_loop_of_mem_path {l : ℕ}
    {x : (skeleton (l + 1)).SidePoint (cellsAndGuide (l + 1)).mid (cellsAndGuide (l + 1)).corner}
    (hx : x ∈ (path l).start :: (path l).inner) (p : Option (ZMod (l + 1 + 3))) :
    x ∉ (cellsAndGuide (l + 1)).loop (Sum.inl p) ∧
      (cellsAndGuide (l + 1)).chord x ∉ (cellsAndGuide (l + 1)).loop (Sum.inl p) := by
  rw [show (path l).start :: (path l).inner = _ from cons_inner_eq l] at hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact not_or.1 fun h => Option.some_ne_none p
    ((mem_loop_iff_label.1 h).symm.trans (label_pathPoint i))

/-- The point over which the string steps belongs to the square of its edge. -/
theorem label_rimSide_one (m : ℕ) :
    label (place ((m + 1 : ℕ) : ZMod (n + 3)) (rimSide 1)) = some (some (m : ZMod (n + 3))) := by
  refine (if_pos (by decide +kernel : colour (rimSide 1) = 0)).trans ?_
  show some (some (((m + 1 : ℕ) : ZMod (n + 3)) + ((-1 : ℤ) : ZMod (n + 3)))) = _
  rw [Int.cast_neg, Int.cast_one, Nat.cast_succ, add_neg_cancel_right]

/-- The vertices of a square are in its row and in the next one. -/
theorem fst_mem_of_mem_plaquetteVertices {j : ZMod (n + 3)} {v : ZMod (n + 3) × Bool}
    (h : v ∈ (cells n).plaquetteVertices (some j)) : v.1 = j ∨ v.1 = j + 1 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
  obtain ⟨m, hm⟩ := (cells n).mem_loop_iff_iterate.1 hx
  have hr : x.1.1 + (rows (inRow x) : ZMod (n + 3)) = j :=
    (of_label_eq ((label_eq_of_iterate (Or.inl hm)).trans (label_start _))).2 j rfl
  show x.1.1 = j ∨ x.1.1 = j + 1
  obtain h | h := (by decide +kernel : ∀ x : Point false, rows x = 0 ∨ rows x = -1) (inRow x)
  · rw [h, Int.cast_zero, add_zero] at hr
    exact Or.inl hr
  · rw [h, Int.cast_neg, Int.cast_one] at hr
    exact Or.inr (eq_add_of_sub_eq ((sub_eq_add_neg _ _).trans hr))

/-- The squares between the ends do not pass them, and the string goes through them once. -/
theorem existsUnique_step {l m : ℕ} (hm : m < l) :
    ((path l).source ∉ (cells (l + 1)).plaquetteVertices (some (m : ZMod (l + 1 + 3))) ∧
      (path l).target ∉ (cells (l + 1)).plaquetteVertices (some (m : ZMod (l + 1 + 3)))) ∧
    ∃! w, (∃ q < l + 1, w = place ((q + 1 : ℕ) : ZMod (l + 1 + 3)) (rimSide 1)) ∧
      (w ∈ (cellsAndGuide (l + 1)).loop (Sum.inl (some (m : ZMod (l + 1 + 3)))) ∨
        (cellsAndGuide (l + 1)).chord w ∈
          (cellsAndGuide (l + 1)).loop (Sum.inl (some (m : ZMod (l + 1 + 3))))) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, place ((m + 1 : ℕ) : ZMod (l + 1 + 3)) (rimSide 1),
    ⟨⟨m, by omega, rfl⟩, mem_loop_iff_label.2 (label_rimSide_one m)⟩, ?_⟩
  · obtain h | h := fst_mem_of_mem_plaquetteVertices h
    · have h' : ((m + 1 : ℕ) : ZMod (l + 1 + 3)) = (0 : ℕ) := by
        rw [Nat.cast_succ, ← h, Nat.cast_zero]
        exact neg_add_cancel 1
      exact absurd (natCast_injOn (by omega) (by omega) h') (Nat.succ_ne_zero _)
    · have h' : ((m + 2 : ℕ) : ZMod (l + 1 + 3)) = (0 : ℕ) := by
        rw [Nat.cast_succ, Nat.cast_succ, ← h, Nat.cast_zero]
        exact neg_add_cancel 1
      exact absurd (natCast_injOn (by omega) (by omega) h') (Nat.succ_ne_zero _)
  · obtain h | h := fst_mem_of_mem_plaquetteVertices h
    · exact absurd (natCast_injOn (by omega) (by omega) h) (by omega)
    · exact absurd (natCast_injOn (by omega) (by omega) (h.trans (Nat.cast_succ m).symm)) (by omega)
  · rintro w ⟨⟨q, hq, rfl⟩, h⟩
    have := Option.some.inj (Option.some.inj ((label_rimSide_one q).symm.trans
      (mem_loop_iff_label.1 h)))
    rw [natCast_injOn (by omega) (by omega) this]

end FurtherTheorems.WalkerWang.Rim
