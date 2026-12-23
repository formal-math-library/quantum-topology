/-
The state of a list of levels after its first levels.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.LevelPlaces

/-!
# The first levels of a list

After the first `j` levels of a list `Kontsevich.Level.Shape.deadAt` pairs of edges have ended and
`Kontsevich.Level.Shape.prefixPerm` carries the places of the edges at this cut to their places on top.

* `Kontsevich.Level.Shape.deadAt`, `Kontsevich.Level.Shape.prefixPerm`, `Kontsevich.Level.Shape.cutWidth`.
* `Kontsevich.Level.Shape.deadAt_succ`, `prefixPerm_succ`, `prefixPerm_eq_of_dead`.
* `Kontsevich.Level.Shape.Chained.below_eq`, `Chained.fits`: the edges fit at every cut.
* `Kontsevich.Level.Shape.left_steps`: the chords of all levels, moved to the top.
-/

open StrandChord StrandChord.SlicedPlat
open CompletedChordAlgebra SemidirectProduct

namespace Kontsevich

namespace Level.Shape

/-- The number of pairs of ended edges after the first levels. -/
def deadAt : List Level.Shape → ℕ → ℕ → ℕ
  | l :: ls, d, j + 1 => deadAt ls (l.deadBelow d) j
  | _, d, _ => d

/-- The permutation that carries the places of the edges after the first levels to the places on
top. -/
noncomputable def prefixPerm (N : ℕ) :
    List Level.Shape → List (List Bool) → ℕ → ℕ → Equiv.Perm (Fin N)
  | l :: ls, o, d, j + 1 =>
      l.stepPerm N o.headI o.tail.headI d * prefixPerm N ls o.tail (l.deadBelow d) j
  | _, _, _, _ => 1

/-- The number of points on the cut above the level number `j`, none beyond the last level. -/
def cutWidth (ls : List Level.Shape) (j : ℕ) : ℕ := (ls.map fun l => l.above.length).getD j 0

/-- The number of points of the cut above a level of a list. -/
theorem cutWidth_eq {ls : List Level.Shape} {j : ℕ} (hj : j < ls.length) :
    cutWidth ls j = ls[j].above.length := by
  simp [cutWidth, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- No point lies below the last level of a list. -/
theorem cutWidth_of_le {ls : List Level.Shape} {j : ℕ} (hj : ls.length ≤ j) : cutWidth ls j = 0 := by
  simp [cutWidth, List.getD_eq_getElem?_getD, hj]

/-- At the start nothing has ended. -/
theorem deadAt_zero (ls : List Level.Shape) (d : ℕ) : deadAt ls d 0 = d := by
  cases ls <;> rfl

/-- One more level ends the pair of a minimum. -/
theorem deadAt_succ (ls : List Level.Shape) (d j : ℕ) (hj : j < ls.length) :
    deadAt ls d (j + 1) = ls[j].deadBelow (deadAt ls d j) := by
  induction ls generalizing d j with
  | nil => simp at hj
  | cons l ls ih =>
    cases j with
    | zero => rw [deadAt_zero]; exact deadAt_zero ls _
    | succ j => exact ih _ _ (by simpa using hj)

/-- The numbers of ended pairs grow. -/
theorem deadAt_mono (ls : List Level.Shape) (d : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ls.length) :
    deadAt ls d i ≤ deadAt ls d j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · refine (ih (by omega) (by omega)).trans ?_
      rw [deadAt_succ ls d j (by omega)]
      cases ls[j] <;> simp [deadBelow]
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

/-- At the start no edge has moved. -/
theorem prefixPerm_zero (N : ℕ) (ls : List Level.Shape) (o : List (List Bool)) (d : ℕ) :
    prefixPerm N ls o d 0 = 1 := by
  cases ls <;> rfl

/-- The first cut of a list of directions. -/
theorem headI_eq_getD (o : List (List Bool)) : o.headI = o.getD 0 [] := by
  cases o <;> rfl

/-- The cuts of the tail of a list of directions. -/
theorem getD_tail (o : List (List Bool)) (j : ℕ) : o.tail.getD j [] = o.getD (j + 1) [] := by
  cases o <;> simp

/-- One more level moves the edges by its permutation. -/
theorem prefixPerm_succ (N : ℕ) (ls : List Level.Shape) (o : List (List Bool)) (d j : ℕ)
    (hj : j < ls.length) :
    prefixPerm N ls o d (j + 1) = prefixPerm N ls o d j *
      ls[j].stepPerm N (o.getD j []) (o.getD (j + 1) []) (deadAt ls d j) := by
  induction ls generalizing o d j with
  | nil => simp at hj
  | cons l ls ih =>
    cases j with
    | zero =>
      rw [prefixPerm_zero, one_mul, deadAt_zero,
        ← headI_eq_getD, ← getD_tail, ← headI_eq_getD]
      show l.stepPerm N _ _ d * prefixPerm N ls _ _ 0 = _
      rw [prefixPerm_zero, mul_one]
      rfl
    | succ j =>
      show l.stepPerm N _ _ d * prefixPerm N ls o.tail (l.deadBelow d) (j + 1) = _
      rw [ih o.tail _ j (by simpa using hj), getD_tail, getD_tail, ← mul_assoc]
      rfl

/-- An edge that has ended keeps its place. -/
theorem prefixPerm_eq_of_dead (N : ℕ) {ls : List Level.Shape}
    (o : List (List Bool)) (d : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ls.length) {x : Fin N}
    (hx : x.val < 2 * deadAt ls d i) : prefixPerm N ls o d j x = prefixPerm N ls o d i x := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · rw [prefixPerm_succ N ls o d j (by omega), Equiv.Perm.mul_apply,
        stepPerm_fix _ _
          (Or.inl (lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 (deadAt_mono ls d (by omega) (by
              omega)))))]
      exact ih (by omega) (by omega)
    · obtain rfl : i = j + 1 := by omega
      rfl

/-- The first cut of chained levels. -/
theorem Chained.cutWidth_zero {ls : List Level.Shape} {w : NonAssocWord Unit} (hc : Chained ls w) :
    cutWidth ls 0 = w.length := by
  cases ls with
  | nil =>
    obtain rfl : w = 1 := hc
    rfl
  | cons l ls =>
    obtain ⟨rfl, -⟩ := hc
    rfl

/-- The cut below a level is the cut above the next one. -/
theorem Chained.below_eq {ls : List Level.Shape} {w : NonAssocWord Unit} (hc : Chained ls w) {j : ℕ}
    (hj : j < ls.length) : ls[j].below.length = cutWidth ls (j + 1) := by
  induction ls generalizing w j with
  | nil => simp at hj
  | cons l ls ih =>
    obtain ⟨-, hc⟩ := hc
    cases j with
    | zero => exact hc.cutWidth_zero.symm
    | succ j => exact ih hc (by simpa using hj)

/-- The pairs ended at a cut, half of its points and the maxima below it are all the pairs. -/
theorem Chained.count {ls : List Level.Shape} {w : NonAssocWord Unit} (hc : Chained ls w) (d : ℕ)
    {j : ℕ} (hj : j ≤ ls.length) :
    cutWidth ls j % 2 = 0 ∧
      deadAt ls d j + cutWidth ls j / 2 + numCaps (ls.drop j) = d + w.length / 2 + numCaps ls := by
  induction ls generalizing w d j with
  | nil =>
    obtain rfl : w = 1 := hc
    simp [cutWidth, numCaps, deadAt, NonAssocWord.length_one]
  | cons l ls ih =>
    cases j with
    | zero =>
      rw [hc.cutWidth_zero, deadAt_zero, List.drop_zero]
      exact ⟨(valid_events _ [] 0 _ hc).1, rfl⟩
    | succ j =>
      obtain ⟨rfl, hc'⟩ := hc
      obtain ⟨h1, h2⟩ := ih hc' (l.deadBelow d) (j := j) (by simpa using hj)
      refine ⟨h1, ?_⟩
      show deadAt ls (l.deadBelow d) j + cutWidth ls j / 2 + numCaps (ls.drop j) = _
      rw [h2]
      cases l with
      | @crossing pos t i hp =>
        obtain ⟨e1, e2⟩ := width_crossing pos t i hp
        simp only [numCaps, deadBelow]
        omega
      | @cap t i hp =>
        obtain ⟨e1, e2⟩ := width_cap t i hp
        have hp' : i < t.length := hp
        simp only [numCaps, deadBelow]
        omega
      | @cup t i hp =>
        obtain ⟨e1, e2⟩ := width_cup t i hp
        have hp' : i < t.length := hp
        simp only [numCaps, deadBelow]
        omega
      | @move rev t i A B C hp =>
        obtain ⟨e1, e2⟩ := width_move rev t i A B C hp
        simp only [numCaps, deadBelow]
        omega

/-- The edges at a cut of a closed list of levels fit on twice as many places as maxima. -/
theorem Chained.fits {ls : List Level.Shape} (hc : Chained ls 1) {j : ℕ} (hj : j ≤ ls.length) :
    2 * deadAt ls 0 j + cutWidth ls j ≤ 2 * numCaps ls := by
  obtain ⟨h1, h2⟩ := hc.count 0 hj
  rw [NonAssocWord.length_one] at h2
  omega

/-- The edges that have been born grow in number from cut to cut. -/
theorem Chained.born_mono {ls : List Level.Shape} {w : NonAssocWord Unit} (hc : Chained ls w) (d : ℕ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ls.length) :
    2 * deadAt ls d i + cutWidth ls i ≤ 2 * deadAt ls d j + cutWidth ls j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · refine (ih (by omega) (by omega)).trans ?_
      have hj' : j < ls.length := hj
      have hw := cutWidth_eq hj'
      have hb := hc.below_eq hj'
      rw [deadAt_succ ls d j hj']
      generalize ls[j] = l at hw hb
      cases l with
      | @crossing pos t i hp =>
        obtain ⟨e1, e2⟩ := width_crossing pos t i hp
        simp only [deadBelow]
        omega
      | @cap t i hp =>
        obtain ⟨e1, e2⟩ := width_cap t i hp
        simp only [deadBelow]
        omega
      | @cup t i hp =>
        obtain ⟨e1, e2⟩ := width_cup t i hp
        simp only [deadBelow]
        omega
      | @move rev t i A B C hp =>
        obtain ⟨e1, e2⟩ := width_move rev t i A B C hp
        simp only [deadBelow]
        omega
    · obtain rfl : i = j + 1 := by omega
      exact le_rfl

/-- All pairs have ended below a closed list of levels. -/
theorem Chained.deadAt_length {ls : List Level.Shape} (hc : Chained ls 1) :
    deadAt ls 0 ls.length = numCaps ls := by
  obtain ⟨-, h2⟩ := hc.count 0 le_rfl
  rw [NonAssocWord.length_one, cutWidth_of_le le_rfl, List.drop_length] at h2
  simp only [numCaps] at h2
  omega

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ)

/-- The permutation of all levels. -/
theorem right_steps_eq (N : ℕ) (ls : List Level.Shape) (o : List (List Bool)) (d : ℕ) :
    (steps h N ls o d).right = prefixPerm N ls o d ls.length := by
  induction ls generalizing o d with
  | nil => rfl
  | cons l ls ih =>
    rw [steps, mul_right, ih]
    show _ = l.stepPerm N _ _ d * _
    simp [stepEl]

/-- **The chords of all levels on the edges**, each moved to the places on top. -/
theorem left_steps (N : ℕ) (ls : List Level.Shape) (o : List (List Bool)) (d : ℕ) :
    (steps h N ls o d).left = (List.ofFn fun j : Fin ls.length =>
      permAut R (Fin N) (prefixPerm N ls o d j) (ls[j].chordsEl h N (deadAt ls d j))).prod := by
  induction ls generalizing o d with
  | nil => rfl
  | cons l ls ih =>
    rw [steps, mul_left, ih, List.ofFn_succ, List.prod_cons]
    simp only [stepEl, mul_left, mul_right, left_inl, right_inl, left_inr, right_inr, map_one,
      mul_one, one_mul]
    congr 1
    · show _ = permAut R (Fin N) (prefixPerm N (l :: ls) o d 0) (l.chordsEl h N (deadAt _ d 0))
      rw [prefixPerm_zero, deadAt_zero, map_one]
      rfl
    · rw [map_list_prod, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
      show _ = permAut R (Fin N) (l.stepPerm N _ _ d * prefixPerm N ls o.tail _ j) _
      rw [map_mul]
      rfl

end Level.Shape

end Kontsevich
