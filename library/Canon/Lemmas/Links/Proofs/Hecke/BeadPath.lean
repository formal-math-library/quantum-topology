import Canon.Lemmas.Hecke.Bead.LabelsImage
import Canon.Lemmas.Links.Young.AdmissibleTableau

/-!
# Bead paths and admissible standard tableaux

Let `l = k + K`. A standard tableau is built up cell by cell. Each cell makes its row longer and
moves the bead of this row, on a circle of `l` places with `k` beads, by one place. The tableau is
`(k, l)`-admissible exactly when all these moves can be made, so that the admissible standard
tableaux of all shapes are the bead paths of `HeckeAlgebraB.Bead.Path`.

## Main definitions

* `Published.Links.BeadPath.path`: the bead path of an admissible standard tableau.
* `Published.Links.BeadPath.pathEquiv`: the bijection between tableaux and paths.

## Main results

* `Published.Links.BeadPath.finish_path`: the shape of a tableau gives the end of its path.
-/

namespace Published.Links.BeadPath

open HeckeAlgebraB.Bead YoungDiagram Published.Young
open Published.Young (content)

variable {k K n : ℕ} {μ ν ν' : YoungDiagram}

/-- The shapes of admissible tableaux are the alcove diagrams. -/
theorem isWenzlDiagram_iff : μ.IsWenzlDiagram k (k + K) ↔ μ.IsAlcove k K := by
  rw [IsWenzlDiagram, IsAlcove]
  exact and_congr_right fun _ => by omega

/-- A cell can be added to an alcove diagram inside the alcove exactly when the bead of its row can
move. -/
theorem isAlcove_iff_movable (h1 : k ≠ 1 ∨ K ≠ 0) (h : ν.IsAlcove k K) {x : ℕ × ℕ}
    (hx : ν.IsAddable x) (hxk : x.1 < k) (hν : ν'.cells = insert x ν.cells) :
    ν'.IsAlcove k K ↔
      Movable (YoungDiagram.betaSet k (k + K) ν) (beta k ν x.1 : ZMod (k + K)) := by
  have hm : (beta k ν x.1 : ZMod (k + K)) ∈ YoungDiagram.betaSet k (k + K) ν :=
    mem_betaSet.2 ⟨_, hxk, rfl⟩
  rcases Nat.lt_or_ge 1 k with hk | hk
  · rw [h.isAlcove_iff_notMem_betaSet hk hx hxk hν, Movable, Nat.cast_succ]
    exact (and_iff_right hm).symm
  · obtain rfl : k = 1 := by omega
    have : Fact (1 < 1 + K) := ⟨by omega⟩
    refine iff_of_true ⟨?_, Nat.le_add_right _ _⟩ ⟨hm, fun hm' => ?_⟩
    · by_contra! hc
      have h' : (1, 0) ∈ ν'.cells := (mem_cells _).2 (mem_iff_lt_colLen.2 hc)
      rw [hν, Finset.mem_insert, mem_cells] at h'
      rcases h' with h' | h'
      · rw [← h'] at hxk
        exact hxk.ne rfl
      · exact (h.fst_lt h').ne rfl
    · obtain ⟨i, hi, e⟩ := mem_betaSet.1 hm'
      obtain rfl : i = x.1 := by omega
      simp at e

variable {l : ℕ}

/-- The residues from which the beads move when a standard tableau is built up cell by cell: the
cell with the number `j` moves the bead of its row. -/
def word (k l : ℕ) (t : StandardTableau μ.cells n) (j : Fin n) : ZMod l :=
  ((content (t.1.symm j) + k - 1 : ℤ) : ZMod l)

/-- The bead of a row is at the place of the number `β` of this row. -/
theorem word_eq_beta {t : StandardTableau μ.cells n} (j : Fin n) (hj : (t.1.symm j).1.1 < k) :
    word k l t j = (beta k (truncatedShape t j) (t.1.symm j).1.1 : ZMod l) := by
  have e : content (t.1.symm j) + k - 1 = (beta k (truncatedShape t j) (t.1.symm j).1.1 : ℕ) := by
    rw [content, snd_symm, beta]
    omega
  rw [word, e, Int.cast_natCast]

/-- The shape of a tableau grows by the cell with the next number. -/
theorem cells_truncatedShape_succ (t : StandardTableau μ.cells n) (j : Fin n) :
    (truncatedShape t (j + 1)).cells =
      insert (t.1.symm j : ℕ × ℕ) (truncatedShape t j).cells := by
  ext c
  rw [mem_cells, Finset.mem_insert, mem_cells, mem_truncatedShape_succ]

/-- The cell with the next number is new. -/
theorem symm_notMem (t : StandardTableau μ.cells n) (j : Fin n) :
    (t.1.symm j : ℕ × ℕ) ∉ truncatedShape t j := by
  rw [mem_truncatedShape]
  rintro ⟨_, h⟩
  simp at h

/-- A cell of an admissible tableau moves the bead of its row. -/
theorem movable_word (h1 : k ≠ 1 ∨ K ≠ 0) {t : StandardTableau μ.cells n}
    (ht : IsAdmissible k (k + K) t) (j : Fin n) :
    Movable (YoungDiagram.betaSet k (k + K) (truncatedShape t j)) (word k (k + K) t j) ∧
      YoungDiagram.betaSet k (k + K) (truncatedShape t (j + 1)) =
        move (YoungDiagram.betaSet k (k + K) (truncatedShape t j)) (word k (k + K) t j) := by
  have h := isWenzlDiagram_iff.1 (ht j j.2.le)
  have hx := isAddable_of_cells_eq_insert (symm_notMem t j) (cells_truncatedShape_succ t j)
  have hk := ht.fst_lt j
  rw [word_eq_beta j hk]
  refine ⟨(isAlcove_iff_movable h1 h hx hk (cells_truncatedShape_succ t j)).1
    (isWenzlDiagram_iff.1 (ht (j + 1) j.2)), ?_⟩
  rw [h.betaSet_of_cells_eq_insert hx hk (cells_truncatedShape_succ t j), move, Nat.cast_succ]

/-- A tableau is built up from the empty diagram. -/
theorem truncatedShape_zero (t : StandardTableau μ.cells n) : truncatedShape t 0 = ⊥ :=
  eq_bot_of_card_eq_zero (card_truncatedShape t (Nat.zero_le n))

/-- The beads on the way are those of the shapes of the tableau. -/
theorem beads_word (h1 : k ≠ 1 ∨ K ≠ 0) {t : StandardTableau μ.cells n}
    (ht : IsAdmissible k (k + K) t) : ∀ j ≤ n,
      beads k (word k (k + K) t) j = YoungDiagram.betaSet k (k + K) (truncatedShape t j)
  | 0, _ => by rw [truncatedShape_zero, betaSet_bot]; rfl
  | j + 1, hj => by
    rw [(movable_word h1 ht ⟨j, hj⟩).2, ← beads_word h1 ht j (by omega)]
    exact beads_succ (⟨j, hj⟩ : Fin n)

/-- All moves of an admissible tableau can be made. -/
theorem isPath_word (h1 : k ≠ 1 ∨ K ≠ 0) {t : StandardTableau μ.cells n}
    (ht : IsAdmissible k (k + K) t) : IsPath k (word k (k + K) t) := fun j => by
  rw [beads_word h1 ht j j.2.le]
  exact (movable_word h1 ht j).1

/-- The bead path of an admissible tableau. -/
def path (h1 : k ≠ 1 ∨ K ≠ 0) (t : AdmissibleTableau k (k + K) μ n) : Path (k + K) k n :=
  ⟨word k (k + K) t.1, isPath_word h1 t.2⟩

/-- The path of a tableau ends at the configuration of its shape. -/
theorem finish_path (h1 : k ≠ 1 ∨ K ≠ 0) (t : AdmissibleTableau k (k + K) μ n) :
    (path h1 t).finish = YoungDiagram.betaSet k (k + K) μ :=
  (beads_word h1 t.2 n le_rfl).trans (by rw [truncatedShape_self])

/-- A tableau is determined by its path. -/
theorem path_injective (h1 : k ≠ 1 ∨ K ≠ 0) : Function.Injective
    fun x : Σ μ : YoungDiagram, AdmissibleTableau k (k + K) μ n => path h1 x.2 := by
  rintro ⟨μ, t⟩ ⟨ν, u⟩ h
  have key : ∀ j ≤ n, truncatedShape t.1 j = truncatedShape u.1 j := fun j hj =>
    (isWenzlDiagram_iff.1 (t.2 j hj)).eq_of_betaSet_eq (isWenzlDiagram_iff.1 (u.2 j hj))
      (by rw [card_truncatedShape _ hj, card_truncatedShape _ hj])
      (by rw [← beads_word h1 t.2 j hj, ← beads_word h1 u.2 j hj,
        show word k (k + K) t.1 = word k (k + K) u.1 from congrArg Subtype.val h])
  obtain rfl : μ = ν := by rw [← truncatedShape_self t.1, key n le_rfl, truncatedShape_self]
  rw [Subtype.ext (eq_of_truncatedShape_eq key)]

/-- A bead of an alcove diagram that can move adds a cell. -/
theorem exists_isAlcove_of_movable (h1 : k ≠ 1 ∨ K ≠ 0) (h : ν.IsAlcove k K) {a : ZMod (k + K)}
    (ha : Movable (YoungDiagram.betaSet k (k + K) ν) a) :
    ∃ ν' : YoungDiagram, ν'.IsAlcove k K ∧ ν ≤ ν' ∧ ν'.card = ν.card + 1 ∧
      YoungDiagram.betaSet k (k + K) ν' = move (YoungDiagram.betaSet k (k + K) ν) a := by
  obtain ⟨i, hi, rfl⟩ := mem_betaSet.1 ha.1
  have hx := isAddable_of_notMem_betaSet (l := k + K) hi (by rw [Nat.cast_succ]; exact ha.2)
  obtain ⟨ν', hcov, hν⟩ := hx.exists_covBy
  refine ⟨ν', (isAlcove_iff_movable h1 h hx hi hν).2 ha, (covBy_iff.1 hcov).1,
    (covBy_iff.1 hcov).2, ?_⟩
  rw [h.betaSet_of_cells_eq_insert hx hi hν, move, Nat.cast_succ]

/-- The configurations on a path are those of alcove diagrams. -/
theorem exists_isAlcove_beads (h1 : k ≠ 1 ∨ K ≠ 0) (p : Path (k + K) k n) : ∀ j ≤ n,
    ∃ ν : YoungDiagram, ν.IsAlcove k K ∧ ν.card = j ∧
      YoungDiagram.betaSet k (k + K) ν = beads k p.1 j
  | 0, _ => ⟨⊥, isAlcove_bot k K, card_bot, betaSet_bot k _⟩
  | j + 1, hj => by
    obtain ⟨ν, hν, hc, hb⟩ := exists_isAlcove_beads h1 p j (by omega)
    obtain ⟨ν', hν', -, hc', hb'⟩ := exists_isAlcove_of_movable h1 hν (hb ▸ p.2 ⟨j, hj⟩)
    exact ⟨ν', hν', by rw [hc', hc], by rw [hb', hb]; exact (beads_succ (⟨j, hj⟩ : Fin n)).symm⟩

/-- Every path is the path of a tableau. -/
theorem path_surjective (h1 : k ≠ 1 ∨ K ≠ 0) : Function.Surjective
    fun x : Σ μ : YoungDiagram, AdmissibleTableau k (k + K) μ n => path h1 x.2 := by
  intro p
  choose D hD hc hb using fun j : Fin (n + 1) => exists_isAlcove_beads h1 p j (by omega)
  have hmono : Monotone D := Fin.monotone_iff_le_succ.2 fun j => by
    obtain ⟨ν, hν, hle, hc', hb'⟩ := exists_isAlcove_of_movable h1 (hD j.castSucc)
      ((hb j.castSucc).symm ▸ p.2 j)
    have e : ν = D j.succ := hν.eq_of_betaSet_eq (hD j.succ) (by rw [hc', hc, hc]; rfl)
      (by rw [hb', hb, hb]; exact (beads_succ j).symm)
    exact e ▸ hle
  obtain ⟨t, ht⟩ := exists_standardTableau D hmono hc rfl
  have ht' : ∀ j (hj : j ≤ n), truncatedShape t j = D ⟨j, Nat.lt_succ_of_le hj⟩ := fun j hj =>
    ht ⟨j, Nat.lt_succ_of_le hj⟩
  have hadm : IsAdmissible k (k + K) t := fun j hj => by
    rw [ht' j hj]
    exact isWenzlDiagram_iff.2 (hD _)
  have hbeads : ∀ j ≤ n, beads k (word k (k + K) t) j = beads k p.1 j := fun j hj => by
    rw [beads_word h1 hadm j hj, ht' j hj, hb]
  refine ⟨⟨_, t, hadm⟩, Subtype.ext (funext fun j => ?_)⟩
  refine eq_of_move_eq (isPath_word h1 hadm j) (hbeads j j.2.le ▸ p.2 j) ?_
  have e := hbeads (j + 1) j.2
  rw [beads_succ, beads_succ, ← hbeads j j.2.le] at e
  exact e

/-- **Bead paths are admissible standard tableaux**: the bijection between the
`(k, l)`-admissible standard tableaux of all shapes and the paths of `HeckeAlgebraB.Bead.Path`. -/
noncomputable def pathEquiv (h1 : k ≠ 1 ∨ K ≠ 0) :
    (Σ μ : YoungDiagram, AdmissibleTableau k (k + K) μ n) ≃ Path (k + K) k n :=
  Equiv.ofBijective _ ⟨path_injective h1, path_surjective h1⟩

end Published.Links.BeadPath
