import Canon.Lemmas.Hecke.Bead.Path
import Canon.Lemmas.KazhdanWenzl.AlcoveRegular
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux

/-!
# Alcove diagrams as bead configurations

For `l = k + K` the residues of the numbers `β_i = μ_i + k - 1 - i` of an alcove diagram `μ` with
`k` rows form a bead configuration, and adding a cell inside the alcove is a move of a bead. The
configurations at the ends of the bead paths of length `n` are therefore the configurations of the
alcove diagrams with `n` cells, each coming from one diagram.

## Main results

* `HeckeAlgebraB.Bead.exists_move_of_edge`, `HeckeAlgebraB.Bead.exists_edge_of_movable`: covers
  of alcove diagrams are the moves.
* `HeckeAlgebraB.Bead.exists_label_finish`, `HeckeAlgebraB.Bead.exists_path_finish`: the ends of
  the paths of length `n` are the configurations of the alcove diagrams with `n` cells.
* `HeckeAlgebraB.Bead.exists_square`: two predecessors of an alcove diagram close up to a square
  of moves of two beads that are not adjacent.
-/

namespace HeckeAlgebraB

namespace Bead

open YoungDiagram KazhdanWenzl

variable {k K m : ℕ}

/-- The configuration of an alcove diagram with `m` cells. -/
def labelBeads (μ : Alc k (k + K) m) : Finset (ZMod (k + K)) := betaSet k (k + K) μ.1.1

/-- The diagram of a label is an alcove diagram of level `K`. -/
theorem isAlcove_label (μ : Alc k (k + K) m) : IsAlcove k K μ.1.1 := by
  have h : IsAlcove k (k + K - k) μ.1.1 := μ.isAlcove
  exact h.mono (Nat.add_sub_cancel_left k K).le

/-- Different alcove diagrams with the same number of cells have different configurations. -/
theorem labelBeads_injective : Function.Injective (labelBeads : Alc k (k + K) m → _) :=
  fun μ ν h => Alc.ext ((isAlcove_label μ).eq_of_betaSet_eq (isAlcove_label ν)
    (μ.1.2.1.trans ν.1.2.1.symm) h)

/-- The configuration of the empty diagram is the start of all paths. -/
theorem betaSet_bot (k l : ℕ) : betaSet k l ⊥ = start l k := by
  have h : ∀ i, beta k (⊥ : YoungDiagram) i = k - 1 - i := fun i => by
    rw [beta, (isAlcove_bot 0 0).rowLen_eq_zero (Nat.zero_le i), zero_add]
  ext s
  simp only [mem_betaSet, start, Finset.mem_image, Finset.mem_range, h]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨k - 1 - i, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨k - 1 - i, by omega, by rw [show k - 1 - (k - 1 - i) = i by omega]⟩

/-- The configuration of the only diagram without cells. -/
theorem labelBeads_zero (μ : Alc k (k + K) 0) : labelBeads μ = start (k + K) k := by
  rw [labelBeads, eq_bot_of_card_eq_zero μ.1.2.1, betaSet_bot]

/-- The cell by which a label exceeds a cover is added by the move of the bead at `β` of its
row. -/
theorem move_of_cells_eq_insert (hk : 2 ≤ k) {μ : Alc k (k + K) m} {ν : Alc k (k + K) (m + 1)}
    {c : ℕ × ℕ} (hc : c ∉ μ.1.1) (hν : ν.1.1.cells = insert c μ.1.1.cells) :
    Movable (labelBeads μ) (beta k μ.1.1 c.1 : ZMod (k + K)) ∧
      labelBeads ν = move (labelBeads μ) (beta k μ.1.1 c.1 : ZMod (k + K)) := by
  have hadd : μ.1.1.IsAddable c := isAddable_of_cells_eq_insert hc hν
  have hck : c.1 < k := ν.fst_lt ((mem_cells _).1 (hν ▸ Finset.mem_insert_self c _))
  refine ⟨⟨mem_betaSet.2 ⟨c.1, hck, rfl⟩, ?_⟩, ?_⟩
  · have h' :=
      ((isAlcove_label μ).isAlcove_iff_notMem_betaSet hk hadd hck hν).1 (isAlcove_label ν)
    rwa [Nat.cast_succ] at h'
  · rw [labelBeads, (isAlcove_label μ).betaSet_of_cells_eq_insert hadd hck hν, move,
      Nat.cast_add, Nat.cast_one]
    rfl

/-- A cover of alcove diagrams is a move of a bead. -/
theorem exists_move_of_edge (hk : 2 ≤ k) {μ : Alc k (k + K) m} {ν : Alc k (k + K) (m + 1)}
    (h : Alc.edge k (k + K) m μ ν) :
    ∃ a, Movable (labelBeads μ) a ∧ labelBeads ν = move (labelBeads μ) a := by
  obtain ⟨c, hc, hν, -, -⟩ := exists_cell_of_le_of_card h (by rw [ν.1.2.1, μ.1.2.1])
  exact ⟨_, move_of_cells_eq_insert hk hc hν⟩

/-- A move of a bead of an alcove diagram is a cover by an alcove diagram. -/
theorem exists_edge_of_movable (hk : 2 ≤ k) (μ : Alc k (k + K) m) {a : ZMod (k + K)}
    (h : Movable (labelBeads μ) a) :
    ∃ ν : Alc k (k + K) (m + 1),
      Alc.edge k (k + K) m μ ν ∧ labelBeads ν = move (labelBeads μ) a := by
  obtain ⟨i, hi, rfl⟩ := mem_betaSet.1 h.1
  have h' : ((beta k μ.1.1 i + 1 : ℕ) : ZMod (k + K)) ∉ betaSet k (k + K) μ.1.1 := by
    rw [Nat.cast_succ]
    exact h.2
  have hadd := isAddable_of_notMem_betaSet hi h'
  obtain ⟨ν, hcov, hν⟩ := hadd.exists_covBy
  have hal : IsAlcove k (k + K - k) ν := by
    rw [Nat.add_sub_cancel_left]
    exact ((isAlcove_label μ).isAlcove_iff_notMem_betaSet hk hadd hi hν).2 h'
  refine ⟨Alc.ofIsAlcove hal (by rw [(covBy_iff.1 hcov).2, μ.1.2.1]), (covBy_iff.1 hcov).1, ?_⟩
  rw [labelBeads, Alc.ofIsAlcove_val,
    (isAlcove_label μ).betaSet_of_cells_eq_insert hadd hi hν, move, Nat.cast_add, Nat.cast_one]
  rfl

/-- The end of every path is the configuration of an alcove diagram. -/
theorem exists_label_finish (hk : 2 ≤ k) :
    ∀ (n : ℕ) (p : Path (k + K) k n), ∃ μ : Alc k (k + K) n, labelBeads μ = p.finish
  | 0, p => by
    refine ⟨Alc.ofIsAlcove (isAlcove_bot k _) card_bot, ?_⟩
    rw [labelBeads_zero]
    rfl
  | n + 1, p => by
    obtain ⟨μ, hμ⟩ := exists_label_finish hk n p.init
    obtain ⟨ν, -, hν⟩ := exists_edge_of_movable hk μ (a := p.last) (hμ ▸ p.movable_last)
    refine ⟨ν, ?_⟩
    rw [hν, hμ, ← Path.finish_snoc _ _ p.movable_last]
    exact congrArg Path.finish (snocEquiv.apply_symm_apply p)

/-- Every alcove diagram is the end of a path. -/
theorem exists_path_finish (hk : 2 ≤ k) (hK : 0 < K) :
    ∀ (n : ℕ) (μ : Alc k (k + K) n), ∃ p : Path (k + K) k n, p.finish = labelBeads μ
  | 0, μ => ⟨⟨Fin.elim0, fun i => i.elim0⟩, (labelBeads_zero μ).symm⟩
  | n + 1, μ => by
    obtain ⟨κ, hκ⟩ := Alc.exists_edge k (k + K) (by omega) n μ
    obtain ⟨p, hp⟩ := exists_path_finish hk hK n κ
    obtain ⟨a, ha, hμ⟩ := exists_move_of_edge hk hκ
    exact ⟨p.snoc a (hp ▸ ha), by rw [Path.finish_snoc, hp, hμ]⟩

/-- Two different predecessors of an alcove diagram have a common predecessor, from which they
are reached by the moves of two beads that are not adjacent. -/
theorem exists_square (hk : 2 ≤ k) {μ₁ μ₂ : Alc k (k + K) (m + 1)}
    {ν : Alc k (k + K) (m + 2)} (h₁ : Alc.edge k (k + K) (m + 1) μ₁ ν)
    (h₂ : Alc.edge k (k + K) (m + 1) μ₂ ν) (hne : μ₁ ≠ μ₂) :
    ∃ (κ : Alc k (k + K) m) (a b : ZMod (k + K)), b ≠ a + 1 ∧ a ≠ b + 1 ∧
      Movable (labelBeads κ) a ∧ labelBeads μ₁ = move (labelBeads κ) a ∧
      Movable (labelBeads κ) b ∧ labelBeads μ₂ = move (labelBeads κ) b ∧
      Movable (labelBeads μ₁) b ∧ labelBeads ν = move (labelBeads μ₁) b := by
  obtain ⟨κ, g₁, g₂⟩ := Alc.exists_edge_edge_of_ne h₁ h₂ hne
  obtain ⟨a, ha, e₁⟩ := exists_move_of_edge hk g₁
  obtain ⟨b, hb, e₂⟩ := exists_move_of_edge hk g₂
  have hab : a ≠ b := fun e => hne (labelBeads_injective (by rw [e₁, e₂, e]))
  have hba₁ : b ≠ a + 1 := fun e => ha.2 (e ▸ hb.1)
  have hab₁ : a ≠ b + 1 := fun e => hb.2 (e ▸ ha.1)
  have hb₁ : Movable (labelBeads μ₁) b := by
    rw [e₁]
    refine ⟨mem_move.2 (Or.inr ⟨hab.symm, hb.1⟩), fun h => ?_⟩
    rcases mem_move.1 h with e | ⟨-, e⟩
    · exact hab (add_right_cancel e).symm
    · exact hb.2 e
  have ha₂ : Movable (labelBeads μ₂) a := by
    rw [e₂]
    refine ⟨mem_move.2 (Or.inr ⟨hab, ha.1⟩), fun h => ?_⟩
    rcases mem_move.1 h with e | ⟨-, e⟩
    · exact hab (add_right_cancel e)
    · exact ha.2 e
  obtain ⟨ν', f₁, e'⟩ := exists_edge_of_movable hk μ₁ hb₁
  obtain ⟨ν'', f₂, e''⟩ := exists_edge_of_movable hk μ₂ ha₂
  have hνν : ν' = ν'' := labelBeads_injective (by
    rw [e', e'', e₁, e₂, move_comm hba₁ hab₁])
  have hlt : μ₁.1.1 < μ₁.1.1 ⊔ μ₂.1.1 := by
    refine lt_of_le_of_ne le_sup_left fun e => hne ?_
    have h3 : μ₂.1.1 ≤ μ₁.1.1 := e ▸ le_sup_right
    exact (Alc.ext (eq_of_le_of_card_le h3 (by rw [μ₁.1.2.1, μ₂.1.2.1]))).symm
  have hcard := card_lt_card_of_lt hlt
  rw [μ₁.1.2.1] at hcard
  have s₁ : μ₁.1.1 ⊔ μ₂.1.1 = ν.1.1 :=
    eq_of_le_of_card_le (sup_le h₁ h₂) (by rw [ν.1.2.1]; omega)
  have s₂ : μ₁.1.1 ⊔ μ₂.1.1 = ν'.1.1 :=
    eq_of_le_of_card_le (sup_le f₁ (hνν ▸ f₂)) (by rw [ν'.1.2.1]; omega)
  have hν : ν = ν' := Alc.ext (s₁.symm.trans s₂)
  exact ⟨κ, a, b, hba₁, hab₁, ha, e₁, hb, e₂, hb₁, hν ▸ e'⟩

end Bead

end HeckeAlgebraB
