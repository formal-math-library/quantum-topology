/-
The parameters from the end of the column in type D.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Halves
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Lines
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Swap

/-!
# The end of the column in type D

* `TubaWenzl.IsVectorLabelling.onGraph`: a power tower of the generator is one over the graph of the
  weights.
* `TubaWenzl.Tower.OnGraph.exists_column_typeD`: the data of the column, and of one of the two
  halves at its end.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat Module

universe v u

namespace TubaWenzl

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsTensor ℂ C] [IsSemisimple C] [BraidedCategory C] {m M : ℕ} {L : (Fin (m + 3) → ℤ) → C} {X : C}
  {P : Param ℂ} {T : Tower P fun n => End (lpow X n)} {p : ExactPairing X X} {γ : ℂ}

/-- **A power tower of the generator** is one over the graph of the weights. -/
theorem IsVectorLabelling.onGraph (h : IsVectorLabelling (weightsD (m + 3) M) ∅ L X) (hM : 2 ≤ M)
    (hT : T.IsPowerTower p γ) {o : weightsD (m + 3) M} (ho : o.1 = 0) :
    T.OnGraph p γ (vectorNbr _) (fun x => L x) o where
  labelling := h.isGraphLabelling
  unit := h.unit.map fun u => eqToIso (congrArg L ho) ≪≫ u.symm
  card_nb := by
    refine Finset.card_eq_one.2 ⟨⟨_, colWeight_mem hM _ 1⟩, Finset.ext fun y => ?_⟩
    rw [mem_vectorNbr, Finset.mem_singleton, Subtype.ext_iff, ho, ← colWeight_zero]
    refine ⟨fun hs => ?_, fun e => e ▸ vectorStep_colWeight (by omega)⟩
    rcases eq_of_step_colWeight (Nat.zero_le _) y.2 hs with ⟨h0, -⟩ | e | e | ⟨h0, -⟩
    · omega
    · exact e
    · exact e.trans (colWeight_succ (by omega)).symm
    · omega
  symm hy := mem_vectorNbr.2 (mem_vectorNbr.1 hy).symm
  power := hT

/-- The second half of the longest column as a vertex. -/
abbrev halfVertex (m : ℕ) (hM : 3 ≤ M) : weightsD (m + 3) M :=
  ⟨colWeight (m + 3) (m + 2) - Pi.single (Fin.last _) 1, colWeight_sub_mem (by omega)⟩

/-- The longest column but one has two neighbours in the chain or beside it, and the two halves. -/
theorem mem_vectorNbr_colVertex (hM : 3 ≤ M) {y : weightsD (m + 3) M} :
    y ∈ vectorNbr _ (colVertex m hM (m + 2)) ↔ y = colVertex m hM (m + 1) ∨
      (y = colVertex m hM (m + 3) ∨ y = halfVertex m hM) ∨ y = colSide m hM (m + 1) := by
  rw [mem_vectorNbr]
  constructor
  · intro h
    rcases eq_of_step_colWeight le_rfl y.2 h with ⟨-, e⟩ | e | e | ⟨-, e⟩
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Or.inl (Or.inl (Subtype.ext e)))
    · exact Or.inr (Or.inr (Subtype.ext e))
    · exact Or.inr (Or.inl (Or.inr (Subtype.ext e)))
  · rintro (rfl | (rfl | rfl) | rfl)
    · exact (vectorStep_colWeight (by omega)).symm
    · exact vectorStep_colWeight (by omega)
    · exact ⟨Fin.last _, Or.inr rfl⟩
    · exact ⟨0, Or.inl rfl⟩

/-- The two halves go on straight. -/
theorem half_unique (hM : 3 ≤ M) {z : weightsD (m + 3) M}
    (hz : z = colVertex m hM (m + 3) ∨ z = halfVertex m hM) :
    z ≠ colVertex m hM (m + 1) ∧ ∀ y ∈ vectorNbr _ (colVertex m hM (m + 1)),
      z ∈ vectorNbr _ y → y = colVertex m hM (m + 2) := by
  have hz' (i : ℕ) (hi : i < m + 2) : z.1 ⟨i, by omega⟩ = 1 := by
    rcases hz with rfl | rfl
    · simp only [colWeight]
      split_ifs <;> omega
    · simp only [sub_single_apply, colWeight, Fin.val_last]
      split_ifs <;> omega
  refine ⟨fun e => ?_, fun y hy hyz => Subtype.ext ?_⟩
  · have := hz' (m + 1) (by omega)
    rw [e] at this
    simp [colWeight] at this
  have hs := mem_vectorNbr.1 hyz
  rcases eq_of_step_colWeight (by omega) y.2 (mem_vectorNbr.1 hy) with ⟨-, e⟩ | e | e | ⟨h0, -⟩
  · have := hs.index_eq (a := ⟨m, by omega⟩) (b := ⟨m + 1, by omega⟩)
      (by rw [hz' _ (by omega), e]; simp [colWeight])
      (by rw [hz' _ (by omega), e]; simp [colWeight])
    simp at this
  · exact e
  · have := hs.index_eq (a := ⟨0, by omega⟩) (b := ⟨m + 1, by omega⟩)
      (by rw [hz' _ (by omega), e]; simp [colWeight])
      (by rw [hz' _ (by omega), e]; simp [colWeight])
    simp at this
  · omega

/-- The first half as a neighbour of the column. -/
abbrev halfNbr (m : ℕ) (hM : 3 ≤ M) : vectorNbr (weightsD (m + 3) M) (colVertex m hM (m + 2)) :=
  ⟨colVertex m hM (m + 3), (mem_vectorNbr_colVertex hM).2 (Or.inr (Or.inl (Or.inl rfl)))⟩

omit [IsSemisimple C] in
/-- **The data of the column and of one half at its end**, the Jucys–Murphy elements commuting with
their idempotents. -/
theorem Tower.OnGraph.exists_column_typeD (hM : 3 ≤ M)
    {c : T.OnGraph p γ (vectorNbr (weightsD (m + 3) M)) (fun x => L x) (colVertex m hM 0)}
    (hw : ∀ a : GraphPath (vectorNbr (weightsD (m + 3) M)) (colVertex m hM 0) 2 (colVertex m hM 2),
      (T.g 0 : End (lpow X 2)) * c.idem a = (-(P.q : ℂ)⁻¹) • c.idem a)
    (hs : ∀ a : GraphPath (vectorNbr (weightsD (m + 3) M)) (colVertex m hM 0) 2 (colSide m hM 0),
      (T.g 0 : End (lpow X 2)) * c.idem a = (P.q : ℂ) • c.idem a)
    (hg : ∀ j hj, c.Good ((isChain_col hM).path j hj))
    (hg' : c.Good (((isChain_col hM).path (m + 2) le_rfl).cons (halfNbr m hM))) :
    ∃ (D : Column P (m + 2)) (a a' b v : ℂ), D.out (m + 2) = a + a' ∧ a ≠ 0 ∧ a' ≠ 0 ∧
      P.IsTriple (m + 3) a⁻¹ 0 b v ∧ b ≠ 0 ∧ v ≠ P.up (m + 2) ∧
        (v = D.val (m + 2) ∨ P.Adjacent (P.up (m + 2)) v) := by
  set ch := isChain_col (m := m) hM
  set π := ch.path (m + 2) le_rfl with hπ
  have hst : π.IsStraight (colVertex m hM 2) := ch.isStraight_path _ _
  let h₁ : vectorNbr (weightsD (m + 3) M) (colVertex m hM (m + 2)) := halfNbr m hM
  let h₂ : vectorNbr (weightsD (m + 3) M) (colVertex m hM (m + 2)) :=
    ⟨halfVertex m hM, (mem_vectorNbr_colVertex hM).2 (Or.inr (Or.inl (Or.inr rfl)))⟩
  let σ : vectorNbr (weightsD (m + 3) M) (colVertex m hM (m + 2)) :=
    ⟨colSide m hM (m + 1), (mem_vectorNbr_colVertex hM).2 (Or.inr (Or.inr rfl))⟩
  have v₀ {j : ℕ} (hj : 0 < j) : (colVertex m hM j).1 0 = 1 := by simp [colWeight, hj]
  have v₁ (j : ℕ) : (colSide m hM j).1 0 = 2 := by simp [colWeight]
  have v₂ : (halfVertex m hM).1 0 = 1 := by simp [colWeight, Fin.ext_iff]
  have hσ (j : ℕ) {z : weightsD (m + 3) M} (hz : z.1 0 = 1) : colSide m hM j ≠ z := fun e => by
    rw [← e, v₁] at hz
    omega
  have h₁₂ : h₁ ≠ h₂ := fun e => by
    have := congrFun (congrArg (fun y => y.1.1) e) (Fin.last _)
    simp [h₁, h₂, colWeight] at this
  have hout : ∀ z ∈ ({h₁, h₂} : Finset (vectorNbr (weightsD (m + 3) M) (colVertex m hM (m + 2)))),
      (π.cons z).IsStraight (colVertex m hM 2) := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hz
    have := half_unique hM (hz.imp Subtype.ext Subtype.ext)
    exact ⟨hst, fun h0 => by omega, this.1, fun y hy => Subtype.ext (this.2 y y.2 hy)⟩
  have g₁ : P.IsTriple (m + 2) (c.weight (ch.path (m + 1) (by omega)) (ch.next (by omega)))⁻¹
      (∑ z ∈ {h₁, h₂}, c.weight π z) (∑ z ∈ {σ}, c.weight π z) (c.val π σ) := by
    refine isTriple hw hst (ch.allGood_path hg _ _) hout ?_ ?_ ?_ ?_
    · refine Finset.disjoint_singleton_right.2 fun h => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h
      rcases h with h | h
      · exact hσ (m + 1) (v₀ (by omega)) (Subtype.ext h)
      · exact hσ (m + 1) v₂ (Subtype.ext h)
    · exact fun h => hσ (m + 1) (v₀ (show 0 < m + 1 by omega))
        (congrArg Subtype.val (Finset.mem_singleton.1 h)).symm
    · intro z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (mem_vectorNbr_colVertex hM).1 z.2 with h | (h | h) | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Or.inl (Subtype.ext h)))
      · exact Or.inr (Or.inl (Or.inr (Subtype.ext h)))
      · exact Or.inr (Or.inr (Subtype.ext h))
    · exact fun z hz => by rw [Finset.mem_singleton.1 hz]; rfl
  rw [Finset.sum_pair h₁₂, Finset.sum_singleton] at g₁
  have hgπ : c.Good π := hg _ _
  have hup : c.val π h₁ = P.up (m + 2) :=
    val_eq_up hw hgπ (hout h₁ (Finset.mem_insert_self _ _))
  obtain ⟨D, hDo, -, hDv, -⟩ := ch.exists_column hw hs (by omega) hg g₁ fun _ => by
    rw [← val_eq_up hw (hg (m + 1) (by omega)) hst]
    exact val_ne_val (hg (m + 1) (by omega)) (ch.next (by omega)) hgπ σ
      (hσ (m + 1) (v₀ (by omega)))
  -- the vertex to the side of the first half
  have hmem : colSide m hM (m + 2) ∈ vectorNbr _ (colVertex m hM (m + 3)) :=
    mem_vectorNbr.2 ⟨0, Or.inl rfl⟩
  let τ : vectorNbr (weightsD (m + 3) M) (h₁ : weightsD (m + 3) M) := ⟨colSide m hM (m + 2), hmem⟩
  have g₂ : P.IsTriple (m + 3) (c.weight π h₁)⁻¹ (∑ z ∈ ∅, c.weight (π.cons h₁) z)
      (∑ z ∈ {τ}, c.weight (π.cons h₁) z) (c.val (π.cons h₁) τ) := by
    refine isTriple hw (hout h₁ (Finset.mem_insert_self _ _)) ⟨ch.allGood_path hg _ _, hg'⟩
      (fun z hz => absurd hz (Finset.notMem_empty z)) (Finset.disjoint_empty_left _) ?_ ?_
      fun z hz => by rw [Finset.mem_singleton.1 hz]
    · exact fun h => hσ (m + 2) (v₀ (show 0 < m + 2 by omega))
        (congrArg Subtype.val (Finset.mem_singleton.1 h)).symm
    · intro z
      rw [Finset.mem_singleton]
      rcases eq_of_step_colWeight_self z.1.2 (mem_vectorNbr.1 z.2) with h | h
      · exact Or.inl (Subtype.ext (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext (Subtype.ext h)))
  rw [Finset.sum_empty, Finset.sum_singleton] at g₂
  have hτ : (τ : weightsD (m + 3) M) ≠ colVertex m hM (m + 2) := hσ (m + 2) (v₀ (by omega))
  refine ⟨D, _, _, _, _, hDo, (weight_back hgπ h₁).1, (weight_back hgπ h₂).1, g₂,
    (weight_back hg' τ).1, hup ▸ val_ne_val hgπ h₁ hg' τ hτ, ?_⟩
  by_cases h : c.val (π.cons h₁) τ = c.val π σ
  · exact Or.inl (h.trans hDv.symm)
  refine Or.inr (hup ▸ adjacent_val hgπ hg' hτ fun y hy hyτ => ?_)
  have key (h0 : y.1.1 0 = 1) (h1 : y.1.1 (Fin.last _) ≠ 1) : False := by
    have := (mem_vectorNbr.1 hyτ).index_eq (a := 0) (b := Fin.last _)
      (by rw [h0, v₁]; norm_num) (by rwa [show τ.1.1 (Fin.last _) = 1 by simp [τ, colWeight]])
    simp [Fin.ext_iff] at this
  rcases (mem_vectorNbr_colVertex hM).1 y.2 with e | (e | e) | e
  · exact (key (e ▸ v₀ (by omega)) (by rw [e]; simp [colWeight])).elim
  · exact absurd (Subtype.ext e) hy
  · exact (key (e ▸ v₂) (by rw [e]; simp [colWeight])).elim
  · rwa [show y = σ from Subtype.ext e]

omit [IsSemisimple C] in
/-- **The data of the row**, the Jucys–Murphy elements commuting with its idempotents: nothing comes
after its end or beside it. -/
theorem Tower.OnGraph.exists_row_typeD {x s : ℕ → weightsD (m + 3) M}
    (hx : ∀ j ≤ M, (x j).1 = rowWeight (m + 3) j) (ch : IsChain (vectorNbr _) x s M) (hM : 2 ≤ M)
    {c : T.OnGraph p γ (vectorNbr (weightsD (m + 3) M)) (fun x => L x) (x 0)}
    (hw : ∀ a : GraphPath (vectorNbr (weightsD (m + 3) M)) (x 0) 2 (x 2),
      (T.g 0 : End (lpow X 2)) * c.idem a = (-(P.q : ℂ)⁻¹) • c.idem a)
    (hs : ∀ a : GraphPath (vectorNbr (weightsD (m + 3) M)) (x 0) 2 (s 0),
      (T.g 0 : End (lpow X 2)) * c.idem a = (P.q : ℂ) • c.idem a)
    (hg : ∀ j hj, c.Good (ch.path j hj)) :
    ∃ R : Column P M, R.out M = 0 ∧ R.side M = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have g : P.IsTriple (N + 1) (c.weight (ch.path N (by omega)) (ch.next (by omega)))⁻¹
      (∑ z ∈ ∅, c.weight (ch.path (N + 1) le_rfl) z)
      (∑ z ∈ ∅, c.weight (ch.path (N + 1) le_rfl) z) 0 := by
    refine isTriple hw (ch.isStraight_path _ _) (ch.allGood_path hg _ _)
      (fun z hz => absurd hz (Finset.notMem_empty z)) (Finset.disjoint_empty_left _)
      (Finset.notMem_empty _) (fun z => Or.inl ?_) fun z hz => absurd hz (Finset.notMem_empty z)
    have hz := mem_vectorNbr.1 z.2
    rw [show (ch.next N.lt_succ_self : weightsD (m + 3) (N + 1)).1 = rowWeight (m + 3) (N + 1) from
      hx _ le_rfl] at hz
    refine Subtype.ext (Subtype.ext ?_)
    change z.1.1 = (x N).1
    rw [hx N (by omega)]
    have hz' := z.1.2
    rcases eq_of_step_rowWeight hz' hz with ⟨-, e⟩ | e | e
    · exact e
    · rw [e, rowWeight_mem_iff] at hz'
      omega
    · rw [e, rowWeight_add_mem_iff (by omega)] at hz'
      omega
  rw [Finset.sum_empty] at g
  obtain ⟨R, ho, hside, -⟩ := ch.exists_column hw hs (by omega) hg g fun h => absurd rfl h
  exact ⟨R, ho, hside⟩

end TubaWenzl
