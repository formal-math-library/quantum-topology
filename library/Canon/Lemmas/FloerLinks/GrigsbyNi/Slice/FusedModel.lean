/-
Models of the pieces of the resolution of the fused grid.
-/
import Canon.Lemmas.Dowlin.DesignedVertex
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FamilyModels
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedBase

/-!
# Models of the pieces of the fused grid

Block by block the piece of the resolution of the fused grid at a state has a model: the designed
grid with the blocks smoothed against the orientation deleted, gathered like the fused grid and
with the variables cut, extended by the pairs of the deleted blocks
(`Grid.BraidGrid.nonempty_fusedModel`).  The blocks may be taken in any order.

## Main declarations

* `Grid.BraidGrid.cutPairs`, `Grid.BraidGrid.FusedModel`.
* `Grid.BraidGrid.nonempty_fusedModel`.
-/

open Finset Function MvPolynomial Dowlin

attribute [local instance] MvPolynomial.invertibleTwo

namespace Grid.BraidGrid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ}

section Gathered

variable {ts : List (Fin w.length)} {N q : ℕ}
  {W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ} {d : Fin N × Fin N → ℕ}
  {col row : Fin (size w) → Fin N}

/-- Where the lines of a block that is not deleted lie, the outer lines being the gathered ones. -/
theorem IsMergedVertex.block_bounds (h : IsMergedVertex w ts W d col row)
    (hnm : n ≤ m) (hcol : ∀ k : Fin m, (k : ℕ) < n → (col (colIdx w (.left k)) : ℕ) = k)
    (hrow : ∀ k : Fin m, (k : ℕ) < n → (row (rowIdx w (.top k)) : ℕ) + k + 1 = N)
    {t : Fin w.length} (ht : t ∉ ts) :
    n ≤ (col (colW w t) : ℕ) ∧ (col (colE w t) : ℕ) = col (colW w t) + 1 ∧
      (row (rowN w t) : ℕ) = row (rowS w t) + 1 ∧ (row (rowN w t) : ℕ) + n < N := by
  have hT := h.turn t ht
  have hcolW : n ≤ (col (colW w t) : ℕ) := by
    by_contra hlt
    have hk : (col (colW w t) : ℕ) < m := by omega
    have e := h.col_inj (colW w t) (colIdx w (.left ⟨_, hk⟩))
      (colIdx_exit_notMem_of_notMem ht false) (Fin.ext (hcol ⟨_, hk⟩ (by simp only; omega)))
    exact absurd ((colIdx w).injective e) (by simp)
  refine ⟨hcolW, hT.west.symm, hT.south.symm, ?_⟩
  by_contra hge
  have hN := (row (rowN w t)).isLt
  have hk : N - 1 - (row (rowN w t) : ℕ) < m := by omega
  have e := h.row_inj (rowN w t) (rowIdx w (.top ⟨_, hk⟩))
    (rowIdx_block_notMem_of_notMem ht true) (Fin.ext (by
      have := hrow ⟨_, hk⟩ (by simp only; omega)
      simp only at this
      omega))
  exact absurd ((rowIdx w).injective e) (by simp)

end Gathered

section Folds

variable {N q e : ℕ} (hq : 0 < q) {a b : Fin N} {a' b' : Fin q}

/-- A column beyond the gathered ones lies alone over its image. -/
theorem colFold_eq_iff (ha : (a' : ℕ) + e = a) (h1 : 1 ≤ (a' : ℕ)) (hN : q + e = N)
    (x : Fin N) : colFold hq e x = a' ↔ x = a := by
  have := x.isLt
  simp only [Fin.ext_iff, val_colFold]
  omega

/-- A row before the gathered ones lies alone over its image. -/
theorem rowFold_eq_iff (hb : (b' : ℕ) = b) (h1 : (b' : ℕ) + 1 < q) (x : Fin N) :
    rowFold hq x = b' ↔ x = b := by
  simp only [Fin.ext_iff, val_rowFold]
  omega

/-- Two merged columns beyond the gathered ones lie alone over their images. -/
theorem colFold_merged_iff (hq' : 0 < q + 1) (ha : (a' : ℕ) + e = a) (h1 : 1 ≤ (a' : ℕ))
    (hN : q + e = N) (x : Fin (N + 1)) :
    (colFold hq' e x = a'.castSucc ∨ colFold hq' e x = a'.succ) ↔
      (x = a.castSucc ∨ x = a.succ) := by
  have := x.isLt
  simp only [Fin.ext_iff, val_colFold, Fin.val_castSucc, Fin.val_succ]
  omega

/-- Two merged rows before the gathered ones lie alone over their images. -/
theorem rowFold_merged_iff (hq' : 0 < q + 1) (hb : (b' : ℕ) = b) (h1 : (b' : ℕ) + 1 < q)
    (x : Fin (N + 1)) :
    (rowFold hq' x = b'.castSucc ∨ rowFold hq' x = b'.succ) ↔
      (x = b.castSucc ∨ x = b.succ) := by
  simp only [Fin.ext_iff, val_rowFold, Fin.val_castSucc, Fin.val_succ]
  omega

/-- Merging commutes with gathering columns. -/
theorem predAbove_colFold (ha : (a' : ℕ) + e = a) (h1 : 1 ≤ (a' : ℕ)) (hN : q + e = N)
    (x : Fin (N + 1)) :
    a'.predAbove (colFold (Nat.succ_pos q) e x) = colFold hq e (a.predAbove x) := by
  have := x.isLt
  apply Fin.ext
  rw [val_predAbove, val_colFold, val_colFold, val_predAbove]
  by_cases h : (x : ℕ) ≤ a
  · rw [if_pos (by omega), if_pos h]
    omega
  · rw [if_neg (by omega), if_neg h]
    omega

/-- Merging commutes with gathering rows. -/
theorem predAbove_rowFold (hb : (b' : ℕ) = b) (h1 : (b' : ℕ) + 1 < q) (x : Fin (N + 1)) :
    b'.predAbove (rowFold (Nat.succ_pos q) x) = rowFold hq (b.predAbove x) := by
  apply Fin.ext
  rw [val_predAbove, val_rowFold, val_rowFold, val_predAbove]
  by_cases h : (x : ℕ) ≤ b
  · rw [if_pos (by omega), if_pos h]
    omega
  · rw [if_neg (by omega), if_neg h]
    omega

end Folds

variable (w n)

/-- The pairs of the blocks of a list in the cut variables. -/
noncomputable def cutPairs (ts : List (Fin w.length)) :
    List (MvPolynomial (CutVar w n) ℚ × MvPolynomial (CutVar w n) ℚ) :=
  ts.map fun t => (cutHom w n (defectForm w t), cutHom w n (totalForm w t))

variable {n} (hn : 0 < n) (hnm : n ≤ m) (o : Equiv.Perm (Fin w.length))
  (S : SignAssignment (size w - n + 1))

/-- A model of the piece of the resolution of the fused family at the first `k` bits `v`: a grid
with the other blocks that gathers the designed grid with the deleted blocks removed, extended by
the pairs of the deleted blocks. -/
structure FusedModel (k r : ℕ) (hr : k + r = w.length) (v : Fin k → Bool) where
  /-- The size of the grid before gathering. -/
  N : ℕ
  /-- The size of the grid. -/
  q : ℕ
  /-- The grid is not empty. -/
  q_pos : 0 < q
  /-- Gathering takes away `n - 1` lines. -/
  size_eq : q + (n - 1) = N
  /-- The grid. -/
  G : BlockGrid (MvPolynomial (CutVar w n) ℚ) q r
  /-- Its sign assignment. -/
  sign : SignAssignment q
  /-- The weights before gathering. -/
  W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ
  /-- The degrees before gathering. -/
  d : Fin N × Fin N → ℕ
  /-- The deleted blocks. -/
  ts : List (Fin w.length)
  /-- The merged columns. -/
  col : Fin (size w) → Fin N
  /-- The merged rows. -/
  row : Fin (size w) → Fin N
  /-- Before gathering it is a merged grid. -/
  merged : IsMergedVertex w ts W d col row
  /-- The left ends below `n` are the first columns. -/
  left_val : ∀ i : Fin m, (i : ℕ) < n → (col (colIdx w (.left i)) : ℕ) = i
  /-- The top rows below `n` are the last rows. -/
  top_val : ∀ i : Fin m, (i : ℕ) < n → (row (rowIdx w (.top i)) : ℕ) + i + 1 = N
  /-- With the other blocks oriented the grid gathers the merged one. -/
  weight : G.halfWeight (orientedChoice w ∘ o ∘ restBlock w hr) =
    foldWeight (colFold q_pos (n - 1)) (rowFold q_pos) (cutHom w n ∘ W)
  /-- The points of the other blocks. -/
  point : ∀ i, G.point i = (colFold q_pos (n - 1) (col (colE w (o (restBlock w hr i)))),
    rowFold q_pos (row (rowN w (o (restBlock w hr i)))))
  /-- The pairs of the other blocks. -/
  pair_eq : ∀ i, G.blockDefect i = cutHom w n (defectForm w (o (restBlock w hr i))) ∧
    G.blockTotal i = cutHom w n (totalForm w (o (restBlock w hr i)))
  /-- The deleted blocks are those of the first `k` whose bit is not that of the crossing. -/
  mem_ts : ∀ t, t ∈ ts ↔ ∃ h : (o.symm t : ℕ) < k, v ⟨o.symm t, h⟩ = !sgn w t
  /-- The model maps into the piece. -/
  into : Family.MapsInto
    (((fusedGrid w hn hnm o).family S).pieceFamily ⅟2 (sgn w ∘ o) k (by omega) v)
    (cutPairs w n ts) ((G.family sign).push (restBlock w hr) (restBlock_injective w hr))

/-- **Before any block the fused grid is the model.** -/
theorem nonempty_fusedModel_zero {r : ℕ} (hr : 0 + r = w.length) (v : Fin 0 → Bool) :
    Nonempty (FusedModel w hn hnm o S 0 r hr v) := by
  obtain rfl : r = w.length := by omega
  have he : restBlock w hr = id := funext fun i => Fin.ext (Nat.zero_add _)
  have hm : m ≤ size w := le_size w
  have hpush : ((fusedGrid w hn hnm o).family S).push (restBlock w hr)
      (restBlock_injective w hr) = (fusedGrid w hn hnm o).family S := by
    refine Family.eq_of_data (fun c x y => ?_) rfl ?_ fun i x => ?_
    · simp [Family.push, he]
    · funext i b
      simp only [Family.push, he]
      exact congrFun (injective_id.extend_apply _ _ i) b
    · simp only [Family.push, he]
      exact congrFun (injective_id.extend_apply _ _ i) x
  refine ⟨⟨size w, size w - n + 1, Nat.succ_pos _, by omega, fusedGrid w hn hnm o, S,
    (diagram w (oriented w)).markWeight ℚ, (diagram w (oriented w)).markDegree, [], id, id,
    isMergedVertex_nil w, fun i _ => colIdx_left_val w i, fun i _ => ?_, ?_, fun i => ?_,
    fun i => ?_, fun t => by simp, ?_⟩⟩
  · have := i.isLt
    rw [id, rowIdx_top_val]
    omega
  · rw [he, comp_id]
    exact halfWeight_fusedGrid w hn hnm o
  · rw [he]
    exact point_fusedGrid w hn hnm o i
  · rw [he]
    exact blockDefect_fusedGrid w hn hnm o i
  · show Nonempty _
    rw [hpush]
    exact ⟨Family.equivalenceReindex _ ((Equiv.uniqueProd _ (Fin 0 → Fin 3)).symm.trans
      (Equiv.subtypeUnivEquiv fun _ => funext fun j => j.elim0).symm)⟩

variable {w hn hnm o S}

/-- **One more block.** -/
theorem FusedModel.nonempty_succ {k r : ℕ} {hr : k + (r + 1) = w.length}
    {v : Fin (k + 1) → Bool}
    (M : FusedModel w hn hnm o S k (r + 1) hr (v ∘ Fin.castSucc)) :
    Nonempty (FusedModel w hn hnm o S (k + 1) r (by omega) v) := by
  obtain ⟨N, q, hq, hsize, G, sign, W, d, ts, col, row, hM, hleft, htop, hwt, hpt, hpair, hts,
    hinto⟩ := M
  have hk : k + 1 ≤ w.length := by omega
  have he := restBlock_injective w hr
  have he' := restBlock_comp_succAbove w hr
  have h0 : restBlock w hr 0 = ⟨k, hk⟩ := Fin.ext (by simp [restBlock])
  set t₀ := o ⟨k, hk⟩ with ht₀
  have ho : (orientedChoice w ∘ o ∘ restBlock w hr) 0 = !(sgn w ∘ o) ⟨k, hk⟩ := by
    rw [comp_apply, comp_apply, h0]
    rfl
  have hcomp : (orientedChoice w ∘ o ∘ restBlock w hr) ∘ (0 : Fin (r + 1)).succAbove =
      orientedChoice w ∘ o ∘ restBlock w (show (k + 1) + r = w.length by omega) := by
    rw [comp_assoc, comp_assoc, he']
  have hnot : t₀ ∉ ts := fun h => by
    obtain ⟨h', -⟩ := (hts _).1 h
    simp [t₀] at h'
  have hmem : ∀ b, v (Fin.last k) = b → ∀ t : Fin w.length,
      (∃ h : (o.symm t : ℕ) < k + 1, v ⟨o.symm t, h⟩ = !sgn w t) ↔
        (t ∈ ts ∨ t = t₀ ∧ b = !sgn w t₀) := by
    intro b hb t
    rw [hts]
    constructor
    · rintro ⟨h, hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inl ⟨h', hv⟩
      · have e : o.symm t = ⟨k, hk⟩ := Fin.ext h'
        obtain rfl : t = t₀ := by rw [ht₀, ← e, Equiv.apply_symm_apply]
        refine Or.inr ⟨rfl, ?_⟩
        rw [← hb, ← hv]
        exact congrArg v (Fin.ext (by simp [h']))
    · rintro (⟨h, hv⟩ | ⟨rfl, hv⟩)
      · exact ⟨by omega, hv⟩
      · refine ⟨by simp [t₀], ?_⟩
        rw [← hv, ← hb]
        exact congrArg v (Fin.ext (by simp [t₀]))
  by_cases hv : v (Fin.last k) = (sgn w ∘ o) ⟨k, hk⟩
  · -- the oriented smoothing: absorb the block
    refine ⟨⟨N, q, hq, hsize, G.absorb 0 ((orientedChoice w ∘ o ∘ restBlock w hr) 0), sign, W, d,
      ts, col, row, hM, hleft, htop, ?_, fun i => ?_, fun i => ?_, fun t => ?_, ?_⟩⟩
    · rw [← hcomp, G.halfWeight_absorb 0]
      exact hwt
    · rw [← he']
      exact hpt _
    · rw [← he']
      obtain ⟨h1, h2, h3, h4⟩ :=
        G.lines_absorb 0 ((orientedChoice w ∘ o ∘ restBlock w hr) 0) i
      have h := hpair ((0 : Fin (r + 1)).succAbove i)
      simp only [BlockGrid.blockDefect, BlockGrid.blockTotal, h1, h2, h3, h4] at h ⊢
      exact h
    · rw [hmem _ hv t]
      simp [t₀]
    · have h := hinto.succ_evalAt hk (v := v) hv
      rw [← ho, ← h0] at h
      rw [G.evalAt_push_family (e := restBlock w hr) (he := he)] at h
      convert h using 2
      exact he'.symm
  · -- the other smoothing: delete the block
    have hv' : v (Fin.last k) = !(sgn w ∘ o) ⟨k, hk⟩ := by
      revert hv
      cases v (Fin.last k) <;> cases (sgn w ∘ o) ⟨k, hk⟩ <;> simp
    obtain ⟨hW2, hEW, hNS, hNn⟩ := hM.block_bounds hnm hleft htop hnot
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hint : G.IsInterior := fun i => by
      have hi : o (restBlock w hr i) ∉ ts := fun h => by
        obtain ⟨h', -⟩ := (hts _).1 h
        simp [restBlock] at h'
      obtain ⟨h1, h2, h3, h4⟩ := hM.block_bounds hnm hleft htop hi
      rw [hpt, val_colFold, val_rowFold]
      omega
    have hcE := (col (colE w t₀)).isLt
    have hq' : 2 ≤ q := by omega
    let a : Fin N := ⟨col (colW w t₀), by omega⟩
    let b : Fin N := ⟨row (rowS w t₀), by omega⟩
    let a' : Fin q := ⟨(col (colW w t₀) : ℕ) - (n - 1), by omega⟩
    let b' : Fin q := ⟨row (rowS w t₀), by omega⟩
    have hca : col (colE w t₀) = a.succ := Fin.ext (by simp [a, hEW])
    have hrb : row (rowN w t₀) = b.succ := Fin.ext (by simp [b, hNS])
    have hj : G.point 0 = (a'.succ, b'.succ) := by
      rw [hpt, h0]
      refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;>
        simp only [val_colFold, val_rowFold, Fin.val_succ, a', b', ← ht₀] <;> omega
    have hq0 : 0 < q := by omega
    obtain ⟨T, ⟨E'⟩⟩ := BlockGrid.exists_equivalence_cone hj hint hq' sign he
    have hfold : update (mergeWeight a' b' (foldWeight (colFold hq (n - 1)) (rowFold hq)
        (cutHom w n ∘ W))) (a', b') (-2) = foldWeight (colFold hq0 (n - 1)) (rowFold hq0)
          (cutHom w n ∘ update (mergeWeight a b W) (a, b) (-2)) := by
      rw [foldWeight_mergeWeight (f' := colFold hq0 (n - 1)) (g' := rowFold hq0) (a := a) (b := b),
        ← foldWeight_update (a := a) (b := b), comp_update, map_neg, map_ofNat]
      · congr 2
        funext p
        simp only [mergeWeight, comp_apply, map_prod, offBlock, apply_ite (cutHom w n), map_one]
      all_goals intro x
      · exact colFold_eq_iff hq0 (a := a) (a' := a') (by simp only [a, a']; omega)
          (by simp only [a']; omega) (by omega) x
      · exact rowFold_eq_iff hq0 (b := b) (b' := b') rfl (by simp only [b']; omega) x
      · exact colFold_merged_iff hq (a := a) (a' := a') (by simp only [a, a']; omega)
          (by simp only [a']; omega) (by omega) x
      · exact rowFold_merged_iff hq (b := b) (b' := b') rfl (by simp only [b']; omega) x
      · exact predAbove_colFold hq0 (a := a) (a' := a') (by simp only [a, a']; omega)
          (by simp only [a']; omega) (by omega) x
      · exact predAbove_rowFold hq0 (b := b) (b' := b') rfl (by simp only [b']; omega) x
    obtain ⟨hdef, htot⟩ := hpair 0
    rw [h0, ← ht₀] at hdef htot
    refine ⟨⟨N, q, hq0, by omega, G.delete hj hint hq', T, update (mergeWeight a b W) (a, b) (-2),
      mergeDegree a b d, t₀ :: ts, a.predAbove ∘ col, b.predAbove ∘ row,
      hM.delete hnot hca hrb, fun i hi => ?_, fun i hi => ?_, ?_, fun i => ?_, fun i => ?_,
      fun t => ?_, ?_⟩⟩
    · rw [comp_apply, val_predAbove, hleft i hi, if_pos (by simp only [a]; omega)]
    · rw [comp_apply, val_predAbove, if_neg (by have := htop i hi; simp only [b]; omega)]
      have := htop i hi
      omega
    · rw [← hcomp]
      show (G.delete hj hint hq').weightAt _ _ _ _ = _
      have h := BlockGrid.weightAt_delete_halfSlope hj hint hq'
        (orientedChoice w ∘ o ∘ restBlock w hr)
      rw [← hfold, ← hwt]
      exact h
    · rw [← he']
      show mergePoint a' b' (G.point _) = _
      rw [hpt]
      exact Prod.ext (predAbove_colFold hq0 (a := a) (a' := a') (by simp only [a, a']; omega)
          (by simp only [a']; omega) (by omega) _)
        (predAbove_rowFold hq0 (b := b) (b' := b') rfl (by simp only [b']; omega) _)
    · rw [← he']
      obtain ⟨l1, l2, l3, l4⟩ := BlockGrid.lines_delete hj hint hq' i
      have h := hpair ((0 : Fin (r + 1)).succAbove i)
      simp only [BlockGrid.blockDefect, BlockGrid.blockTotal, l1, l2, l3, l4] at h ⊢
      exact h
    · rw [hmem _ hv' t, List.mem_cons]
      simp only [comp_apply, ← ht₀, and_true]
      tauto
    · show Family.MapsInto _ ((_, _) :: cutPairs w n ts) _
      revert E'
      rw [hdef, htot, h0]
      intro E'
      cases hs : (sgn w ∘ o) ⟨k, hk⟩
      · -- a positive crossing: the negative of the cone
        rw [hs] at hv'
        have h := hinto.succ_negFamily_cone hk (v := v) hs hv'
        let u : Equiv.Perm (Fin q) → MvPolynomial (CutVar w n) ℚ :=
          fun x => ((Equiv.Perm.sign x : ℤ) : MvPolynomial (CutVar w n) ℚ)
        have hu : ∀ x, u x * u x = 1 := fun x => by
          simp [u, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        have E'' := (E'.twist _ (Family.sumSign_mul_self hu) _ Family.halfSign_mul_self).negFamily
        rw [Family.negFamily_twist_pair _ _ _ hu, BlockGrid.negFamily_twist_sign_push] at E''
        have hc := Family.MapsInto.comp E'' h
        simp only [he'] at hc
        exact hc
      · rw [hs] at hv'
        have hc := Family.MapsInto.comp E' (hinto.succ_cone hk (v := v) hs hv')
        simp only [he'] at hc
        exact hc

variable (w hn hnm o S)

/-- **Every piece has a model.** -/
theorem nonempty_fusedModel : ∀ (k r : ℕ) (hr : k + r = w.length) (v : Fin k → Bool),
    Nonempty (FusedModel w hn hnm o S k r hr v)
  | 0, _, hr, v => nonempty_fusedModel_zero w hn hnm o S hr v
  | k + 1, r, _, v =>
    let ⟨M⟩ := nonempty_fusedModel k (r + 1) (by omega) (v ∘ Fin.castSucc)
    M.nonempty_succ

end Grid.BraidGrid
