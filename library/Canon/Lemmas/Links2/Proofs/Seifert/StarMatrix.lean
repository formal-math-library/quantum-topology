/-
The matrix of a star of chains is the linking matrix of a star-shaped plumbing graph.
-/
import Canon.ChernSimons.UnitaryPlumbing
import Canon.Lemmas.Aarhus.StarMatrix
import Canon.Lemmas.Checks.Plumbing.AttachedChain
import Canon.Published3.Plumbing.StarEulerNumber

/-!
# The star of chains as a plumbing graph

The proofs about surgery on a star of unknots use the matrix of a star of chains and the framing
that remains at its centre once the chains are split off. Here the matrix is shown to be the linking
matrix of the star-shaped plumbing graph of a Seifert fibred manifold, and the framing of the centre
is shown to be the Euler number of the plumbing. The first fact is about chains in which no tail has
numerator zero, as the plumbing graph asks for; the chain `0, 0` is not of that kind. The second one
holds for all chains.

## Main results

* `Published2.Links.Seifert.StarMatrix.starMatrix_eq`: the matrix is the linking matrix.
* `Published2.Links.Seifert.StarMatrix.starFraming_eq`: the framing is the Euler number.
-/

noncomputable section

namespace Published2.Links.Seifert.StarMatrix

open Matrix

/-- The determinant of the matrix of a chain is the numerator of the continued fraction. -/
theorem det_chain_eq : ∀ {n : ℕ} (a : Fin n → ℤ),
    (chain a).det = (Plumbing.chainPair (List.ofFn a)).1
  | 0, a => by simp [Plumbing.chainPair]
  | 1, a => by simp [Plumbing.chainPair, chain]
  | n + 2, a => by
    have hc : ((chain a).submatrix Fin.succ (Fin.succAbove 1)).det =
        (chain (Fin.tail (Fin.tail a))).det := by
      rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
      · have e : (chain a) (Fin.succ 0) 0 = 1 := by rw [chain_succ_zero]; simp
        simp only [Fin.val_zero, pow_zero, submatrix_apply, one_mul, add_zero]
        rw [show (Fin.succAbove (1 : Fin (n + 2)) 0) = 0 from rfl, e, one_mul]
        congr 1
        ext i j
        exact (chain_succ_succ a _ _).trans (chain_succ_succ _ _ _)
      · intro i _
        rw [submatrix_apply, show (Fin.succAbove (1 : Fin (n + 2)) 0) = 0 from rfl,
          chain_succ_zero]
        simp
    have h0 : (chain a).submatrix Fin.succ (Fin.succAbove 0) = chain (Fin.tail a) := by
      ext i j
      exact chain_succ_succ a _ _
    rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_eq_zero]
    · rw [h0, det_chain_eq (Fin.tail a), chain_zero_zero, chain_zero_succ,
        show Fin.succ (0 : Fin (n + 1)) = 1 from rfl, hc, det_chain_eq (Fin.tail (Fin.tail a))]
      simp [Plumbing.chainPair, List.ofFn_succ, Fin.tail_def, sub_eq_add_neg]
    · intro i _
      rw [chain_zero_succ]
      simp

/-- The corner of the inverse of a chain is the inverse of the continued fraction. -/
theorem chainInverse_eq (K : Type*) [Field K] [CharZero K] {n : ℕ} (a : Fin (n + 1) → ℤ) :
    ((chain a).map (Int.cast : ℤ → K))⁻¹ 0 0 =
      (((Plumbing.chainFraction (List.ofFn a))⁻¹ : ℚ) : K) := by
  have h0 : ((chain a).map (Int.cast : ℤ → K)).submatrix (Fin.succAbove 0) (Fin.succAbove 0) =
      (chain (Fin.tail a)).map (Int.cast : ℤ → K) := by
    ext i j
    exact congrArg Int.cast (chain_succ_succ a _ _)
  have hd : ∀ {m : ℕ} (b : Fin m → ℤ), ((chain b).map (Int.cast : ℤ → K)).det =
      (((Plumbing.chainPair (List.ofFn b)).1 : ℤ) : K) := fun b => by
    rw [← det_chain_eq, Int.cast_det]
  rw [inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, h0, hd, hd,
    Ring.inverse_eq_inv', Plumbing.chainFraction, List.ofFn_succ]
  simp [Plumbing.chainPair, div_eq_mul_inv, mul_comm, Fin.tail_def]

/-- The continued fraction changes its sign with the entries of the chain. -/
private theorem chainFraction_neg {n : ℕ} (a : Fin n → ℤ) :
    Plumbing.chainFraction (List.ofFn (-a)) = -Plumbing.chainFraction (List.ofFn a) := by
  have h : List.ofFn (-a) = (List.ofFn a).map fun x => -x := by simp [List.map_ofFn, funext_iff]
  rw [h, Plumbing.chainFraction, Checks.AttachedChain.chainPair_neg, Plumbing.chainFraction]
  push_cast
  rw [neg_mul, div_neg, mul_div_mul_left _ _ (by positivity)]

/-- The framing of the centre of a star of chains, once the chains are split off, is the Euler
number of the star-shaped plumbing with the same weights.  The official number takes the opposites
of the weights along the arms. -/
theorem starFraming_eq (K : Type*) [Field K] [CharZero K] {n : ℕ} {l : Fin n → ℕ} (b : ℤ)
    (a : (i : Fin n) → Fin (l i + 1) → ℤ) :
    starFraming K b a =
      (Published3.starEulerNumber b (List.ofFn fun i => List.ofFn (-a i)) : K) := by
  simp only [starFraming, chainInverse, chainInverse_eq, Published3.starEulerNumber,
    List.map_ofFn, List.sum_ofFn, Function.comp_def, chainFraction_neg]
  push_cast
  simp [sub_eq_add_neg, inv_neg]

variable {n : ℕ} {l : Fin n → ℕ}

/-- The vertices of a star of chains, counted from the centre and then along the chains. -/
def starEquiv (a : (i : Fin n) → Fin (l i + 1) → ℤ) :
    StarIndex l ≃ Fin (1 + ∑ i, (List.ofFn (a i)).length) :=
  (Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1))
    ((Equiv.sigmaCongrRight fun _ => finCongr List.length_ofFn.symm).trans finSigmaFinEquiv)).trans
    finSumFinEquiv

theorem starPosition_inl (a : (i : Fin n) → Fin (l i + 1) → ℤ) (u : Unit) :
    ChernSimons.starPosition (fun i => List.ofFn (a i)) (starEquiv a (.inl u)) = (0, 0) := by
  simp [ChernSimons.starPosition, starEquiv]

theorem starPosition_inr (a : (i : Fin n) → Fin (l i + 1) → ℤ) (x : (i : Fin n) × Fin (l i + 1)) :
    ChernSimons.starPosition (fun i => List.ofFn (a i)) (starEquiv a (.inr x)) =
      ((x.1 : ℕ) + 1, (x.2 : ℕ) + 1) := by
  simp only [ChernSimons.starPosition, starEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.sumCongr_apply, Sum.map_inr]
  rw [Equiv.symm_apply_apply]
  rfl

/-- The matrix of a star of chains is the linking matrix of the star-shaped plumbing graph of a
Seifert fibred manifold, whenever the chains expand the surgery coefficients `p i / q i`. -/
theorem starMatrix_eq (b : ℤ) (a : (i : Fin n) → Fin (l i + 1) → ℤ) {p q : Fin n → ℤ}
    (h : ∀ i, ChernSimons.IsSurgeryChain (p i) (q i) (List.ofFn (a i))) :
    starMatrix b a =
      (ChernSimons.seifertStar b h).linkingMatrix.submatrix (starEquiv a) (starEquiv a) := by
  have hw : ∀ x, (ChernSimons.seifertStar b h).weight (starEquiv a (.inr x)) = a x.1 x.2 := by
    intro x
    simp only [ChernSimons.seifertStar, starEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.sumCongr_apply, Sum.map_inr]
    rw [Equiv.symm_apply_apply]
    exact List.get_ofFn _ _
  have hadj : ∀ u v, (ChernSimons.seifertStar b h).graph.Adj (starEquiv a u) (starEquiv a v) ↔
      u ≠ v ∧ ((ChernSimons.starPosition _ (starEquiv a v)).2 =
          (ChernSimons.starPosition _ (starEquiv a u)).2 + 1 ∧
        ((ChernSimons.starPosition _ (starEquiv a u)).2 = 0 ∨
          (ChernSimons.starPosition _ (starEquiv a u)).1 =
            (ChernSimons.starPosition _ (starEquiv a v)).1) ∨
        (ChernSimons.starPosition _ (starEquiv a u)).2 =
          (ChernSimons.starPosition _ (starEquiv a v)).2 + 1 ∧
        ((ChernSimons.starPosition _ (starEquiv a v)).2 = 0 ∨
          (ChernSimons.starPosition _ (starEquiv a v)).1 =
            (ChernSimons.starPosition _ (starEquiv a u)).1)) := fun u v => by
    rw [ChernSimons.seifertStar, SimpleGraph.fromRel_adj, (starEquiv a).injective.ne_iff]
  ext u v
  simp only [submatrix_apply, Plumbing.Graph.linkingMatrix, of_apply, EmbeddingLike.apply_eq_iff_eq]
  rcases u with u | x <;> rcases v with v | y
  · simp [starMatrix, ChernSimons.seifertStar, starEquiv]
  · simp [starMatrix, starColumn, hadj, starPosition_inl, starPosition_inr]
  · simp [starMatrix, starColumn, hadj, starPosition_inl, starPosition_inr]
  · obtain ⟨i, x⟩ := x
    obtain ⟨j, y⟩ := y
    simp only [starMatrix, fromBlocks_apply₂₂, hadj, starPosition_inr, hw]
    rcases eq_or_ne i j with rfl | hij
    · rw [blockDiagonal'_apply_eq]
      by_cases hxy : x = y
      · simp [chain, hxy]
      · simp [chain, hxy, eq_comm]
    · rw [blockDiagonal'_apply_ne _ _ _ hij]
      simpa [hij, Fin.val_inj] using fun _ => hij.symm

/-- A chain no tail of which has numerator zero expands its own continued fraction, so the last
theorem holds for every star of such chains. -/
theorem isSurgeryChain_of_isChainRegular {m : ℕ} (a : Fin (m + 1) → ℤ) (h : IsChainRegular a) :
    ChernSimons.IsSurgeryChain (Plumbing.chainPair (List.ofFn a)).1
      (Plumbing.chainPair (List.ofFn a)).2 (List.ofFn a) := by
  have hs : ∀ {k : ℕ} (c : Fin k → ℤ),
      chainState c 0 0 = (Plumbing.chainPair (List.ofFn c)).1 ∧
        chainState c 1 0 = (Plumbing.chainPair (List.ofFn c)).2 := by
    intro k
    induction k with
    | zero => intro c; simp [chainState, Plumbing.chainPair]
    | succ k ih =>
      intro c
      rw [chainState_zero_apply, chainState_one_apply, (ih _).1, (ih _).2, List.ofFn_succ]
      exact ⟨rfl, rfl⟩
  have ht : ∀ {k : ℕ} (c : Fin k → ℤ), IsChainRegular c → ∀ t, t <:+ List.ofFn c → t ≠ [] →
      (Plumbing.chainPair t).1 ≠ 0 := by
    intro k
    induction k with
    | zero => intro c _ t h0 h1; simp_all
    | succ k ih =>
      intro c hc t h0 h1
      rw [List.ofFn_succ, List.suffix_cons_iff] at h0
      rcases h0 with rfl | h0
      · rw [← List.ofFn_succ, ← (hs c).1]
        exact hc.1
      · exact ih (Fin.tail c) hc.2 t h0 h1
  exact ⟨fun h0 => ht a h _ List.suffix_rfl (by simp) (congrArg Prod.fst h0),
    fun t h0 _ h1 => ht a h t h0 h1, mul_comm _ _⟩

end Published2.Links.Seifert.StarMatrix
