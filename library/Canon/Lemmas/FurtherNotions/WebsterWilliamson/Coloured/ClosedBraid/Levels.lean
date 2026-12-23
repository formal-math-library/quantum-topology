import Canon.Lemmas.FurtherNotions.WebsterWilliamson.ClosedBraid
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.ClosedBraid.Strands
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Slots

/-!
# The levels of the diagram of a closed braid

The diagram of a closed braid has a vertex for every letter, and marked points on the other strands
beside it. So the matrices of the vertices and of the edges of one level are the blocks of one block
diagonal matrix.

## Main definitions

* `WebsterWilliamson.levelLabels i t`: the labels of the strands at a level.
* `WebsterWilliamson.edgeMatrix i t` and `WebsterWilliamson.vertexMatrix i t`: the block diagonal
  matrices of a level.

## Main results

* `WebsterWilliamson.vertexMatrix_inward` and `WebsterWilliamson.vertexMatrix_outward`: the edges
  that end or start at the vertices of a level.
-/

open Matrix Soergel Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  (i : Quotient (Equiv.Perm.SameCycle.setoid (nextEdge w)) → ℕ)

/-- The labels of the strands at a level of a closed braid. -/
def levelLabels (t : Fin (w.length + 1)) (q : Fin n) : ℕ := i (Quotient.mk _ (t, q))

theorem label_nextEdge (e : Fin (w.length + 1) × Fin n) :
    levelLabels i (nextEdge w e).1 (nextEdge w e).2 = levelLabels i e.1 e.2 :=
  congrArg i (Quotient.sound (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)))

theorem levelLabels_succ (c : Fin w.length) :
    levelLabels i c.succ = levelLabels i c.castSucc ∘ adjSwap n w[c].1 := by
  funext q
  have h := label_nextEdge i (c.castSucc, adjSwap n w[c].1 q)
  have h' : adjSwap n (w.get c).1 (adjSwap n w[c].1 q) = q := Equiv.swap_apply_self _ _ _
  rw [nextEdge_castSucc, Fin.coeSucc_eq_succ, h'] at h
  exact h

theorem levelLabels_last : levelLabels i (Fin.last _) = levelLabels i 0 := by
  funext q
  have h := label_nextEdge i (Fin.last _, q)
  rw [show nextEdge w (Fin.last _, q) = (0, q) by simp [nextEdge]] at h
  exact h.symm

theorem endColours_take (t : Fin (w.length + 1)) :
    Singular.endColours (w.take t) (levelLabels i 0) = levelLabels i t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ c h =>
    rw [levelLabels_succ, ← h]
    exact endColours_take_succ _ c

theorem sum_levelLabels (t : Fin (w.length + 1)) :
    ∑ q, levelLabels i t q = ∑ q, levelLabels i 0 q := by
  rw [← endColours_take]
  exact Singular.sum_endColours _ rfl _

variable (w) in
/-- The vertex of the web of a closed braid at a level of the diagram. -/
def levelVertex : Fin (w.length + 1) → Fin (2 * w.length + 1) :=
  Fin.lastCases (letterStart w (Fin.last _)) (letterMiddle w)

@[simp]
theorem levelVertex_last : levelVertex w (Fin.last _) = letterStart w (Fin.last _) :=
  Fin.lastCases_last

@[simp]
theorem levelVertex_castSucc (c : Fin w.length) : levelVertex w c.castSucc = letterMiddle w c :=
  Fin.lastCases_castSucc _

variable (w) in
/-- The sizes of the blocks of a level of the diagram. The strands of a letter have one block, which
counts for the second strand. -/
def levelBlockSizes (t : Fin (w.length + 1)) : Fin n → ℕ :=
  wordColours (levelLabels i 0) w 0 (levelVertex w t)

theorem levelBlockSizes_last : levelBlockSizes w i (Fin.last _) = levelLabels i (Fin.last _) := by
  rw [levelBlockSizes, levelVertex_last, wordColours_letterStart, endColours_take]

theorem levelBlockSizes_castSucc (c : Fin w.length) : levelBlockSizes w i c.castSucc =
    levelColours (levelLabels i c.castSucc) w[c].1 0 := by
  rw [levelBlockSizes, levelVertex_castSucc, wordColours_letterMiddle]
  exact congrArg (levelColours · _ _) (endColours_take i c.castSucc)

theorem sum_levelBlockSizes (t : Fin (w.length + 1)) :
    ∑ q, levelBlockSizes w i t q = ∑ q, levelLabels i 0 q := by
  induction t using Fin.lastCases with
  | last => rw [levelBlockSizes_last, sum_levelLabels]
  | cast c =>
    rw [levelBlockSizes_castSucc]
    exact sum_univ_levelColours (sum_levelLabels i c.castSucc) (Nat.zero_le _)

/-- The level of a vertex of the diagram of a closed braid. -/
def vertexLevel : (closedBraid w i).Mark ⊕ (closedBraid w i).Crossing → Fin (w.length + 1) :=
  Sum.elim (fun e ↦ e.1.1) Fin.castSucc

/-- The place of a vertex of the diagram of a closed braid on its level. -/
def vertexPlace : (closedBraid w i).Mark ⊕ (closedBraid w i).Crossing → Fin n :=
  Sum.elim (fun e ↦ e.1.2) fun c ↦ hi n (w.get c).1

theorem levelBlockSizes_vertexPlace (v) :
    levelBlockSizes w i (vertexLevel i v) (vertexPlace i v) = (closedBraid w i).rank v := by
  obtain ⟨⟨t, q⟩, he⟩ | (c : Fin w.length) := v
  · change levelBlockSizes w i t q = levelLabels i t q
    induction t using Fin.lastCases with
    | last => rw [levelBlockSizes_last]
    | cast c =>
      rw [levelBlockSizes_castSucc]
      refine levelColours_of_ne _ _ _ ?_ ?_
      · rintro rfl
        exact he ⟨(c, 0), rfl⟩
      · rintro rfl
        exact he ⟨(c, 1), rfl⟩
  · change levelBlockSizes w i c.castSucc (hi n w[c].1) = _
    rw [levelBlockSizes_castSucc, levelColours_hi]
    rfl

theorem injective_vertexPlace (t : Fin (w.length + 1)) :
    Function.Injective fun v : {v // vertexLevel i v = t} ↦ vertexPlace i v.1 := by
  rintro ⟨⟨⟨t', q⟩, he⟩ | (c : Fin w.length), hv⟩ ⟨⟨⟨t'', q'⟩, he'⟩ | (c' : Fin w.length), hv'⟩ h
  · obtain rfl : t' = t := hv
    obtain rfl : t'' = t' := hv'
    obtain rfl : q = q' := h
    rfl
  · obtain rfl : t' = t := hv
    obtain rfl : c'.castSucc = t' := hv'
    exact (he ⟨(c', 1), Prod.ext rfl h.symm⟩).elim
  · obtain rfl : c.castSucc = t := hv
    obtain rfl : t'' = c.castSucc := hv'
    exact (he' ⟨(c, 1), Prod.ext rfl h⟩).elim
  · obtain rfl : c = c' := Fin.castSucc_injective _ (hv.trans hv'.symm)
    rfl

theorem levelBlockSizes_eq_zero (t : Fin (w.length + 1)) (q : Fin n)
    (h : q ∉ Set.range fun v : {v // vertexLevel i v = t} ↦ vertexPlace i v.1) :
    levelBlockSizes w i t q = 0 := by
  by_cases he : (t, q) ∈ Set.range (letterEdge w)
  · obtain ⟨⟨c, s⟩, hs⟩ := he
    obtain rfl : c.castSucc = t := congr(($hs).1)
    rw [levelBlockSizes_castSucc]
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · obtain rfl : lo n w[c].1 = q := congr(($hs).2)
      exact levelColours_lo _ _ _
    · obtain rfl : hi n w[c].1 = q := congr(($hs).2)
      exact (h ⟨⟨.inr c, rfl⟩, rfl⟩).elim
  · exact (h ⟨⟨.inl ⟨(t, q), he⟩, rfl⟩, rfl⟩).elim

section Matrices

variable {A : Type} [CommRing A]

variable {i} in
theorem levelLabels_eq {t : Fin (w.length + 1)} {q : Fin n} {e : (closedBraid w i).Edge}
    (h : e.1 = t) (h' : e.2 = q) : levelLabels i t q = (closedBraid w i).label e := by
  subst h h'
  rfl

variable {i} in
theorem levelBlockSizes_eq {t : Fin (w.length + 1)}
    {v : (closedBraid w i).Mark ⊕ (closedBraid w i).Crossing} (h : vertexLevel i v = t) :
    levelBlockSizes w i t (vertexPlace i v) = (closedBraid w i).rank v := by
  subst h
  exact levelBlockSizes_vertexPlace i v

/-- The edges at a level of a closed braid are the blocks of a partition. -/
theorem isBlocks_edge (t : Fin (w.length + 1)) :
    blockSubgroup.IsBlocks (m := fun e : {e : (closedBraid w i).Edge // e.1 = t} ↦
      (closedBraid w i).label e.1) (intervals (colourStarts (levelLabels i t))) fun e ↦
        strand (levelLabels i t) e.1.2 (levelLabels_eq e.2 rfl) (sum_levelLabels i t) := by
  have := (closedBraid w i).finite
  refine isBlocks_strand (f := fun e : {e : (closedBraid w i).Edge // e.1 = t} ↦ e.1.2)
    (fun e e' h ↦ Subtype.ext (Prod.ext (e.2.trans e'.2.symm) h)) _ (fun q hq ↦ ?_) _
  exact (hq ⟨⟨(t, q), rfl⟩, rfl⟩).elim

instance : Finite ((closedBraid w i).Mark ⊕ (closedBraid w i).Crossing) :=
  inferInstanceAs (Finite ({e // e ∉ Set.range (letterEdge w)} ⊕ Fin w.length))

/-- The vertices at a level of a closed braid are the blocks of a partition. -/
theorem isBlocks_vertex (t : Fin (w.length + 1)) :
    blockSubgroup.IsBlocks (m := fun v : {v // vertexLevel i v = t} ↦ (closedBraid w i).rank v.1)
      (intervals (colourStarts (levelBlockSizes w i t))) fun v ↦
        strand (levelBlockSizes w i t) (vertexPlace i v.1) (levelBlockSizes_eq v.2)
          (sum_levelBlockSizes i t) :=
  isBlocks_strand (injective_vertexPlace i t) _ (levelBlockSizes_eq_zero i t) _

/-- The block diagonal matrix of the edges at a level. -/
def edgeMatrix (t : Fin (w.length + 1)) : (closedBraid w i).EdgeGroup A →*
    blockSubgroup (intervals (N := ∑ q, levelLabels i 0 q) (colourStarts (levelLabels i t))) A :=
  have := (closedBraid w i).finite
  (isBlocks_edge i t).equiv.symm.toMonoidHom.comp (MonoidHom.pi fun e ↦ Pi.evalMonoidHom _ e.1)

/-- The block diagonal matrix of the vertices at a level. -/
def vertexMatrix (t : Fin (w.length + 1)) : (closedBraid w i).VertexSpace A →*
    blockSubgroup (intervals (N := ∑ q, levelLabels i 0 q)
      (colourStarts (levelBlockSizes w i t))) A :=
  (isBlocks_vertex i t).equiv.symm.toMonoidHom.comp (MonoidHom.pi fun v ↦ Pi.evalMonoidHom _ v.1)

theorem submatrix_edgeMatrix {t : Fin (w.length + 1)} (g : (closedBraid w i).EdgeGroup A)
    {e : (closedBraid w i).Edge} (he : e.1 = t) {q : Fin n} (hq : e.2 = q) :
    (edgeMatrix i t g).1.1.submatrix
      (strand (levelLabels i t) q (levelLabels_eq he hq) (sum_levelLabels i t))
        (strand (levelLabels i t) q (levelLabels_eq he hq) (sum_levelLabels i t)) = (g e).1 := by
  subst hq
  have := (closedBraid w i).finite
  exact ext fun r r' ↦ (isBlocks_edge i t).equiv_symm_apply (fun e ↦ g e.1) ⟨e, he⟩ r r'

theorem vertexMatrix_eq {t : Fin (w.length + 1)} (x : (closedBraid w i).VertexSpace A)
    (M : blockSubgroup (intervals (N := ∑ q, levelLabels i 0 q)
      (colourStarts (levelBlockSizes w i t))) A)
    (h : ∀ v (hv : vertexLevel i v = t), M.1.1.submatrix
      (strand (levelBlockSizes w i t) (vertexPlace i v) (levelBlockSizes_eq hv)
        (sum_levelBlockSizes i t)) (strand (levelBlockSizes w i t) (vertexPlace i v)
          (levelBlockSizes_eq hv) (sum_levelBlockSizes i t)) = (x v).1) :
    vertexMatrix i t x = M := by
  refine (isBlocks_vertex i t).equiv.symm_apply_eq.2 (funext fun v ↦ Units.ext ?_)
  exact (h v.1 v.2).symm

open LabelledDiagram

/-- The matrices of the edges that end at the vertices of a level. -/
theorem vertexMatrix_inward (t : Fin (w.length + 1)) (g : (closedBraid w i).EdgeGroup A) :
    (vertexMatrix i t fun v ↦ inward v g).1 = (edgeMatrix i t g).1 := by
  induction t using Fin.lastCases with
  | last =>
    have h := levelBlockSizes_last (w := w) i
    refine congrArg Subtype.val (vertexMatrix_eq i _
      ⟨_, blockSubgroup_intervals_le (congrArg colourStarts h).subset (edgeMatrix i _ g).2⟩ ?_)
    rintro (⟨⟨t, q⟩, he⟩ | (c : Fin w.length)) hv
    · obtain rfl : t = Fin.last _ := hv
      have h₁ (hm) := strand_congr h (q := q) hm rfl (sum_levelBlockSizes i _)
        (sum_levelLabels i _) ▸ submatrix_edgeMatrix i g (e := (Fin.last _, q)) rfl rfl
      exact h₁ _
    · exact ((Fin.castSucc_lt_last c).ne hv).elim
  | cast c =>
    have h := levelBlockSizes_castSucc i c
    refine congrArg Subtype.val (vertexMatrix_eq i _
      ⟨_, blockSubgroup_intervals_le (colourStarts_subset h) (edgeMatrix i _ g).2⟩ ?_)
    rintro (⟨⟨t, q⟩, he⟩ | (c' : Fin w.length)) hv
    · obtain rfl : t = c.castSucc := hv
      have hq : q ≠ hi n w[c].1 := by
        rintro rfl
        exact he ⟨(c, 1), rfl⟩
      have h₁ (hm) := strand_eq_of_ne (sum_levelLabels i _) (sum_levelBlockSizes i _) h hq hm rfl ▸
        submatrix_edgeMatrix i g (e := (c.castSucc, q)) rfl rfl
      exact h₁ _
    · obtain rfl : c' = c := Fin.castSucc_injective _ hv
      have h₀ := submatrix_edgeMatrix i g (e := letterEdge w (c', 0)) rfl rfl
      have h₁ := submatrix_edgeMatrix i g (e := letterEdge w (c', 1)) rfl rfl
      have h₂ (hm) := submatrix_strand_hi _ (sum_levelBlockSizes i _) h _ rfl rfl rfl hm
        (G := (g (letterEdge w (c', 0)), g (letterEdge w (c', 1)))) h₀ h₁
      exact h₂ _

theorem submatrix_reindex {N m m' : ℕ} (M : Matrix (Fin N) (Fin N) A) (h : m' = m)
    {r : Fin m ↪ Fin N} {r' : Fin m' ↪ Fin N} (hr : ∀ x, (r (finCongr h x) : ℕ) = r' x)
    {G : GL (Fin m') A} (hG : M.submatrix r' r' = G.1) :
    M.submatrix r r = (Units.map (reindexRingEquiv A (finCongr h)).toMonoidHom G).1 := by
  subst h
  obtain rfl : r = r' := Function.Embedding.ext fun x ↦ Fin.ext (hr x)
  exact hG

/-- The matrices of the edges that start at the vertices of a level. -/
theorem vertexMatrix_outward (t : Fin (w.length + 1)) (g : (closedBraid w i).EdgeGroup A) :
    (vertexMatrix i t fun v ↦ outward v g).1 = (edgeMatrix i (t + 1) g).1 := by
  induction t using Fin.lastCases with
  | last =>
    have h : levelBlockSizes w i (Fin.last _) = levelLabels i (Fin.last _ + 1) := by
      rw [levelBlockSizes_last, levelLabels_last, Fin.last_add_one]
    refine congrArg Subtype.val (vertexMatrix_eq i _
      ⟨_, blockSubgroup_intervals_le (congrArg colourStarts h).subset (edgeMatrix i _ g).2⟩ ?_)
    rintro (⟨⟨t, q⟩, he⟩ | (c : Fin w.length)) hv
    · obtain rfl : t = Fin.last _ := hv
      have he' := nextEdge_of_notMem he
      refine submatrix_reindex _ ((closedBraid w i).label_starting (.inl ⟨_, he⟩)) (fun x ↦ ?_)
        (submatrix_edgeMatrix i g congr(($he').1) congr(($he').2))
      exact congrArg (fun κ ↦ ∑ r ∈ Finset.Iio q, κ r + x.1) h
    · exact ((Fin.castSucc_lt_last c).ne hv).elim
  | cast c =>
    have h : levelBlockSizes w i c.castSucc =
        levelColours (levelLabels i (c.castSucc + 1)) w[c].1 0 := by
      rw [levelBlockSizes_castSucc, Fin.coeSucc_eq_succ, levelLabels_succ, levelColours_adjSwap]
    refine congrArg Subtype.val (vertexMatrix_eq i _
      ⟨_, blockSubgroup_intervals_le (colourStarts_subset h) (edgeMatrix i _ g).2⟩ ?_)
    rintro (⟨⟨t, q⟩, he⟩ | (c' : Fin w.length)) hv
    · obtain rfl : t = c.castSucc := hv
      have he' := nextEdge_of_notMem he
      have hS : ∑ r ∈ Finset.Iio q, levelBlockSizes w i c.castSucc r =
          ∑ r ∈ Finset.Iio q, levelLabels i (c.castSucc + 1) r := by
        rw [h]
        refine sum_levelColours (Nat.zero_le _) ?_
        rintro rfl
        exact he ⟨(c, 1), rfl⟩
      exact submatrix_reindex _ ((closedBraid w i).label_starting (.inl ⟨_, he⟩))
        (fun x ↦ congrArg (· + x.1) hS) (submatrix_edgeMatrix i g congr(($he').1) congr(($he').2))
    · obtain rfl : c' = c := Fin.castSucc_injective _ hv
      have h₀ : nextEdge w (letterEdge w (c', 1)) = (_, lo n w[c'].1) := nextEdge_letterEdge c' 1
      have h₁ : nextEdge w (letterEdge w (c', 0)) = (_, hi n w[c'].1) := nextEdge_letterEdge c' 0
      have h₂ (hm) := submatrix_strand_hi _ (sum_levelBlockSizes i _) h (edgeMatrix i _ g)
        ((closedBraid w i).rank_starting c') _ _ hm
        (G := (g (nextEdge w (letterEdge w (c', 1))), g (nextEdge w (letterEdge w (c', 0)))))
        (submatrix_edgeMatrix i g congr(($h₀).1) congr(($h₀).2))
        (submatrix_edgeMatrix i g congr(($h₁).1) congr(($h₁).2))
      exact h₂ _

variable {B : Type} [CommRing B] (f : A →+* B)

theorem map_edgeMatrix (t : Fin (w.length + 1)) (g : (closedBraid w i).EdgeGroup A) :
    blockSubgroup.map _ f (edgeMatrix i t g) =
      edgeMatrix i t fun e ↦ GeneralLinearGroup.map f (g e) :=
  have := (closedBraid w i).finite
  (isBlocks_edge i t).map_equiv_symm f _

theorem map_vertexMatrix (t : Fin (w.length + 1)) (x : (closedBraid w i).VertexSpace A) :
    blockSubgroup.map _ f (vertexMatrix i t x) =
      vertexMatrix i t fun v ↦ GeneralLinearGroup.map f (x v) :=
  (isBlocks_vertex i t).map_equiv_symm f _

end Matrices

end WebsterWilliamson
