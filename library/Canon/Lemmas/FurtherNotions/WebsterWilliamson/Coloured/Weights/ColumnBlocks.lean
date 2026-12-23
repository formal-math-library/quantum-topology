import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.Levels
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Minors

/-!
# The columns of a square block at neighbouring levels

The web for two neighbouring levels of a letter splits a column off the webs for each of them. The
first columns vanish for the larger level, if they do for the smaller one and the column vanishes
too. Where the first columns vanish, the block of the other ones has the rank of the square block.

## Main definitions

* `WebsterWilliamson.Web.columnEntries κ n`: the entries of a column.

## Main results

* `WebsterWilliamson.Web.isSplit_firstLevel`: the column that is split off.
* `WebsterWilliamson.Web.entryIdeal_firstLevel`: the entries that vanish.
* `WebsterWilliamson.Web.rank_toBlock_kernelWeb`: the rank.
-/

open Matrix WebsterWilliamson QuotientStack Web FurtherNotions.WebsterWilliamson

noncomputable section

/-- A block of a matrix has the rank of a larger one, if the other columns are zero. -/
theorem Matrix.rank_toBlock_eq {L m n m' n' : Type*} [Field L] [Finite m'] [Fintype n'] [Fintype n]
    (M : Matrix m n L) {r : m' → m} {s : n' → n} {p : n → Prop} [Fintype {j // p j}]
    (hp : ∀ j, p j → j ∈ Set.range s) (h : ∀ i j, ¬ p (s j) → M (r i) (s j) = 0) :
    (M.toBlock (· ∈ Set.range r) p).rank = (M.submatrix r s).rank := by
  refine le_antisymm ?_ ?_
  · choose r' hr' using fun i : {i // i ∈ Set.range r} ↦ i.2
    choose s' hs' using fun j : {j // p j} ↦ hp j j.2
    have e : M.toBlock (· ∈ Set.range r) p = (M.submatrix r s).submatrix r' s' := by
      ext i j
      exact congrArg₂ M (hr' i).symm (hs' j).symm
    exact e ▸ rank_submatrix_le _ _ _
  · obtain ⟨r', s', hrs⟩ := exists_isUnit_submatrix (rfl : (M.submatrix r s).rank = _)
    have hs (l) : p (s (s' l)) := by
      by_contra hl
      exact ((isUnit_iff_isUnit_det _).1 hrs).ne_zero
        (det_eq_zero_of_column_eq_zero l fun i ↦ h (r' i) _ hl)
    have h₁ := (M.toBlock (· ∈ Set.range r) p).rank_submatrix_le
      (fun l ↦ ⟨r (r' l), _, rfl⟩) fun l ↦ ⟨s (s' l), hs l⟩
    refine le_trans ?_ h₁
    have h₂ := rank_of_isUnit _ hrs
    rw [Fintype.card_fin] at h₂
    exact h₂.ge

namespace WebsterWilliamson.Web

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {A B : ι → ℕ} {t : ι}
  {n : Fin (m t)}

variable (κ n) in
/-- The entries of a column of a square block. -/
def columnEntries (a : W.Vertex) : Set (Fin N × Fin N) :=
  {p | a = (κ t).vertex ∧ p.1 ∈ Set.range (κ t).row ∧ p.2 = (κ t).col n}

section Levels

variable (hB : B t = n) (hA : A t = n + 1) (h : ∀ s ≠ t, A s = B s)

include hB hA h

/-- The entries for a level and for the one below it. -/
theorem kernelEntries_eq_union (a : W.Vertex) :
    kernelEntries κ A a = kernelEntries κ B a ∪ columnEntries κ n a := by
  ext p
  constructor
  · rintro ⟨s, rfl, hi, j, hj, hj'⟩
    obtain rfl | hs := eq_or_ne s t
    · obtain hj | hj := Nat.lt_succ_iff_lt_or_eq.1 (hA ▸ hj)
      · exact .inl ⟨s, rfl, hi, j, hB ▸ hj, hj'⟩
      · exact .inr ⟨rfl, hi, by rw [← hj', Fin.ext hj]⟩
    · exact .inl ⟨s, rfl, hi, j, h s hs ▸ hj, hj'⟩
  · rintro (⟨s, rfl, hi, j, hj, hj'⟩ | ⟨rfl, hi, hj⟩)
    · obtain rfl | hs := eq_or_ne s t
      · exact ⟨s, rfl, hi, j, by lia, hj'⟩
      · exact ⟨s, rfl, hi, j, h s hs ▸ hj, hj'⟩
    · exact ⟨t, rfl, hi, n, by lia, hj.symm⟩

/-- The ideals of the entries for a level and for the one below it. -/
theorem entryIdeal_firstLevel {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
    (x : ((middleWeb κ B A).stack k).Points R) :
    entryIdeal (W := kernelWeb κ A) (kernelEntries κ A) ((fromMiddleWeb.map k).onPoints x) =
      entryIdeal (W := kernelWeb κ B) (kernelEntries κ B)
        ((((kernelWeb κ B).fromRefined (kernelColumns (W := W) κ A)).map k).onPoints x) ⊔
          entryIdeal (W := middleWeb κ B A) (columnEntries (W := W) κ n) x := by
  refine Eq.trans ?_ (Ideal.span_union ..)
  have e (a : W.Vertex) := kernelEntries_eq_union (κ := κ) hB hA h a
  refine congrArg Ideal.span (Set.ext fun c ↦ ⟨?_, ?_⟩)
  · rintro ⟨a, p, hp, rfl⟩
    obtain hp | hp := (e a).le hp
    exacts [.inl ⟨a, p, hp, rfl⟩, .inr ⟨a, p, hp, rfl⟩]
  · rintro (⟨a, p, hp, rfl⟩ | ⟨a, p, hp, rfl⟩)
    exacts [⟨a, p, (e a).ge (.inl hp), rfl⟩, ⟨a, p, (e a).ge (.inr hp), rfl⟩]

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)

include hκ

/-- The entries of a column are a block of the web for two levels. -/
theorem isBlockUnion_columnEntries :
    (middleWeb κ B A).IsBlockUnion (columnEntries (W := W) κ n) := by
  rintro _ i j i' j' ⟨rfl, ⟨l, rfl⟩, rfl⟩ hi hj
  refine ⟨rfl, (κ t).exists_row l i' (kernelWeb_edge_eq_iff.1 (middleWeb_edge_eq_iff.1 hi).1).1, ?_⟩
  obtain h | h := ((isSplit_fromMiddleWeb hκ (.inr ⟨hA, hB⟩) h).edge_eq_iff _ _).1 hj
  exacts [h.symm, (h.1 rfl).elim]

/-- The web for two neighbouring levels splits a column off the web for the larger one. -/
theorem isSplit_firstLevel : (fromMiddleWeb : (middleWeb κ B A).Hom (kernelWeb κ A)).IsSplit
    (W.right (κ t).vertex) ((κ t).col n) where
  bijective_vertex := Function.bijective_id
  bijective_edge := Function.bijective_id
  vertex_eq _ _ _ := id
  edge_eq {y} hy i j hij := by
    have e : kernelColumns κ A y = kernelColumns κ B y :=
      kernelColumns_congr fun s hs ↦ h s fun e ↦ hy (by rw [← hs, e])
    obtain ⟨h₁, h₂⟩ := kernelWeb_edge_eq_iff.1 hij
    exact middleWeb_edge_eq_iff.2 ⟨kernelWeb_edge_eq_iff.2 ⟨h₁, e ▸ h₂⟩, h₂⟩
  edge_eq_iff i j := by
    let x := W.right (κ t).vertex
    have h₁ := mem_kernelColumns_iff_iff (A := B) (B := A) hκ (.inl ⟨hB, hA⟩) (i := i) (j := j)
    have h₂ : (kernelWeb κ B).edge x i = (kernelWeb κ B).edge x j ↔ _ := kernelWeb_edge_eq_iff
    have h₃ : (kernelWeb κ A).edge x i = (kernelWeb κ A).edge x j ↔ _ := kernelWeb_edge_eq_iff
    refine (middleWeb_edge_eq_iff (x := x)).trans ?_
    rw [h₂]
    refine Iff.trans ?_ (or_congr_right (and_congr_right fun _ ↦ and_congr_right fun _ ↦ h₃.symm))
    grind

end Levels

variable (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {k : Type} [CommRing k] {L : Type}
  [Field L] [Algebra k L]

/-- The entries outside an open substack are zero. -/
theorem apply_eq_zero_of_notMem {E : W.Vertex → Set (Fin N × Fin N)} {hE : W.IsBlockUnion E}
    {x : (W.stack k).Points L} (hx : x ∉ (nonzeroPart hE k).1 L) {a : W.Vertex} {i j : Fin N}
    (h : (i, j) ∈ E a) : (W.points L x a).1.1 i j = 0 := by
  have h₁ : entryIdeal E x = ⊥ := (Ideal.eq_bot_or_top _).resolve_right hx
  rw [← Ideal.mem_bot, ← h₁]
  exact Ideal.subset_span ⟨a, _, h, rfl⟩

/-- The block of the other columns has the rank of the square block, where the first columns are
zero. -/
theorem rank_toBlock_kernelWeb (hB : B t = n)
    (hs : ∀ i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j)) {x : ((kernelWeb κ B).stack k).Points L}
    (hx : x ∉ (nonzeroPart (isBlockUnion_kernelEntries B hκ) k).1 L) :
    (((kernelWeb κ B).points L x (κ t).vertex).1.1.toBlock (· ∈ Set.range (κ t).row)
      ((kernelWeb κ B).edge (W.right (κ t).vertex) · =
        (kernelWeb κ B).edge (W.right (κ t).vertex) ((κ t).col n))).rank =
    (matrixStack.points L (((κ t).map k).onPoints
      (((W.fromRefined (kernelColumns κ B)).map k).onPoints x))).rank := by
  refine (rank_toBlock_eq _ (s := (κ t).col) (fun q hq ↦ ?_) fun i j hj ↦ ?_).trans rfl
  · exact (κ t).exists_col n q (kernelWeb_edge_eq_iff.1 hq).1.symm
  · refine apply_eq_zero_of_notMem hx ⟨t, rfl, ⟨i, rfl⟩, j, ?_, rfl⟩
    by_contra hj'
    refine hj (kernelWeb_edge_eq_iff.2 ⟨hs _ _, ?_⟩)
    have key (j : Fin (m t)) : (κ t).col j ∈ kernelColumns κ B (W.right (κ t).vertex) ↔
        (j : ℕ) < B t := by
      rw [mem_kernelColumns_iff hκ]
      refine ⟨?_, fun h ↦ ⟨j, h, rfl⟩⟩
      rintro ⟨i, hi, h⟩
      rwa [← (κ t).col.injective h]
    rw [key, key]
    exact iff_of_false hj' (by lia)

end WebsterWilliamson.Web
