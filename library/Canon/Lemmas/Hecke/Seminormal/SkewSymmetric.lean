/-
The Littlewood–Richardson numbers of a row are the indicator of the horizontal strips.
-/
import Canon.Lemmas.Hecke.Seminormal.LRTrace
import Canon.Lemmas.Hecke.Seminormal.Skew
import Canon.Lemmas.Hecke.Seminormal.SkewSign
import Canon.Lemmas.Young.Reading

/-!
# The Pieri numbers of the Hecke algebra

Let `p` be the idempotent of the one-row tableau with `n` cells, on which every generator acts by
`t`.  In the seminormal matrices on standard tableaux with `m + n` cells, the image `shift p` on
the last `n` strands is, on the tableaux with given first `m` cells and given shape, an idempotent
of rank one when the last cells lie in pairwise different columns and zero otherwise: the vectors
on which the last generators act by `t` have the coefficient `skewWeight`, a product over the
pairs of the last cells, up to a common factor.

## Main results

* `YoungDiagram.IsHorizontalStrip lam nu`: `nu` arises from `lam` by adding cells in pairwise
  different columns.
* `HeckeAlgebraB.ContentRep.lrNumber_row`: the Littlewood–Richardson number of a diagram, a row
  and a diagram with the right number of cells is `1` for horizontal strips and `0` otherwise.
-/

namespace YoungDiagram

/-- The diagram `nu` arises from `lam` by adding cells in pairwise different columns: it contains
`lam`, and each of its rows below the first is at most as long as the row of `lam` above it. -/
def IsHorizontalStrip (lam nu : YoungDiagram) : Prop :=
  lam ≤ nu ∧ ∀ i, nu.rowLen (i + 1) ≤ lam.rowLen i

/-- Two cells in one column outside `lam` are excluded by a horizontal strip. -/
theorem IsHorizontalStrip.eq_of_snd_eq {lam nu : YoungDiagram} (h : IsHorizontalStrip lam nu)
    {x y : ℕ × ℕ} (hx : x ∈ nu) (hx' : x ∉ lam) (hy : y ∈ nu) (hy' : y ∉ lam) (hc : x.2 = y.2) :
    x = y := by
  have key : ∀ {x y : ℕ × ℕ}, x ∉ lam → y ∈ nu → x.2 = y.2 → ¬ x.1 < y.1 := by
    intro x y hx' hy hc hlt
    have h2 := mem_iff_lt_rowLen.1 (show (y.1, y.2) ∈ nu from hy)
    have h3 := nu.rowLen_anti (x.1 + 1) y.1 hlt
    have h4 := h.2 x.1
    exact hx' (mem_iff_lt_rowLen.2 (by omega) : (x.1, x.2) ∈ lam)
  exact Prod.ext (le_antisymm (not_lt.1 (key hy' hx hc.symm)) (not_lt.1 (key hx' hy hc))) hc

namespace Std

variable {m n N : ℕ}

/-- If the last cells of a tableau lie in pairwise different columns, the shape arises from the
shape of the first cells by adding a horizontal strip. -/
theorem isHorizontalStrip_of_tailBox_snd_injective (T : Std (m + n))
    (h : Function.Injective fun j => (T.tailBox m j).2) :
    IsHorizontalStrip (T.take n).shape T.shape := by
  refine ⟨T.shape_take_le, fun i => ?_⟩
  by_contra hcon
  have hlt := not_le.1 hcon
  have hnot : (i, (T.take n).shape.rowLen i) ∉ (T.take n).shape :=
    fun e => lt_irrefl _ (mem_iff_lt_rowLen.1 e)
  have hbel : (i + 1, (T.take n).shape.rowLen i) ∈ T.shape := mem_iff_lt_rowLen.2 hlt
  have habv := T.shape.up_left_mem (Nat.le_succ i) le_rfl hbel
  have hnot' : (i + 1, (T.take n).shape.rowLen i) ∉ (T.take n).shape :=
    fun e => hnot ((T.take n).shape.up_left_mem (Nat.le_succ i) le_rfl e)
  obtain ⟨a, ha⟩ := (T.mem_shape_iff_take_or_tailBox.1 habv).resolve_left hnot
  obtain ⟨b, hb⟩ := (T.mem_shape_iff_take_or_tailBox.1 hbel).resolve_left hnot'
  have hab : a = b := h (by simp only [ha, hb])
  rw [hab, hb] at ha
  simp at ha

/-- The one-row tableau. -/
def row (n : ℕ) : Std n where
  box := fun j => (0, j.val)
  isStdSeq := by
    refine ⟨fun i j h => Fin.ext (congrArg Prod.snd h), fun j hj => absurd hj (lt_irrefl 0),
      fun j hj => ?_⟩
    have hj' : 0 < j.val := hj
    exact ⟨⟨j.val - 1, by omega⟩, by rw [Fin.lt_def]; simp only; omega, rfl⟩

/-- The content of the cell of the entry `j + 1` of the one-row tableau is `j`. -/
@[simp]
theorem row_content (n : ℕ) (j : Fin n) : (row n).content j = j.val := by
  simp [content, row]

/-- The row lengths of the one-row diagram. -/
theorem rowLen_shape_row (n i : ℕ) : (row n).shape.rowLen i = if i = 0 then n else 0 := by
  have h : ∀ j, (i, j) ∈ (row n).shape ↔ i = 0 ∧ j < n := fun j =>
    ⟨fun hx => by obtain ⟨k, hk⟩ := mem_shape.1 hx; simp [row] at hk; omega,
      fun ⟨hi, hj⟩ => mem_shape.2 ⟨⟨j, hj⟩, by simp [row, hi]⟩⟩
  refine eq_of_forall_lt_iff fun j => ?_
  rw [← mem_iff_lt_rowLen, h]
  split_ifs with hi <;> simp [hi]

/-- The transposed tableau. -/
def swapAxes (T : Std N) : Std N where
  box j := (T.box j).swap
  isStdSeq :=
    ⟨fun i j h => T.isStdSeq.1 (Prod.swap_injective h),
      fun j hj => (T.isStdSeq.2.2 j hj).imp fun i hi => ⟨hi.1, by simp [hi.2]⟩,
      fun j hj => (T.isStdSeq.2.1 j hj).imp fun i hi => ⟨hi.1, by simp [hi.2]⟩⟩

/-- Transposing changes the signs of the contents. -/
theorem swapAxes_content (T : Std N) (j : Fin N) : T.swapAxes.content j = -T.content j := by
  simp [content, swapAxes]

/-- If two of the cells of a standard tableau at the positions from `m` on lie in one column, a
chain of exchanges of consecutive entries at positions from `m` on leads to a tableau in which two
consecutive entries, at positions from `m` on, are one below the other. -/
theorem exists_reflTransGen_swap_content_pred (U : Std N) (m : ℕ) {a b : Fin N}
    (ha : m ≤ a.val) (hb : m ≤ b.val) (hne : a ≠ b) (hcol : (U.box a).2 = (U.box b).2) :
    ∃ (V : Std N) (p : Fin N) (hp : p.val + 1 < N), m ≤ p.val ∧
      Relation.ReflTransGen (fun A B => ∃ i h hd, m ≤ i.val ∧ B = A.swap i h hd) U V ∧
      V.content ⟨p.val + 1, hp⟩ = V.content p - 1 := by
  obtain ⟨V, p, hp, hmp, hR, hc⟩ :=
    U.swapAxes.exists_reflTransGen_swap_content_succ m ha hb hne hcol
  refine ⟨V.swapAxes, p, hp, hmp, ?_, ?_⟩
  · have h := hR.lift swapAxes (p := fun A B => ∃ i h hd, m ≤ i.val ∧ B = A.swap i h hd)
      (fun A B ⟨i, h, hd, hmi, hB⟩ => ⟨i, h, by
        rw [swapAxes_content, swapAxes_content, neg_sub_neg, abs_sub_comm]
        exact hd, hmi, by subst hB; exact Std.ext fun j => rfl⟩)
    simp only [Function.onFun, show U.swapAxes.swapAxes = U from Std.ext fun j => rfl] at h
    exact h
  · rw [swapAxes_content, swapAxes_content]
    omega

/-- Two consecutive entries in different columns whose contents differ by at most `1` are side by
side in one row. -/
theorem content_succ_eq_add_one (U : Std N) (p : Fin N) (hp : p.val + 1 < N)
    (hd : ¬ 2 ≤ |U.content ⟨p.val + 1, hp⟩ - U.content p|)
    (hcol : (U.box ⟨p.val + 1, hp⟩).2 ≠ (U.box p).2) :
    U.content ⟨p.val + 1, hp⟩ = U.content p + 1 := by
  have h0 := U.content_succ_ne p hp
  rcases abs_cases (U.content ⟨p.val + 1, hp⟩ - U.content p) with ⟨h1, _⟩ | ⟨h1, _⟩
  · omega
  exfalso
  have hc : U.content ⟨p.val + 1, hp⟩ = U.content p - 1 := by omega
  have hle : U.box p ≤ U.box ⟨p.val + 1, hp⟩ := by
    rcases le_or_le_of_abs_content_sub_le_one (x := U.box p) (y := U.box ⟨p.val + 1, hp⟩)
      (by change |U.content ⟨p.val + 1, hp⟩ - U.content p| ≤ 1; omega) with hle | hle
    · exact hle
    · have h2 : p.val + 1 ≤ p.val := U.le_of_box_le hle
      omega
  obtain ⟨hr, hk⟩ := Prod.le_def.1 hle
  simp only [content] at hc
  -- the cell below the cell of `p` would be at a position strictly in between
  obtain ⟨q, hq⟩ := mem_shape.1 (U.shape.up_left_mem (i1 := (U.box p).1 + 1) (by omega) hk
    (mem_shape.2 ⟨_, rfl⟩ : ((U.box ⟨p.val + 1, hp⟩).1, (U.box ⟨p.val + 1, hp⟩).2) ∈ U.shape))
  have h2 : p ≤ q := U.le_of_box_le (by rw [hq]; exact Prod.le_def.2 ⟨Nat.le_succ _, le_rfl⟩)
  have h3 : q ≤ ⟨p.val + 1, hp⟩ := U.le_of_box_le (by
    rw [hq]; exact Prod.le_def.2 ⟨by simp only; omega, hk⟩)
  have h2' : p.val ≤ q.val := h2
  have h3' : q.val ≤ p.val + 1 := h3
  rcases Nat.eq_or_lt_of_le h2' with h4 | h4
  · rw [← Fin.ext h4] at hq
    simpa using congrArg Prod.fst hq
  · rw [show q = ⟨p.val + 1, hp⟩ from Fin.ext (by simp only; omega)] at hq
    exact hcol (congrArg Prod.snd hq :)

/-- A standard tableau with `m` cells extends to one of every larger shape. -/
theorem exists_take_eq_of_le (S : Std m) {nu : YoungDiagram} (hle : S.shape ≤ nu)
    (hcard : nu.card = m + n) : ∃ U : Std (m + n), U.take n = S ∧ U.shape = nu := by
  classical
  let κ : ℕ × ℕ → Bool ×ₗ (ℕ ×ₗ ℕ) := fun c => toLex (decide (c ∉ S.shape), toLex c)
  have hκ : Function.Injective κ := fun a b hab => by
    have := congrArg (fun z => (ofLex z).2) hab
    simpa [κ] using this
  have hmono : Monotone κ := fun a b hab => by
    rw [Prod.Lex.toLex_le_toLex]
    by_cases ha : a ∈ S.shape
    · by_cases hb : b ∈ S.shape
      · exact Or.inr ⟨by simp [ha, hb], Prod.Lex.toLex_mono hab⟩
      · exact Or.inl (by simp [ha, hb])
    · have hb : b ∉ S.shape := fun hb => ha (S.shape.isLowerSet hab hb)
      exact Or.inr ⟨by simp [ha, hb], Prod.Lex.toLex_mono hab⟩
  obtain ⟨U, hU, hUmono⟩ := exists_std_strictMono (Equiv.ofInjective κ hκ)
    (fun a b hab => Subtype.coe_le_coe.1 (hmono hab)) nu hcard
  have key : ∀ j : Fin m, U.box (Fin.castAdd n j) ∈ S.shape := by
    intro j
    by_contra hj
    -- all the later cells lie outside the small shape, so fewer than `m` cells are inside
    have hout : ∀ i : Fin (m + n), Fin.castAdd n j ≤ i → U.box i ∉ S.shape := by
      intro i hi hmem
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact hj hmem
      · have h1 := hUmono hlt
        simp only [Function.comp_apply, Equiv.ofInjective_apply, ← Subtype.coe_lt_coe, κ,
          Prod.Lex.toLex_lt_toLex, hj, hmem] at h1
        simp at h1
        exact absurd h1 (by decide)
    have hsub : S.shape.cells ⊆
        (Finset.univ.filter fun i : Fin (m + n) => i < Fin.castAdd n j).image U.box := by
      intro c hc
      obtain ⟨i, rfl⟩ := mem_shape.1 (hU.symm ▸ hle hc : c ∈ U.shape)
      refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      exact not_le.1 fun hi => hout i hi hc
    have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio, S.card_shape] at h1
    exact absurd h1 (not_le.2 j.isLt)
  have hshape : (U.take n).shape = S.shape := by
    refine YoungDiagram.ext (Finset.eq_of_subset_of_card_le (fun c hc => ?_) ?_)
    · obtain ⟨j, rfl⟩ := mem_shape.1 hc
      exact key j
    · rw [S.card_shape, card_shape]
  exact ⟨U.replaceTake S hshape.symm, take_replaceTake _ _ _, by rw [shape_replaceTake, hU]⟩

end Std

end YoungDiagram

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep YoungDiagram Finset

variable {R : Type*} [CommRing R] {t : Rˣ} {N m n : ℕ}

/-- The factor of a pair of cells in the weight: `t ^ d / [d] + 1` when the contents differ by
`d` with `|d| ≥ 2`, and `1` otherwise. -/
noncomputable def pairWeight (t : Rˣ) (d : ℤ) : R :=
  if 2 ≤ |d| then diagC t d + 1 else 1

/-- The pairs of positions from `m` on, the first before the second. -/
def tailPairs (N m : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter fun x => m ≤ x.1.val ∧ x.1 < x.2

/-- The weight of a tableau for the positions from `m` on: the product of the factors of the
pairs of positions. -/
noncomputable def skewWeight (t : Rˣ) (m : ℕ) (U : Std N) : R :=
  ∏ x ∈ tailPairs N m, pairWeight t (U.content x.2 - U.content x.1)

/-- At an admissible parameter the factors are units. -/
theorem Admissible.isUnit_pairWeight (ht : Admissible t) (d : ℤ) : IsUnit (pairWeight t d) := by
  rw [pairWeight]
  split_ifs with h
  · exact ht.isUnit_diagC_add_one_of_le h
  · exact isUnit_one

/-- At an admissible parameter the weights are units. -/
theorem Admissible.isUnit_skewWeight (ht : Admissible t) (m : ℕ) (U : Std N) :
    IsUnit (skewWeight t m U) :=
  IsUnit.prod_iff.2 fun _ _ => ht.isUnit_pairWeight _

/-- The off-diagonal coefficient at `-d` is the factor at `d`. -/
theorem Admissible.offC_neg_eq_pairWeight (ht : Admissible t) {d : ℤ} (hd : 2 ≤ |d|) :
    offC t (-d) = pairWeight t d := by
  rw [offC_of_le t (by rwa [abs_neg]), pairWeight, if_pos hd,
    ht.qinv_neg (by rintro rfl; norm_num at hd), diagC]
  ring

/-- The factor at `-d` is `t` minus the diagonal coefficient at `d`. -/
theorem Admissible.pairWeight_neg (ht : Admissible t) {d : ℤ} (hd : 2 ≤ |d|) :
    pairWeight t (-d) = (t : R) - diagC t d := by
  have h := ht.diagC_add_neg (d := d) (by rintro rfl; norm_num at hd)
  rw [pairWeight, if_pos (by rwa [abs_neg])]
  linear_combination h

/-- Exchanging two consecutive entries at positions from `m` on moves one factor of the weight to
the opposite difference. -/
theorem skewWeight_swap_mul (t : Rˣ) (U : Std N) (p : Fin N) (hp : p.val + 1 < N)
    (hd : 2 ≤ |U.content ⟨p.val + 1, hp⟩ - U.content p|) (hmp : m ≤ p.val) :
    skewWeight t m (U.swap p hp hd) *
        pairWeight t (U.content ⟨p.val + 1, hp⟩ - U.content p) =
      skewWeight t m U * pairWeight t (U.content p - U.content ⟨p.val + 1, hp⟩) := by
  have hmem : (p, (⟨p.val + 1, hp⟩ : Fin N)) ∈ tailPairs N m :=
    mem_filter.2 ⟨mem_univ _, hmp, Nat.lt_succ_self p.val⟩
  unfold skewWeight
  rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem]
  simp only [Std.swap_content, Equiv.swap_apply_left, Equiv.swap_apply_right]
  set σ := Equiv.swap p (⟨p.val + 1, hp⟩ : Fin N) with hσ
  have hmap : ∀ x ∈ (tailPairs N m).erase (p, ⟨p.val + 1, hp⟩),
      (σ x.1, σ x.2) ∈ (tailPairs N m).erase (p, ⟨p.val + 1, hp⟩) := by
    rintro ⟨a, b⟩ hx
    simp only [mem_erase, tailPairs, mem_filter, mem_univ, true_and, ne_eq, Prod.ext_iff,
      Fin.ext_iff, Fin.lt_def] at hx ⊢
    simp only [hσ, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp only [not_and] at * <;> omega
  rw [show ∏ x ∈ (tailPairs N m).erase (p, ⟨p.val + 1, hp⟩),
      pairWeight t (U.content (σ x.2) - U.content (σ x.1)) =
      ∏ x ∈ (tailPairs N m).erase (p, ⟨p.val + 1, hp⟩),
        pairWeight t (U.content x.2 - U.content x.1) from
    prod_nbij' (fun x => (σ x.1, σ x.2)) (fun x => (σ x.1, σ x.2)) hmap hmap
      (fun x _ => by simp [hσ]) (fun x _ => by simp [hσ]) (fun x _ => rfl)]
  ring

/-- The equation of a vector on which a generator acts by `t`, at a tableau whose two entries
differ in content by at least `2`. -/
theorem pairWeight_mul_eq_of_mulVec_eq (ht : Admissible t) {y : Std N → R} (U : Std N)
    (p : Fin N) (hp : p.val + 1 < N) (hd : 2 ≤ |U.content ⟨p.val + 1, hp⟩ - U.content p|) :
    (seminormalRep ht N (T ((t : R) - 1) (t : R) ⟨p.val, by omega⟩)).mulVec y U =
      diagC t (U.content ⟨p.val + 1, hp⟩ - U.content p) * y U +
        pairWeight t (U.content ⟨p.val + 1, hp⟩ - U.content p) * y (U.swap p hp hd) := by
  classical
  rw [seminormalRep_T_mulVec]
  have hL : (posL (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = p := rfl
  have hR : (posR (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = ⟨p.val + 1, hp⟩ := rfl
  rw [hL, hR, Finset.sum_eq_single (U.swap p hp hd)]
  · rw [if_pos]
    · rw [Std.swap_content, Std.swap_content, Equiv.swap_apply_right, Equiv.swap_apply_left,
        ← neg_sub (U.content ⟨p.val + 1, hp⟩), ht.offC_neg_eq_pairWeight hd]
    · funext j
      simp
  · intro V _ hV
    rw [if_neg]
    intro hc
    refine hV (Std.content_injective ?_)
    funext j
    rw [Std.swap_content, ← hc]
    simp
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- At a tableau whose two entries differ in content by at most `1` a generator acts by the
diagonal coefficient alone. -/
theorem mulVec_eq_of_not_le (ht : Admissible t) {y : Std N → R} (U : Std N)
    (p : Fin N) (hp : p.val + 1 < N) (hd : ¬ 2 ≤ |U.content ⟨p.val + 1, hp⟩ - U.content p|) :
    (seminormalRep ht N (T ((t : R) - 1) (t : R) ⟨p.val, by omega⟩)).mulVec y U =
      diagC t (U.content ⟨p.val + 1, hp⟩ - U.content p) * y U := by
  classical
  rw [seminormalRep_T_mulVec]
  have hL : (posL (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = p := rfl
  have hR : (posR (⟨p.val, by omega⟩ : Fin (N - 1)) : Fin N) = ⟨p.val + 1, hp⟩ := rfl
  rw [hL, hR, Finset.sum_eq_zero, add_zero]
  intro V _
  split_ifs with hV
  · have e1 := congrFun hV p
    have e2 := congrFun hV ⟨p.val + 1, hp⟩
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] at e1 e2
    rw [e1, e2, offC_of_not_le t (by rwa [abs_sub_comm]), zero_mul]
  · rfl

/-- A function on which the generators from `m` on act by `t` has the ratios of the weights along
exchanges of entries at positions from `m` on. -/
theorem mul_skewWeight_eq_of_reflTransGen (ht : Admissible t) {y : Std N → R}
    (hy : ∀ i : Fin (N - 1), m ≤ i.val →
      (seminormalRep ht N (T ((t : R) - 1) (t : R) i)).mulVec y = (t : R) • y)
    {U V : Std N}
    (h : Relation.ReflTransGen (fun A B => ∃ i h hd, m ≤ i.val ∧ B = A.swap i h hd) U V) :
    y V * skewWeight t m U = y U * skewWeight t m V := by
  induction h with
  | refl => rfl
  | @tail W V _ hstep ih =>
    obtain ⟨p, hp, hd, hmp, rfl⟩ := hstep
    have h1 := congrFun (hy ⟨p.val, by omega⟩ hmp) W
    rw [pairWeight_mul_eq_of_mulVec_eq ht W p hp hd, Pi.smul_apply, smul_eq_mul] at h1
    have h2 := ht.pairWeight_neg hd
    rw [neg_sub] at h2
    have h3 := skewWeight_swap_mul (m := m) t W p hp hd hmp
    apply (ht.isUnit_pairWeight (W.content ⟨p.val + 1, hp⟩ - W.content p)).mul_left_cancel
    rw [h2] at h3
    linear_combination skewWeight t m U * h1 +
      ((t : R) - diagC t (W.content ⟨p.val + 1, hp⟩ - W.content p)) * ih - y U * h3

/-- A function on which the generators from `m` on act by `t` vanishes at the tableaux with two
cells, at positions from `m` on, in one column. -/
theorem eq_zero_of_snd_eq (ht : Admissible t) {y : Std N → R}
    (hy : ∀ i : Fin (N - 1), m ≤ i.val →
      (seminormalRep ht N (T ((t : R) - 1) (t : R) i)).mulVec y = (t : R) • y)
    (U : Std N) {a b : Fin N} (ha : m ≤ a.val) (hb : m ≤ b.val) (hne : a ≠ b)
    (hcol : (U.box a).2 = (U.box b).2) : y U = 0 := by
  obtain ⟨V, p, hp, hmp, hR, hc⟩ := U.exists_reflTransGen_swap_content_pred m ha hb hne hcol
  have hd : V.content ⟨p.val + 1, hp⟩ - V.content p = -1 := by rw [hc]; ring
  have h1 := congrFun (hy ⟨p.val, by omega⟩ hmp) V
  rw [mulVec_eq_of_not_le ht V p hp (by rw [hd]; norm_num), Pi.smul_apply, smul_eq_mul, hd,
    diagC_neg_one ht] at h1
  have h2 : qnum t ((1 : ℕ) + 1 : ℤ) * y V = 0 := by
    rw [qnum_add_one, Nat.cast_one, qnum_one, zp_one]
    linear_combination -h1
  have hV : y V = 0 := (ht 1).mul_right_eq_zero.1 h2
  have h3 := mul_skewWeight_eq_of_reflTransGen ht hy hR
  rw [hV, zero_mul] at h3
  exact (ht.isUnit_skewWeight m V).mul_left_eq_zero.1 h3.symm

/-- The idempotent of the one-row tableau absorbs every generator with the eigenvalue `t`. -/
theorem T_mul_matUnit_row (ht : Admissible t) (i : Fin (n - 1)) :
    T ((t : R) - 1) (t : R) i * matUnit ht (Std.row n) (Std.row n) =
      (t : R) • matUnit ht (Std.row n) (Std.row n) := by
  classical
  have hd : (Std.row n).content (posR i) - (Std.row n).content (posL i) = 1 := by
    rw [Std.row_content, Std.row_content]
    simp only [posR, posL]
    push_cast
    ring
  apply seminormalRep_injective ht n
  rw [map_mul, map_smul, seminormalRep_matUnit ht rfl]
  ext U V
  rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single (Std.row n)]
  · rw [seminormalRep_T_apply, hd, diagC_one, offC_of_not_le t (by norm_num), ite_self, add_zero]
    by_cases hU : Std.row n = U
    · subst hU
      simp
    · rw [if_neg hU, zero_mul, Matrix.single_apply, if_neg (fun h => hU h.1), smul_zero]
  · intro W _ hW
    rw [Matrix.single_apply, if_neg fun h => hW h.1.symm, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The function that is the weight on the tableaux of shape `nu` with the first cells `S`, and
zero elsewhere. -/
noncomputable def skewVector (t : Rˣ) (n : ℕ) (S : Std m) (nu : YoungDiagram) :
    Std (m + n) → R :=
  open Classical in fun U => if U.take n = S ∧ U.shape = nu then skewWeight t m U else 0

/-- On a horizontal strip the generators of the last strands act on the weight vector by `t`. -/
theorem mulVec_skewVector (ht : Admissible t) (S : Std m) {nu : YoungDiagram}
    (h : IsHorizontalStrip S.shape nu) (i : Fin (m + n - 1)) (hi : m ≤ i.val) :
    (seminormalRep ht (m + n) (T ((t : R) - 1) (t : R) i)).mulVec (skewVector t n S nu) =
      (t : R) • skewVector t n S nu := by
  classical
  funext U
  have hp : i.val + 1 < m + n := by have := i.isLt; omega
  obtain ⟨p, hpv⟩ : ∃ p : Fin (m + n), p.val = i.val := ⟨⟨i.val, by omega⟩, rfl⟩
  rw [show i = ⟨p.val, by omega⟩ from Fin.ext hpv.symm]
  replace hp : p.val + 1 < m + n := by omega
  replace hi : m ≤ p.val := by omega
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hd : 2 ≤ |U.content ⟨p.val + 1, hp⟩ - U.content p|
  · rw [pairWeight_mul_eq_of_mulVec_eq ht U p hp hd]
    have htake : (U.swap p hp hd).take n = U.take n := Std.ext fun j => by
      simp only [Std.take_box, Std.swap_box]
      rw [Equiv.swap_apply_of_ne_of_ne] <;>
      · intro e
        have := congrArg Fin.val e
        simp only [Fin.val_castAdd] at this
        omega
    simp only [skewVector, htake, Std.shape_swap]
    split_ifs
    · have h2 := ht.pairWeight_neg hd
      rw [neg_sub] at h2
      have h3 := skewWeight_swap_mul (m := m) t U p hp hd hi
      rw [h2] at h3
      linear_combination h3
    · simp
  · rw [mulVec_eq_of_not_le ht U p hp hd, skewVector]
    split_ifs with hU
    · obtain ⟨hS, hnu⟩ := hU
      have key : ∀ q : Fin (m + n), m ≤ q.val → U.box q ∈ nu ∧ U.box q ∉ S.shape := by
        intro q hq
        obtain ⟨j, rfl⟩ : ∃ j : Fin n, q = Fin.natAdd m j :=
          ⟨⟨q.val - m, by omega⟩, Fin.ext (by simp; omega)⟩
        exact ⟨hnu ▸ Std.mem_shape.2 ⟨_, rfl⟩, hS ▸ U.tailBox_notMem_shape_take j⟩
      have hc := U.content_succ_eq_add_one p hp hd fun e => by
        have := h.eq_of_snd_eq (key ⟨p.val + 1, hp⟩ (by simp only; omega)).1
          (key ⟨p.val + 1, hp⟩ (by simp only; omega)).2 (key p hi).1 (key p hi).2 e
        have := congrArg Fin.val (U.isStdSeq.1 this)
        simp at this
      rw [show U.content ⟨p.val + 1, hp⟩ - U.content p = 1 by omega, diagC_one]
    · simp

/-- The block trace, on the tableaux with first cells `S`, of the idempotent of the last row: `1`
on horizontal strips and `0` otherwise. -/
theorem blockTrace_lrIdem_row [DecidableEq YoungDiagram] [Nontrivial R] (ht : Admissible t)
    (S : Std m) (nu : YoungDiagram) (hcard : nu.card = m + n)
    [Decidable (IsHorizontalStrip S.shape nu)] :
    Matrix.blockTrace (seminormalRep ht (m + n) (lrIdem ht S (Std.row n))) Std.shape nu =
      if IsHorizontalStrip S.shape nu then 1 else 0 := by
  classical
  obtain ⟨p, hp⟩ : ∃ p, p = matUnit ht (Std.row n) (Std.row n) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = seminormalRep ht (m + n) (shift _ _ m p) := ⟨_, rfl⟩
  have hTM : ∀ i : Fin (m + n - 1), m ≤ i.val →
      seminormalRep ht (m + n) (T ((t : R) - 1) (t : R) i) * M = (t : R) • M := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j : Fin (n - 1), i = shiftIdx m j :=
      ⟨⟨i.val - m, by have := i.isLt; omega⟩, Fin.ext (by rw [shiftIdx_val]; simp only; omega)⟩
    rw [hM, ← map_mul, ← shift_T, ← map_mul, hp, T_mul_matUnit_row, map_smul, map_smul]
  have hcol : ∀ (V : Std (m + n)) (i : Fin (m + n - 1)), m ≤ i.val →
      (seminormalRep ht (m + n) (T ((t : R) - 1) (t : R) i)).mulVec (fun U => M U V) =
        (t : R) • fun U => M U V := fun V i hi => funext fun U => by
    have := congrFun (congrFun (hTM i hi) U) V
    rwa [Matrix.mul_apply] at this
  have hdiag : ∀ U : Std (m + n), seminormalRep ht (m + n) (lrIdem ht S (Std.row n)) U U =
      if U.take n = S then M U U else 0 := by
    intro U
    rw [lrIdem, map_mul, Matrix.mul_apply, Finset.sum_eq_single U]
    · rw [seminormalRep_incl_add, if_pos rfl, seminormalRep_matUnit ht rfl, Matrix.single_apply,
        hM, hp]
      by_cases hU : U.take n = S
      · rw [if_pos ⟨hU.symm, hU.symm⟩, if_pos hU, one_mul]
      · rw [if_neg (fun e => hU e.1.symm), if_neg hU, zero_mul]
    · intro V _ hV
      rw [seminormalRep_incl_add]
      split_ifs with htail
      · rw [seminormalRep_matUnit ht rfl, Matrix.single_apply, if_neg, zero_mul]
        exact fun e => hV (Std.ext_take_tailBox (e.2.symm.trans e.1) htail.symm)
      · rw [zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Matrix.blockTrace, Finset.sum_congr rfl fun U _ => hdiag U, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.filter_filter]
  by_cases hstrip : IsHorizontalStrip S.shape nu
  · rw [if_pos hstrip]
    obtain ⟨U₀, hU₀, hU₀'⟩ := S.exists_take_eq_of_le hstrip.1 hcard
    obtain ⟨w, hw⟩ := ht.isUnit_skewWeight m U₀
    have hMy : M.mulVec (skewVector t n S nu) = skewVector t n S nu := by
      obtain ⟨c, hc, hcy⟩ : ∃ c : R, p * p = c • p ∧
          M.mulVec (skewVector t n S nu) = c • skewVector t n S nu := by
        rw [hM]
        suffices ∀ z, ∃ c : R, z * p = c • p ∧
            (seminormalRep ht (m + n) (shift _ _ m z)).mulVec (skewVector t n S nu) =
              c • skewVector t n S nu from this p
        intro z
        induction z using HeckeAlgebraB.induction_on with
        | scalar r =>
          refine ⟨r, (Algebra.smul_def r p).symm, ?_⟩
          rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
            Matrix.one_mulVec]
        | gen j =>
          refine ⟨(t : R), by rw [hp, T_mul_matUnit_row], ?_⟩
          rw [shift_T]
          exact mulVec_skewVector ht S hstrip _ (by rw [shiftIdx_val]; omega)
        | add a b ha hb =>
          obtain ⟨c, h1, h2⟩ := ha
          obtain ⟨d, h3, h4⟩ := hb
          exact ⟨c + d, by rw [add_mul, h1, h3, add_smul],
            by rw [map_add, map_add, Matrix.add_mulVec, h2, h4, add_smul]⟩
        | mul a b ha hb =>
          obtain ⟨c, h1, h2⟩ := ha
          obtain ⟨d, h3, h4⟩ := hb
          exact ⟨d * c, by rw [mul_assoc, h3, mul_smul_comm, h1, smul_smul],
            by rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, h4, Matrix.mulVec_smul, h2, smul_smul]⟩
      have hc1 : c = 1 := by
        have h1 := congrArg (fun x => seminormalRep ht n x (Std.row n) (Std.row n)) hc
        rw [hp] at h1
        simp only [matUnit_mul_matUnit ht rfl rfl, if_pos, map_smul, Matrix.smul_apply,
          seminormalRep_matUnit ht rfl, Matrix.single_apply_same, smul_eq_mul, mul_one] at h1
        exact h1.symm
      rw [hcy, hc1, one_smul]
    have hprop : ∀ U V : Std (m + n), U.take n = S → U.shape = nu →
        M U V * w = M U₀ V * skewWeight t m U := by
      intro U V hU hU'
      rw [hw]
      refine mul_skewWeight_eq_of_reflTransGen ht (hcol V)
        (Std.connected U₀ U m (hU₀'.trans hU'.symm) fun j hj => ?_)
      obtain ⟨j', rfl⟩ : ∃ j' : Fin m, j = Fin.castAdd n j' := ⟨⟨j.val, hj⟩, rfl⟩
      rw [← Std.take_box, ← Std.take_box, hU, hU₀]
    have h1 := congrFun hMy U₀
    simp only [Matrix.mulVec, dotProduct, skewVector, mul_ite, mul_zero] at h1
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, if_pos ⟨hU₀, hU₀'⟩, ← hw] at h1
    refine w.isUnit.mul_right_cancel ?_
    rw [one_mul, Finset.sum_mul]
    refine Eq.trans ?_ h1
    refine Finset.sum_congr (Finset.filter_congr fun U _ => and_comm) fun U hU => ?_
    exact hprop U U (Finset.mem_filter.1 hU).2.1 (Finset.mem_filter.1 hU).2.2
  · rw [if_neg hstrip]
    refine Finset.sum_eq_zero fun U hU => ?_
    obtain ⟨-, hU', hU⟩ := Finset.mem_filter.1 hU
    have hni : ¬ Function.Injective fun j => (U.tailBox m j).2 := fun hinj =>
      hstrip (hU ▸ hU' ▸ U.isHorizontalStrip_of_tailBox_snd_injective hinj)
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨a, b, hab, hne⟩ := hni
    exact eq_zero_of_snd_eq ht (hcol U) U (a := Fin.natAdd m a) (b := Fin.natAdd m b)
      (by simp) (by simp) (fun e => hne (Fin.natAdd_injective _ _ e)) hab

/-- **The Pieri numbers.** For a diagram `lam` with `m` cells and a diagram `nu` with `m + n`
cells, the Littlewood–Richardson number of `lam`, the row of `n` cells and `nu` is `1` when `nu`
arises from `lam` by adding a horizontal strip and `0` otherwise. -/
theorem lrNumber_row (S : Std m) (nu : YoungDiagram) (hcard : nu.card = m + n)
    [Decidable (IsHorizontalStrip S.shape nu)] :
    lrNumber S.shape (Std.row n).shape nu = if IsHorizontalStrip S.shape nu then 1 else 0 := by
  classical
  apply Nat.cast_injective (R := UAdm)
  rw [← blockTrace_lrIdem UAdm.admissible_tau S (Std.row n) nu,
    blockTrace_lrIdem_row UAdm.admissible_tau S nu hcard]
  split_ifs <;> simp

end ContentRep

end HeckeAlgebraB
