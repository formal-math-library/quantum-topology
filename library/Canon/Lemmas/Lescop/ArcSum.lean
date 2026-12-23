/-
The sums of paths for the base arcs of a closed braid as one determinant.
-/
import Canon.Lemmas.Lescop.GapMatrix

/-!
# The sums for all base arcs

For the base arc on a strand at the top of a braid word the paths of covered gaps run from the
two gaps along the strand to the two outer gaps.  Their sum is, up to sign, the determinant of the
gap matrix minus one with two columns replaced.  Two covectors are carried along the word, so
the sums at all strands, and at all cuts of the word, are one number times `x - x⁻¹`.

* `Lescop.topSum`, `Lescop.topSum_eq_det`.
* `Lescop.topSum_cut_mul`: the sum at any cut from the sum at the last strand of the top.
-/

namespace Lescop

open Matrix Finset

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The two gaps along a strand and the two outer gaps. -/
def arcGaps (p : Fin (n + 1)) : Finset (Fin (n + 2)) :=
  {0, Fin.last (n + 1), p.castSucc, p.succ}

/-- The sum over the paths for the base arc on the strand `p` at the top. -/
def topSum (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ) (p : Fin (n + 1)) : R :=
  ∑ S ∈ (arcGaps p)ᶜ.powerset,
    pathSum w T ({p.castSucc, p.succ} ∪ S) ({0, Fin.last (n + 1)} ∪ S)

/-- A matrix with its two outer columns replaced. -/
def withColumns (X : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (r s : Fin (n + 2) → R) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  (X.updateCol 0 r).updateCol (Fin.last (n + 1)) s

/-- The two outer gaps differ. -/
theorem last_ne_zero' : (Fin.last (n + 1)) ≠ (0 : Fin (n + 2)) := by simp [Fin.ext_iff]

omit [CommRing R] in
/-- The replaced first column. -/
theorem withColumns_zero (X : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (r s : Fin (n + 2) → R)
    (g : Fin (n + 2)) : withColumns X r s g 0 = r g := by
  rw [withColumns, updateCol_ne last_ne_zero'.symm, updateCol_self]

omit [CommRing R] in
/-- The replaced last column. -/
theorem withColumns_last (X : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (r s : Fin (n + 2) → R)
    (g : Fin (n + 2)) : withColumns X r s g (Fin.last (n + 1)) = s g := by
  rw [withColumns, updateCol_self]

omit [CommRing R] in
/-- The other columns stay. -/
theorem withColumns_of_ne (X : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (r s : Fin (n + 2) → R)
    {c : Fin (n + 2)} (h0 : c ≠ 0) (hl : c ≠ Fin.last (n + 1)) (g : Fin (n + 2)) :
    withColumns X r s g c = X g c := by
  rw [withColumns, updateCol_ne hl, updateCol_ne h0]

/-! ### The outer columns and the determinant of the gap matrix -/

/-- The gap of a letter is an inner one. -/
theorem midGap_ne (i : Fin (n + 1 - 1)) : midGap i ≠ 0 ∧ midGap i ≠ Fin.last (n + 1) := by
  have := i.isLt
  constructor <;> simp [midGap, Fin.ext_iff]
  omega

/-- The outer gaps are fixed by the gap matrix. -/
theorem gapMatrix_outer (w : List (Fin (n + 1 - 1) × Bool)) :
    ∀ (T : Fin (n + 1) → Rˣ) (g c : Fin (n + 2)), c = 0 ∨ c = Fin.last (n + 1) →
      gapMatrix w T g c = if g = c then 1 else 0 := by
  induction w with
  | nil => intro T g c _; rw [gapMatrix, one_apply]
  | cons a w ih =>
    intro T g c hc
    rw [gapMatrix, mul_gapLetter_of_ne]
    · exact ih _ g c hc
    · rcases hc with rfl | rfl
      exacts [(midGap_ne a.1).1.symm, (midGap_ne a.1).2.symm]

/-- The gap matrix of a letter has the determinant weight below over weight above. -/
theorem det_gapLetter (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ) :
    (gapLetter a T).det = ((aboveUnit a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)))⁻¹ : Rˣ) *
      cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 0 := by
  have h := det_updateCol_sum (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) (midGap a.1)
    (gapColumn a T)
  have h1 : (fun k => ∑ i, gapColumn a T i • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R) k i) =
      gapColumn a T := by
    funext k
    simp [one_apply]
  rw [h1, det_one, smul_eq_mul, mul_one] at h
  rw [gapLetter, h, gapColumn]
  have hne : midGap a.1 ≠ cornerGap a.1 3 ∧ midGap a.1 ≠ cornerGap a.1 1 := by
    obtain ⟨-, v3, v1⟩ := cornerGap_val a.1
    constructor <;> intro e <;> have := congrArg Fin.val e <;> simp [midGap, v3, v1] at this
  simp [hne.1, hne.2]

/-- The determinant of the gap matrix is a unit. -/
theorem isUnit_det_gapMatrix (w : List (Fin (n + 1 - 1) × Bool)) :
    ∀ T : Fin (n + 1) → Rˣ, IsUnit (gapMatrix w T).det := by
  induction w with
  | nil => intro T; rw [gapMatrix, det_one]; exact isUnit_one
  | cons a w ih =>
    intro T
    rw [gapMatrix, det_mul, det_gapLetter]
    refine (ih _).mul ((Units.isUnit _).mul ?_)
    obtain ⟨i, b⟩ := a
    cases b <;> simp [cornerWeight]

/-! ### The sum as a determinant -/

/-- A minor with a zero column vanishes. -/
theorem sortedMinor_eq_zero_of_col (X : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    {A B : Finset (Fin (n + 2))} {b : Fin (n + 2)} (hb : b ∈ B) (h : ∀ a ∈ A, X a b = 0) :
    sortedMinor X A B = 0 := by
  unfold sortedMinor
  split_ifs with hc
  · obtain ⟨j, rfl⟩ : b ∈ Set.range (B.orderEmbOfFin rfl) := by rwa [Finset.range_orderEmbOfFin]
    exact det_eq_zero_of_column_eq_zero j fun r => h _ (A.orderEmbOfFin_mem hc r)
  · rfl

/-- The principal minor with the two columns replaced is the minor of the paths. -/
theorem sortedMinor_withColumns (N : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hN : ∀ g c, c = 0 ∨ c = Fin.last (n + 1) → N g c = if g = c then 1 else 0)
    (p : Fin (n + 1)) {S : Finset (Fin (n + 2))} (hS : Disjoint S (arcGaps p)) :
    sortedMinor (withColumns N (Pi.single p.castSucc 1) (Pi.single p.succ 1)) (arcGaps p ∪ S)
        (arcGaps p ∪ S) =
      (-1) ^ (arcGaps p ∪ S).card *
        sortedMinor N ({0, Fin.last (n + 1)} ∪ S) ({p.castSucc, p.succ} ∪ S) := by
  set s := arcGaps p ∪ S with hs
  set N' := withColumns N (Pi.single p.castSucc 1) (Pi.single p.succ 1) with hN'
  have h0 : (0 : Fin (n + 2)) ∈ s := by simp [hs, arcGaps]
  have hl : Fin.last (n + 1) ∈ s := by simp [hs, arcGaps]
  have hc : p.castSucc ∈ s := by simp [hs, arcGaps]
  have hp : p.succ ∈ s := by simp [hs, arcGaps]
  have hsucc : (p.castSucc).val + 1 = p.succ.val := by simp
  rw [sortedMinor_erase N' hc h0 fun r _ => by rw [hN', withColumns_zero, Pi.single_apply],
    sortedMinor_erase N' (a := p.succ) (b := Fin.last (n + 1))
      (mem_erase.2 ⟨fun e => by rw [Fin.ext_iff] at e; omega, hp⟩)
      (mem_erase.2 ⟨last_ne_zero', hl⟩) fun r _ => by
        rw [hN', withColumns_last, Pi.single_apply]]
  have hz : s.filter (· < (0 : Fin (n + 2))) = ∅ := filter_eq_empty_iff.2 fun x _ => by simp
  have he : ((s.erase p.castSucc).filter (· < p.succ)).card =
      (s.filter (· < p.castSucc)).card := by
    congr 1
    ext x
    simp only [mem_filter, mem_erase, Fin.lt_def, ne_eq, Fin.ext_iff]
    constructor <;> intro h
    · exact ⟨h.1.2, by have := h.1.1; have := h.2; omega⟩
    · have := h.2
      exact ⟨⟨by omega, h.1⟩, by omega⟩
  have hlast : ((s.erase 0).filter (· < Fin.last (n + 1))) =
      (s.erase 0).erase (Fin.last (n + 1)) := by
    ext x
    simp only [mem_filter, mem_erase, Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_last]
    constructor <;> intro h
    · exact ⟨by have := h.2; omega, h.1⟩
    · exact ⟨h.2, by have := x.isLt; have := h.1; omega⟩
  rw [hz, card_empty, add_zero, he, hlast]
  have hcard : ((s.erase 0).erase (Fin.last (n + 1))).card + 2 = s.card := by
    rw [← card_erase_add_one h0, ← card_erase_add_one (s := s.erase 0)
      (mem_erase.2 ⟨last_ne_zero', hl⟩)]
  rw [← mul_assoc, ← pow_add,
    show (s.filter (· < p.castSucc)).card + ((s.filter (· < p.castSucc)).card +
        ((s.erase 0).erase (Fin.last (n + 1))).card) =
      2 * (s.filter (· < p.castSucc)).card + ((s.erase 0).erase (Fin.last (n + 1))).card by ring,
    pow_add, pow_mul, neg_one_sq, one_pow, one_mul, ← hcard, pow_add, neg_one_sq, mul_one,
    sortedMinor_congr (X := N') (Y := N) fun a _ b hb => by
      simp only [mem_erase] at hb
      exact withColumns_of_ne _ _ _ hb.2.1 hb.1 a]
  congr 1
  -- remove the common outer gaps from the minor of the paths
  have hcommon : ∀ (A B : Finset (Fin (n + 2))) (c : Fin (n + 2)), c = 0 ∨ c = Fin.last (n + 1) →
      c ∈ A → c ∈ B → A.card = B.card →
        sortedMinor N A B = sortedMinor N (A.erase c) (B.erase c) := by
    intro A B c hc' hA hB hAB
    rw [sortedMinor_erase N hA hB fun r _ => hN r c hc']
    have : ((A.filter (· < c)).card + (B.filter (· < c)).card) % 2 = 0 := by
      rcases hc' with rfl | rfl
      · simp
      · have := card_filter_lt_top hA Fin.le_last
        have := card_filter_lt_top hB Fin.le_last
        omega
    rw [neg_one_pow_eq_pow_mod_two, this, pow_zero, one_mul]
  have hS' : ∀ x ∈ S, x ≠ 0 ∧ x ≠ Fin.last (n + 1) ∧ x ≠ p.castSucc ∧ x ≠ p.succ := fun x hx => by
    have := disjoint_left.1 hS hx
    simpa [arcGaps, not_or] using this
  have hcardE : ∀ (u v : Fin (n + 2)), u ≠ v → u ∈ arcGaps p → v ∈ arcGaps p →
      (({u, v} : Finset _) ∪ S).card = 2 + S.card := fun u v huv hu hv => by
    rw [card_union_of_disjoint, card_pair huv]
    refine disjoint_left.2 fun x hx hxS => disjoint_left.1 hS hxS ?_
    rcases mem_insert.1 hx with rfl | hx
    · exact hu
    · rw [mem_singleton.1 hx]
      exact hv
  have hAB : (({0, Fin.last (n + 1)} : Finset (Fin (n + 2))) ∪ S).card =
      (({p.castSucc, p.succ} : Finset (Fin (n + 2))) ∪ S).card := by
    rw [hcardE _ _ last_ne_zero'.symm (by simp [arcGaps]) (by simp [arcGaps]),
      hcardE _ _ (fun e => by rw [Fin.ext_iff] at e; omega) (by simp [arcGaps]) (by simp [arcGaps])]
  have hcommonSet : ∀ C : Finset (Fin (n + 2)), C ⊆ {0, Fin.last (n + 1)} →
      ∀ A B : Finset (Fin (n + 2)), C ⊆ A → C ⊆ B → A.card = B.card →
        sortedMinor N A B = sortedMinor N (A \ C) (B \ C) := by
    intro C
    induction C using Finset.induction with
    | empty => intro _ A B _ _ _; rw [sdiff_empty, sdiff_empty]
    | insert c C hc ih =>
      intro hC A B hA hB hAB
      rw [insert_subset_iff] at hC hA hB
      rw [hcommon A B c (by simpa using hC.1) hA.1 hB.1 hAB,
        ih hC.2 _ _ (subset_erase.2 ⟨hA.2, hc⟩) (subset_erase.2 ⟨hB.2, hc⟩)
          (by rw [card_erase_of_mem hA.1, card_erase_of_mem hB.1, hAB])]
      congr 1 <;> ext x <;> simp only [mem_sdiff, mem_erase, mem_insert] <;> tauto
  rw [hcommonSet (({0, Fin.last (n + 1)} : Finset (Fin (n + 2))).filter
      (· ∈ ({p.castSucc, p.succ} : Finset (Fin (n + 2))))) (filter_subset _ _) _ _
    (fun x hx => mem_union_left _ (mem_filter.1 hx).1)
    (fun x hx => mem_union_left _ (mem_filter.1 hx).2) hAB]
  congr 1 <;> ext x <;> have := hS' x <;>
    simp only [hs, arcGaps, mem_sdiff, mem_erase, mem_union, mem_insert, mem_singleton,
      mem_filter] <;> tauto

/-- **The sum for a base arc at the top is a determinant.** -/
theorem topSum_eq_det (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ)
    (p : Fin (n + 1)) :
    topSum w T p = (aboveProd w T : R) * (-1) ^ n *
      (withColumns (gapMatrix w T - 1) (Pi.single p.castSucc 1) (Pi.single p.succ 1)).det := by
  set N := gapMatrix w T
  set N' := withColumns N (Pi.single p.castSucc (1 : R)) (Pi.single p.succ 1) with hN'
  set d : Fin (n + 2) → R := fun g => if g = 0 ∨ g = Fin.last (n + 1) then 0 else -1 with hd
  have hY : withColumns (N - 1) (Pi.single p.castSucc (1 : R)) (Pi.single p.succ 1) =
      N' + diagonal d := by
    ext g c
    by_cases h0 : c = 0
    · subst h0
      rw [Matrix.add_apply, hN', withColumns_zero, withColumns_zero, diagonal_apply]
      split_ifs with hg <;> simp [hd, hg]
    · by_cases hl : c = Fin.last (n + 1)
      · subst hl
        rw [Matrix.add_apply, hN', withColumns_last, withColumns_last, diagonal_apply]
        split_ifs with hg <;> simp [hd, hg]
      · rw [Matrix.add_apply, hN', withColumns_of_ne _ _ _ h0 hl, withColumns_of_ne _ _ _ h0 hl,
          Matrix.sub_apply, diagonal_apply, one_apply]
        split_ifs with hg
        · simp [hd, hg, h0, hl, sub_eq_add_neg]
        · simp
  rw [hY, det_add_diagonal, ← sum_subset (subset_univ ((arcGaps p)ᶜ.powerset.image (arcGaps p ∪ ·)))
    fun s _ hs => ?_, sum_image, topSum, mul_sum]
  · refine sum_congr rfl fun S hS => ?_
    rw [mem_powerset] at hS
    have hdis : Disjoint S (arcGaps p) :=
      disjoint_left.2 fun x hx hx' => mem_compl.1 (hS hx) hx'
    have hd' : ∏ i ∈ (arcGaps p ∪ S)ᶜ, d i = (-1) ^ ((arcGaps p ∪ S)ᶜ).card := by
      rw [prod_congr rfl fun i hi => ?_, prod_const]
      simp only [compl_union, mem_inter, mem_compl, arcGaps, mem_insert, mem_singleton,
        not_or] at hi
      simp [hd, hi.1.1, hi.1.2.1]
    have hsz : (({p.castSucc, p.succ} : Finset (Fin (n + 2))) ∪ S).card =
        (({0, Fin.last (n + 1)} : Finset (Fin (n + 2))) ∪ S).card := by
      rw [card_union_of_disjoint, card_union_of_disjoint, card_pair, card_pair last_ne_zero'.symm]
      · intro e
        rw [Fin.ext_iff] at e
        simp at e
      · exact (hdis.symm.mono_left (by simp [arcGaps, insert_subset_iff]))
      · exact (hdis.symm.mono_left (by simp [arcGaps, insert_subset_iff]))
    rw [hd', hN', sortedMinor_withColumns N (gapMatrix_outer w T) p hdis,
      pathSum_eq_sortedMinor w T hsz, card_compl, Fintype.card_fin]
    have hle : (arcGaps p ∪ S).card ≤ n + 2 := by
      simpa using card_le_univ (arcGaps p ∪ S)
    have hpow : ((-1 : R)) ^ (n + 2 - (arcGaps p ∪ S).card) * (-1) ^ (arcGaps p ∪ S).card =
        (-1) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hle, pow_add, neg_one_sq, mul_one]
    have hsq : ((-1 : R)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-((aboveProd w T : R) * (-1) ^ n *
        sortedMinor N ({0, Fin.last (n + 1)} ∪ S) ({p.castSucc, p.succ} ∪ S))) * hpow -
      ((aboveProd w T : R) * sortedMinor N ({0, Fin.last (n + 1)} ∪ S)
        ({p.castSucc, p.succ} ∪ S)) * hsq
  · intro S hS S' hS' e
    simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hS hS'
    ext x
    have := congrArg (x ∈ ·) e
    simp only [mem_union, eq_iff_iff] at this
    constructor <;> intro hx
    · exact (this.1 (Or.inr hx)).resolve_left (mem_compl.1 (hS hx))
    · exact (this.2 (Or.inr hx)).resolve_left (mem_compl.1 (hS' hx))
  · -- the other principal minors vanish
    by_cases h : arcGaps p ⊆ s
    · exact absurd (mem_image.2 ⟨s \ arcGaps p, mem_powerset.2 fun x hx =>
        mem_compl.2 (mem_sdiff.1 hx).2, by rw [union_sdiff_of_subset h]⟩) hs
    obtain ⟨x, hx, hxs⟩ := not_subset.1 h
    by_cases h0 : (0 : Fin (n + 2)) ∈ s
    swap
    · rw [prod_eq_zero (mem_compl.2 h0) (by simp [hd]), zero_mul]
    by_cases hl : Fin.last (n + 1) ∈ s
    swap
    · rw [prod_eq_zero (mem_compl.2 hl) (by simp [hd]), zero_mul]
    simp only [arcGaps, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact absurd h0 hxs
    · exact absurd hl hxs
    · rw [sortedMinor_eq_zero_of_col N' h0 fun a ha => ?_, mul_zero]
      rw [hN', withColumns_zero, Pi.single_eq_of_ne (ne_of_mem_of_not_mem ha hxs)]
    · rw [sortedMinor_eq_zero_of_col N' hl fun a ha => ?_, mul_zero]
      rw [hN', withColumns_last, Pi.single_eq_of_ne (ne_of_mem_of_not_mem ha hxs)]

/-! ### Two covectors and the change of cut -/

/-- The matrix that adds multiples of the two outer columns to the others has determinant `1`. -/
theorem det_outerShear (K : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    (hout : ∀ g c, c = 0 ∨ c = Fin.last (n + 1) → K g c = if g = c then 1 else 0)
    (hin : ∀ g c, g ≠ 0 → g ≠ Fin.last (n + 1) → K g c = if g = c then 1 else 0) : K.det = 1 := by
  rw [twoBlockTriangular_det K (fun g => g = 0 ∨ g = Fin.last (n + 1)) fun i hi j hj => by
    rw [hout i j hj, if_neg]
    rintro rfl
    exact hi hj]
  rw [show toSquareBlockProp K _ = 1 from Matrix.ext fun i j => by
      rw [toSquareBlockProp, toBlock_apply, hout _ _ j.2, one_apply]
      exact if_congr Subtype.ext_iff.symm rfl rfl,
    show toSquareBlockProp K _ = 1 from Matrix.ext fun i j => by
      rw [toSquareBlockProp, toBlock_apply, hin _ _ (fun e => i.2 (Or.inl e))
        (fun e => i.2 (Or.inr e)),
        one_apply]
      exact if_congr Subtype.ext_iff.symm rfl rfl,
    det_one, det_one, one_mul]

/-- The determinant of the identity with two columns replaced. -/
theorem det_one_updateCol_updateCol {A B : Fin (n + 2)} (hAB : A ≠ B) (u v : Fin (n + 2) → R) :
    (((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R).updateCol A u).updateCol B v).det =
      u A * v B - v A * u B := by
  set M := ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R).updateCol A u).updateCol B v with hM
  rw [twoBlockTriangular_det' M (fun g => g = A ∨ g = B) fun i hi j hj => by
    rw [not_or] at hj
    rw [hM, updateCol_ne hj.2, updateCol_ne hj.1, one_apply_ne]
    rintro rfl
    exact hi.elim hj.1 hj.2]
  let e : Fin 2 ≃ {g : Fin (n + 2) // g = A ∨ g = B} := Equiv.ofBijective
    ![⟨A, Or.inl rfl⟩, ⟨B, Or.inr rfl⟩] ⟨fun i j h => by
      fin_cases i <;> fin_cases j <;> simp [Subtype.ext_iff, hAB, hAB.symm] at h ⊢, fun g => by
      obtain ⟨g, rfl | rfl⟩ := g
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩]⟩
  rw [show (toSquareBlockProp M fun g => g = A ∨ g = B).det = u A * v B - v A * u B from by
      have he0 : (e 0 : Fin (n + 2)) = A := rfl
      have he1 : (e 1 : Fin (n + 2)) = B := rfl
      rw [← det_submatrix_equiv_self e, det_fin_two]
      simp [toSquareBlockProp, toBlock_apply, he0, he1, hM, hAB],
    show toSquareBlockProp M _ = 1 from Matrix.ext fun i j => by
      have hj := not_or.1 j.2
      rw [toSquareBlockProp, toBlock_apply, hM, updateCol_ne hj.2, updateCol_ne hj.1, one_apply,
        one_apply]
      exact if_congr Subtype.ext_iff.symm rfl rfl,
    det_one, mul_one]

/-- The alternating form of two covectors. -/
def covectorForm (v w r s : Fin (n + 2) → R) : R :=
  (v ⬝ᵥ r) * (w ⬝ᵥ s) - (v ⬝ᵥ s) * (w ⬝ᵥ r)

/-- **With two covectors in the left kernel the replaced columns count by their form.** -/
theorem det_withColumns_mul (X : Matrix (Fin (n + 2)) (Fin (n + 2)) R) {v w : Fin (n + 2) → R}
    (hv : ∀ c, c ≠ 0 → c ≠ Fin.last (n + 1) → (v ᵥ* X) c = 0)
    (hw : ∀ c, c ≠ 0 → c ≠ Fin.last (n + 1) → (w ᵥ* X) c = 0) {A B : Fin (n + 2)} (hAB : A ≠ B)
    (r s : Fin (n + 2) → R) :
    (withColumns X r s).det * covectorForm v w (Pi.single A 1) (Pi.single B 1) =
      (withColumns X (Pi.single A 1) (Pi.single B 1)).det * covectorForm v w r s := by
  set Q : Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
    (((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R).updateCol A v).updateCol B w)ᵀ with hQ
  have hQA : ∀ c, Q A c = v c := fun c => by
    rw [hQ, transpose_apply, updateCol_ne hAB, updateCol_self]
  have hQB : ∀ c, Q B c = w c := fun c => by rw [hQ, transpose_apply, updateCol_self]
  have hQg : ∀ g, g ≠ A → g ≠ B → ∀ c, Q g c = if c = g then 1 else 0 := fun g hA hB c => by
    rw [hQ, transpose_apply, updateCol_ne hB, updateCol_ne hA, one_apply]
  have hdetQ : Q.det = covectorForm v w (Pi.single A 1) (Pi.single B 1) := by
    rw [hQ, det_transpose, det_one_updateCol_updateCol hAB, covectorForm]
    simp only [dotProduct_single, mul_one]
    ring
  have hQmul : ∀ (u : Fin (n + 2) → R), (Q *ᵥ u) A = v ⬝ᵥ u ∧ (Q *ᵥ u) B = w ⬝ᵥ u ∧
      ∀ g, g ≠ A → g ≠ B → (Q *ᵥ u) g = u g := fun u =>
    ⟨by simp [mulVec, dotProduct, hQA], by simp [mulVec, dotProduct, hQB],
      fun g h1 h2 => by simp [mulVec, dotProduct, hQg g h1 h2]⟩
  -- `W` is the matrix without the rows `A` and `B` off the two outer columns
  set W : Matrix (Fin (n + 2)) (Fin (n + 2)) R := withColumns
    (of fun g c => if g = A ∨ g = B then 0 else X g c) (Pi.single A 1) (Pi.single B 1) with hW
  set L := ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) R).updateCol A (Q *ᵥ r)).updateCol B (Q *ᵥ s)
    with hL
  have hLcol : ∀ g c, c ≠ A → c ≠ B → L g c = if g = c then 1 else 0 := fun g c h1 h2 => by
    rw [hL, updateCol_ne h2, updateCol_ne h1, one_apply]
  have hQY : Q * withColumns X r s = L * W := by
    ext g c
    by_cases h0 : c = 0
    · subst h0
      rw [mul_apply, mul_apply]
      simp only [withColumns_zero, hW, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', mem_univ, if_true, hL, updateCol_ne hAB, updateCol_self]
      rfl
    by_cases hl : c = Fin.last (n + 1)
    · subst hl
      rw [mul_apply, mul_apply]
      simp only [withColumns_last, hW, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', mem_univ, if_true, hL, updateCol_self]
      rfl
    have lhs : (Q * withColumns X r s) g c = (Q *ᵥ fun i => X i c) g := by
      simp [mul_apply, mulVec, dotProduct, withColumns_of_ne _ _ _ h0 hl]
    have rhs : (L * W) g c = if g = A ∨ g = B then 0 else X g c := by
      rw [mul_apply, sum_eq_single g]
      · rw [hW, withColumns_of_ne _ _ _ h0 hl, of_apply]
        split_ifs with hg
        · rw [mul_zero]
        · rw [hLcol g g (fun e => hg (Or.inl e)) (fun e => hg (Or.inr e)), if_pos rfl, one_mul]
      · intro i _ hi
        rw [hW, withColumns_of_ne _ _ _ h0 hl, of_apply]
        split_ifs with hg
        · rw [mul_zero]
        · rw [hLcol g i (fun e => hg (Or.inl e)) (fun e => hg (Or.inr e)), if_neg hi.symm, zero_mul]
      · simp
    rw [lhs, rhs]
    split_ifs with hg
    · rcases hg with rfl | rfl
      exacts [(hQmul _).1.trans (hv c h0 hl), (hQmul _).2.1.trans (hw c h0 hl)]
    · exact (hQmul _).2.2 g (fun e => hg (Or.inl e)) (fun e => hg (Or.inr e))
  have hWZ : W.det = (withColumns X (Pi.single A (1 : R)) (Pi.single B 1)).det := by
    set K : Matrix (Fin (n + 2)) (Fin (n + 2)) R := of fun g c =>
      if c = 0 ∨ c = Fin.last (n + 1) then (if g = c then 1 else 0) else
        if g = c then 1 else if g = 0 then X A c else if g = Fin.last (n + 1) then X B c else 0
      with hK
    have hWK : W * K = withColumns X (Pi.single A 1) (Pi.single B 1) := by
      ext g c
      rw [mul_apply]
      by_cases hc : c = 0 ∨ c = Fin.last (n + 1)
      · rw [sum_eq_single c]
        · rcases hc with rfl | rfl <;> simp [hK, hW, withColumns_zero, withColumns_last]
        · intro i _ hi
          simp [hK, hc, hi]
        · simp
      · rw [not_or] at hc
        rw [withColumns_of_ne _ _ _ hc.1 hc.2,
          ← sum_subset (subset_univ {c, (0 : Fin (n + 2)), Fin.last (n + 1)}) fun i _ hi => by
            simp only [mem_insert, mem_singleton, not_or] at hi
            simp [hK, hc.1, hc.2, hi.1, hi.2.1, hi.2.2],
          sum_insert (by simp [hc.1, hc.2]), sum_insert (by simp [last_ne_zero'.symm]),
          sum_singleton]
        simp only [hK, hW, of_apply, withColumns_zero, withColumns_last,
          withColumns_of_ne _ _ _ hc.1 hc.2, hc.1, hc.2, Ne.symm hc.1, Ne.symm hc.2, last_ne_zero',
          if_false, if_true, or_self, Pi.single_apply]
        by_cases hA : g = A
        · subst hA; simp [hAB]
        by_cases hB : g = B
        · subst hB; simp [hAB.symm]
        simp [hA, hB]
    rw [← hWK, det_mul, det_outerShear K (fun g c hc => by simp [hK, hc]) fun g c h1 h2 => by
      by_cases hgc : g = c
      · subst hgc; simp [hK, h1, h2]
      · simp [hK, hgc, h1, h2], mul_one]
  have h := congrArg Matrix.det hQY
  rw [det_mul, det_mul, hdetQ, hWZ, hL, det_one_updateCol_updateCol hAB, (hQmul r).1,
    (hQmul r).2.1, (hQmul s).1, (hQmul s).2.1] at h
  rw [mul_comm, h, covectorForm]
  ring

/-- **Conjugation by a matrix that fixes the outer gaps keeps the determinant.** -/
theorem det_withColumns_conj {X X' P : Matrix (Fin (n + 2)) (Fin (n + 2)) R}
    (hP : ∀ g c, c = 0 ∨ c = Fin.last (n + 1) → P g c = if g = c then 1 else 0)
    (hdet : IsUnit P.det) (hX' : ∀ g c, c = 0 ∨ c = Fin.last (n + 1) → X' g c = 0)
    (hcomm : X' * P = P * X) (r s : Fin (n + 2) → R) :
    (withColumns X' (P *ᵥ r) (P *ᵥ s)).det = (withColumns X r s).det := by
  set P' : Matrix (Fin (n + 2)) (Fin (n + 2)) R := of fun g c =>
    if c = 0 ∨ c = Fin.last (n + 1) then (if g = c then 1 else 0)
    else if g = 0 ∨ g = Fin.last (n + 1) then 0 else P g c with hP'
  set K : Matrix (Fin (n + 2)) (Fin (n + 2)) R := of fun g c =>
    if c = 0 ∨ c = Fin.last (n + 1) then (if g = c then 1 else 0)
    else if g = 0 ∨ g = Fin.last (n + 1) then P g c else (if g = c then 1 else 0) with hK
  have hPK : P' * K = P := by
    ext g c
    rw [mul_apply]
    by_cases hc : c = 0 ∨ c = Fin.last (n + 1)
    · rw [sum_eq_single c]
      · simp [hP', hK, hc, hP g c hc]
      · intro i _ hi
        simp [hK, hc, hi]
      · simp
    · rw [not_or] at hc
      rw [← sum_subset (subset_univ {c, (0 : Fin (n + 2)), Fin.last (n + 1)}) fun i _ hi => by
            simp only [mem_insert, mem_singleton, not_or] at hi
            simp [hK, hc.1, hc.2, hi.1, hi.2.1, hi.2.2],
          sum_insert (by simp [hc.1, hc.2]), sum_insert (by simp [last_ne_zero'.symm]),
          sum_singleton]
      by_cases h0 : g = 0
      · subst h0; simp [hP', hK, hc.1, hc.2, last_ne_zero'.symm]
      by_cases hl : g = Fin.last (n + 1)
      · subst hl; simp [hP', hK, hc.1, hc.2]
      simp [hP', hK, hc.1, hc.2, h0, hl]
  have hPdet : P'.det = P.det := by
    rw [← hPK, det_mul, det_outerShear K (fun g c hc => by simp [hK, hc]) fun g c h1 h2 => by
      by_cases hc : c = 0 ∨ c = Fin.last (n + 1) <;> simp [hK, hc, h1, h2], mul_one]
  have hYP : withColumns X' (P *ᵥ r) (P *ᵥ s) * P' = P * withColumns X r s := by
    ext g c
    rw [mul_apply, mul_apply]
    by_cases h0 : c = 0
    · subst h0
      simp [hP', withColumns_zero, mulVec, dotProduct]
    by_cases hl : c = Fin.last (n + 1)
    · subst hl
      simp [hP', withColumns_last, mulVec, dotProduct]
    simp only [withColumns_of_ne _ _ _ h0 hl]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (congrFun (congrFun hcomm g) c)
    by_cases hi : i = 0 ∨ i = Fin.last (n + 1)
    · simp [hP', hi, h0, hl, hX' g i hi]
    · rw [not_or] at hi
      simp [hP', hi.1, hi.2, h0, hl, withColumns_of_ne _ _ _ hi.1 hi.2]
  have h := congrArg Matrix.det hYP
  rw [det_mul, det_mul, hPdet, mul_comm] at h
  exact hdet.mul_left_cancel h

/-- The products of the colours to the left of the gaps. -/
def leftProd (T : Fin (n + 1) → Rˣ) : Fin (n + 2) → R :=
  fun g => ((∏ q ∈ univ.filter fun q : Fin (n + 1) => q.castSucc < g, T q : Rˣ) : R)

/-- Crossing a strand multiplies by its colour. -/
theorem leftProd_succ (T : Fin (n + 1) → Rˣ) (p : Fin (n + 1)) :
    leftProd T p.succ = leftProd T p.castSucc * (T p : R) := by
  simp only [leftProd]
  rw [← Units.val_mul, mul_comm _ (T p),
    ← prod_insert (s := univ.filter fun q : Fin (n + 1) => q.castSucc < p.castSucc) (a := p)
      (by simp)]
  congr 2
  ext q
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def, Fin.ext_iff,
    Fin.val_castSucc, Fin.val_succ]
  omega

/-- A gap other than that of a letter is the same above and below it. -/
theorem leftProd_coloursBelow (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ)
    {g : Fin (n + 2)} (hg : g ≠ midGap a.1) : leftProd (coloursBelow a T) g = leftProd T g := by
  rw [leftProd, leftProd]
  refine congrArg _ (prod_equiv (Equiv.swap (Burau.lo a.1) (Burau.hi a.1)) (fun q => ?_)
    fun q _ => rfl)
  have hv : g.val ≠ a.1.val + 1 := fun h => hg (Fin.ext h)
  simp only [mem_filter, mem_univ, true_and, Fin.lt_def, Fin.val_castSucc, Equiv.swap_apply_def]
  split_ifs with h1 h2 <;> simp [Burau.lo, Burau.hi, Fin.ext_iff] at * <;> omega

/-- Two covectors of this kind are carried along a letter. -/
theorem leftProd_vecMul_gapLetter (a : Fin (n + 1 - 1) × Bool) (T : Fin (n + 1) → Rˣ) :
    leftProd (coloursBelow a T) ᵥ* gapLetter a T = leftProd T ∧
      leftProd (coloursBelow a T)⁻¹ ᵥ* gapLetter a T = leftProd T⁻¹ := by
  have h3 : cornerGap a.1 3 = (Burau.lo a.1).castSucc := Fin.ext rfl
  have hm : midGap a.1 = (Burau.lo a.1).succ := Fin.ext rfl
  have hm' : midGap a.1 = (Burau.hi a.1).castSucc := Fin.ext rfl
  have h1 : cornerGap a.1 1 = (Burau.hi a.1).succ := Fin.ext rfl
  have hne : cornerGap a.1 3 ≠ midGap a.1 :=
    fun e => by simpa [midGap, (cornerGap_val a.1).2.1] using congrArg Fin.val e
  have key : ∀ U : Fin (n + 1) → Rˣ, ∀ c : Fin (n + 2), c ≠ midGap a.1 →
      (leftProd (coloursBelow a U) ᵥ* gapLetter a T) c = leftProd U c := fun U c hc => by
    rw [← leftProd_coloursBelow a U hc, vecMul, dotProduct]
    simp [gapLetter, updateCol_ne hc, one_apply]
  have hinv : (coloursBelow a T)⁻¹ = coloursBelow a T⁻¹ := rfl
  have mid : ∀ U : Fin (n + 1) → Rˣ,
      (leftProd (coloursBelow a U) ᵥ* gapLetter a T) (midGap a.1) =
        ((aboveUnit a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)))⁻¹ : Rˣ) *
          (cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 0 *
              (leftProd U (cornerGap a.1 3) * (U (Burau.hi a.1) : R)) +
            cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 3 *
              leftProd U (cornerGap a.1 3) +
            cornerWeight a.2 (T (Burau.lo a.1)) (T (Burau.hi a.1)) 1 *
              (leftProd U (cornerGap a.1 3) * (U (Burau.hi a.1) : R) *
                (U (Burau.lo a.1) : R))) := fun U => by
    have e1 := leftProd_coloursBelow a U hne
    have e2 : leftProd (coloursBelow a U) (midGap a.1) =
        leftProd U (cornerGap a.1 3) * (U (Burau.hi a.1) : R) := by
      rw [hm, leftProd_succ, ← h3, e1]
      simp [coloursBelow]
    have e3 : leftProd (coloursBelow a U) (cornerGap a.1 1) =
        leftProd U (cornerGap a.1 3) * (U (Burau.hi a.1) : R) * (U (Burau.lo a.1) : R) := by
      rw [h1, leftProd_succ, ← hm', e2]
      simp [coloursBelow]
    rw [vecMul, dotProduct]
    simp only [gapLetter, updateCol_self, gapColumn, mul_add, sum_add_distrib, Pi.single_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true, e1, e2, e3]
    ring
  constructor <;> funext c <;> by_cases hc : c = midGap a.1
  · subst hc
    rw [mid, hm, leftProd_succ, ← h3]
    obtain ⟨i, b⟩ := a
    cases b <;> simp [aboveUnit, cornerWeight, show (3 : ZMod 4) ≠ 0 from by decide,
      show (3 : ZMod 4) ≠ 1 from by decide, show (3 : ZMod 4) ≠ 2 from by decide,
      show (1 : ZMod 4) ≠ 0 from by decide] <;>
      [linear_combination ((T (Burau.lo i) : R) * (T (Burau.hi i) : R) ^ 2 *
            leftProd T (cornerGap i 3)) * Units.inv_mul (T (Burau.lo i));
        linear_combination (leftProd T (cornerGap i 3) * (T (Burau.lo i) : R)) *
          Units.inv_mul (T (Burau.hi i))]
  · exact key T c hc
  · subst hc
    rw [hinv, mid, hm, leftProd_succ, ← h3, Pi.inv_apply, Pi.inv_apply]
    obtain ⟨i, b⟩ := a
    cases b <;> simp [aboveUnit, cornerWeight, show (3 : ZMod 4) ≠ 0 from by decide,
      show (3 : ZMod 4) ≠ 1 from by decide, show (3 : ZMod 4) ≠ 2 from by decide,
      show (1 : ZMod 4) ≠ 0 from by decide] <;>
      [linear_combination (((T (Burau.lo i))⁻¹ : Rˣ) - (T (Burau.lo i) : R)) *
            leftProd T⁻¹ (cornerGap i 3) * Units.inv_mul (T (Burau.hi i)) +
          ((T (Burau.hi i) : R) * leftProd T⁻¹ (cornerGap i 3) * ((T (Burau.hi i))⁻¹ : Rˣ) *
            ((T (Burau.lo i))⁻¹ : Rˣ)) * Units.inv_mul (T (Burau.lo i));
        linear_combination (leftProd T⁻¹ (cornerGap i 3) * ((T (Burau.lo i))⁻¹ : Rˣ)) *
          Units.inv_mul (T (Burau.hi i))]
  · rw [hinv]
    exact key T⁻¹ c hc

/-- Two covectors of this kind are carried along a word. -/
theorem leftProd_vecMul_gapMatrix : ∀ (w : List (Fin (n + 1 - 1) × Bool))
    (T : Fin (n + 1) → Rˣ), leftProd (coloursAfter w T) ᵥ* gapMatrix w T = leftProd T ∧
      leftProd (coloursAfter w T)⁻¹ ᵥ* gapMatrix w T = leftProd T⁻¹
  | [], T => by simp [coloursAfter, gapMatrix]
  | a :: w, T => by
    obtain ⟨h1, h2⟩ := leftProd_vecMul_gapMatrix w (coloursBelow a T)
    obtain ⟨k1, k2⟩ := leftProd_vecMul_gapLetter a T
    simp only [coloursAfter, gapMatrix, ← vecMul_vecMul, h1, h2, k1, k2, and_self]

/-- The colours below a concatenation. -/
theorem coloursAfter_append : ∀ (u v : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ),
    coloursAfter (u ++ v) T = coloursAfter v (coloursAfter u T)
  | [], _, _ => rfl
  | _ :: u, v, _ => coloursAfter_append u v _

/-- The gap matrix of a concatenation. -/
theorem gapMatrix_append : ∀ (u v : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ),
    gapMatrix (u ++ v) T = gapMatrix v (coloursAfter u T) * gapMatrix u T
  | [], v, T => (Matrix.mul_one _).symm
  | a :: u, v, T => by
    rw [List.cons_append, gapMatrix, gapMatrix_append u v, gapMatrix, coloursAfter,
      Matrix.mul_assoc]

/-- The product of the weights above the crossings of a concatenation. -/
theorem aboveProd_append : ∀ (u v : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ),
    aboveProd (u ++ v) T = aboveProd u T * aboveProd v (coloursAfter u T)
  | [], _, _ => (one_mul _).symm
  | a :: u, v, T => by
    rw [List.cons_append, aboveProd, aboveProd_append u v, aboveProd, coloursAfter, mul_assoc]

/-- The form of the two covectors at the two gaps along a strand. -/
theorem covectorForm_strand (T : Fin (n + 1) → Rˣ) (p : Fin (n + 1)) :
    covectorForm (leftProd T) (leftProd T⁻¹) (Pi.single p.castSucc 1) (Pi.single p.succ 1) =
      ((T p)⁻¹ : Rˣ) - (T p : R) := by
  have h : leftProd T p.castSucc * leftProd T⁻¹ p.castSucc = 1 := by
    simp [leftProd]
  rw [covectorForm]
  simp only [dotProduct_single, mul_one, leftProd_succ, Pi.inv_apply]
  linear_combination (((T p)⁻¹ : Rˣ) - (T p : R)) * h

/-- **The sums at all strands and cuts are proportional to `x - x⁻¹`.** -/
theorem topSum_cut_mul (u v : List (Fin (n + 1 - 1) × Bool)) {T : Fin (n + 1) → Rˣ}
    (hT : coloursAfter (u ++ v) T = T) (p : Fin (n + 1)) :
    topSum (v ++ u) (coloursAfter u T) p *
        ((T (Fin.last n) : R) - ((T (Fin.last n))⁻¹ : Rˣ)) =
      topSum (u ++ v) T (Fin.last n) *
        ((coloursAfter u T p : R) - ((coloursAfter u T p)⁻¹ : Rˣ)) := by
  set T' := coloursAfter u T with hT'
  have hT2 : coloursAfter v T' = T := by rw [hT', ← coloursAfter_append, hT]
  set P := gapMatrix u T with hP
  set X := gapMatrix (u ++ v) T - 1 with hX
  set X' := gapMatrix (v ++ u) T' - 1 with hX'
  have hdet := isUnit_det_gapMatrix u T
  have hcomm : X' * P = P * X := by
    rw [hX', hX, gapMatrix_append, gapMatrix_append, hT2, ← hT', hP, sub_mul, mul_sub, one_mul,
      mul_one, Matrix.mul_assoc]
  have hconj := det_withColumns_conj (gapMatrix_outer u T) hdet
    (fun g c hc => by rw [hX', Matrix.sub_apply, gapMatrix_outer _ _ g c hc, one_apply,
      sub_self]) hcomm
    (P⁻¹ *ᵥ Pi.single p.castSucc 1) (P⁻¹ *ᵥ Pi.single p.succ 1)
  rw [mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec, one_mulVec] at hconj
  obtain ⟨k1, k2⟩ := leftProd_vecMul_gapMatrix (u ++ v) T
  rw [hT] at k1 k2
  have hker := det_withColumns_mul X (v := leftProd T) (w := leftProd T⁻¹)
    (fun c _ _ => by rw [hX, vecMul_sub, k1, vecMul_one, sub_self, Pi.zero_apply])
    (fun c _ _ => by rw [hX, vecMul_sub, k2, vecMul_one, sub_self, Pi.zero_apply])
    (Fin.castSucc_lt_succ (i := Fin.last n)).ne
    (P⁻¹ *ᵥ Pi.single p.castSucc 1) (P⁻¹ *ᵥ Pi.single p.succ 1)
  obtain ⟨j1, j2⟩ := leftProd_vecMul_gapMatrix u T
  have hform : covectorForm (leftProd T) (leftProd T⁻¹) (P⁻¹ *ᵥ Pi.single p.castSucc 1)
      (P⁻¹ *ᵥ Pi.single p.succ 1) = covectorForm (leftProd T') (leftProd T'⁻¹)
        (Pi.single p.castSucc 1) (Pi.single p.succ 1) := by
    have e1 : ∀ r, leftProd T ⬝ᵥ (P⁻¹ *ᵥ r) = leftProd T' ⬝ᵥ r := fun r => by
      rw [dotProduct_mulVec, ← j1, vecMul_vecMul, hP, mul_nonsing_inv _ hdet, vecMul_one, hT']
    have e2 : ∀ r, leftProd T⁻¹ ⬝ᵥ (P⁻¹ *ᵥ r) = leftProd T'⁻¹ ⬝ᵥ r := fun r => by
      rw [dotProduct_mulVec, ← j2, vecMul_vecMul, hP, mul_nonsing_inv _ hdet, vecMul_one, hT']
    simp only [covectorForm, e1, e2]
  rw [hform, covectorForm_strand, covectorForm_strand, ← hconj] at hker
  rw [topSum_eq_det, topSum_eq_det, ← hX, ← hX', aboveProd_append, aboveProd_append, hT2,
    Units.val_mul, Units.val_mul, ← hT']
  linear_combination (-((aboveProd u T : R) * (aboveProd v T' : R) * (-1) ^ n)) * hker

end Lescop
