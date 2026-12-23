/-
The Euler series of a braid closed against a symmetrizer on its first strands.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.FurtherTheory.KRSSEuler.BlockEuler
import Canon.Lemmas.FurtherTheory.KRSSInvariance.MarkovStep
import Canon.Lemmas.FoamCategories.KRSS.Curl
import Canon.Lemmas.FoamCategories.KRSS.Unknot
import Canon.Lemmas.Soergel.Symmetrizer.WordAction

/-!
# The Euler series of a braid with a symmetrizer

For a family of symmetrizers `K` and a braid on `N ≥ r` strands, the Euler series of the reduced
block homology of the Rouquier complex times `K r` on the first strands satisfies the skein
relation, changes by a monomial at a stabilisation, also of a product, and on `r` strands is a
monomial.

## Main definitions

* `FurtherTheory.KRSSEuler.braidTerm`, `FurtherTheory.KRSSEuler.braidSeries`: the complex of a
  word and the series of a braid.

## Main results

* `FurtherTheory.KRSSEuler.braidSeries_skein`, `FurtherTheory.KRSSEuler.braidSeries_markov_pos`,
  `FurtherTheory.KRSSEuler.braidSeries_markov_neg`, `FurtherTheory.KRSSEuler.braidSeries_block`.
-/

noncomputable section

namespace FurtherTheory.KRSSEuler

open Soergel Soergel.BimoduleComplex KnotsQuivers FoamCat Module Braid
open LaurentPolynomial (T)

variable (K : (l : ℕ) → BimoduleComplex ℚ l) (r : ℕ)

/-- The complex of a word times the symmetrizer on the first strands. -/
def braidTerm (N : ℕ) (w : List (Fin (N - 1) × Bool)) : BimoduleComplex ℚ N :=
  (rouquierEH ℚ N w).tensor ((K r).extendTo N)

/-- The series of a braid with the symmetrizer on the first strands. -/
def braidSeries {N : ℕ} (y : BraidGroup N) : LaurentSeries (LaurentPolynomial ℤ) :=
  blockEuler (braidTerm K r N (exists_mk_eq y).choose) r

variable {K r}

/-- The series at the braid of a word. -/
theorem braidSeries_mk {N : ℕ} (w : List (Fin (N - 1) × Bool)) :
    braidSeries K r (BraidGroup.mk N (FreeGroup.mk w)) = blockEuler (braidTerm K r N w) r :=
  blockEuler_eq_of_htpyEquiv ((rouquierEH_htpyEquiv_of_mk_eq ℚ N _ w
    (exists_mk_eq (BraidGroup.mk N (FreeGroup.mk w))).choose_spec).tensor (HtpyEquiv.refl _))

/-- The complex of a word is homotopy equivalent to the model of the word on a model of the
symmetrizer. -/
theorem htpyEquiv_braidTerm_modelOn {N : ℕ} {X : BimoduleComplex ℚ N}
    (e : HtpyEquiv ((K r).extendTo N) X) (w : List (Fin (N - 1) × Bool)) :
    HtpyEquiv (braidTerm K r N w) (modelOn w X) := by
  induction w with
  | nil => exact (HtpyEquiv.leftUnit _).trans e
  | cons l w ih =>
    obtain ⟨i, b⟩ := l
    cases b
    · exact (HtpyEquiv.assoc _ _ _).trans (htpyEquiv_negativeEH_tensor_of i ih)
    · exact (HtpyEquiv.assoc _ _ _).trans (htpyEquiv_positiveEH_tensor_of i ih)

/-- The complex of a concatenation. -/
theorem htpyEquiv_braidTerm_append {N : ℕ} {u v : List (Fin (N - 1) × Bool)} :
    HtpyEquiv (braidTerm K r N (u ++ v)) ((rouquierEH ℚ N u).tensor (braidTerm K r N v)) :=
  ((htpyEquiv_rouquierEH_append u v).tensor (HtpyEquiv.refl _)).trans (HtpyEquiv.assoc _ _ _)

section Skein

/-- **The skein relation.** -/
theorem braidSeries_skein (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r) {N : ℕ} (hN : r ≤ N)
    (x y : BraidGroup N) (i : Fin (N - 1)) :
    braidSeries K r (x * BraidGroup.σ i * y) - braidSeries K r (x * (BraidGroup.σ i)⁻¹ * y) =
      (HahnSeries.single 1 (1 : LaurentPolynomial ℤ) - HahnSeries.single (-1) 1) *
        braidSeries K r (x * y) := by
  obtain ⟨X, c, e, hX⟩ := exists_pieceBound_extendTo hK hr hN
  obtain ⟨wx, rfl⟩ := exists_mk_eq x
  obtain ⟨wy, rfl⟩ := exists_mk_eq y
  have e1 : BraidGroup.mk N (FreeGroup.mk wx) * BraidGroup.σ i *
      BraidGroup.mk N (FreeGroup.mk wy) =
      BraidGroup.mk N (FreeGroup.mk (wx ++ (i, true) :: wy)) := by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
      mul_assoc]
    rfl
  have e2 : BraidGroup.mk N (FreeGroup.mk wx) * (BraidGroup.σ i)⁻¹ *
      BraidGroup.mk N (FreeGroup.mk wy) =
      BraidGroup.mk N (FreeGroup.mk (wx ++ (i, false) :: wy)) := by
    rw [← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul,
      mul_assoc, show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv]
    rfl
  have e3 : BraidGroup.mk N (FreeGroup.mk wx) * BraidGroup.mk N (FreeGroup.mk wy) =
      BraidGroup.mk N (FreeGroup.mk (wx ++ wy)) := by
    rw [← FreeGroup.mul_mk, map_mul]
  rw [e1, e2, e3, braidSeries_mk, braidSeries_mk, braidSeries_mk,
    blockEuler_eq_of_htpyEquiv (htpyEquiv_braidTerm_modelOn e _),
    blockEuler_eq_of_htpyEquiv (htpyEquiv_braidTerm_modelOn e _),
    blockEuler_eq_of_htpyEquiv (htpyEquiv_braidTerm_modelOn e _),
    modelOn_append, modelOn_append, modelOn_append, modelOn_cons_true, modelOn_cons_false]
  set Z := modelOn wy X
  have hZ : PieceBound Z (c + wy.length) := hX.modelOn wy
  have hB : PieceBound (Bfun (lo N i) (hi N i) Z) (c + wy.length + 1) := hZ.bfun _ _
  rw [blockEuler_grSum ((GrSum.ofFp (lo N i) (hi N i) Z).modelOn wx) ((hZ.Fp _ _).modelOn wx)
      (hB.modelOn wx) (hZ.modelOn wx),
    blockEuler_grSum ((GrSum.ofFm (lo N i) (hi N i) Z).modelOn wx) ((hZ.Fm _ _).modelOn wx)
      (hZ.modelOn wx) (hB.modelOn wx)]
  simp [Int.negOnePow_neg, sub_mul]
  ring

end Skein

section Markov

variable {m : ℕ}

/-- A word on old strands on a complex with a variable added. -/
theorem htpyEquiv_rouquierEH_map (w : List (Fin (m + 1 - 1) × Bool)) :
    HtpyEquiv (rouquierEH ℚ (m + 2) (w.map fun x => (⟨x.1.val, by omega⟩, x.2)))
      (rouquierEH ℚ (m + 1) w).extend :=
  htpyEquiv_rouquierEH_map_extend ℚ (m + 1) w

/-- The word `u σ^± v` on one more strand. -/
def middleWord (u v : List (Fin (m + 1 - 1) × Bool)) (b : Bool) : List (Fin (m + 2 - 1) × Bool) :=
  u.map (fun x => (⟨x.1.val, by omega⟩, x.2)) ++
    (⟨m, by omega⟩, b) :: v.map (fun x => (⟨x.1.val, by omega⟩, x.2))

/-- The complex of a product with a last crossing in the middle. -/
theorem htpyEquiv_braidTerm_middle (hN : r ≤ m + 1) (u v : List (Fin (m + 1 - 1) × Bool))
    (b : Bool) :
    HtpyEquiv
      (braidTerm K r (m + 2) (middleWord u v b))
      ((rouquierEH ℚ (m + 1) u).extend.tensor
        (if b then Fp (Fin.last m).castSucc (Fin.last (m + 1)) (braidTerm K r (m + 1) v).extend
          else Fm (Fin.last m).castSucc (Fin.last (m + 1)) (braidTerm K r (m + 1) v).extend)) := by
  have hv : HtpyEquiv
      ((rouquierEH ℚ (m + 2)
        (v.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 2 - 1)), x.2))).tensor
          ((K r).extendTo (m + 2)))
      (braidTerm K r (m + 1) v).extend := by
    rw [extendTo_succ (K r) hN]
    exact ((htpyEquiv_rouquierEH_map v).tensor (HtpyEquiv.refl _)).trans
      (HtpyEquiv.extend_tensor _ _).symm
  refine (((htpyEquiv_rouquierEH_append _ _).tensor (HtpyEquiv.refl _)).trans
    (HtpyEquiv.assoc _ _ _)).trans ((htpyEquiv_rouquierEH_map u).tensor ?_)
  cases b
  · exact (HtpyEquiv.assoc _ _ _).trans (htpyEquiv_negativeEH_tensor_of _ hv)
  · exact (HtpyEquiv.assoc _ _ _).trans (htpyEquiv_positiveEH_tensor_of _ hv)

/-- The word of a product with a last crossing in the middle. -/
theorem inclSucc_mul_last (u v : List (Fin (m + 1 - 1) × Bool)) (b : Bool) :
    BraidGroup.inclSucc (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk u)) *
        (cond b (BraidGroup.σ (n := m + 2) (Fin.last m))
          (BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹) *
        BraidGroup.inclSucc (m + 1) (BraidGroup.mk (m + 1) (FreeGroup.mk v)) =
      BraidGroup.mk (m + 2) (FreeGroup.mk (middleWord u v b)) := by
  rw [middleWord]
  rw [BraidGroup.inclSucc_mk, BraidGroup.inclSucc_mk, FreeGroup.map.mk, FreeGroup.map.mk,
    ← List.singleton_append, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul, mul_assoc]
  cases b <;> rfl

/-- **A positive stabilisation** in the middle of a product. -/
theorem braidSeries_markov_pos (hr : 1 ≤ r) (hN : r ≤ m + 1) (x y : BraidGroup (m + 1)) :
    braidSeries K r (BraidGroup.inclSucc (m + 1) x * BraidGroup.σ (n := m + 2) (Fin.last m) *
        BraidGroup.inclSucc (m + 1) y) =
      HahnSeries.single (-1) (-1 : LaurentPolynomial ℤ) * braidSeries K r (x * y) := by
  obtain ⟨u, rfl⟩ := exists_mk_eq x
  obtain ⟨v, rfl⟩ := exists_mk_eq y
  rw [show BraidGroup.σ (n := m + 2) (Fin.last m) =
      cond true (BraidGroup.σ (n := m + 2) (Fin.last m))
      (BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹ from rfl, inclSucc_mul_last, braidSeries_mk,
    ← map_mul, FreeGroup.mul_mk, braidSeries_mk,
    blockEuler_eq_of_htpyEquiv (htpyEquiv_braidTerm_middle hN u v true), if_pos rfl]
  have e := blockEuler_of_finrank_eq (r := r) 1 0 (-1) fun a j b => by
    obtain ⟨e⟩ := nonempty_reducedBlockHomology_tensor_Fp_extend (rouquierEH ℚ (m + 1) u)
      (braidTerm K r (m + 1) v) (Fin.last m) (rightFree_rouquierEH u) hr hN a j b
    rw [add_zero, ← sub_eq_add_neg]
    exact e.finrank_eq
  rw [e, blockEuler_eq_of_htpyEquiv (htpyEquiv_braidTerm_append (u := u) (v := v))]
  simp [Int.negOnePow_neg]

/-- **A negative stabilisation** in the middle of a product. -/
theorem braidSeries_markov_neg (hr : 1 ≤ r) (hN : r ≤ m + 1) (x y : BraidGroup (m + 1)) :
    braidSeries K r (BraidGroup.inclSucc (m + 1) x * (BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹ *
        BraidGroup.inclSucc (m + 1) y) =
      HahnSeries.single (-1) (-(T (-2)) : LaurentPolynomial ℤ) * braidSeries K r (x * y) := by
  obtain ⟨u, rfl⟩ := exists_mk_eq x
  obtain ⟨v, rfl⟩ := exists_mk_eq y
  rw [show (BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹ =
      cond false (BraidGroup.σ (n := m + 2) (Fin.last m))
        (BraidGroup.σ (n := m + 2) (Fin.last m))⁻¹ from rfl, inclSucc_mul_last, braidSeries_mk,
    ← map_mul, FreeGroup.mul_mk, braidSeries_mk,
    blockEuler_eq_of_htpyEquiv (htpyEquiv_braidTerm_middle hN u v false),
    if_neg Bool.false_ne_true]
  have e := blockEuler_of_finrank_eq (r := r) 3 (-1) 0 fun a j b => by
    obtain ⟨e⟩ := nonempty_reducedBlockHomology_tensor_Fm_extend (rouquierEH ℚ (m + 1) u)
      (braidTerm K r (m + 1) v) (Fin.last m) (rightFree_rouquierEH u) hr hN a j b
    rw [add_zero, ← sub_eq_add_neg]
    exact e.finrank_eq
  rw [e, blockEuler_eq_of_htpyEquiv (htpyEquiv_braidTerm_append (u := u) (v := v))]
  simp [Int.negOnePow_neg]

end Markov

section Block

/-- The series of the symmetrizer alone is a monomial. -/
theorem blockEuler_symmetrizer (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r) :
    blockEuler (K r) r = HahnSeries.single (-((r : ℤ) * (r - 1))) (1 : LaurentPolynomial ℤ) := by
  have hrank : ∀ a j b : ℤ, finrank ℚ (ReducedBlockHomology (K r) r a j b) =
      if a = -((r : ℤ) * (r - 1)) ∧ j = 0 ∧ b = (r : ℤ) * (r - 1) then 1 else 0 := fun a j b => by
    obtain ⟨e⟩ := nonempty_reducedBlockHomology_nil_equiv r (K r) a j b (1 * r) (one_mul r)
    rw [← (finrank_reducedBlockHomology_unknot hK hr a j b).2]
    exact e.finrank_eq.symm
  have heven : Even ((r : ℤ) * (r - 1)) := by
    have := Int.even_mul_succ_self ((r : ℤ) - 1)
    rwa [sub_add_cancel, mul_comm] at this
  have hrow : ∀ p : ℤ, eulerRow (K r) r p = if p = -((r : ℤ) * (r - 1)) then 1 else 0 := by
    intro p
    unfold eulerRow
    rw [finsum_eq_single _ (0, (r : ℤ) * (r - 1)) fun x hx => ?_]
    · rw [hrank]
      simp [Int.negOnePow_even _ heven]
    · rw [hrank, if_neg fun h => hx (Prod.ext h.2.1 h.2.2)]
      simp
  have hb : BddBelow (Function.support (eulerRow (K r) r)) := by
    refine ⟨-((r : ℤ) * (r - 1)), fun p hp => ?_⟩
    rw [Function.mem_support, hrow] at hp
    split_ifs at hp with h
    · exact h.ge
    · exact absurd rfl hp
  apply HahnSeries.ext
  funext p
  rw [blockEuler, dif_pos hb, HahnSeries.coeff_ofSuppBddBelow, hrow, HahnSeries.coeff_single]
  split_ifs <;> rfl

/-- **The braids of the block.**  On `r` strands the series of a word is a monomial. -/
theorem braidSeries_block (hK : IsSymmetrizerFamily K) (hr : 1 ≤ r)
    (w : List (Fin (r - 1) × Bool)) :
    braidSeries K r (BraidGroup.mk r (FreeGroup.mk w)) =
      HahnSeries.single (-wordExp w) ((((wordExp w).negOnePow : ℤ) : LaurentPolynomial ℤ)) *
        HahnSeries.single (-((r : ℤ) * (r - 1))) (1 : LaurentPolynomial ℤ) := by
  have hW : HtpyEquiv (braidTerm K r r w)
      ((K r).shift (-wordExp w) (wordExp w)) := by
    rw [braidTerm, extendTo_self]
    exact (htpyEquiv_wordTensor _ w).symm.trans
      (htpyEquiv_wordTensor_of_contractible fun x _ => (hK.2.1 r x.1).1)
  rw [braidSeries_mk, blockEuler_eq_of_htpyEquiv hW, blockEuler_shift,
    blockEuler_symmetrizer hK hr]

end Block

end FurtherTheory.KRSSEuler
