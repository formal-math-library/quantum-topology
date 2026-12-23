/-
The coloured vertex sum of a closed braid is the quantum trace of the braid.
-/
import Canon.Lemmas.FurtherNotions.ColouredJones.ClosureCrossing
import Canon.Lemmas.FurtherNotions.ColouredJones.ClosureTurning
import Canon.Lemmas.FurtherNotions.ColouredJones.Reversal
import Canon.Lemmas.FurtherNotions.ColouredJones.VertexKernel

/-!
# The coloured vertex sum of a closed braid

The states in the coloured vertex sum of the closure of a braid word are the labellings of the
levels of the braid, and the weights of the crossings are the entries of the matrices of the
letters.  So the vertex sum is a trace of the matrix of the braid, and the turning of the arcs
around the closure makes it the quantum trace.

## Main results

* `FurtherNotions.ColouredJones.vertexSum_closure`: the vertex sum as a sum over labellings.
* `FurtherNotions.ColouredJones.vertexSum_closure_eq_framed`: the vertex sum as a quantum trace.
-/

open Equiv Finset Braid Diagram.PD ColoredJones

noncomputable section

namespace FurtherNotions.ColouredJones

variable {n : ℕ} {w : List (Fin (n + 1 - 1) × Bool)} {N : ℕ}
  {l : Fin w.length → Fin (n + 1) → Fin (N + 1)}

/-- The part of the turning that comes from the corners of the crossings. -/
theorem sum_oddDart_mul_outCount (hl : IsLevelLabelling w l) :
    ∑ d, (oddDart d.2 - oddDart (closureEdge w d).2) * (outCount l d : ℤ) =
      ∑ j, 2 * (((l (finRotate w.length j) (Burau.lo (w.get j).1)).val : ℤ) -
        (l j (Burau.hi (w.get j).1)).val) := by
  have h1 : ∑ d, oddDart (closureEdge w d).2 * (outCount l d : ℤ) =
      ∑ d, oddDart d.2 * (N - (outCount l d : ℤ)) := by
    refine Fintype.sum_equiv (Function.Involutive.toPerm _ (closureEdge_closureEdge w)) _ _
      fun d => congrArg _ ?_
    have := outCount_add_outCount_closureEdge hl d
    change (outCount l d : ℤ) = N - (outCount l (closureEdge w d) : ℤ)
    omega
  simp only [sub_mul, sum_sub_distrib]
  rw [h1, ← sum_sub_distrib, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨-, h2, -, h3⟩ := outCount_crossing l j
  have := (l j (Burau.hi (w.get j).1)).isLt
  have o0 : oddDart 0 = 0 := if_neg (by decide)
  have o1 : oddDart 1 = 1 := if_pos (by decide)
  have o2 : oddDart 2 = 0 := if_neg (by decide)
  have o3 : oddDart 3 = 1 := if_pos (by decide)
  refine (Fin.sum_univ_four _).trans ?_
  change oddDart 0 * _ - oddDart 0 * _ + (oddDart 1 * (outCount l (j, 1) : ℤ) -
    oddDart 1 * (N - (outCount l (j, 1) : ℤ))) + (oddDart 2 * _ - oddDart 2 * _) +
    (oddDart 3 * (outCount l (j, 3) : ℤ) - oddDart 3 * (N - (outCount l (j, 3) : ℤ))) = _
  rw [o0, o1, o2, o3, h2, h3, Nat.cast_sub (by omega)]
  ring

/-- The part of the turning that comes from the arcs around the closure. -/
theorem sum_closureWind_mul_outCount (hl : IsLevelLabelling w l)
    (hw : ∀ p : Fin (n + 1), ∃ j, Touches w p.val j) {t : Fin w.length} (ht : t.val = 0) :
    ∑ d, closureWind w d * (outCount l d : ℤ) = ∑ p, (2 * ((l t p).val : ℤ) - N) := by
  classical
  rw [← sum_fiberwise univ fun d : Fin w.length × ZMod 4 =>
    (⟨dartPosition w d, dartPosition_lt w d⟩ : Fin (n + 1))]
  refine sum_congr rfl fun p _ => ?_
  obtain ⟨j, hj⟩ := hw p
  have hne : (univ.filter fun m => Touches w p.val m).Nonempty := ⟨j, by simp [hj]⟩
  obtain ⟨f, hf, hmin⟩ := exists_min_image _ id hne
  obtain ⟨e, he, hmax⟩ := exists_max_image _ id hne
  simp only [mem_filter, mem_univ, true_and, id] at hf hmin he hmax
  have hnext : IsCyclicNext (Touches w p.val) e f := ⟨hf, Or.inr ⟨hmin e he,
    fun m hm h => absurd (hmax m h) (not_le.2 hm), fun m hm h => absurd (hmin m h) (not_le.2 hm)⟩⟩
  have hfirst : l t p = l f p := by
    refine hl.eq_of_isFirstTouch ⟨f.val, Fin.ext ?_, hf, fun i hi h => ?_⟩
    · rw [val_finRotate_pow, ht, zero_add, Nat.mod_eq_of_lt f.isLt]
    · have := hmin _ h
      have h2 : ((finRotate w.length ^ i) t).val = i := by
        rw [val_finRotate_pow, ht, zero_add, Nat.mod_eq_of_lt (hi.trans f.isLt)]
      exact absurd (Fin.le_def.1 this) (by omega)
  have hlast : l (finRotate w.length e) p = l f p := by
    rw [hnext.unique (isCyclicNext_nextLetterAt w he)]
    exact hl.eq_of_isFirstTouch (ClosureModel.isFirstTouch_nextLetterAt he)
  have hbelow : (outCount l (e, dartAt w e p.val true) : ℤ) = (l f p).val := by
    rw [outCount, if_pos ((dartAt_below_iff w e p.val true).2 rfl), dartLabel_below l he, hlast]
  have habove : (outCount l (f, dartAt w f p.val false) : ℤ) = N - (l f p).val := by
    have := (l f p).isLt
    rw [outCount, if_neg (by rw [dartAt_below_iff]; exact Bool.false_ne_true), dartLabel_above l hf]
    omega
  rw [sum_eq_add (e, dartAt w e p.val true) (f, dartAt w f p.val false), hbelow, habove,
    closureWind_below he hnext, closureWind_above he hnext, if_pos (hmin e he), hfirst]
  · ring
  · intro h
    have h2 := (dartAt_below_iff w e p.val true).2 rfl
    have h3 : dartAt w e p.val true = dartAt w f p.val false := congrArg Prod.snd h
    rw [h3, dartAt_below_iff] at h2
    exact Bool.false_ne_true h2
  · intro c hc hne
    obtain ⟨m, q, b, hm, rfl⟩ := exists_eq_dartAt w c
    have hpos := dartPosition_dartAt w ((mem_lettersAt w q.val m).2 hm) b
    obtain rfl : q = p := Fin.ext (hpos.symm.trans (congrArg Fin.val (mem_filter.1 hc).2))
    refine mul_eq_zero_of_left ?_ _
    cases b
    · rw [closureWind, if_neg (by rw [dartAt_below_iff]; exact Bool.false_ne_true), hpos,
        if_neg fun h => h f (lt_of_le_of_ne (hmin m hm) fun h' : f = m => hne.2 (by rw [h'])) hf]
    · rw [closureWind, if_pos ((dartAt_below_iff w m q.val true).2 rfl), hpos,
        if_neg fun h => h e (lt_of_le_of_ne (hmax m hm) fun h' : m = e => hne.1 (by rw [h'])) he]
  · exact fun h => (h (mem_filter.2 ⟨mem_univ _, Fin.ext
      (dartPosition_dartAt w ((mem_lettersAt w _ _).2 he) true)⟩)).elim
  · exact fun h => (h (mem_filter.2 ⟨mem_univ _, Fin.ext
      (dartPosition_dartAt w ((mem_lettersAt w _ _).2 hf) false)⟩)).elim

/-- The factors of a labelling that changes where no letter crosses vanish. -/
theorem exists_letterMatrix_eq_zero {k : Type*} [Semiring k]
    {P Q : Matrix (Fin N × Fin N) (Fin N × Fin N) k} {l : Fin w.length → Fin (n + 1) → Fin N}
    (hl : ¬ IsLevelLabelling w l) :
    ∃ j, YangBaxter.letterMatrix P Q (n + 1) ((w.get j).1, !(w.get j).2)
      (l (finRotate w.length j)) (l j) = 0 := by
  simp only [IsLevelLabelling, not_forall] at hl
  obtain ⟨j, p, hp, h⟩ := hl
  exact ⟨j, if_neg fun h' => h (h' p (fun h => hp (Or.inl h)) fun h => hp (Or.inr h))⟩

variable {R : Type*} [CommRing R] {η A : Rˣ} {φ : PowerSeries ℤ →+* R}

/-- **The coloured vertex sum of a closed braid** is the sum over the labellings of the levels. -/
theorem vertexSum_closure (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R))
    (hw : ∀ p : Fin (n + 1), ∃ j, Touches w p.val j) {t : Fin w.length} (ht : t.val = 0) (N : ℕ) :
    (closureDiagram w).vertexSum η A φ (closureTurn w) N =
      ∑ l : Fin w.length → Fin (n + 1) → Fin (N + 1),
        ((η ^ (4 * ∑ p, (2 * ((l t p).val : ℤ) - N)) : Rˣ) : R) *
          ∏ j, LaurentPolynomial.eval₂ (Int.castRingHom R) A
            (YangBaxter.letterMatrix (rPlus (N + 1)) (rMinus (N + 1)) (n + 1)
              ((w.get j).1, !(w.get j).2) (l (finRotate w.length j)) (l j)) := by
  classical
  have hloops : (closureDiagram w).loops = 0 := by
    change (univ.filter fun p : Fin (n + 1) =>
      ∀ a ∈ w, p.val ≠ a.1.val ∧ p.val ≠ a.1.val + 1).card = 0
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun {p} _ h => ?_)
    obtain ⟨j, hj⟩ := hw p
    have := h (w.get j) (List.get_mem w j)
    exact hj.elim this.1 this.2
  refine (vertexSum_eq_sum_crossingKernel (closureDiagram w) (closureOrientation w) η A φ
    (closureTurn w) N).trans ?_
  rw [hloops, pow_zero, mul_one,
    ← sum_filter_add_sum_filter_not univ fun l : Fin w.length → Fin (n + 1) → Fin (N + 1) =>
      IsLevelLabelling w l,
    sum_eq_zero (s := univ.filter fun l : Fin w.length → Fin (n + 1) → Fin (N + 1) =>
      ¬ IsLevelLabelling w l), add_zero]
  · symm
    refine sum_nbij (fun l => outCount l) (fun l hl => ?_) (fun l hl l' hl' h => ?_)
      (fun m hm => ?_) fun l hl => ?_
    · have hl' := (mem_filter.1 hl).2
      exact mem_filter.2 ⟨Fintype.mem_piFinset.2 fun d => mem_range.2 (Nat.lt_succ_of_le
        (le_of_le_of_eq (Nat.le_add_right _ _) (outCount_add_outCount_closureEdge hl' d))),
        outCount_add_outCount_closureEdge hl'⟩
    · refine (mem_filter.1 hl).2.ext (mem_filter.1 hl').2 hw fun d => Fin.ext ?_
      have h1 := congrFun h d
      have h2 := (dartLabel l d).isLt
      have h3 := (dartLabel l' d).isLt
      simp only [outCount] at h1
      split_ifs at h1 <;> omega
    · obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
      have hm1 : ∀ d, m d < N + 1 := fun d => mem_range.1 (Fintype.mem_piFinset.1 hm1 d)
      have hm2 : ∀ d, m d + m (closureEdge w d) = N := hm2
      obtain ⟨l, hl, hlx⟩ := exists_isLevelLabelling hw
        (x := fun d => (⟨if d.2 = 0 ∨ d.2 = 3 then m d else N - m d,
          by have := hm1 d; split_ifs <;> omega⟩ : Fin (N + 1))) fun d => Fin.ext (by
            have h1 := closureEdge_below_iff w d
            have h2 := hm2 d
            dsimp only
            by_cases hd : d.2 = 0 ∨ d.2 = 3
            · rw [if_pos hd, if_neg fun h => h1.1 h hd]
              omega
            · rw [if_neg hd, if_pos (h1.2 hd)]
              omega)
      refine ⟨l, mem_filter.2 ⟨mem_univ _, hl⟩, funext fun d => ?_⟩
      have h1 := hm1 d
      simp only [outCount, hlx]
      split_ifs
      · rfl
      · omega
    · have hl' := (mem_filter.1 hl).2
      have hexp : ∑ d, closureTurn w d * (outCount l d : ℤ) =
          ∑ j, 2 * (((l (finRotate w.length j) (Burau.lo (w.get j).1)).val : ℤ) -
            (l j (Burau.hi (w.get j).1)).val) + 4 * ∑ p, (2 * ((l t p).val : ℤ) - N) := by
        rw [← sum_oddDart_mul_outCount hl', ← sum_closureWind_mul_outCount hl' hw ht, mul_sum,
          ← sum_add_distrib]
        refine sum_congr rfl fun d _ => ?_
        rw [closureTurn]
        ring
      have hpow : ∀ f : Fin w.length → ℤ,
          ∏ j, ((η ^ f j : Rˣ) : R) = ((η ^ ∑ j, f j : Rˣ) : R) := fun f => by
        rw [← Units.coe_prod]
        refine congrArg _ ?_
        induction (univ : Finset (Fin w.length)) using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [sum_cons, prod_cons, zpow_add, ih]
      rw [← prod_congr rfl fun j _ => zpow_mul_crossingKernel_closure hη hφ hl' j, prod_mul_distrib,
        hpow, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm, ← hexp]
      rfl
  · intro l hl
    obtain ⟨j, hj⟩ := exists_letterMatrix_eq_zero (P := rPlus (N + 1)) (Q := rMinus (N + 1))
      (mem_filter.1 hl).2
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (by rw [hj, map_zero]))

/-- The entries of a product of matrices as sums over paths. -/
theorem prod_ofFn_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R] {k : ℕ}
    (M : Fin (k + 1) → Matrix ι ι R) (a b : ι) :
    (List.ofFn M).prod a b = ∑ t : Fin k → ι, ∏ j,
      M j ((Fin.cons a t : Fin (k + 1) → ι) j) ((Fin.snoc t b : Fin (k + 1) → ι) j) := by
  induction k generalizing a with
  | zero => simp [Fin.snoc]
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ => ?_
    rw [ih, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    refine Eq.trans ?_ (Fin.prod_univ_succ _).symm
    change _ = M 0 a ((Fin.snoc (Fin.cons c t) b : Fin (k + 2) → ι) 0) *
      ∏ j : Fin (k + 1), M j.succ ((Fin.cons c t : Fin (k + 1) → ι) j)
        ((Fin.snoc (Fin.cons c t) b : Fin (k + 2) → ι) j.succ)
    rw [← Fin.cons_snoc_eq_snoc_cons]
    rfl

/-- The weighted trace of a product of matrices as a sum over closed paths. -/
theorem sum_mul_prod_ofFn_apply_self {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {k : ℕ} (M : Fin (k + 1) → Matrix ι ι R) (D : ι → R) :
    ∑ a, D a * (List.ofFn M).prod a a =
      ∑ l : Fin (k + 1) → ι, D (l 0) * ∏ j, M j (l j) (l (finRotate (k + 1) j)) := by
  rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ι).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [prod_ofFn_apply, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Fin.snoc_eq_cons_rotate]
  rfl

/-- The closing weight of a labelling is, up to sign, the entry of `K⁻¹` in the quantum trace. -/
theorem zpow_four_mul_sum (hη : η ^ 4 = -A ^ 2) {N : ℕ} (b : Fin (n + 1) → Fin (N + 1)) :
    η ^ (4 * ∑ p, (2 * ((b p).val : ℤ) - N)) = (-1) ^ (N * (n + 1)) *
      A ^ (-(2 * ((((N + 1 : ℕ) : ℤ) - 1) * ((n + 1 : ℕ) : ℤ) - 2 * ∑ p, ((b p).val : ℤ)))) := by
  have h1 : ∑ p, (2 * ((b p).val : ℤ) - N) = 2 * ∑ p, ((b p).val : ℤ) - (N * (n + 1) : ℕ) := by
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h2 : η ^ (4 : ℤ) = -1 * A ^ (2 : ℤ) := by
    rw [neg_one_mul]
    exact_mod_cast hη
  have h3 : (-1 : Rˣ) ^ (2 * ∑ p, ((b p).val : ℤ) - (N * (n + 1) : ℕ)) = (-1) ^ (N * (n + 1)) := by
    rw [zpow_sub, zpow_mul, zpow_natCast, ← inv_pow, inv_neg, inv_one]
    norm_num
  rw [zpow_mul, h2, h1, mul_zpow, h3, ← zpow_mul]
  congr 2
  push_cast
  ring

/-- **The coloured vertex sum of a closed braid is a quantum trace**: that of the word in which the
generators and their inverses are exchanged. -/
theorem vertexSum_closure_eq_framed (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R))
    (hw : ∀ p : Fin (n + 1), ∃ j, Touches w p.val j) (N : ℕ) :
    (closureDiagram w).vertexSum η A φ (closureTurn w) N =
      (-1) ^ (N * (n + 1)) * LaurentPolynomial.eval₂ (Int.castRingHom R) A
        (framed (N + 1) (n + 1) (w.map fun x => (x.1, !x.2))) := by
  cases w with
  | nil => exact (hw 0).elim fun j _ => j.elim0
  | cons a w =>
    rw [vertexSum_closure hη hφ hw (t := (0 : Fin (w.length + 1))) rfl N]
    set f := LaurentPolynomial.eval₂ (Int.castRingHom R) A
    have h := sum_mul_prod_ofFn_apply_self (k := w.length) (fun j =>
      ((YangBaxter.letterMatrix (rPlus (N + 1)) (rMinus (N + 1)) (n + 1)
        (((a :: w).get j).1, !((a :: w).get j).2)).map f).transpose) fun b =>
          ((η ^ (4 * ∑ p, (2 * ((b p).val : ℤ) - N)) : Rˣ) : R)
    refine Eq.trans h.symm ?_
    have hlist : ∀ u : List (Fin (n + 1 - 1) × Bool),
        (u.map fun x => ((YangBaxter.letterMatrix (rPlus (N + 1)) (rMinus (N + 1)) (n + 1) x).map
          f).transpose).prod =
            ((braidMatrix (N + 1) (n + 1) u.reverse).map f).transpose := fun u => by
      induction u with
      | nil => simp [braidMatrix, YangBaxter.wordMatrix]
      | cons x u ih =>
        rw [List.map_cons, List.prod_cons, ih, ← Matrix.transpose_mul, ← Matrix.map_mul,
          List.reverse_cons, braidMatrix, braidMatrix, YangBaxter.wordMatrix_append,
          YangBaxter.wordMatrix_cons, YangBaxter.wordMatrix_nil, mul_one]
    have hofn := (List.ofFn_getElem_eq_map (a :: w) fun x => ((YangBaxter.letterMatrix
      (rPlus (N + 1)) (rMinus (N + 1)) (n + 1) (x.1, !x.2)).map f).transpose).trans
        (List.map_map (f := fun x : Fin (n + 1 - 1) × Bool => (x.1, !x.2)) (l := a :: w)
          (g := fun x => ((YangBaxter.letterMatrix
      (rPlus (N + 1)) (rMinus (N + 1)) (n + 1) x).map f).transpose)).symm
    rw [framed, map_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    refine (congrArg (fun L : List (Matrix (Fin (n + 1) → Fin (N + 1))
      (Fin (n + 1) → Fin (N + 1)) R) => _ * L.prod b b) hofn).trans ?_
    rw [hlist, Matrix.transpose_apply, Matrix.map_apply, braidMatrix_reverse_apply_self, map_mul,
      zpow_four_mul_sum hη, LaurentPolynomial.eval₂_T, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
    ring

end FurtherNotions.ColouredJones
