import Canon.Lemmas.KLR.StendhalJuxtaposition
import Canon.Lemmas.KLR.DividedSequenceIdempotent
import Canon.Lemmas.KLR.OneRedNonzero
import Mathlib.Data.Fin.VecNotation

/-!
# Lemmas on idempotents of divided-power sequences placed between the red strands

The element `e(i, κ)` of Webster is the image under `℘_ν = KLR.StendhalAlgebra.ofTensorKLR` of a
tensor of idempotents of divided-power sequences. This file collects what its tests use:

* a list cut at weakly increasing places is the concatenation of its pieces
  (`List.flatten_ofFn_drop_take`, `List.flatten_ofFn_of_cut` for the places `List.cutPlace` of
  a weakly increasing map), and the weight `KLRAlgebra.divContent` is additive
  (`KLRAlgebra.divContent_flatten`);
* `℘_ν` sends a tensor of idempotents to an idempotent (`ofTensorKLR_tprod_mul_self`), tensors
  with a pair of orthogonal factors to orthogonal elements
  (`ofTensorKLR_tprod_mul_tprod_eq_zero`), and the unit to the unit when there are no black
  strands (`ofTensorKLR_one_of_forall_eq_zero`);
* blocks with at most one entry, of multiplicity `1`, give the unit and its image
  (`tprod_dividedSeqIdem_of_forall_single`,
  `ofTensorKLR_tprod_dividedSeqIdem_of_forall_single`);
* for one red strand with the block `0^(2)` on its left the image is a dot times a crossing
  (`ofTensorKLR_tprod_dividedSeqIdem_square`), which is not a sum of idempotents of triples
  (`sum_idem_ne_dot_lo_mul_cross`);
* if all multiplicities are `1`, the image is the idempotent of the Stendhal triple with the
  labels of the sequence (`exists_ofTensorKLR_tprod_dividedSeqIdem_eq_idem`).
-/

universe u v

open scoped TensorProduct

/-- The entries of a list between the places `a` and `b`, followed by those between `b` and
`c`, are the entries between `a` and `c`. -/
theorem List.drop_take_append_drop_take {α : Type*} (w : List α) {a b c : ℕ} (hab : a ≤ b)
    (hbc : b ≤ c) : (w.take b).drop a ++ (w.take c).drop b = (w.take c).drop a := by
  have h1 : w.drop b = (w.drop a).drop (b - a) := by
    rw [List.drop_drop]
    congr 1
    omega
  have h2 : c - a = (b - a) + (c - b) := by omega
  rw [List.drop_take, List.drop_take, List.drop_take, h1, h2, List.take_add]

/-- The pieces that the places `c 0 ≤ c 1 ≤ ⋯ ≤ c n` cut out of a list, written one after
another, are the entries of the list between the first and the last place. -/
theorem List.flatten_ofFn_drop_take {α : Type*} (w : List α) (c : ℕ → ℕ) (hc : Monotone c) :
    ∀ n : ℕ, (List.ofFn fun j : Fin n => (w.take (c (j + 1))).drop (c j)).flatten =
      (w.take (c n)).drop (c 0)
  | 0 => by simp
  | n + 1 => by
    rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append]
    have ih := List.flatten_ofFn_drop_take w c hc n
    simp only [Fin.val_castSucc, Fin.val_last, List.flatten_cons, List.flatten_nil,
      List.append_nil] at ih ⊢
    rw [ih, List.drop_take_append_drop_take w (hc (Nat.zero_le n)) (hc (Nat.le_succ n))]

section Cut

variable {α : Type*} {l : ℕ} (w : List α) (κ : Fin l →o Fin (w.length + 1))

/-- The places at which a weakly increasing map `κ` cuts a list `w`: the place `0` is `0`, the
place `m + 1` is `κ m` for `m < l`, and the later places are the length of `w`. -/
def List.cutPlace (m : ℕ) : ℕ :=
  if m = 0 then 0 else if h : m - 1 < l then (κ ⟨m - 1, h⟩ : ℕ) else w.length

/-- The place `0` at which `κ` cuts a list is `0`. -/
theorem List.cutPlace_zero : w.cutPlace κ 0 = 0 := rfl

/-- The place `m + 1` at which `κ` cuts a list is `κ m`, for `m < l`. -/
theorem List.cutPlace_succ (m : Fin l) : w.cutPlace κ (m + 1) = κ m := by
  simp [List.cutPlace]

/-- The place `l + 1` at which `κ` cuts a list `w` is the length of `w`. -/
theorem List.cutPlace_last : w.cutPlace κ (l + 1) = w.length := by
  simp [List.cutPlace]

/-- Every place at which `κ` cuts a list `w` is at most the length of `w`. -/
theorem List.cutPlace_le (m : ℕ) : w.cutPlace κ m ≤ w.length := by
  unfold List.cutPlace
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · exact Nat.lt_succ_iff.1 (κ ⟨m - 1, h2⟩).isLt
  · exact le_rfl

/-- The places at which `κ` cuts a list are weakly increasing. -/
theorem List.cutPlace_monotone : Monotone (w.cutPlace κ) := by
  refine monotone_nat_of_le_succ fun m => ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact Nat.zero_le _
  · have h0 : ¬ m = 0 := by omega
    have h1 : ¬ m + 1 = 0 := by omega
    simp only [List.cutPlace, h0, h1, if_false]
    by_cases h2 : m + 1 - 1 < l
    · rw [dif_pos h2, dif_pos (by omega)]
      exact Fin.le_def.1 (κ.monotone (Fin.mk_le_mk.2 (by omega)))
    · rw [dif_neg h2]
      split_ifs with h3
      · exact Nat.lt_succ_iff.1 (κ ⟨m - 1, h3⟩).isLt
      · exact le_rfl

/-- The piece of a list between two neighbouring places of a cut, written with the values of
`κ`. -/
theorem List.drop_take_cutPlace (j : Fin (l + 1)) :
    (w.take (w.cutPlace κ (j + 1))).drop (w.cutPlace κ j) =
      (w.take (if h : (j : ℕ) < l then (κ ⟨j, h⟩ : ℕ) else w.length)).drop
        (if h : (j : ℕ) = 0 then 0 else (κ ⟨j - 1, by omega⟩ : ℕ)) := by
  have hj := j.isLt
  have h2 : (j : ℕ) + 1 - 1 = j := rfl
  by_cases h1 : (j : ℕ) = 0
  · simp [List.cutPlace, h1]
  · have h3 : (j : ℕ) - 1 < l := by omega
    simp only [List.cutPlace, h1, h2, h3, Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false,
      dite_true, dite_false]

/-- The pieces of a list cut at the places of `κ`, written one after another, are the list. -/
theorem List.flatten_ofFn_of_cut (b : Fin (l + 1) → List α)
    (hb : ∀ j : Fin (l + 1), b j =
      (w.take (if h : (j : ℕ) < l then (κ ⟨j, h⟩ : ℕ) else w.length)).drop
        (if h : (j : ℕ) = 0 then 0 else (κ ⟨j - 1, by omega⟩ : ℕ))) :
    (List.ofFn b).flatten = w := by
  have h := List.flatten_ofFn_drop_take w (w.cutPlace κ) (w.cutPlace_monotone κ) (l + 1)
  rw [w.cutPlace_zero κ, w.cutPlace_last κ, List.take_length, List.drop_zero] at h
  refine (congrArg List.flatten (congrArg List.ofFn (funext fun j => ?_))).trans h
  rw [hb j, w.drop_take_cutPlace κ j]

end Cut

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- The weight of a divided-power sequence written in two pieces is the sum of the weights of
the pieces. -/
theorem divContent_append (w w' : List (I × ℕ)) :
    divContent (w ++ w') = divContent w + divContent w' := by
  induction w with
  | nil => exact (zero_add _).symm
  | cons p w ih =>
    change p.2 • ({p.1} : Multiset I) + divContent (w ++ w') =
      p.2 • ({p.1} : Multiset I) + divContent w + divContent w'
    rw [ih, add_assoc]

/-- The weight of a divided-power sequence written in several pieces is the sum of the weights
of the pieces. -/
theorem divContent_flatten (L : List (List (I × ℕ))) :
    divContent L.flatten = (L.map divContent).sum := by
  induction L with
  | nil => rfl
  | cons w L ih => rw [List.flatten_cons, divContent_append, ih, List.map_cons, List.sum_cons]

/-- A divided-power sequence whose multiplicities are all `1` has as many strands as
entries. -/
theorem card_divContent_of_forall_eq_one :
    ∀ w : List (I × ℕ), (∀ p ∈ w, p.2 = 1) → Multiset.card (divContent w) = w.length
  | [], _ => rfl
  | p :: w, h => by
    change Multiset.card (p.2 • ({p.1} : Multiset I) + divContent w) = _
    rw [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton,
      h p List.mem_cons_self,
      card_divContent_of_forall_eq_one w fun q hq => h q (List.mem_cons_of_mem p hq),
      List.length_cons, mul_one, add_comm]

/-- A sequence with the one block `i^(0)`, without strands, has the idempotent `1`. -/
theorem dividedSeqIdem_single_zero (i : I) : dividedSeqIdem Q [(i, 0)] = 1 := by
  rw [dividedSeqIdem_singleton]
  change congr Q _ (nilIdem Q i 0) = 1
  rw [nilIdem_zero, map_one]

/-- For two strands of the colour `i`, a dot on the first strand times the crossing is the
idempotent `e_{i,2}`, after the identification of `R(2i)` with `R(μ)` for `μ = 2i`. -/
theorem dot_lo_mul_cross_eq_congr_nilIdem_two (i : I) {μ : Multiset I}
    (h : 2 • ({i} : Multiset I) = μ) (a : Fin (Multiset.card μ - 1)) (s : Seq μ) :
    dot Q (lo a) s * cross Q a s = congr Q h (nilIdem Q i 2) := by
  have hall : ∀ x ∈ μ, ∀ y ∈ μ, x = y := by
    rw [← h]
    intro x hx y hy
    rw [Multiset.mem_nsmul] at hx hy
    rw [Multiset.mem_singleton.1 hx.2, Multiset.mem_singleton.1 hy.2]
  have h1 : idem Q s = 1 := idem_eq_one_of_forall_eq Q hall s
  rw [congr_nilIdem_two Q i h a, ← dotSum_mul_idem, ← crossSum_mul_idem, h1, mul_one, mul_one]

end KLRAlgebra

namespace KLR

open KLRAlgebra (Seq lo hi divContent dividedSeqIdem)

/-- For one red strand and black strands of one colour, a triple is determined by the number
of black strands on the left of the red strand. -/
theorem StendhalTriple.eq_of_kappa_zero_eq {I : Type u} {lam : Fin 1 → I → ℕ} {N : Multiset I}
    (hN : ∀ x ∈ N, ∀ y ∈ N, x = y) {s t : StendhalTriple lam N}
    (h : s.kappa 0 = t.kappa 0) : s = t := by
  refine StendhalTriple.ext (Seq.ext fun a => hN _ (s.seq.mem a) _ (t.seq.mem a))
    (OrderHom.ext _ _ (funext fun m => ?_))
  rw [Subsingleton.elim m 0, h]

namespace StendhalAlgebra

open ofTensorKLR

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) (ν : Fin (l + 1) → Multiset I)

/-- The product of the images of two pure tensors under `℘_ν` is the image of the tensor of
the products of their factors. -/
theorem ofTensorKLR_tprod_mul_tprod (x y : ∀ j, KLRAlgebra Q (ν j)) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) *
        ofTensorKLR Q lam ν (PiTensorProduct.tprod k y) =
      ofTensorKLR Q lam ν (PiTensorProduct.tprod k fun j => x j * y j) := by
  rw [← map_mul, PiTensorProduct.tprod_mul_tprod]
  rfl

/-- The map `℘_ν` sends a tensor of idempotents to an idempotent. -/
theorem ofTensorKLR_tprod_mul_self (x : ∀ j, KLRAlgebra Q (ν j)) (h : ∀ j, x j * x j = x j) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) *
        ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) =
      ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) := by
  rw [ofTensorKLR_tprod_mul_tprod, funext h]

/-- The images under `℘_ν` of two pure tensors with a pair of factors of product zero have
the product zero. -/
theorem ofTensorKLR_tprod_mul_tprod_eq_zero (x y : ∀ j, KLRAlgebra Q (ν j)) (j : Fin (l + 1))
    (h : x j * y j = 0) :
    ofTensorKLR Q lam ν (PiTensorProduct.tprod k x) *
      ofTensorKLR Q lam ν (PiTensorProduct.tprod k y) = 0 := by
  rw [ofTensorKLR_tprod_mul_tprod, (PiTensorProduct.tprod k).map_coord_zero j h, map_zero]

/-- Without black strands the map `℘_ν` sends the unit to the unit. -/
theorem ofTensorKLR_one_of_forall_eq_zero (h : ∀ j, ν j = 0) : ofTensorKLR Q lam ν 1 = 1 := by
  rw [ofTensorKLR_one]
  have hcard : Multiset.card (∑ j, ν j) = 0 := by
    rw [Finset.sum_eq_zero fun j _ => h j, Multiset.card_zero]
  have huniv : splitTriples lam ν = Finset.univ := by
    refine Finset.eq_univ_of_forall fun s => mem_splitTriples.2 ⟨fun m => ?_, fun j => ?_⟩
    · have h1 : segStart ν m.succ = 0 := by
        have := segStart_add_card_le ν m.succ
        omega
      have h2 := (s.kappa m).isLt
      omega
    · refine (Multiset.card_eq_zero.1 ?_).trans (h j).symm
      rw [Multiset.card_map, ← Finset.card_def, Finset.card_univ, Fintype.card_fin, h j,
        Multiset.card_zero]
  rw [huniv, sum_idem]

/-- If every block of divided-power sequences is empty or has one entry of multiplicity `1`,
the tensor of the idempotents of the blocks is the unit. -/
theorem tprod_dividedSeqIdem_of_forall_single (b : Fin (l + 1) → List (I × ℕ))
    (h : ∀ j, b j = [] ∨ ∃ i, b j = [(i, 1)]) :
    (PiTensorProduct.tprod k fun j => dividedSeqIdem Q (b j)) = 1 := by
  have key : ∀ w : List (I × ℕ), (w = [] ∨ ∃ i, w = [(i, 1)]) → dividedSeqIdem Q w = 1 := by
    rintro w (rfl | ⟨i, rfl⟩)
    · rfl
    · exact KLRAlgebra.dividedSeqIdem_single_one Q i
  rw [funext fun j => key (b j) (h j)]
  rfl

/-- If every block of divided-power sequences is empty or has one entry of multiplicity `1`,
the map `℘_ν` sends the tensor of the idempotents of the blocks to the image of the unit: the
sum of the idempotents of the triples in `splitTriples`. -/
theorem ofTensorKLR_tprod_dividedSeqIdem_of_forall_single (b : Fin (l + 1) → List (I × ℕ))
    (h : ∀ j, b j = [] ∨ ∃ i, b j = [(i, 1)]) :
    ofTensorKLR Q lam (fun j => divContent (b j))
        (PiTensorProduct.tprod k fun j => dividedSeqIdem Q (b j)) =
      ∑ s ∈ splitTriples lam (fun j => divContent (b j)), idem Q lam s := by
  rw [tprod_dividedSeqIdem_of_forall_single Q b h]
  exact ofTensorKLR_one Q lam _

/-- For one red strand and two black strands of one colour, over a nonzero ring, a dot on the
first black strand times the crossing of the two black strands is not a sum of idempotents of
triples: it is not zero and not an idempotent `e(s)`. -/
theorem sum_idem_ne_dot_lo_mul_cross [Nontrivial k] (lam : Fin 1 → I → ℕ) (i : I)
    {N : Multiset I} (hN : 2 • ({i} : Multiset I) = N) (A : Finset (StendhalTriple lam N))
    (a : Fin (Multiset.card N - 1)) (s : StendhalTriple lam N) (h : s.Adjacent a) :
    ∑ t ∈ A, idem Q lam t ≠ dot Q lam (lo a) s * cross Q lam a s h := by
  classical
  have hall : ∀ x ∈ N, ∀ y ∈ N, x = y := by
    rw [← hN]
    intro x hx y hy
    rw [Multiset.mem_nsmul] at hx hy
    rw [Multiset.mem_singleton.1 hx.2, Multiset.mem_singleton.1 hy.2]
  intro e
  have e1 := congrArg (fun x => matrixRep Q lam (AlgHom.id k (KLRAlgebra Q N)) x
    (s.kappa 0) (s.kappa 0)) e
  simp only [map_sum, map_mul, matrixRep_idem, matrixRep_dot, matrixRep_cross, AlgHom.id_apply,
    Matrix.single_mul_single_same, Matrix.single_apply_same, Matrix.sum_apply,
    KLRAlgebra.idem_eq_one_of_forall_eq Q hall,
    KLRAlgebra.dot_lo_mul_cross_eq_congr_nilIdem_two Q i hN] at e1
  have e2 : ∀ t ∈ A, Matrix.single (t.kappa 0) (t.kappa 0) (1 : KLRAlgebra Q N)
      (s.kappa 0) (s.kappa 0) = if t = s then 1 else 0 := fun t _ => by
    by_cases hts : t = s
    · rw [hts, if_pos rfl, Matrix.single_apply_same]
    · rw [if_neg hts, Matrix.single_apply_of_ne]
      exact fun hk => hts (StendhalTriple.eq_of_kappa_zero_eq hall hk.1)
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq' A s] at e1
  obtain ⟨h0, h1⟩ := KLRAlgebra.nilIdem_two_ne Q i
  split_ifs at e1
  · exact h1 ((KLRAlgebra.congr Q hN).injective (e1.symm.trans (map_one _).symm))
  · exact h0 ((KLRAlgebra.congr Q hN).injective (e1.symm.trans (map_zero _).symm))

/-- One red strand with the block `0^(2)` of two black strands of one colour on its left: the
map `℘_ν` sends the tensor of the idempotents of the two blocks to a dot on the first black
strand times the crossing of the two black strands. -/
theorem ofTensorKLR_tprod_dividedSeqIdem_square (Q : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k)
    (lam : Fin 1 → Fin 1 → ℕ) (b : Fin 2 → List (Fin 1 × ℕ)) (h0 : b 0 = [(0, 2)])
    (h1 : b 1 = []) (s : StendhalTriple lam (∑ j, divContent (b j)))
    (a : Fin (Multiset.card (∑ j, divContent (b j)) - 1)) (h : s.Adjacent a)
    (hs : (s.kappa 0 : ℕ) = 2) :
    ofTensorKLR Q lam (fun j => divContent (b j))
        (PiTensorProduct.tprod k fun j => dividedSeqIdem Q (b j)) =
      dot Q lam (lo a) s * cross Q lam a s h := by
  obtain rfl : b = ![[(0, 2)], []] := by
    funext j
    fin_cases j
    · exact h0
    · exact h1
  let ν : Fin 2 → Multiset (Fin 1) := fun j => divContent ((![[(0, 2)], []] : Fin 2 → _) j)
  have hmem : s ∈ splitTriples lam ν := by
    refine mem_splitTriples.2 ⟨fun m => ?_, fun j => ?_⟩
    · rw [Subsingleton.elim m 0, hs]
      decide
    · have hf : (fun a => s.seq (blockPos (segStart ν j) (segStart_add_card_le ν j) a)) =
          fun _ => (0 : Fin 1) := funext fun a => Subsingleton.elim _ _
      rw [hf]
      fin_cases j <;> decide
  have huniq : ∀ t ∈ splitTriples lam ν, t = s := fun t ht =>
    eq_of_mem_splitTriples hmem ht fun j a => Subsingleton.elim _ _
  have hν0 : (2 : ℕ) • ({0} : Multiset (Fin 1)) = ν 0 :=
    (add_zero ((2 : ℕ) • ({0} : Multiset (Fin 1)))).symm
  let a' : Fin (Multiset.card (ν 0) - 1) := ⟨0, by decide⟩
  obtain ⟨i₀⟩ := Seq.nonempty (ν 0)
  have hblock : blockTriples (splitTriples lam ν) (segStart ν 0) (segStart_add_card_le ν 0) i₀ =
      {s} := by
    ext t
    rw [mem_blockTriples, Finset.mem_singleton]
    exact ⟨fun ht => huniq t ht.1, fun ht => ht ▸ ⟨hmem, fun _ => Subsingleton.elim _ _⟩⟩
  have hx : (fun j => dividedSeqIdem Q ((![[(0, 2)], []] : Fin 2 → List (Fin 1 × ℕ)) j)) =
      Pi.mulSingle (M := fun j => KLRAlgebra Q (ν j)) (0 : Fin 2)
        (KLRAlgebra.dot Q (lo a') i₀ * KLRAlgebra.cross Q a' i₀) := by
    funext j
    fin_cases j
    · exact (KLRAlgebra.dividedSeqIdem_singleton Q _).trans
        ((KLRAlgebra.dot_lo_mul_cross_eq_congr_nilIdem_two Q 0 hν0 a' i₀).symm.trans
          (Pi.mulSingle_eq_same (M := fun j => KLRAlgebra Q (ν j)) (0 : Fin 2) _).symm)
    · exact (Pi.mulSingle_eq_of_ne (M := fun j => KLRAlgebra Q (ν j)) (i := (0 : Fin 2))
        (i' := (1 : Fin 2)) (by decide) _).symm
  have ha : a = blockPair (segStart ν 0) (segStart_add_card_le ν 0) a' := by
    have h3 : (a : ℕ) < 1 := lt_of_lt_of_eq a.isLt (by decide)
    have h4 : segStart ν 0 = 0 := by decide
    refine Fin.ext ?_
    change (a : ℕ) = segStart ν 0 + 0
    omega
  subst ha
  change ofTensorKLR Q lam ν (PiTensorProduct.tprod k fun j =>
    dividedSeqIdem Q ((![[(0, 2)], []] : Fin 2 → List (Fin 1 × ℕ)) j)) = _
  rw [hx, ofTensorKLR_mulSingle, map_mul]
  change blockHom Q (isBlock_splitTriples lam ν 0) _ * blockHom Q (isBlock_splitTriples lam ν 0) _ =
    _
  rw [blockHom_dot, blockHom_cross]
  have hs' : s ∈ blockTriples (splitTriples lam ν) (segStart ν 0) (segStart_add_card_le ν 0) i₀ :=
    hblock ▸ Finset.mem_singleton_self s
  rw [Finset.sum_eq_single_of_mem s hs' fun t ht hts =>
      absurd (Finset.mem_singleton.1 (hblock ▸ ht)) hts,
    Finset.sum_eq_single_of_mem ⟨s, hs'⟩ (Finset.mem_attach _ _) fun t _ hts =>
      absurd (Subtype.ext (Finset.mem_singleton.1 (hblock ▸ t.2))) hts]
  rfl

/-- If all multiplicities of a divided-power sequence `w` are `1`, the map `℘_ν` sends the
tensor of the idempotents of the blocks into which `κ` cuts `w` to the idempotent of the
Stendhal triple with the labels of `w` and with `κ m` black strands on the left of the `m`-th
red strand. -/
theorem exists_ofTensorKLR_tprod_dividedSeqIdem_eq_idem (w : List (I × ℕ))
    (κ : Fin l →o Fin (w.length + 1)) (hw : ∀ p ∈ w, p.2 = 1) (b : Fin (l + 1) → List (I × ℕ))
    (hb : ∀ j : Fin (l + 1), b j =
      (w.take (if h : (j : ℕ) < l then (κ ⟨j, h⟩ : ℕ) else w.length)).drop
        (if h : (j : ℕ) = 0 then 0 else (κ ⟨j - 1, by omega⟩ : ℕ))) :
    ∃ s : StendhalTriple lam (∑ j, divContent (b j)),
      (∀ m, (s.kappa m : ℕ) = κ m) ∧ List.ofFn s.seq.1 = w.map Prod.fst ∧
        ofTensorKLR Q lam (fun j => divContent (b j))
          (PiTensorProduct.tprod k fun j => dividedSeqIdem Q (b j)) = idem Q lam s := by
  have hb' : ∀ j : Fin (l + 1), b j = (w.take (w.cutPlace κ (j + 1))).drop (w.cutPlace κ j) :=
    fun j => (hb j).trans (w.drop_take_cutPlace κ j).symm
  have hmono := w.cutPlace_monotone κ
  have hbw : ∀ j, ∀ p ∈ b j, p.2 = 1 := fun j p hp => hw p (by
    rw [hb' j] at hp
    exact List.mem_of_mem_take (List.mem_of_mem_drop hp))
  let ν : Fin (l + 1) → Multiset I := fun j => divContent (b j)
  have hcard : ∀ j : Fin (l + 1),
      Multiset.card (ν j) = w.cutPlace κ (j + 1) - w.cutPlace κ j := fun j => by
    rw [KLRAlgebra.card_divContent_of_forall_eq_one (b j) (hbw j), hb' j, List.length_drop,
      List.length_take, min_eq_left (w.cutPlace_le κ _)]
  have hseg : ∀ j : Fin (l + 1), segStart ν j = w.cutPlace κ j := fun j => by
    have h1 := Finset.sum_range_tsub hmono (j : ℕ)
    rw [w.cutPlace_zero κ, Nat.sub_zero] at h1
    rw [← h1, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.sum_map]
    exact Finset.sum_congr rfl fun j' _ => hcard j'
  have hlen : Multiset.card (∑ j, ν j) = w.length := by
    rw [Multiset.card_sum, Finset.sum_congr rfl fun j _ => hcard j,
      Fin.sum_univ_eq_sum_range (fun n => w.cutPlace κ (n + 1) - w.cutPlace κ n) (l + 1),
      Finset.sum_range_tsub hmono, w.cutPlace_last κ, w.cutPlace_zero κ, Nat.sub_zero]
  choose i hi1 hi2 using fun j => KLRAlgebra.exists_dividedSeqIdem_eq_idem Q (b j) (hbw j)
  obtain ⟨s, hs, hlab⟩ := exists_mem_splitTriples lam ν i
  refine ⟨s, fun m => ?_, List.ext_getElem? fun n => ?_, ?_⟩
  · rw [(mem_splitTriples.1 hs).1 m, hseg]
    exact w.cutPlace_succ κ m
  · by_cases hn : n < Multiset.card (∑ j, ν j)
    · obtain ⟨j, a, hja⟩ := exists_blockPos_eq ν ⟨n, hn⟩
      have hn' : segStart ν j + a = n := congrArg Fin.val hja
      have ha : (a : ℕ) < Multiset.card (divContent (b j)) := a.isLt
      have h1 : some ((i j).1 a) = ((b j).map Prod.fst)[(a : ℕ)]? := by
        rw [← hi1 j, List.getElem?_ofFn, dif_pos ha]
      have h2 : s.seq.1 ⟨n, hn⟩ = (i j).1 a := by
        rw [← hlab j a, hja]
      have h3 : Multiset.card (divContent (b j)) =
          w.cutPlace κ (j + 1) - w.cutPlace κ j := hcard j
      have h4 := hmono (Nat.le_succ (j : ℕ))
      rw [List.getElem?_ofFn, dif_pos hn, h2, h1, hb' j, List.getElem?_map, List.getElem?_drop,
        List.getElem?_take, if_pos (by omega), List.getElem?_map, ← hn', hseg]
    · rw [List.getElem?_eq_none (by rw [List.length_ofFn]; exact not_lt.1 hn),
        List.getElem?_eq_none (by rw [List.length_map, ← hlen]; exact not_lt.1 hn)]
  · rw [funext hi2]
    exact ofTensorKLR_tprod_idem_of_seq Q lam ν hs i hlab

end StendhalAlgebra

end KLR
