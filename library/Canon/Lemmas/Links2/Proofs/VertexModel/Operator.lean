import Canon.Other.Proofs.Lemmas.DiagramAlgebra.VertexModel
import Canon.Published2.VertexModel

/-!
# Vertex models and their operators

A vertex model of the proofs has a weight for minima, a functional for maxima and operators for the
two crossings, and it acts on functions of words. For a finite set of labels this is an official
vertex model, written without matrices: the weights are the matrix entries of these maps. The
operators of sliced diagrams agree.

## Main definitions and results

* `Published2.Links.VertexModel.rows`: the official sliced diagram of a word of slices.
* `Published2.Links.VertexModel.equiv`: the vertex models of the proofs are the official ones.
* `Published2.Links.VertexModel.wordOp_ofFn`: the operators of a sliced diagram agree.
-/

noncomputable section

open Diagram Canon.UnorientedSlicedTangle
open Canon (UnorientedGenerator UnorientedSlice)
open Canon.VertexModel (State AgreeAt shift)

universe u v

namespace Published2.Links.VertexModel

/-! ### Slices and rows -/

/-- The official elementary piece with the same picture. A crossing with the flag `true`, in which
the strand from the lower left is on top, is `Diagram.Elementary.crossPos`. -/
def piece : UnorientedGenerator → Elementary
  | .crossing true => .crossPos
  | .crossing false => .crossNeg
  | .cup => .min
  | .cap => .max

/-- The official row of a slice: its elementary tangle between vertical strands. -/
def row (x : UnorientedSlice) : List Elementary :=
  .replicate x.left .id ++ piece x.gen :: .replicate x.right .id

/-- The official sliced diagram of a word of slices: the slices are listed from the lowest one up,
and the rows from the top one down. -/
def rows (w : List UnorientedSlice) : List (List Elementary) :=
  (w.map row).reverse

private theorem rows_concat (w : List UnorientedSlice) (x : UnorientedSlice) :
    rows (w ++ [x]) = row x :: rows w := by
  simp [rows]

private theorem isPath_concat {n m : ℕ} {w : List UnorientedSlice} {x : UnorientedSlice} :
    IsPath n (w ++ [x]) m ↔ IsPath n w x.src ∧ x.tgt = m := by
  induction w generalizing n with
  | nil => exact and_congr_left fun _ => eq_comm
  | cons y w ih => simp only [List.cons_append, IsPath, ih, and_assoc]

/-- The row of a slice has the end points of the slice on its top line and on its bottom line. -/
theorem simpleEnds_row (x : UnorientedSlice) :
    simpleEnds (row x) true = x.tgt ∧ simpleEnds (row x) false = x.src := by
  obtain ⟨l, g, r⟩ := x
  have h : ∀ b, Elementary.id.ends b = 1 := fun b => rfl
  have hg : (piece g).ends true = g.tgt ∧ (piece g).ends false = g.src := by
    rcases g with (_ | _) | _ | _ <;> exact ⟨rfl, rfl⟩
  simp [simpleEnds, row, UnorientedSlice.src, UnorientedSlice.tgt, h, hg.1, hg.2]

/-- The rows of a composable word of slices fit together. -/
theorem isSliced_rows {n m : ℕ} {w : List UnorientedSlice} (h : IsPath n w m) :
    IsSliced (rows w) n m := by
  induction w using List.reverseRecOn generalizing m with
  | nil => exact h
  | append_singleton w x ih =>
    obtain ⟨hw, rfl⟩ := isPath_concat.1 h
    rw [rows_concat]
    exact ⟨(simpleEnds_row x).1, (simpleEnds_row x).2 ▸ ih hw⟩

variable {R : Type u} [CommRing R] {L : Type v}

/-! ### Elementary pieces -/

/-- A word of length `n` lists the values of a function on `n` places. -/
theorem exists_ofFn_eq {n : ℕ} {u : List L} (h : u.length = n) :
    ∃ z : Fin n → L, List.ofFn z = u := by
  subst h
  exact ⟨u.get, List.ofFn_get u⟩

/-- The operator of an official elementary piece in a vertex model of the proofs. -/
def pieceOp (V : Canon.VertexModel R L) : Elementary → (State R L →ₗ[R] State R L)
  | .id => LinearMap.id
  | .crossPos => V.genOp (.crossing true)
  | .crossNeg => V.genOp (.crossing false)
  | .max => V.genOp .cap
  | .min => V.genOp .cup

private theorem pieceOp_piece (V : Canon.VertexModel R L) (g : UnorientedGenerator) :
    pieceOp V (piece g) = V.genOp g := by
  rcases g with (_ | _) | _ | _ <;> rfl

private theorem pieceOp_congr (V : Canon.VertexModel R L) (e : Elementary) (f g : State R L)
    (h : AgreeAt (e.ends false) f g) : AgreeAt (e.ends true) (pieceOp V e f) (pieceOp V e g) := by
  cases e
  · exact h
  · exact AgreeAt.genOp_congr V (.crossing true) 0 f g h
  · exact AgreeAt.genOp_congr V (.crossing false) 0 f g h
  · exact AgreeAt.genOp_congr V .cap 0 f g h
  · exact AgreeAt.genOp_congr V .cup 0 f g h

private theorem genOp_append (V : Canon.VertexModel R L) (g : UnorientedGenerator) (f : State R L)
    {x : List L} (hx : x.length = g.tgt) (z : List L) :
    V.genOp g (fun u => f (u ++ z)) x = V.genOp g f (x ++ z) := by
  rcases g with o | _ | _
  · obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hx
    rfl
  · obtain ⟨p, q, rfl⟩ := List.length_eq_two.1 hx
    rfl
  · obtain rfl := List.length_eq_zero_iff.1 hx
    rfl

variable [DecidableEq L]

/-- The official vertex model of a vertex model of the proofs. The weight of a piece with labelled
ends is an entry of the matrix of its operator: the value at the labels of the top ends of the image
of the indicator function of the labels of the bottom ends. -/
def toOfficial (V : Canon.VertexModel R L) : Published2.VertexModel L R where
  weight e x y := pieceOp V e (Pi.single (List.ofFn y) 1) (List.ofFn x)
  weight_id a b := by
    change (Pi.single [b] 1 : List L → R) [a] = _
    simp [Pi.single_apply]

/-- The weight of a minimum is the official weight. -/
theorem weight_min (V : Canon.VertexModel R L) (p q : L) :
    (toOfficial V).weight .min ![p, q] ![] = V.cup p q :=
  mul_one _

variable [Fintype L]

/-- The operator of a piece has the matrix of the official weights. -/
theorem pieceOp_ofFn (V : Canon.VertexModel R L) (e : Elementary) (f : State R L)
    (x : Fin (e.ends true) → L) :
    pieceOp V e f (List.ofFn x) = ∑ y, (toOfficial V).weight e x y * f (List.ofFn y) := by
  have h : AgreeAt (e.ends false) f
      (∑ y : Fin (e.ends false) → L, f (List.ofFn y) • Pi.single (List.ofFn y) 1) := by
    intro u hu
    obtain ⟨z, rfl⟩ := exists_ofFn_eq hu
    simp [Finset.sum_apply, Pi.single_apply, List.ofFn_inj]
  rw [pieceOp_congr V e _ _ h _ List.length_ofFn, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-! ### The equivalence -/

private def rowMap {n : ℕ} (A : Matrix (Fin n → L) (Fin 2 → L) R) (x : Fin n → L) :
    (L → L → R) →ₗ[R] R where
  toFun f := ∑ y, A x y * f (y 0) (y 1)
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [mul_left_comm, Finset.mul_sum]

private theorem rowMap_single {n : ℕ} (A : Matrix (Fin n → L) (Fin 2 → L) R) (x : Fin n → L)
    (y : Fin 2 → L) :
    rowMap A x (fun a b => (Pi.single (List.ofFn y) 1 : State R L) [a, b]) = A x y := by
  change ∑ z, A x z * (Pi.single (List.ofFn y) 1 : State R L) (List.ofFn z) = _
  simp only [Pi.single_apply, List.ofFn_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

omit [Fintype L] in
/-- Two official vertex models with the same weights are equal. -/
theorem official_ext {M N : Published2.VertexModel L R}
    (h : ∀ e x y, M.weight e x y = N.weight e x y) : M = N := by
  obtain ⟨A, _⟩ := M
  obtain ⟨B, _⟩ := N
  obtain rfl : A = B := funext fun e => funext fun x => funext fun y => h e x y
  rfl

private theorem bijective_toOfficial :
    Function.Bijective (toOfficial (R := R) (L := L)) := by
  constructor
  · intro V W h
    have key : ∀ e f (x : Fin (e.ends true) → L),
        pieceOp V e f (List.ofFn x) = pieceOp W e f (List.ofFn x) := fun e f x => by
      rw [pieceOp_ofFn, pieceOp_ofFn, h]
    have hcup : V.cup = W.cup := funext fun p => funext fun q => by
      rw [← weight_min V, ← weight_min W, h]
    have hcap : V.cap = W.cap := LinearMap.ext fun f =>
      key .max (fun | [a, b] => f a b | _ => 0) ![]
    have hcross : V.cross = W.cross := by
      funext o
      refine LinearMap.ext fun f => funext fun p => funext fun q => ?_
      cases o
      · exact key .crossNeg (fun | [a, b] => f a b | _ => 0) ![p, q]
      · exact key .crossPos (fun | [a, b] => f a b | _ => 0) ![p, q]
    obtain ⟨_, _, _⟩ := V
    obtain ⟨_, _, _⟩ := W
    simp_all
  · intro M
    refine ⟨{ cup := fun p q => M.weight .min ![p, q] ![]
              cap := rowMap (n := 0) (M.weight .max) ![]
              cross := fun
                | true => LinearMap.pi fun p => LinearMap.pi fun q =>
                  rowMap (n := 2) (M.weight .crossPos) ![p, q]
                | false => LinearMap.pi fun p => LinearMap.pi fun q =>
                  rowMap (n := 2) (M.weight .crossNeg) ![p, q] }, official_ext fun e x y => ?_⟩
    have h2 : ∀ x : Fin 2 → L, ![x 0, x 1] = x := fun x => funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    cases e
    · have h1 : ∀ x : Fin 1 → L, (fun _ => x 0) = x := fun x =>
        funext fun i => congrArg x (Subsingleton.elim 0 i)
      rw [← h1 x, ← h1 y]
      exact ((toOfficial _).weight_id _ _).trans (M.weight_id _ _).symm
    · exact (rowMap_single (n := 2) (M.weight .crossPos) _ y).trans
        (congrArg (M.weight .crossPos · y) (h2 x))
    · exact (rowMap_single (n := 2) (M.weight .crossNeg) _ y).trans
        (congrArg (M.weight .crossNeg · y) (h2 x))
    · exact (rowMap_single (n := 0) (M.weight .max) ![] y).trans
        (congrArg (M.weight .max · y) (Subsingleton.elim (α := Fin 0 → L) _ _))
    · obtain rfl : y = (![] : Fin 0 → L) := Subsingleton.elim (α := Fin 0 → L) _ _
      rw [← h2 x]
      exact weight_min _ _ _

/-- For every finite set of labels, the vertex models of the proofs are the official ones. -/
def equiv : Canon.VertexModel R L ≃ Published2.VertexModel L R :=
  Equiv.ofBijective toOfficial bijective_toOfficial

/-! ### Operators of rows and diagrams -/

private theorem sum_simpleOperator_cons (M : Published2.VertexModel L R) (e : Elementary)
    (s : List Elementary) (f : State R L) (v : Fin (simpleEnds (e :: s) true) → L) :
    ∑ y, M.simpleOperator (e :: s) v y * f (List.ofFn y) =
      ∑ y : Fin (e.ends false) → L, M.weight e (fun i => v (Fin.castAdd _ i)) y *
        ∑ z : Fin (simpleEnds s false) → L,
          M.simpleOperator s (fun i => v (Fin.natAdd _ i)) z * f (List.ofFn y ++ List.ofFn z) := by
  simp only [Finset.mul_sum, ← mul_assoc, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.appendEquiv _ _) _ _ fun p => ?_).symm
  obtain ⟨y, z⟩ := p
  change _ = M.weight e _ (fun i => Fin.append y z (Fin.castAdd _ i)) *
    M.simpleOperator s _ (fun i => Fin.append y z (Fin.natAdd _ i)) *
      f (List.ofFn (Fin.append y z))
  rw [List.ofFn_fin_append]
  exact congrArg₂ (fun p q => M.weight e _ p * M.simpleOperator s _ q *
    f (List.ofFn y ++ List.ofFn z)) (funext (Fin.append_left y z)).symm
    (funext (Fin.append_right y z)).symm

private theorem sum_weight_id (M : Published2.VertexModel L R) (f : State R L)
    (v : Fin (Elementary.id.ends true) → L) :
    ∑ y : Fin (Elementary.id.ends false) → L, M.weight .id v y * f (List.ofFn y) =
      f (List.ofFn v) := by
  obtain ⟨a, rfl⟩ : ∃ a, v = fun _ => a :=
    ⟨v (0 : Fin 1), funext fun i => congrArg v (Subsingleton.elim (α := Fin 1) _ _)⟩
  refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) L).symm
    (fun b => (if a = b then 1 else 0) * f [b]) _ fun b => ?_).symm.trans (by simp; rfl)
  exact congrArg (· * f [b]) (M.weight_id a b).symm

private theorem sum_simpleOperator_replicate (M : Published2.VertexModel L R) (r : ℕ)
    (f : State R L) (v : Fin (simpleEnds (.replicate r .id) true) → L) :
    ∑ y, M.simpleOperator (.replicate r .id) v y * f (List.ofFn y) = f (List.ofFn v) := by
  induction r generalizing f with
  | zero => exact (Fintype.sum_unique (ι := Fin 0 → L) _).trans (one_mul _)
  | succ r ih =>
    refine (sum_simpleOperator_cons M .id (.replicate r .id) f v).trans ?_
    simp only [fun y : Fin (Elementary.id.ends false) → L => ih (fun u => f (List.ofFn y ++ u))]
    exact (sum_weight_id M (fun u => f (u ++ _)) _).trans
      (congrArg f (List.ofFn_add (f := v)).symm)

/-- The operator of a slice has the matrix of the official operator of its row. -/
theorem sliceOp_ofFn (V : Canon.VertexModel R L) (x : UnorientedSlice) (f : State R L)
    (v : Fin (simpleEnds (row x) true) → L) :
    V.sliceOp x f (List.ofFn v) = ∑ y, (equiv V).simpleOperator (row x) v y * f (List.ofFn y) := by
  obtain ⟨l, g, r⟩ := x
  induction l generalizing f with
  | zero =>
    refine Eq.trans ?_ (sum_simpleOperator_cons (equiv V) (piece g) (.replicate r .id) f v).symm
    simp only [fun y : Fin ((piece g).ends false) → L =>
      sum_simpleOperator_replicate (equiv V) r (fun u => f (List.ofFn y ++ u))]
    refine Eq.trans ?_ (pieceOp_ofFn V (piece g) (fun u => f (u ++ _)) _)
    rw [pieceOp_piece, genOp_append]
    · exact congrArg (V.genOp g f) (List.ofFn_add (f := v))
    · rw [List.length_ofFn]
      rcases g with (_ | _) | _ | _ <;> rfl
  | succ l ih =>
    let w : Fin (simpleEnds (row ⟨l, g, r⟩) true) → L := fun i =>
      v (Fin.natAdd (Elementary.id.ends true) i)
    have h : ∀ y : Fin (Elementary.id.ends false) → L,
        ∑ z, (equiv V).simpleOperator (row ⟨l, g, r⟩) w z * f (List.ofFn y ++ List.ofFn z) =
          V.sliceOp ⟨l, g, r⟩ (fun u => f (List.ofFn y ++ u)) (List.ofFn w) := fun y =>
      (ih (fun u => f (List.ofFn y ++ u)) w).symm
    refine Eq.trans ?_ (((sum_weight_id (equiv V)
      (fun t => V.sliceOp ⟨l, g, r⟩ (fun u => f (t ++ u)) (List.ofFn w)) _).symm.trans
      (Finset.sum_congr rfl fun y _ => congrArg _ (h y).symm)).trans
        (sum_simpleOperator_cons (equiv V) .id (row ⟨l, g, r⟩) f v).symm)
    rw [show V.sliceOp ⟨l + 1, g, r⟩ = shift (V.sliceOp ⟨l, g, r⟩) from
      Canon.VertexModel.shiftN_succ l _]
    exact congrArg (shift (V.sliceOp ⟨l, g, r⟩) f) (List.ofFn_add (f := v))

private theorem wordOp_ofFn_aux (V : Canon.VertexModel R L) {n : ℕ} (w : List UnorientedSlice)
    (f : State R L) : ∀ (m : ℕ) (h : IsSliced (rows w) n m) (v : Fin m → L),
      V.wordOp w f (List.ofFn v) =
        ((equiv V).operator (rows w) n m h).mulVec (fun y => f (List.ofFn y)) v := by
  induction w using List.reverseRecOn generalizing f with
  | nil =>
    rintro _ rfl v
    exact (congrFun (Matrix.one_mulVec fun y => f (List.ofFn y)) v).symm
  | append_singleton w x ih =>
    intro m h v
    rw [Canon.VertexModel.wordOp_append]
    generalize_proofs at *
    revert h
    rw [rows_concat]
    rintro ⟨rfl, h⟩
    change V.sliceOp x (V.wordOp w f) (List.ofFn v) = (((equiv V).simpleOperator (row x) *
      (equiv V).operator (rows w) n _ h).mulVec fun y => f (List.ofFn y)) v
    rw [← Matrix.mulVec_mulVec, sliceOp_ofFn]
    exact Finset.sum_congr rfl fun y _ => congrArg _ (ih f _ h y)

/-- For every vertex model with finitely many labels and every word of slices from `n` ends to `m`
ends, the operator of the word in the proofs has the matrix of the official operator. -/
theorem wordOp_ofFn (V : Canon.VertexModel R L) {n m : ℕ} {w : List UnorientedSlice}
    (h : IsPath n w m) (f : State R L) (v : Fin m → L) : V.wordOp w f (List.ofFn v) =
      ((equiv V).operator (rows w) n m (isSliced_rows h)).mulVec (fun y => f (List.ofFn y)) v :=
  wordOp_ofFn_aux V w f m _ v

/-- Two words of slices have equal official operators exactly if their operators in the proofs agree
on the words of labels for their top ends. -/
theorem operator_eq_iff (V : Canon.VertexModel R L) {n m : ℕ} {w w' : List UnorientedSlice}
    (h : IsPath n w m) (h' : IsPath n w' m) :
    (equiv V).operator (rows w) n m (isSliced_rows h) =
        (equiv V).operator (rows w') n m (isSliced_rows h') ↔
      ∀ f, AgreeAt m (V.wordOp w f) (V.wordOp w' f) := by
  constructor
  · intro H f u hu
    obtain ⟨v, rfl⟩ := exists_ofFn_eq hu
    rw [wordOp_ofFn V h, wordOp_ofFn V h', H]
  · intro H
    refine Matrix.ext_of_mulVec_single fun y => funext fun x => ?_
    have := H (Pi.single (List.ofFn y) 1) (List.ofFn x) List.length_ofFn
    rw [wordOp_ofFn V h, wordOp_ofFn V h'] at this
    have hy : (fun z : Fin n → L => (Pi.single (List.ofFn y) 1 : State R L) (List.ofFn z)) =
        Pi.single y 1 := by
      funext z
      simp [Pi.single_apply, List.ofFn_inj]
    rwa [hy] at this

end Published2.Links.VertexModel
