import Canon.Lemmas.FurtherTheorems.IndexFour.TensorAction
import Canon.Lemmas.FurtherTheorems.IndexFour.Transport

/-!
# A connection with two given unitary matrices as holonomies

On the complete bipartite graph with three vertices in each class, two unitary matrices `g` and `h`
of size two are put on two disjoint edges and the identity on the others. The parallel sections of
the powers of this connection are the common fixed vectors of `g` and `h` in the tensor powers of
the matrices of size two.

## Main definitions

* `FurtherTheorems.IndexFour.Transport.power`: the powers of the product of a connection with its
  conjugate.
* `FurtherTheorems.IndexFour.bipartite`: the graph.
* `FurtherTheorems.IndexFour.holonomy`: the parallel transport.

## Main results

* `FurtherTheorems.IndexFour.finrank_flat_holonomy`: the flat fields are the common fixed vectors.
-/

open Matrix Subfactor
open scoped ComplexConjugate

namespace FurtherTheorems.IndexFour

variable {K : StringGraph}

namespace Frame

variable {δ : Connection K K} {I J : Type*}

/-- A framing with other labels. -/
def relabel (F : Frame δ I) (e : I ≃ J) : Frame δ J where
  edge := (Equiv.prodCongr (Equiv.refl _) e.symm).trans F.edge
  s_edge _ := F.s_edge _
  t_edge _ := F.t_edge _

end Frame

namespace Transport

variable (T : Transport K)

/-- The framing of the connection of a parallel transport. -/
def frame : Frame T.conn (Fin 2) where
  edge := Equiv.refl _
  s_edge _ := rfl
  t_edge _ := rfl

/-- The powers of the product of the connection with its conjugate. -/
noncomputable def power : ℕ → Connection K K
  | 0 => Connection.one K
  | k + 1 => (power k).comp (T.conn.comp T.conn.dual)

/-- The framing of the powers. -/
noncomputable def powerFrame : ∀ k, Frame (T.power k) (Fin k → Fin 2 × Fin 2)
  | 0 => (Frame.one K).relabel (Equiv.ofUnique _ _)
  | k + 1 => ((powerFrame k).comp (T.frame.comp T.frame.dual)).relabel
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin 2 × Fin 2))

/-- The cells of the powers between neighbours. -/
theorem mat_powerFrame {a b : K.V} (hab : K.adj a b) :
    ∀ k, (T.powerFrame k).mat a b = action (T.u a b) k := by
  intro k
  induction k with
  | zero =>
    ext p q
    change (if K.adj a b then 1 else 0) = action (T.u a b) 0 p q
    rw [if_pos hab, action, of_apply, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    ext p q
    change (T.powerFrame k).mat a b (Fin.init p) (Fin.init q) *
      ((if K.adj a b then T.u a b (p (Fin.last k)).1 (q (Fin.last k)).1 else 0) *
        if K.adj b a then T.u b a (q (Fin.last k)).2 (p (Fin.last k)).2 else 0) = _
    rw [ih, if_pos hab, if_pos (K.adj_symm hab), T.symm a b hab, conjTranspose_apply, action,
      action, of_apply, of_apply, Fin.prod_univ_castSucc]
    rfl

end Transport

/-- The complete bipartite graph with three vertices in each class. -/
@[reducible] noncomputable def bipartite : StringGraph where
  V := Bool × Fin 3
  adj a b := a.1 ≠ b.1
  adj_symm h := h.symm
  start a := a.1 = true
  start_iff_not {a b} h := by
    rcases a with ⟨_ | _, _⟩ <;> rcases b with ⟨_ | _, _⟩ <;> simp_all
  μ _ := 1
  μ_pos _ := one_pos
  β := 3
  β_pos := three_pos
  sum_μ a := by
    refine (Fintype.sum_prod_type _).trans ?_
    rw [Fintype.sum_bool]
    rcases a with ⟨_ | _, _⟩ <;> simp

/-- The graph is connected. -/
theorem isConnected_bipartite : bipartite.IsConnected := by
  have h1 : ∀ a b : Bool × Fin 3, a.1 ≠ b.1 → Relation.ReflTransGen bipartite.adj a b :=
    fun a b h => Relation.ReflTransGen.single h
  intro a b
  by_cases h : a.1 = b.1
  · exact (h1 a (!a.1, 0) (by simp)).trans (h1 (!a.1, 0) b (by simp [h]))
  · exact h1 a b h

section Holonomy

variable (g h : Matrix (Fin 2) (Fin 2) ℂ)

/-- The matrices on the edges: `g` on one edge, `h` on another one that has no end in common with
it, and the identity on the others. -/
def edgeMatrix (i j : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  if i = 1 ∧ j = 1 then g else if i = 2 ∧ j = 2 then h else 1

variable {g h} (hg : g * gᴴ = 1) (hh : h * hᴴ = 1)

include hg hh in
/-- The matrices on the edges are unitary. -/
theorem edgeMatrix_mul (i j : Fin 3) : edgeMatrix g h i j * (edgeMatrix g h i j)ᴴ = 1 := by
  unfold edgeMatrix
  split_ifs
  · exact hg
  · exact hh
  · simp

/-- The parallel transport with the holonomies `g` and `h`. -/
def holonomy : Transport bipartite where
  u a b := if a.1 then edgeMatrix g h a.2 b.2 else (edgeMatrix g h b.2 a.2)ᴴ
  symm a b hab := by
    rcases a with ⟨_ | _, i⟩ <;> rcases b with ⟨_ | _, j⟩
    · exact absurd rfl hab
    · exact (conjTranspose_conjTranspose _).symm
    · rfl
    · exact absurd rfl hab
  unitary a b _ := by
    rcases a with ⟨_ | _, i⟩
    · change (edgeMatrix g h b.2 i)ᴴ * (edgeMatrix g h b.2 i)ᴴᴴ = 1
      rw [conjTranspose_conjTranspose]
      exact mul_eq_one_comm.1 (edgeMatrix_mul hg hh b.2 i)
    · exact edgeMatrix_mul hg hh i b.2

/-- **The flat fields into the powers of the connection are the common fixed vectors.** -/
theorem finrank_flat_holonomy (k : ℕ) :
    Module.finrank ℂ (Connection.Flat (Connection.one bipartite) ((holonomy hg hh).power k)) =
      Module.finrank ℂ (fixed g h k) := by
  rw [((holonomy hg hh).powerFrame k).flatEquiv.finrank_eq]
  set F := (holonomy hg hh).powerFrame k
  have hmat : ∀ i j, F.mat (true, i) (false, j) = action (edgeMatrix g h i j) k := fun i j =>
    (holonomy hg hh).mat_powerFrame (a := (true, i)) (b := (false, j)) Bool.false_ne_true.symm k
  have hmat' : ∀ i j, F.mat (false, j) (true, i) = action (edgeMatrix g h i j)ᴴ k := fun i j =>
    (holonomy hg hh).mat_powerFrame (a := (false, j)) (b := (true, i)) Bool.false_ne_true k
  have hone : ∀ (x : (Fin k → Fin 2 × Fin 2) → ℂ), action 1 k *ᵥ x = x := fun x => by
    rw [action_one, one_mulVec]
  have hconst : ∀ x ∈ F.parallel, ∀ v, x v = x (true, 0) := by
    intro x hx
    have h1 : ∀ j, x (false, j) = x (true, 0) := fun j => by
      have := hx (true, 0) (false, j) Bool.false_ne_true.symm
      rw [hmat, show edgeMatrix g h 0 j = 1 from (if_neg (by simp)).trans (if_neg (by simp)),
        hone] at this
      exact this.symm
    have h2 : ∀ i, x (true, i) = x (true, 0) := fun i => by
      have := hx (true, i) (false, 0) Bool.false_ne_true.symm
      rwa [hmat, show edgeMatrix g h i 0 = 1 from (if_neg (by simp)).trans (if_neg (by simp)),
        hone, h1] at this
    rintro ⟨_ | _, i⟩
    exacts [h1 i, h2 i]
  refine LinearEquiv.finrank_eq
    { toFun := fun x => ⟨x.1 (true, 0), ?_, ?_⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun _ => y.1, ?_⟩
      left_inv := fun x => Subtype.ext (funext fun v => (hconst x.1 x.2 v).symm)
      right_inv := fun y => rfl }
  · have := x.2 (true, 1) (false, 1) Bool.false_ne_true.symm
    rw [hmat, hconst x.1 x.2, hconst x.1 x.2 (false, 1)] at this
    exact this.symm
  · have := x.2 (true, 2) (false, 2) Bool.false_ne_true.symm
    rw [hmat, hconst x.1 x.2, hconst x.1 x.2 (false, 2)] at this
    exact this.symm
  · have h1 : ∀ i j, action (edgeMatrix g h i j) k *ᵥ y.1 = y.1 := fun i j => by
      unfold edgeMatrix
      split_ifs
      · exact y.2.1
      · exact y.2.2
      · exact hone _
    have h2 : ∀ i j, action (edgeMatrix g h i j)ᴴ k *ᵥ y.1 = y.1 := fun i j => by
      conv_lhs => rw [← h1 i j]
      rw [mulVec_mulVec, ← action_mul, mul_eq_one_comm.1 (edgeMatrix_mul hg hh i j), hone]
    rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ hab
    · exact absurd rfl hab
    · rw [hmat', h2]
    · rw [hmat, h1]
    · exact absurd rfl hab

end Holonomy

end FurtherTheorems.IndexFour
