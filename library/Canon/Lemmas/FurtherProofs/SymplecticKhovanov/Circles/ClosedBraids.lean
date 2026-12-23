/-
The cohomology over the vertices and edges of the cube of a closed braid word.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.EdgeRanks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.StateCircles

/-!
# The cube of a closed braid word

A closed braid word is folded to two matchings of points, one of them with the crossings.  When all
crossings are resolved, the cohomology of the two matchings has a basis of labellings of the circles
of the state.  When one crossing is kept, it still has the dimension of that of some circles.

## Main results

* `SeidelSmith.ArcCalculus.Dots.exists_hasCircles`: the vertices.
* `SeidelSmith.ArcCalculus.Dots.exists_finrank_edge`: the edges.
-/

open Braid Function Module

attribute [local instance] SeidelSmith.DottedSpace.addCommGroup SeidelSmith.DottedSpace.module

namespace SymplecticKhovanov.ArcWord

open SeidelSmith.ArcCalculus

variable {n : ℕ}

/-- The outermost arc of a nest may be written last. -/
theorem nest_succ (q r : ℕ) : nest (q + 1) r = nest q (r + 1) ++ [r] := by
  induction q with
  | zero => rfl
  | succ q ih => rw [nest, ih, nest, List.cons_append, Nat.add_right_comm, Nat.add_assoc]

/-- The arcs that are there first may be added at the end. -/
theorem lower_append (u v : List ℕ) (w : List (Fin (n - 1) × Bool)) :
    lower (u ++ v) w = lower u w ++ v := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih => rw [lower_concat, lower_concat, ih]; simp

/-- The number of the arcs depends only on the strands that cross. -/
theorem length_upper (u : List ℕ) (w : List (Fin (n - 1) × Bool)) :
    (upper u w).length = u.length + ((w.map Prod.fst).map fun i => n - i.val).sum := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih => simp [length_upper_concat, ih]; omega

/-- The arcs above the line lie on the left of the last point. -/
theorem isLeft_upper {u : List ℕ} (hu : IsLeft u) (hn : n ≤ 2 * u.length + 2)
    (w : List (Fin (n - 1) × Bool)) : IsLeft (upper u w) := by
  induction w using List.reverseRecOn with
  | nil => exact hu
  | append_singleton w x ih =>
    have h1 := length_le_length_upper u w
    have h2 := x.1.isLt
    rw [upper_concat]
    exact (isBlock_nest _ _).isLeft ih (by omega)

/-- The arcs below the line lie on the left of the last point. -/
theorem isLeft_lower {u : List ℕ} (hu : IsLeft u) (hn : n ≤ 2 * u.length + 1)
    (w : List (Fin (n - 1) × Bool)) : IsLeft (lower u w) := by
  induction w using List.reverseRecOn with
  | nil => exact hu
  | append_singleton w x ih =>
    have h1 := length_le_length_upper u w
    have h2 := length_lower u w
    have h3 := x.1.isLt
    have h4 := Bool.toNat_le x.2
    rw [lower_concat]
    refine ⟨?_, (isBlock_nest _ _).isLeft ih (by omega)⟩
    rw [List.length_append, length_nest]
    omega

end SymplecticKhovanov.ArcWord

namespace SeidelSmith.ArcCalculus.Dots

open SymplecticKhovanov.ArcWord

variable {Obj V : Type*} {S : ArcCalculus Obj V} {F : Type} [Field F] {D : S.Dots F} {n : ℕ}

/-- **The states of a closed braid word.**  The cohomology of the two matchings of a state has a
basis of labellings of the circles of the state. -/
theorem exists_hasCircles (D : S.Dots F) (h2 : (2 : F) ≠ 0) (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) :
    ∃ e : Fin (2 * (upper (nest n 0) w).length) → (closureDiagram w).Edge, Surjective e ∧ ∀ s,
      (D.value (S.arcs (upper (nest (n - 1) 1) w) D.arc)
        (S.arcs (lower (nest (n - 1) 1) (resolve w s)) D.arc)).HasCircles
          fun p => (closureDiagram w).circleOf s (e p) := by
  classical
  obtain ⟨e, he, hcirc⟩ := exists_edge w
  refine ⟨e, he, fun s => ?_⟩
  have hnest : nest n 0 = nest (n - 1) 1 ++ [0] := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact nest_succ n 0
  have hu := fits_upper_nest w
  have hv := fits_lower_nest (resolve w s)
  have hU : upper (nest n 0) w = upper (nest (n - 1) 1) w ++ [0] := by rw [hnest, upper_append]
  have hL : lower (nest n 0) (resolve w s) = lower (nest (n - 1) 1) (resolve w s) ++ [0] := by
    rw [hnest, lower_append]
  have hl : (upper (nest (n - 1) 1) w).length =
      (lower (nest (n - 1) 1) (resolve w s)).length := by
    rw [length_lower, length_upper, length_upper, map_fst_resolve]
  replace hcirc := hcirc s
  revert e
  rw [hU] at hu ⊢
  rw [hL] at hv ⊢
  rw [List.length_append, List.length_singleton]
  intro e he hcirc
  have := Fintype.ofFinite (Quotient (circles ((upper (nest (n - 1) 1) w).length + 1)
    (upper (nest (n - 1) 1) w ++ [0]) (lower (nest (n - 1) 1) (resolve w s) ++ [0])))
  exact DottedSpace.HasCircles.of_isSame (g := id) (ε := 1) (s := 1)
    (DottedSpace.isSame_relabel fun _ => rfl) (D.hasCircles_arcs h2 hu hv hl) (fun _ h => h)
    (((closureDiagram w).circleOf_surjective s).comp he) Quotient.mk_surjective
    (fun x y => (hcirc x y).symm.trans Quotient.eq.symm) (fun _ => .inl rfl)
    fun p => by simp [← two_mul]

/-- **The edges of the cube.**  With one crossing kept the two matchings have the cohomology of some
circles. -/
theorem exists_finrank_edge (h : D.ranks.IsTurning) (h2 : (2 : F) ≠ 0) (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (s : (closureDiagram w).State) (k : Fin w.length) :
    ∃ c, finrank F (D.value (S.arcs (upper (nest (n - 1) 1) w) D.arc)
      (S.arcs (lower [] ((resolve w s).drop (k + 1))) (S.twist (2 * n - (w.get k).1) (w.get k).2
        (S.arcs (nest (n - (w.get k).1) n ++ lower (nest (n - 1) 1) ((resolve w s).take k))
          D.arc)))).carrier = 2 ^ c := by
  have hk : k.val < (resolve w s).length := by rw [length_resolve]; exact k.2
  have hw : w.map Prod.fst = ((resolve w s).take k).map Prod.fst ++
      (w.get k).1 :: ((resolve w s).drop (k + 1)).map Prod.fst := by
    conv_lhs => rw [← map_fst_resolve w s, ← List.take_append_drop k (resolve w s),
      List.drop_eq_getElem_cons hk, List.map_append, List.map_cons, getElem_resolve]
  generalize w.get k = x at hw ⊢
  generalize (resolve w s).take k = w₁ at hw ⊢
  generalize (resolve w s).drop (k + 1) = w₂ at hw ⊢
  have hx := x.1.isLt
  have h0 : IsLeft (nest (n - 1) 1) := (List.append_nil (nest (n - 1) 1)) ▸
    (isBlock_nest _ _).isLeft (r := 1) trivial le_rfl
  have h1 := length_nest (n - 1) 1
  have h3 := length_upper (nest (n - 1) 1) w₁
  have h4 := length_lower (nest (n - 1) 1) w₁
  refine D.exists_finrank_eq h h2 (isLeft_upper h0 (by omega) w) ?_ ?_ ?_
  · rw [← lower_append, List.nil_append]
    refine isLeft_lower ((isBlock_nest _ _).isLeft (isLeft_lower h0 (by omega) w₁) ?_) ?_ w₂
    · omega
    · rw [List.length_append, length_nest]
      omega
  · simp only [length_upper, hw, List.length_append, length_nest, length_lower, List.map_append,
      List.map_cons, List.sum_append, List.sum_cons, List.length_nil]
    omega
  · rw [List.length_append, length_nest]
    omega

end SeidelSmith.ArcCalculus.Dots
