/-
A chain of labels at whose end the poles of the generating function meet, for `q = ±1`.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Parameters.Chain

/-!
# Where the eigenvalues along a chain meet

If at the end of a straight path all steps but the step back have the eigenvalue of the step that
would go on straight, then a shifted quantum integer vanishes. For `q = ±1` this gives the loop
value. Along a chain of labels this happens at the end, or at the first vertex where the
Jucys–Murphy element does not separate the step along the chain from the step to the side.

* `TubaWenzl.Tower.OnGraph.shifted_eq_zero`: the quantum integer.
* `TubaWenzl.IsChain.good_or_exists`: the alternative along a chain.
* `TubaWenzl.IsChain.exists_loop_eq`: the loop value for a chain without a neighbour after its end.
-/

open CategoryTheory MonoidalCategory Limits KazhdanWenzl TensorCat

universe w v u z

namespace TubaWenzl

namespace Param

variable {k : Type*} [Field k] {P : Param k}

/-- For `q = ±1` the quantum integers do not vanish. -/
theorem qz_ne_zero_of_eta [CharZero k] (hη : P.eta = 0) {j : ℤ} (hj : j ≠ 0) : P.qz j ≠ 0 := by
  rw [P.qz_of_eta_eq_zero hη]
  exact mul_ne_zero (Int.cast_ne_zero.2 hj) (zpow_ne_zero _ P.q.ne_zero)

/-- For `q = ±1` a shifted quantum integer is up to sign the sum of the loop value and an
integer. -/
theorem shifted_of_eta (hη : P.eta = 0) (j : ℤ) :
    P.shifted j = (P.q : k) ^ j * (P.d - 1 + j * (P.r * P.q)) := by
  have h1 := P.sq_r_of_eta_eq_zero hη
  have hr : (P.r : k)⁻¹ = P.r := inv_eq_of_mul_eq_one_left h1
  rw [shifted, P.qz_of_eta_eq_zero hη, zpow_add_one₀ P.q.ne_zero, hr]
  ring

/-- For `q = ±1` a zero of the shifted quantum integers is the loop value. -/
theorem d_eq_of_shifted_eq_zero (hη : P.eta = 0) {j : ℤ} (h : P.shifted j = 0) :
    P.d = 1 - j * (P.r * P.q) := by
  rw [shifted_of_eta hη] at h
  have := (mul_eq_zero.1 h).resolve_left (zpow_ne_zero _ P.q.ne_zero)
  linear_combination this

end Param

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsTensor k C] [BraidedCategory C] {ι : Type z}
  {nb : ι → Finset ι} {L : ι → C} {X : C} {P : Param k} {T : Tower P fun n => End (lpow X n)}
  {p : ExactPairing X X} {γ : k}

namespace Tower.OnGraph

variable {o w : ι} {c : T.OnGraph p γ nb L o}
  (hw : ∀ a : GraphPath nb o 2 w, (T.g 0 : End (lpow X 2)) * c.idem a =
    (-(P.q : k)⁻¹) • c.idem a)

include hw in
/-- **The shifted quantum integer** where all steps but the step back have one eigenvalue. -/
theorem shifted_eq_zero (h2 : P.shifted 2 + 1 ≠ 0) {n : ℕ} (hn : P.qz (n + 1 : ℕ) ≠ 0) {x : ι}
    {a : GraphPath nb o n x} {y : nb x} (h : (a.cons y).IsStraight w) (hg : c.AllGood (a.cons y))
    (hv : ∀ z, z ≠ c.turn y → c.val (a.cons y) z = P.up (n + 1)) :
    P.shifted (1 - (n + 1 : ℕ)) = 0 := by
  classical
  have g := isTriple hw h hg (out := ∅) (rest := Finset.univ.erase (c.turn y)) (by simp) (by simp)
    (by simp) (fun z => by simp [or_iff_not_imp_left]) fun z hz => hv z (Finset.ne_of_mem_erase hz)
  have e := (g.merge_up rfl).eq_colPoly (P.q : k)
  rw [sub_self, mul_zero, mul_zero, zero_mul, zero_mul, add_zero, add_zero, P.colPoly_side] at e
  simpa only [zero_eq_mul, mul_eq_zero, P.q.ne_zero, inv_eq_zero, P.r.ne_zero, h2, hn, false_or,
    Units.ne_zero] using e

end Tower.OnGraph

namespace IsChain

variable {x s : ℕ → ι} {N : ℕ} {c : T.OnGraph p γ nb L (x 0)}

omit [CharZero k] in
/-- Either the Jucys–Murphy elements commute with the chain, or there is a first vertex where they
do not separate the step along the chain from the step to the side. -/
theorem good_or_exists (h : IsChain nb x s N) : (∀ j hj, c.Good (h.path j hj)) ∨
    ∃ j, ∃ hj : j + 1 < N, (∀ i hi, i ≤ j + 1 → c.Good (h.path i hi)) ∧
      c.val (h.path (j + 1) hj.le) (h.next hj) = c.val (h.path (j + 1) hj.le) (h.side hj) := by
  by_contra hno
  push Not at hno
  exact hno.1.elim fun j hj => hj.elim fun hj' hg => hg (h.good_path hno.2 j hj')

variable (hη : P.eta = 0)
  (hw : ∀ a : GraphPath nb (x 0) 2 (x 2), (T.g 0 : End (lpow X 2)) * c.idem a =
    (-(P.q : k)⁻¹) • c.idem a)
  (hs : ∀ a : GraphPath nb (x 0) 2 (s 0), (T.g 0 : End (lpow X 2)) * c.idem a =
    (P.q : k) • c.idem a)

include hη hw hs in
/-- At the vertex after the unit the residue at `q` does not vanish. -/
theorem shifted_two_add_one_ne (h : IsChain nb x s N) (hN : 1 < N) (h1 : P.shifted 1 ≠ 0) :
    P.shifted 2 + 1 ≠ 0 := by
  have g := Tower.OnGraph.isTriple hw (h.isStraight_path 1 hN.le)
    ⟨trivial, Tower.OnGraph.good_one (c := c) _⟩ (out := {h.next hN}) (rest := {h.side hN})
    (v := P.q) (fun z hz => Finset.mem_singleton.1 hz ▸ h.isStraight_path 2 hN)
    (Finset.disjoint_singleton.2 fun e => (h.side_ne 0 hN).2 (congrArg Subtype.val e).symm)
    (fun hz => (h.side_ne 0 hN).1 (congrArg Subtype.val (Finset.mem_singleton.1 hz)).symm)
    (fun z => by
      simp only [Finset.mem_singleton, Subtype.ext_iff]
      exact h.nb_eq 0 hN z z.2)
    (fun z hz => by rw [Finset.mem_singleton.1 hz]; exact h.val_side_zero hs hN)
  refine (Column.shifted_two_add_one_ne_of_isTriple (Param.qz_ne_zero_of_eta hη two_ne_zero) h1 g
    ?_).1
  rw [Finset.sum_singleton]
  exact (Tower.OnGraph.weight_back (Tower.OnGraph.good_one _) _).1

omit [IsAlgClosed k] [CharZero k] [IsTensor k C] in
/-- All beginnings of a part of the chain are good. -/
theorem allGood_path_of_le (h : IsChain nb x s N) : ∀ j hj,
    (∀ i hi, i ≤ j → c.Good (h.path i hi)) → c.AllGood (h.path j hj)
  | 0, _, _ => trivial
  | j + 1, hj, hg => ⟨h.allGood_path_of_le j _ fun i hi hij => hg i hi (by omega), hg _ hj le_rfl⟩

include hη hw hs in
/-- **The loop value at a vertex of a chain** where all steps but the step back have one
eigenvalue. -/
theorem loop_eq (h : IsChain nb x s N) (hN : 1 < N) (h1 : P.shifted 1 ≠ 0) {j : ℕ} (hj : j + 1 ≤ N)
    (hg : ∀ i hi, i ≤ j + 1 → c.Good (h.path i hi))
    (hv : ∀ z : nb (x (j + 1)), (z : ι) ≠ x j → c.val (h.path (j + 1) hj) z = P.up (j + 1)) :
    P.d = 1 + j * (P.r * P.q) := by
  have e := Param.d_eq_of_shifted_eq_zero hη <|
    Tower.OnGraph.shifted_eq_zero hw (h.shifted_two_add_one_ne hη hw hs hN h1)
      (Param.qz_ne_zero_of_eta hη (by omega)) (h.isStraight_path (j + 1) hj)
      (h.allGood_path_of_le _ _ hg) fun z hz => hv z fun e => hz (Subtype.ext e)
  rw [e]
  push_cast
  ring

include hη hw hs in
/-- The loop value where the Jucys–Murphy element does not separate the step along the chain from
the step to the side. -/
theorem loop_eq_of_val_eq (h : IsChain nb x s N) (h1 : P.shifted 1 ≠ 0)
    (hv : ∀ hN : 2 < N, c.val (h.path 2 hN.le) (h.side hN) ≠ P.up 2) {j : ℕ} (hj : j + 1 < N)
    (hg : ∀ i hi, i ≤ j + 1 → c.Good (h.path i hi))
    (he : c.val (h.path (j + 1) hj.le) (h.next hj) = c.val (h.path (j + 1) hj.le) (h.side hj)) :
    2 ≤ j ∧ P.d = 1 + j * (P.r * P.q) := by
  have hup : c.val (h.path (j + 1) hj.le) (h.next hj) = P.up (j + 1) :=
    Tower.OnGraph.val_eq_up hw (hg _ _ le_rfl) (h.isStraight_path (j + 2) hj)
  refine ⟨?_, h.loop_eq hη hw hs (by omega) h1 hj.le hg fun z hz => ?_⟩
  · by_contra hlt
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [h.val_side_zero hs hj] at he
      exact Column.side_sub_ne (n := 1) (by
        rw [Nat.cast_one]
        exact Param.qz_ne_zero_of_eta hη two_ne_zero) (sub_eq_zero.2 (he.symm.trans hup))
    · exact hv hj (he.symm.trans hup)
  · rcases h.nb_eq j hj z z.2 with e | e | e
    · exact absurd e hz
    · exact (congrArg _ (Subtype.ext e)).trans hup
    · exact (congrArg _ (Subtype.ext e)).trans (he.symm.trans hup)

include hη hw hs in
/-- **The loop value for a chain without a neighbour after its end.** -/
theorem exists_loop_eq (h : IsChain nb x s N) (hN : 3 ≤ N) (hend : ∀ y ∈ nb (x N), y = x (N - 1))
    (h1 : P.shifted 1 ≠ 0)
    (hv : ∀ hN : 2 < N, c.val (h.path 2 hN.le) (h.side hN) ≠ P.up 2) :
    ∃ j : ℕ, 2 ≤ j ∧ P.d = 1 + j * (P.r * P.q) := by
  rcases h.good_or_exists (c := c) with hg | ⟨j, hj, hg, he⟩
  · obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
    exact ⟨j, by omega, h.loop_eq hη hw hs (by omega) h1 le_rfl (fun i hi _ => hg i hi)
      fun z hz => absurd (hend z z.2) hz⟩
  · exact ⟨j, h.loop_eq_of_val_eq hη hw hs h1 hv hj hg he⟩

end IsChain

end TubaWenzl
