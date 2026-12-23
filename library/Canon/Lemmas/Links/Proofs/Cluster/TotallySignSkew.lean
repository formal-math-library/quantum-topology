import Canon.Lemmas.Links.Proofs.Cluster.LaurentData
import Mathlib.Tactic.FinCases

/-!
# A matrix that is totally sign-skew-symmetric and not skew-symmetrizable

The proof of the Laurent phenomenon asks of the exchange matrix only that it be sign-skew-symmetric
after every sequence of mutations. This is less than to be skew-symmetrizable: Fomin and Zelevinsky
(Cluster algebras I, Proposition 4.7) give an example with three labels, whose arrows form an
oriented triangle before and after every mutation.

## Main results

* `Published.Links.LaurentTriangle.exists_valid_not_isSkewSymmetrizable`
-/

namespace Published.Links.LaurentTriangle

open ClusterAlgebra _root_.Cluster _root_.Cluster.LaurentPhenomenon StandardForms.ClusterType
open LaurentSeed (exchangeMatrix valid_iff)

/-- The numbers on the edges of an oriented triangle: from the vertex `i` to the next one the first
number `i`, and back the second one. -/
abbrev Edges : Type := (Fin 3 → ℤ) × (Fin 3 → ℤ)

/-- The matrix of an oriented triangle, positive in the direction of the arrows. -/
def triangle (s : Edges) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, s.1 0, -s.2 2; -s.2 0, 0, s.1 1; s.1 2, -s.2 1, 0]

/-- The mutation at the vertex `k` changes the numbers on the opposite edge and turns the arrows
round. -/
def flipEdge (s : Edges) (k : Fin 3) : Edges :=
  (Function.update s.1 (k + 1) (s.2 k * s.2 (k + 2) - s.1 (k + 1)),
    Function.update s.2 (k + 1) (s.1 k * s.1 (k + 2) - s.2 (k + 1)))

/-- Two mutations at the same vertex cancel. -/
theorem flipEdge_flipEdge (s : Edges) (k : Fin 3) : flipEdge (flipEdge s k) k = s := by
  have h1 : k ≠ k + 1 := by fin_cases k <;> decide
  have h2 : k + 2 ≠ k + 1 := by fin_cases k <;> decide
  simp [flipEdge, h1, h2]

/-- The matrix after a mutation. -/
theorem matrixMutation_triangle {s : Edges} (hp : ∀ i, 0 < s.1 i) (hq : ∀ i, 0 < s.2 i)
    (k : Fin 3) : matrixMutation id (triangle s) k = -triangle (flipEdge s k) := by
  have hp' (i) : max (s.1 i) 0 = s.1 i := max_eq_left (hp i).le
  have hq' (i) : max (s.2 i) 0 = s.2 i := max_eq_left (hq i).le
  have hpn (i) : max (-s.1 i) 0 = 0 := max_eq_right (by have := hp i; omega)
  have hqn (i) : max (-s.2 i) 0 = 0 := max_eq_right (by have := hq i; omega)
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [matrixMutation, triangle, flipEdge, abs_mul_add_mul_abs_ediv_two_eq, hp', hq', hpn, hqn]
  all_goals ring

/-- Mutation commutes with the change of all signs. -/
private theorem matrixMutation_neg {ι : Type*} [DecidableEq ι] (B : Matrix ι ι ℤ) (k : ι) :
    matrixMutation id (-B) k = -matrixMutation id B k := by
  ext i j
  simp only [matrixMutation, Matrix.of_apply, Matrix.neg_apply, id_eq,
    abs_mul_add_mul_abs_ediv_two_eq]
  split_ifs
  · rfl
  · rw [neg_neg, neg_neg]
    ring

/-- The edge `e` has grown: its numbers are large in comparison with those of the other edges. -/
structure HasGrown (s : Edges) (e : Fin 3) : Prop where
  /-- The numbers in the direction of the arrows are positive. -/
  pos_fst (i) : 0 < s.1 i
  /-- The numbers in the other direction are positive. -/
  pos_snd (i) : 0 < s.2 i
  /-- No edge is small. -/
  four_le (i) : 4 ≤ s.1 i * s.2 i
  /-- The first number of the edge is large. -/
  le_fst : s.2 (e + 1) * s.2 (e + 2) ≤ 2 * s.1 e
  /-- The second number of the edge is large. -/
  le_snd : s.1 (e + 1) * s.1 (e + 2) ≤ 2 * s.2 e

/-- The estimate for the next edge. -/
theorem two_mul_le {a b c d : ℤ} (ha : 0 < a) (hd : 0 < d) (hbd : 4 ≤ b * d) (h : a * b ≤ 2 * c) :
    2 * a ≤ c * d := by
  nlinarith [mul_le_mul_of_nonneg_right h hd.le, mul_le_mul_of_nonneg_left hbd ha.le]

/-- After an edge has grown, each of the two others grows with the next mutation. -/
theorem HasGrown.next {s : Edges} {e : Fin 3} (h : HasGrown s e) {k : Fin 3} (hk : k + 1 ≠ e) :
    HasGrown (flipEdge s k) (k + 1) := by
  obtain ⟨p, q⟩ := s
  obtain ⟨hp, hq, h4, h1, h2⟩ := h
  dsimp only at hp hq h4 h1 h2
  have h4' (i) : 4 ≤ q i * p i := (h4 i).trans_eq (mul_comm _ _)
  have key : 2 * p (k + 1) ≤ q k * q (k + 2) ∧ 2 * q (k + 1) ≤ p k * p (k + 2) := by
    obtain rfl | rfl := (by decide : ∀ e k : Fin 3, k + 1 ≠ e → e = k ∨ e = k + 2) e k hk
    · exact ⟨two_mul_le (hp _) (hq _) (h4 _) h2, two_mul_le (hq _) (hp _) (h4' _) h1⟩
    · rw [(by decide : ∀ k : Fin 3, k + 2 + 1 = k), (by decide : ∀ k : Fin 3, k + 2 + 2 = k + 1),
        mul_comm] at h1 h2
      rw [mul_comm (q k), mul_comm (p k)]
      exact ⟨two_mul_le (hp _) (hq _) (h4 _) h2, two_mul_le (hq _) (hp _) (h4' _) h1⟩
  have hf := hp (k + 1)
  have hs := hq (k + 1)
  have h5 := h4 (k + 1)
  have e1 : (flipEdge (p, q) k).1 (k + 1) =
      q k * q (k + 2) - p (k + 1) := Function.update_self _ _ _
  have e2 : (flipEdge (p, q) k).2 (k + 1) =
      p k * p (k + 2) - q (k + 1) := Function.update_self _ _ _
  have e3 {i : Fin 3} (hi : i ≠ k + 1) : (flipEdge (p, q) k).1 i = p i :=
    Function.update_of_ne hi _ _
  have e4 {i : Fin 3} (hi : i ≠ k + 1) : (flipEdge (p, q) k).2 i = q i :=
    Function.update_of_ne hi _ _
  have n1 : k ≠ k + 1 := (by decide : ∀ k : Fin 3, k ≠ k + 1) k
  have n2 : k + 2 ≠ k + 1 := (by decide : ∀ k : Fin 3, k + 2 ≠ k + 1) k
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · obtain rfl | hi := eq_or_ne i (k + 1)
    · omega
    · exact e3 hi ▸ hp i
  · obtain rfl | hi := eq_or_ne i (k + 1)
    · omega
    · exact e4 hi ▸ hq i
  · obtain rfl | hi := eq_or_ne i (k + 1)
    · rw [e1, e2]
      nlinarith
    · exact e3 hi ▸ e4 hi ▸ h4 i
  all_goals
    rw [(by decide : ∀ k : Fin 3, k + 1 + 1 = k + 2), (by decide : ∀ k : Fin 3, k + 1 + 2 = k)]
  · rw [e1, e4 n1, e4 n2, mul_comm]
    omega
  · rw [e2, e3 n1, e3 n2, mul_comm]
    omega

/-- The numbers of the example. -/
def start : Edges := (![2, 2, 3], ![3, 3, 2])

/-- What sequences of mutations lead to from the example, with the vertex of the last one; no
vertex is used twice in succession. -/
inductive Reached : Edges → Option (Fin 3) → Prop
  /-- The example itself. -/
  | start : Reached start none
  /-- One more mutation. -/
  | step {s l} (k : Fin 3) : Reached s l → l ≠ some k → Reached (flipEdge s k) (some k)

/-- The edge opposite the last vertex has grown. -/
theorem Reached.hasGrown {s : Edges} {l : Option (Fin 3)} (h : Reached s l) :
    ∀ k ∈ l, HasGrown s (k + 1) := by
  induction h with
  | start => simp
  | step k h hl ih =>
    rintro _ ⟨⟩
    cases h with
    | start =>
      constructor <;> revert k <;> decide
    | step k' h h' =>
      exact (ih k' rfl).next fun h0 => hl (congrArg some (add_right_cancel h0).symm)

/-- All numbers stay positive. -/
theorem Reached.pos {s : Edges} {l : Option (Fin 3)} (h : Reached s l) :
    (∀ i, 0 < s.1 i) ∧ ∀ i, 0 < s.2 i := by
  rcases l with _ | k
  · cases h
    decide
  · exact ⟨(h.hasGrown k rfl).pos_fst, (h.hasGrown k rfl).pos_snd⟩

/-- Every mutation leads to numbers of the same kind. -/
theorem Reached.exists_flipEdge {s : Edges} {l : Option (Fin 3)} (h : Reached s l) (k : Fin 3) :
    ∃ l', Reached (flipEdge s k) l' := by
  by_cases hl : l = some k
  · subst hl
    cases h with
    | step _ h _ => exact ⟨_, by rwa [flipEdge_flipEdge]⟩
  · exact ⟨_, h.step k hl⟩

/-- Every sequence of mutations of the example leads to the matrix of an oriented triangle. -/
theorem exists_foldl_eq (w : List (Fin 3)) : ∃ s l, Reached s l ∧
    (w.foldl (matrixMutation id) (triangle start) = triangle s ∨
      w.foldl (matrixMutation id) (triangle start) = -triangle s) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨_, _, .start, Or.inl rfl⟩
  | append_singleton w k ih =>
    obtain ⟨s, l, h, hs⟩ := ih
    obtain ⟨l', h'⟩ := h.exists_flipEdge k
    refine ⟨_, l', h', ?_⟩
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain hs | hs := hs <;> rw [hs]
    · exact Or.inr (matrixMutation_triangle h.pos.1 h.pos.2 k)
    · rw [matrixMutation_neg, matrixMutation_triangle h.pos.1 h.pos.2 k, neg_neg]
      exact Or.inl rfl

/-- The matrix of an oriented triangle with positive numbers is sign-skew-symmetric. -/
theorem isSignSkewSymmetric_triangle {s : Edges} (hp : ∀ i, 0 < s.1 i) (hq : ∀ i, 0 < s.2 i) :
    IsSignSkewSymmetric (triangle s) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [triangle, hp, hq]

/-- **The condition of the proof is wider**: there are data that satisfy it whose exchange matrix is
not skew-symmetrizable. -/
theorem exists_valid_not_isSkewSymmetrizable :
    ∃ D : Data (Fin 3) PEmpty Unit, D.Valid ∧ ¬ (exchangeMatrix D).IsSkewSymmetrizable := by
  refine ⟨⟨fun _ => (), fun j => Sum.elim (fun i => triangle start i j) PEmpty.elim⟩,
    (valid_iff _).2 fun w => ?_, fun ⟨d, hd, h⟩ => ?_⟩
  · obtain ⟨s, l, h, hs⟩ := exists_foldl_eq w
    have h1 := isSignSkewSymmetric_triangle h.pos.1 h.pos.2
    change IsSignSkewSymmetric (w.foldl (matrixMutation id) (triangle start))
    obtain hs | hs := hs <;> rw [hs]
    · exact h1
    · exact fun i j => by simpa using h1 i j
  · have h0 : 0 < d 2 := hd 2
    have h1 : d 0 * 2 = -(d 1 * -3) := h 0 1
    have h2 : d 1 * 2 = -(d 2 * -3) := h 1 2
    have h3 : d 2 * 3 = -(d 0 * -2) := h 2 0
    omega

end Published.Links.LaurentTriangle
