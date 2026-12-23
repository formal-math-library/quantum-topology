/-
New points on the sums over graphs.
-/
import Canon.Lemmas.FurtherTheory.GiventalAction.Tail

/-!
# New points on all vertices of a graph

If every vertex of the graphs gets new points, all carrying the same series and then forgotten, the
sums over graphs get them as a whole: the exponential of a derivation is multiplicative.

Route: induction on the number of edges, by the recursion which cuts an edge.

## Main results

* `FurtherTheory.Tail.tail_pow_node`: several new points on a curve with a node.
* `FurtherTheory.Tail.graphCoeff_exp_tail`: new points on the vertices of the sums over graphs.
-/

open AlgebraicTopology Finset ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.Tail

/-- A double exponential sum, ordered by the sum of the exponents. -/
theorem sum_factorial_antidiagonal {A : Type*} [AddCommGroup A] [Module ℂ A] (f : ℕ → ℕ → A)
    (K : ℕ) (hf : ∀ i j, K ≤ i + j → f i j = 0) :
    ∑ m ∈ range K, (m.factorial : ℂ)⁻¹ • ∑ ij ∈ antidiagonal m, m.choose ij.1 • f ij.1 ij.2 =
      ∑ i ∈ range K, (i.factorial : ℂ)⁻¹ • ∑ j ∈ range K, (j.factorial : ℂ)⁻¹ • f i j := by
  have e : ∀ m, (m.factorial : ℂ)⁻¹ • ∑ ij ∈ antidiagonal m, m.choose ij.1 • f ij.1 ij.2 =
      ∑ i ∈ range (m + 1), (i.factorial : ℂ)⁻¹ • ((m - i).factorial : ℂ)⁻¹ • f i (m - i) :=
    fun m => by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have hm : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m.factorial_ne_zero
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul, Nat.cast_choose ℂ hi']
      congr 1
      field_simp
  simp only [e]
  rw [sum_range_diag_flip K fun i j => (i.factorial : ℂ)⁻¹ • (j.factorial : ℂ)⁻¹ • f i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_subset (range_subset_range.2 (Nat.sub_le _ _)) fun j _ hj => by
    rw [hf i j (by simp at hj; omega), smul_zero, smul_zero]

variable {M : ModuliIntersectionData.{1}} {r : ℕ} {X Y : IndexedFamily M r}
  {E : ℕ × Fin r → ℕ × Fin r → ℂ} (u : ℕ × Fin r → ℂ)

/-- Several new points see one type only. -/
theorem tail_pow_congr {g n : ℕ} (m : ℕ) {X Y : IndexedFamily M r} (e : X g (n + m) = Y g (n + m)) :
    (tail M u ^ m) X g n = (tail M u ^ m) Y g n := by
  induction m generalizing X Y with
  | zero => exact e
  | succ m ih =>
    refine ih (X := tail M u X) (Y := tail M u Y) (funext fun p => ?_)
    have e' : X g (n + m + 1) = Y g (n + m + 1) := e
    simp [tail, e']

section

variable (hM : M.IsDeligneMumford) (hX : IsVertexClass X) (hY : IsVertexClass Y)

include hM hX

/-- Several new points keep the kind of a family. -/
theorem isVertexClass_tail_pow : ∀ m, IsVertexClass ((tail M u ^ m) X)
  | 0 => hX
  | m + 1 => by
    rw [pow_succ']
    exact isVertexClass_tail hM (isVertexClass_tail_pow m) u

/-- Several new points on a curve with a non-separating node. -/
theorem tail_pow_loop : ∀ m, (tail M u ^ m) (loop M E X) = loop M E ((tail M u ^ m) X)
  | 0 => rfl
  | m + 1 => by
    rw [pow_succ', Module.End.mul_apply, tail_pow_loop m,
      tail_loop hM (isVertexClass_tail_pow u hM hX m), Module.End.mul_apply]

include hY

/-- **Several new points on a curve with a separating node** are shared between the sides. -/
theorem tail_pow_node (hE : ∀ x y, E x y = E y x) (m : ℕ) :
    (tail M u ^ m) (node M E X Y) = ∑ ij ∈ antidiagonal m,
      m.choose ij.1 • node M E ((tail M u ^ ij.1) X) ((tail M u ^ ij.2) Y) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_antidiagonal_choose_succ_nsmul
      fun i j => node M E ((tail M u ^ i) X) ((tail M u ^ j) Y), pow_succ', Module.End.mul_apply,
      ih, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [map_nsmul, tail_node hM (isVertexClass_tail_pow u hM hX _)
      (isVertexClass_tail_pow u hM hY _) u hE, smul_add, add_comm, pow_succ', pow_succ',
      Module.End.mul_apply, Module.End.mul_apply,
      Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

end

/-- The family vanishes on the types of dimension below `m`. -/
def VanishesBelow (m : ℕ) (X : IndexedFamily M r) : Prop :=
  ∀ g n, 2 < 2 * g + n → 3 * g + n - 2 ≤ m → X g n = 0

/-- At a separating node the bounds add. -/
theorem VanishesBelow.node {i j : ℕ} (hX : VanishesBelow i X) (hY : VanishesBelow j Y) :
    VanishesBelow (i + j) (node M E X Y) := fun g n h hij => by
  funext p
  refine (if_pos h).trans (Finset.sum_eq_zero fun s _ => ?_)
  have := s.genus_eq
  have := s.card_add_card_compl
  have := s.stable_fst
  have := s.stable_snd
  by_cases hi : 3 * s.genusFst + (s.legs.card + 1) - 2 ≤ i
  · simp [cross, hX _ _ s.stable_fst hi, pairClass, pairSum]
  · simp [cross, hY _ _ s.stable_snd (by omega), pairClass, pairSum]

/-- At a non-separating node the bound stays. -/
theorem VanishesBelow.loop {m : ℕ} (hX : VanishesBelow m X) : VanishesBelow m (loop M E X) :=
  fun g n h hm => by
    funext p
    refine (if_pos h).trans (Finset.sum_eq_zero fun z _ => ?_)
    have := z.2
    simp [hX z.1 (n + 2) (by omega) (by omega), pairSum]

/-- The push-forward from the separating nodes sees smaller types only. -/
theorem node_congr {X X' Y Y' : IndexedFamily M r} {g n : ℕ}
    (hX : ∀ g' n', 2 < 2 * g' + n' → 3 * g' + n' < 3 * g + n → X g' n' = X' g' n')
    (hY : ∀ g' n', 2 < 2 * g' + n' → 3 * g' + n' < 3 * g + n → Y g' n' = Y' g' n') :
    node M E X Y g n = node M E X' Y' g n := by
  funext p
  refine congrArg (ite (2 < 2 * g + n) · 0) (Finset.sum_congr rfl fun s _ => ?_)
  have := s.genus_eq
  have := s.card_add_card_compl
  have := s.stable_fst
  have := s.stable_snd
  rw [cross, cross, hX _ _ s.stable_fst (by omega), hY _ _ s.stable_snd (by omega)]

/-- The push-forward from the non-separating node sees smaller types only. -/
theorem loop_congr {X X' : IndexedFamily M r} {g n : ℕ} (h : 2 < 2 * g + n)
    (hX : ∀ g' n', 2 < 2 * g' + n' → 3 * g' + n' < 3 * g + n → X g' n' = X' g' n') :
    loop M E X g n = loop M E X' g n := by
  funext p
  refine congrArg (ite (2 < 2 * g + n) · 0) (Finset.sum_congr rfl fun z _ => ?_)
  have := z.2
  rw [hX z.1 (n + 2) (by omega) (by omega)]

section Graphs

variable (hM : M.IsDeligneMumford) (hE : ∀ x y, E x y = E y x) {c c' : IndexedFamily M r}
  (hc : IsVertexClass c) (hc' : IsVertexClass c')

include hM hE hc

/-- The sums over graphs are families of the same kind. -/
theorem isVertexClass_graphCoeff (N : ℕ) : IsVertexClass (graphCoeff M E c N) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  exact ⟨⟨fun g n h p => C.isEvenClass_graphCoeff H hc hE N h p,
    fun g n h σ p => C.pullback_relabel_graphCoeff H hc hE N h σ p⟩,
    C.psiClass_mul_graphCoeff H hc hE N⟩

/-- **The recursion**, in terms of the two push-forwards. -/
theorem smul_graphCoeff_succ (N : ℕ) {g n : ℕ} (h : 2 < 2 * g + n) :
    (((N : ℂ) + 1) • graphCoeff M E c (N + 1)) g n =
      ((1 / 2 : ℂ) • (∑ a : Fin (N + 1), node M E (graphCoeff M E c a) (graphCoeff M E c (N - a)) +
        loop M E (graphCoeff M E c N)) : IndexedFamily M r) g n := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  funext p
  have hG := isVertexClass_graphCoeff hM hE hc
  refine (C.graphCoeff_succ_of_le H hc hE N h (K := 3 * g + n) (by omega) p).trans ?_
  simp only [boundaryPush, edgePair, edgeLoop, pairSum_sum, map_sum, Pi.smul_apply, Pi.add_apply,
    Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [node_apply C H (hG _) (hG _) h le_rfl, loop_apply C H (hG _) h le_rfl]
  rfl

/-- The recursion with new points. -/
theorem smul_tail_pow_graphCoeff_succ (N m : ℕ) {g n : ℕ} (h : 2 < 2 * g + n) :
    (((N : ℂ) + 1) • (tail M u ^ m) (graphCoeff M E c (N + 1))) g n =
      ((1 / 2 : ℂ) • (∑ a : Fin (N + 1), ∑ ij ∈ antidiagonal m, m.choose ij.1 •
          node M E ((tail M u ^ ij.1) (graphCoeff M E c a))
            ((tail M u ^ ij.2) (graphCoeff M E c (N - a))) +
        loop M E ((tail M u ^ m) (graphCoeff M E c N))) : IndexedFamily M r) g n := by
  have hG := isVertexClass_graphCoeff hM hE hc
  have e := tail_pow_congr u m (smul_graphCoeff_succ hM hE hc N (show 2 < 2 * g + (n + m) by omega))
  rw [map_smul, map_smul, map_add, map_sum, tail_pow_loop u hM (hG N)] at e
  simpa only [tail_pow_node u hM (hG _) (hG _) hE] using e

/-- There are no more new points and edges than the dimension. -/
theorem vanishesBelow_tail_pow_graphCoeff (h₀ : ∀ m, VanishesBelow m ((tail M u ^ m) c))
    (N m : ℕ) : VanishesBelow m ((tail M u ^ m) (graphCoeff M E c N)) := by
  induction N using Nat.strong_induction_on generalizing m with
  | _ N ih =>
  rcases N with _ | N
  · rw [show graphCoeff M E c 0 = c from funext fun g => funext fun n => funext fun p =>
      graphCoeff_zero M E c g n p]
    exact h₀ m
  intro g n h hm
  refine smul_right_injective _ (Nat.cast_add_one_ne_zero (R := ℂ) N) ?_
  refine (smul_tail_pow_graphCoeff_succ u hM hE hc N m h).trans ?_
  have e1 : ∀ a : Fin (N + 1), ∀ ij ∈ antidiagonal m, node M E
      ((tail M u ^ ij.1) (graphCoeff M E c a)) ((tail M u ^ ij.2) (graphCoeff M E c (N - a))) g n =
        0 := fun a ij hij =>
    (VanishesBelow.node (ih a (by omega) ij.1) (ih (N - a) (by omega) ij.2)) g n h
      (by rwa [mem_antidiagonal.1 hij])
  have e2 := (ih N (by omega) m).loop (E := E) g n h hm
  funext p
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, e2, Pi.zero_apply, add_zero, smul_zero]
  rw [Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun ij hij => by
    rw [e1 a ij hij, Pi.zero_apply, smul_zero], smul_zero]

include hc' in
/-- **New points on all vertices**: if `c'` is `c` with any number of new points, the sums over
graphs of `c'` are those of `c` with any number of new points. -/
theorem graphCoeff_exp_tail (h₀ : ∀ m, VanishesBelow m ((tail M u ^ m) c))
    (h' : ∀ g n K, 2 < 2 * g + n → 3 * g + n - 2 ≤ K → c' g n =
      (∑ m ∈ range K, (m.factorial : ℂ)⁻¹ • (tail M u ^ m) c : IndexedFamily M r) g n)
    (N g n K : ℕ) (h : 2 < 2 * g + n) (hK : 3 * g + n - 2 ≤ K) :
    graphCoeff M E c' N g n = (∑ m ∈ range K, (m.factorial : ℂ)⁻¹ •
      (tail M u ^ m) (graphCoeff M E c N) : IndexedFamily M r) g n := by
  induction N using Nat.strong_induction_on generalizing g n K with
  | _ N ih =>
  rcases N with _ | N
  · have e : ∀ d : IndexedFamily M r, graphCoeff M E d 0 = d := fun d =>
      funext fun g => funext fun n => funext fun p => graphCoeff_zero M E d g n p
    rw [e, e]
    exact h' g n K h hK
  let G : ℕ → IndexedFamily M r := graphCoeff M E c
  let S : ℕ → IndexedFamily M r := fun a =>
    ∑ m ∈ range K, (m.factorial : ℂ)⁻¹ • (tail M u ^ m) (G a)
  have hS : ∀ a ≤ N, ∀ g' n', 2 < 2 * g' + n' → 3 * g' + n' < 3 * g + n →
      graphCoeff M E c' a g' n' = S a g' n' := fun a ha g' n' h' hlt =>
    ih a (by omega) g' n' K h' (by omega)
  have hnode : ∀ a b, node M E (S a) (S b) g n = ∑ m ∈ range K, (m.factorial : ℂ)⁻¹ •
      ∑ ij ∈ antidiagonal m, m.choose ij.1 •
        node M E ((tail M u ^ ij.1) (G a)) ((tail M u ^ ij.2) (G b)) g n := fun a b => by
    rw [sum_factorial_antidiagonal
      (fun i j => node M E ((tail M u ^ i) (G a)) ((tail M u ^ j) (G b)) g n) K fun i j hij =>
        (vanishesBelow_tail_pow_graphCoeff u hM hE hc h₀ a i).node
          (vanishesBelow_tail_pow_graphCoeff u hM hE hc h₀ b j) g n h (by omega)]
    simp only [S, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  refine smul_right_injective _ (Nat.cast_add_one_ne_zero (R := ℂ) N) ?_
  calc ((N : ℂ) + 1) • graphCoeff M E c' (N + 1) g n
      = (1 / 2 : ℂ) • (∑ a : Fin (N + 1), node M E (graphCoeff M E c' a)
          (graphCoeff M E c' (N - a)) g n + loop M E (graphCoeff M E c' N) g n) := by
        refine (smul_graphCoeff_succ hM hE hc' N h).trans ?_
        simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply]
    _ = (1 / 2 : ℂ) • (∑ a : Fin (N + 1), node M E (S a) (S (N - a)) g n +
          loop M E (S N) g n) := by
        rw [loop_congr h (hS N le_rfl)]
        refine congrArg (fun x => (1 / 2 : ℂ) • (x + _)) (Finset.sum_congr rfl fun a _ => ?_)
        exact node_congr (hS a (by omega)) (hS (N - a) (by omega))
    _ = ∑ m ∈ range K, (m.factorial : ℂ)⁻¹ •
          (((N : ℂ) + 1) • (tail M u ^ m) (graphCoeff M E c (N + 1))) g n := by
        simp only [smul_tail_pow_graphCoeff_succ u hM hE hc N _ h, hnode]
        rw [Finset.sum_comm]
        simp only [S, map_sum, map_smul, Pi.smul_apply, Pi.add_apply, Finset.sum_apply,
          ← Finset.sum_add_distrib, Finset.smul_sum, smul_add, smul_comm (1 / 2 : ℂ)]
        rfl
    _ = _ := by
        simp only [Pi.smul_apply, Finset.sum_apply, Finset.smul_sum, smul_comm ((N : ℂ) + 1)]

end Graphs

end FurtherTheory.Tail
