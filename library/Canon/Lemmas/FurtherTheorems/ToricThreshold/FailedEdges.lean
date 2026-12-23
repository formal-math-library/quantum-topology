import Canon.Lemmas.FurtherTheorems.ToricThreshold.RandomEdges
import Canon.Lemmas.ToricCode.Trail
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-!
# Trails through failed edges

The edges of a finite multigraph fail independently.  A trail passes through failed edges and
others.  Only the failed edges are recorded, together with a bound for the edges in between that
depends on where the trail leaves one failed edge and enters the next.  The weighted number of
such records has a mean that is geometric in the number of failed edges, and it bounds the
weight of every trail.
-/

open Finset EdgeTrail

namespace FurtherTheorems.ToricThreshold

variable {V ι : Type*} [DecidableEq V] [Fintype V] [DecidableEq ι] [Fintype ι] (s t : ι → V)

/-- The edges at a vertex. -/
abbrev edgesAt (v : V) : Finset ι := {e | s e = v ∨ t e = v}

/-- The weighted number of sequences of `n` different edges of `E` that follow the edge `m`, left
at the vertex `x`: an edge `e` counts `g e`, and going on from `m` at `x` to `e` at its endpoint
`u` counts `K x m u e`. -/
def linkSum (g : ι → ℝ) (K : V → ι → V → ι → ℝ) : ℕ → Finset ι → V → ι → ℝ
  | 0, _, _, _ => 1
  | n + 1, E, x, m => ∑ u, ∑ e ∈ edgesAt s t u,
      g e * K x m u e * if e ∈ E then linkSum g K n (E.erase e) (other s t e u) e else 0

variable {s t}

omit [Fintype V] [DecidableEq ι] in
/-- An edge lies at its endpoint opposite to a vertex. -/
theorem mem_edgesAt_other (e : ι) (v : V) : e ∈ edgesAt s t (other s t e v) := by
  simp only [mem_filter, mem_univ, true_and, other]
  split_ifs <;> simp

variable {g : ι → ℝ} {K : V → ι → V → ι → ℝ}

/-- The weighted numbers of sequences are non-negative. -/
theorem linkSum_nonneg (hg : ∀ e, 0 ≤ g e) (hK : ∀ x m u e, 0 ≤ K x m u e) (n : ℕ) (E : Finset ι)
    (x : V) (m : ι) : 0 ≤ linkSum s t g K n E x m := by
  induction n generalizing E x m with
  | zero => exact zero_le_one
  | succ n ih =>
    refine sum_nonneg fun u _ => sum_nonneg fun e _ => mul_nonneg (mul_nonneg (hg e) (hK ..)) ?_
    split_ifs
    exacts [ih .., le_rfl]

/-- The weighted numbers of sequences increase with the set of edges. -/
theorem monotone_linkSum (hg : ∀ e, 0 ≤ g e) (hK : ∀ x m u e, 0 ≤ K x m u e) (n : ℕ) (x : V)
    (m : ι) : Monotone fun E => linkSum s t g K n E x m := by
  induction n generalizing x m with
  | zero => exact monotone_const
  | succ n ih =>
    refine fun E F hEF => sum_le_sum fun u _ => sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hg e) (hK ..))
    split_ifs with hE hF
    exacts [ih _ _ (erase_subset_erase e hEF), absurd (hEF hE) hF, linkSum_nonneg hg hK .., le_rfl]

variable {p : ι → ℝ}

/-- The mean weighted number of sequences of `n` failed edges is at most `r ^ n`, if the weights
of the steps from any failed edge to the next add up to at most `r`. -/
theorem sum_errorWeight_linkSum_le (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e ≤ 1) (hg : ∀ e, 0 ≤ g e)
    (hK : ∀ x m u e, 0 ≤ K x m u e) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ x, ∀ m ∈ edgesAt s t x, ∑ u, ∑ e ∈ edgesAt s t u, p e * g e * K x m u e ≤ r) (n : ℕ)
    {x : V} {m : ι} (hm : m ∈ edgesAt s t x) :
    ∑ E, errorWeight p E * linkSum s t g K n E x m ≤ r ^ n := by
  induction n generalizing x m with
  | zero => simp [linkSum, sum_errorWeight]
  | succ n ih =>
    calc ∑ E, errorWeight p E * linkSum s t g K (n + 1) E x m
        = ∑ u, ∑ e ∈ edgesAt s t u, g e * K x m u e * ∑ E, errorWeight p E *
            (if e ∈ E then linkSum s t g K n (E.erase e) (other s t e u) e else 0) := by
          simp only [linkSum, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun e _ => sum_congr rfl fun E _ => by ring
      _ ≤ ∑ u, ∑ e ∈ edgesAt s t u, p e * g e * K x m u e * r ^ n := by
          refine sum_le_sum fun u _ => sum_le_sum fun e _ => ?_
          have h := (sum_errorWeight_erase_le h0 h1
            (monotone_linkSum (s := s) (t := t) hg hK n (other s t e u) e) e).trans
            (mul_le_mul_of_nonneg_left (ih (mem_edgesAt_other e u)) (h0 e))
          calc _ ≤ g e * K x m u e * (p e * r ^ n) :=
                mul_le_mul_of_nonneg_left h (mul_nonneg (hg e) (hK ..))
            _ = _ := by ring
      _ ≤ r ^ (n + 1) := by
          simp only [← sum_mul]
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (hr x m hm) (pow_nonneg hr0 n)

/-- The weight of a list of edges in which the edges of `E` count `g` and the others `y`. -/
def listWeight (g : ι → ℝ) (y : ℝ) (E : Finset ι) (l : List ι) : ℝ :=
  (l.map fun e => if e ∈ E then g e else y).prod

omit [Fintype ι] in
/-- Weights of lists are non-negative. -/
theorem listWeight_nonneg (hg : ∀ e, 0 ≤ g e) {y : ℝ} (hy : 0 ≤ y) (E : Finset ι) (l : List ι) :
    0 ≤ listWeight g y E l :=
  List.prod_nonneg fun a ha => by
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
    split_ifs
    exacts [hg e, hy]

omit [Fintype ι] in
/-- An edge outside a list does not matter for its weight. -/
theorem listWeight_erase {y : ℝ} {E : Finset ι} {e : ι} {l : List ι} (h : e ∉ l) :
    listWeight g y (E.erase e) l = listWeight g y E l := by
  refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
  simp [ne_of_mem_of_not_mem ha h]

/-- The weight of a trail is at most the weighted number of sequences of as many edges of `E`, if
the steps of the sequences allow for the edges of the trail in between. -/
theorem listWeight_le_linkSum (hg : ∀ e, 0 ≤ g e) (hK : ∀ x m u e, 0 ≤ K x m u e) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hrun : ∀ x, ∀ m ∈ edgesAt s t x, ∀ l u, IsWalk s t x l u → ∀ e ∈ edgesAt s t u,
      (m :: (l ++ [e])).Nodup → y ^ l.length ≤ K x m u e)
    (l₂ : List ι) {w : V} (E : Finset ι) {x : V} {m : ι} (hm : m ∈ edgesAt s t x) (l₁ : List ι)
    {u : V} (h₁ : IsWalk s t x l₁ u) (h₂ : IsWalk s t u l₂ w) (hl : (m :: (l₁ ++ l₂)).Nodup) :
    y ^ l₁.length * listWeight g y E l₂ ≤
      linkSum s t g K (l₂.countP (· ∈ E)) E x m := by
  induction l₂ generalizing E x m l₁ u with
  | nil => simpa [listWeight, linkSum] using pow_le_one₀ hy0 hy1
  | cons e l₂ ih =>
    obtain ⟨he, hwalk⟩ := h₂
    have he' : e ∈ edgesAt s t u := by simpa using he
    have hmem : e ∉ l₂ := by
      have := (List.nodup_append.mp (List.nodup_cons.mp hl).2).2.1
      exact (List.nodup_cons.mp this).1
    by_cases heE : e ∈ E
    · have hcount : (e :: l₂).countP (· ∈ E) = l₂.countP (· ∈ E.erase e) + 1 := by
        rw [List.countP_cons_of_pos (by simpa using heE)]
        refine congrArg (· + 1) (List.countP_congr fun a ha => ?_)
        simp [ne_of_mem_of_not_mem ha hmem]
      have hnext := ih (E.erase e) (mem_edgesAt_other e u) [] rfl hwalk (by
        simpa using (List.nodup_append.mp (List.nodup_cons.mp hl).2).2.1)
      rw [List.length_nil, pow_zero, one_mul, listWeight_erase hmem] at hnext
      have hstep := hrun x m hm l₁ u h₁ e he' (hl.sublist (by simp))
      have hterm : ∀ u' e', 0 ≤ g e' * K x m u' e' * (if e' ∈ E then linkSum s t g K
          (l₂.countP (· ∈ E.erase e)) (E.erase e') (other s t e' u') e' else 0) := fun u' e' =>
        mul_nonneg (mul_nonneg (hg e') (hK ..)) (by
          split_ifs
          exacts [linkSum_nonneg hg hK .., le_rfl])
      rw [hcount, linkSum]
      refine le_trans ?_ (single_le_sum (fun u' _ => sum_nonneg fun e' _ => hterm u' e')
        (mem_univ u))
      refine le_trans ?_ (single_le_sum (fun e' _ => hterm u e') he')
      rw [if_pos heE]
      have hge : listWeight g y E (e :: l₂) = g e * listWeight g y E l₂ := by
        simp [listWeight, heE]
      rw [hge]
      calc y ^ l₁.length * (g e * listWeight g y E l₂)
          = g e * y ^ l₁.length * listWeight g y E l₂ := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hstep (hg e)) hnext
          (listWeight_nonneg hg hy0 ..) (mul_nonneg (hg e) (hK ..))
    · have hcount : (e :: l₂).countP (· ∈ E) = l₂.countP (· ∈ E) :=
        List.countP_cons_of_neg (by simpa using heE)
      have hge : listWeight g y E (e :: l₂) = y * listWeight g y E l₂ := by
        simp [listWeight, heE]
      have := ih E hm (l₁ ++ [e]) (h₁.concat he) hwalk (by simpa using hl)
      rw [hcount, hge, ← mul_assoc, ← pow_succ]
      simpa using this

variable (s t) in
/-- The weighted number of sequences of at most `N` different edges of `E`, starting with any of
them. -/
def recordSum (g : ι → ℝ) (K : V → ι → V → ι → ℝ) (N : ℕ) (E : Finset ι) : ℝ :=
  ∑ u, ∑ e ∈ edgesAt s t u, g e *
    if e ∈ E then ∑ n ∈ range N, linkSum s t g K n (E.erase e) (other s t e u) e else 0

/-- The weight of a trail through an edge of `E` is at most the weighted number of sequences. -/
theorem listWeight_le_recordSum (hg : ∀ e, 0 ≤ g e) (hK : ∀ x m u e, 0 ≤ K x m u e) {y : ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hrun : ∀ x, ∀ m ∈ edgesAt s t x, ∀ l u, IsWalk s t x l u → ∀ e ∈ edgesAt s t u,
      (m :: (l ++ [e])).Nodup → y ^ l.length ≤ K x m u e)
    {E : Finset ι} {v w : V} {l : List ι} (hw : IsWalk s t v l w) (hl : l.Nodup)
    (hE : ∃ e ∈ l, e ∈ E) {N : ℕ} (hN : l.length ≤ N) :
    listWeight g y E l ≤ recordSum s t g K N E := by
  induction l generalizing v with
  | nil => simp at hE
  | cons e l ih =>
    obtain ⟨he, hwalk⟩ := hw
    obtain ⟨hel, hl⟩ := List.nodup_cons.mp hl
    by_cases heE : e ∈ E
    · have h := listWeight_le_linkSum hg hK hy0 hy1 hrun l (E.erase e) (mem_edgesAt_other e v) []
        rfl hwalk (by simpa using ⟨hel, hl⟩)
      rw [List.length_nil, pow_zero, one_mul, listWeight_erase hel] at h
      have hlin := linkSum_nonneg (s := s) (t := t) hg hK
      have hn : l.countP (· ∈ E.erase e) ∈ range N :=
        mem_range.mpr (lt_of_le_of_lt List.countP_le_length (Nat.lt_of_succ_le hN))
      have hterm : ∀ u' e', 0 ≤ g e' * (if e' ∈ E then ∑ n ∈ range N,
          linkSum s t g K n (E.erase e') (other s t e' u') e' else 0) := fun u' e' =>
        mul_nonneg (hg e') (by
          split_ifs
          exacts [sum_nonneg fun n _ => hlin .., le_rfl])
      refine le_trans ?_ (single_le_sum (fun u' _ => sum_nonneg fun e' _ => hterm u' e')
        (mem_univ v))
      refine le_trans ?_ (single_le_sum (fun e' _ => hterm v e') (by simpa using he : e ∈ _))
      rw [if_pos heE]
      have hge : listWeight g y E (e :: l) = g e * listWeight g y E l := by
        simp [listWeight, heE]
      rw [hge]
      exact mul_le_mul_of_nonneg_left
        (h.trans (single_le_sum (fun n _ => hlin n (E.erase e) (other s t e v) e) hn)) (hg e)
    · have hge : listWeight g y E (e :: l) = y * listWeight g y E l := by
        simp [listWeight, heE]
      rw [hge]
      refine (mul_le_of_le_one_left (listWeight_nonneg hg hy0 ..) hy1).trans
        (ih hwalk hl ?_ (Nat.le_of_succ_le hN))
      obtain ⟨a, ha, haE⟩ := hE
      exact ⟨a, (List.mem_cons.mp ha).resolve_left fun h => heE (h ▸ haE), haE⟩

/-- The mean weighted number of sequences of failed edges is bounded in terms of the number of
vertices. -/
theorem sum_errorWeight_recordSum_le (h0 : ∀ e, 0 ≤ p e) (h1 : ∀ e, p e ≤ 1) (hg : ∀ e, 0 ≤ g e)
    (hK : ∀ x m u e, 0 ≤ K x m u e) {r z : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hz0 : 0 ≤ z)
    (hz : ∀ e, p e * g e ≤ z) {D : ℕ} (hD : ∀ v, #(edgesAt s t v) ≤ D)
    (hr : ∀ x, ∀ m ∈ edgesAt s t x, ∑ u, ∑ e ∈ edgesAt s t u, p e * g e * K x m u e ≤ r) (N : ℕ) :
    ∑ E, errorWeight p E * recordSum s t g K N E ≤ Fintype.card V * (D * (z / (1 - r))) := by
  have hstep : ∀ u e, ∑ E, errorWeight p E * (g e * if e ∈ E then ∑ n ∈ range N,
      linkSum s t g K n (E.erase e) (other s t e u) e else 0) ≤ z / (1 - r) := fun u e => by
    have hmono : Monotone fun E => ∑ n ∈ range N, linkSum s t g K n E (other s t e u) e :=
      fun E F hEF => sum_le_sum fun n _ => monotone_linkSum hg hK n _ _ hEF
    have hmean : ∑ E, errorWeight p E * ∑ n ∈ range N, linkSum s t g K n E (other s t e u) e ≤
        1 / (1 - r) := by
      simp only [mul_sum]
      rw [sum_comm]
      refine (sum_le_sum fun n _ =>
        sum_errorWeight_linkSum_le h0 h1 hg hK hr0 hr n (mem_edgesAt_other e u)).trans ?_
      simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hr0 hr1
    calc _ = g e * ∑ E, errorWeight p E * (if e ∈ E then ∑ n ∈ range N,
          linkSum s t g K n (E.erase e) (other s t e u) e else 0) := by
          rw [mul_sum]
          exact sum_congr rfl fun E _ => by ring
      _ ≤ g e * (p e * (1 / (1 - r))) := mul_le_mul_of_nonneg_left
          ((sum_errorWeight_erase_le h0 h1 hmono e).trans
            (mul_le_mul_of_nonneg_left hmean (h0 e))) (hg e)
      _ = p e * g e * (1 / (1 - r)) := by ring
      _ ≤ z * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_right (hz e) (one_div_nonneg.mpr (sub_nonneg.mpr hr1.le))
      _ = _ := by ring
  have hq : 0 ≤ z / (1 - r) := div_nonneg hz0 (sub_nonneg.mpr hr1.le)
  calc ∑ E, errorWeight p E * recordSum s t g K N E
      = ∑ u, ∑ e ∈ edgesAt s t u, ∑ E, errorWeight p E * (g e * if e ∈ E then
          ∑ n ∈ range N, linkSum s t g K n (E.erase e) (other s t e u) e else 0) := by
        simp only [recordSum, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_comm
    _ ≤ ∑ u : V, D * (z / (1 - r)) := by
        refine sum_le_sum fun u _ => (sum_le_card_nsmul _ _ _ fun e _ => hstep u e).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD u) hq
    _ = _ := by simp

end FurtherTheorems.ToricThreshold
