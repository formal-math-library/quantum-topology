import Canon.Lemmas.Greene.IntersectionGraph.Basic
import Canon.Lemmas.Greene.ChangemakerBasis
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# The intersection graph of a standard basis

The graph on the indices of a standard basis whose edges are the pairs of abutting intervals, and
its basic properties (Greene, section 4.2): it has no claw, two neighbours of a vertex that are
connected away from it are adjacent, and the vectors of norm at least three among the unbreakable
ones separate one another.

## Main definitions

* `Greene.LinearModel.graph`: the intersection graph.
* `Greene.LinearModel.Connects P a b`: a chain of abutting intervals through indices in `P`.

## Main statements

* `Greene.LinearModel.not_claw`, `adj_of_connects`, `not_heavyTriple`, `not_heavy_triangle`,
  `sign_of_triangle`.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

namespace LinearModel

open LinearLatticeData (Interval)

variable (M : LinearModel σ) (h : IsChangemaker σ)

/-- The classes of the intervals of the standard vectors are linearly independent. -/
theorem linearIndependent_interval :
    LinearIndependent ℤ fun j : Idx n => (M.interval h j).vec := by
  have hb : LinearIndependent ℤ fun j : Idx n => h.standard j.2 := by
    have hcomp := h.linearIndependent_standardFamily.comp
      (fun j : Idx n => (j : Fin (n + 1)).pred j.2)
      (fun a b hab => Subtype.ext (Fin.pred_inj.1 hab))
    convert hcomp using 1
    funext j
    exact Subtype.ext (congrArg (standardVector σ) (Fin.succ_pred _ j.2).symm)
  rw [← LinearMap.linearIndependent_iff M.equiv.toLinearMap (LinearEquiv.ker _)] at hb
  have hs : ∀ j : Idx n, M.sign h j * M.sign h j = 1 := M.sign_mul_self h
  have := hb.units_smul fun j => ⟨M.sign h j, M.sign h j, hs j, hs j⟩
  convert this using 1
  all_goals first
    | rfl
    | funext j
  simp only [Pi.smul_apply', Function.comp_apply, LinearEquiv.coe_coe, Units.smul_def,
    equiv_standard, smul_smul, hs, one_smul]

/-- The intersection graph: two indices are adjacent when their intervals abut. -/
def graph : SimpleGraph (Idx n) where
  Adj i j := (M.interval h i).Abuts (M.interval h j)
  symm := ⟨fun _ _ => Interval.Abuts.symm⟩
  loopless := ⟨fun _ ha => ha.1 rfl⟩

/-- Adjacency is abutting of the intervals. -/
theorem graph_adj {i j : Idx n} :
    (M.graph h).Adj i j ↔ (M.interval h i).Abuts (M.interval h j) := Iff.rfl

/-- Two unbreakable standard vectors are adjacent exactly if they pair non-trivially. -/
theorem adj_iff {i j : Idx n} (hne : i ≠ j) (hi : h.Unbreakable i) (hj : h.Unbreakable j) :
    (M.graph h).Adj i j ↔ standardVector σ i ⬝ᵥ standardVector σ j ≠ 0 :=
  (M.abuts_iff_dotProduct_ne_zero h hne hi hj).1

/-- **There is no claw** (Greene, Lemma 4.10). -/
theorem not_claw {c a b d : Idx n} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hca : (M.graph h).Adj c a) (hcb : (M.graph h).Adj c b) (hcd : (M.graph h).Adj c d) :
    (M.graph h).Adj a b ∨ (M.graph h).Adj a d ∨ (M.graph h).Adj b d :=
  Interval.abuts_of_abuts_three hca hcb hcd (M.interval_ne h hab) (M.interval_ne h had)
    (M.interval_ne h hbd)

/-- Adjacency between two indices in `P`. -/
def AdjIn (P : Idx n → Prop) (a b : Idx n) : Prop := (M.graph h).Adj a b ∧ P a ∧ P b

/-- A chain of adjacent indices in `P` from `a` to `b`. -/
def Connects (P : Idx n → Prop) (a b : Idx n) : Prop := Relation.ReflTransGen (M.AdjIn h P) a b

/-- A chain can be read backwards. -/
theorem Connects.symm {P : Idx n → Prop} {a b : Idx n} (hab : M.Connects h P a b) :
    M.Connects h P b a := by
  induction hab with
  | refl => exact .refl
  | tail _ hl ih => exact .head ⟨hl.1.symm, hl.2.2, hl.2.1⟩ ih

/-- A chain inside `P` is a chain inside any larger set. -/
theorem Connects.mono {P Q : Idx n → Prop} (hPQ : ∀ x, P x → Q x) {a b : Idx n}
    (hab : M.Connects h P a b) : M.Connects h Q a b := by
  induction hab with
  | refl => exact .refl
  | tail _ hl ih => exact .tail ih ⟨hl.1, hPQ _ hl.2.1, hPQ _ hl.2.2⟩

/-- An edge inside `P` is a chain. -/
theorem Connects.single {P : Idx n → Prop} {a b : Idx n} (hab : (M.graph h).Adj a b) (ha : P a)
    (hb : P b) : M.Connects h P a b :=
  Relation.ReflTransGen.single ⟨hab, ha, hb⟩

/-- A chain avoiding `m` gives a path avoiding `m`. -/
theorem exists_path_of_connects {P : Idx n → Prop} {m a b : Idx n} (hm : ∀ x, P x → x ≠ m)
    (ha : a ≠ m) (hab : M.Connects h P a b) :
    ∃ w : (M.graph h).Walk a b, w.IsPath ∧ m ∉ w.support := by
  classical
  suffices hw : ∃ w : (M.graph h).Walk a b, m ∉ w.support by
    obtain ⟨w, hw⟩ := hw
    exact ⟨w.bypass, w.bypass_isPath, fun hmem => hw (w.support_bypass_subset_support hmem)⟩
  induction hab with
  | refl => exact ⟨.nil, by simpa using ha.symm⟩
  | tail _ hl ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w.concat hl.1, ?_⟩
    rw [SimpleGraph.Walk.support_concat]
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hw, (hm _ hl.2.2).symm⟩

/-- **Two neighbours of an index that are connected away from it are adjacent**; in particular
every cycle spans a complete subgraph (Greene, Lemma 3.9 and Corollary 4.13). -/
theorem adj_of_connects {P : Idx n → Prop} {m a b : Idx n} (hm : ∀ x, P x → x ≠ m)
    (hma : (M.graph h).Adj m a) (hmb : (M.graph h).Adj m b) (hne : a ≠ b)
    (hab : M.Connects h P a b) : (M.graph h).Adj a b := by
  obtain ⟨w, hw, hmw⟩ := M.exists_path_of_connects h hm hma.ne' hab
  let k := w.length + 2
  let c : ℕ → Idx n := fun i => if i % k = 0 then m else w.getVert (i % k - 1)
  have hcm : ∀ i, i ≤ w.length → w.getVert i ≠ m := fun i _ e =>
    hmw (e ▸ w.getVert_mem_support i)
  have hadj : ∀ i, (M.interval h (c i)).Abuts (M.interval h (c (i + 1))) := fun i => by
    rw [← graph_adj]
    have hlt : i % k < k := Nat.mod_lt _ (by omega)
    simp only [c, Nat.add_mod i 1 k, Nat.mod_eq_of_lt (show 1 < k by omega)]
    rcases Nat.eq_zero_or_pos (i % k) with h0 | h0
    · rw [h0, if_pos rfl, Nat.mod_eq_of_lt (show 0 + 1 < k by omega), if_neg (by omega)]
      simpa using hma
    · rw [if_neg h0.ne']
      rcases Nat.lt_or_ge (i % k + 1) k with hk | hk
      · rw [Nat.mod_eq_of_lt hk, if_neg (by omega)]
        have := w.adj_getVert_succ (show i % k - 1 < w.length by omega)
        rwa [show i % k - 1 + 1 = i % k + 1 - 1 by omega] at this
      · rw [show i % k + 1 = k by omega, Nat.mod_self, if_pos rfl,
          w.getVert_of_length_le (show w.length ≤ i % k - 1 by omega)]
        exact hmb.symm
  have hinj : Function.Injective fun i : Fin k => c i := by
    intro p q hpq
    simp only [c, Nat.mod_eq_of_lt p.2, Nat.mod_eq_of_lt q.2] at hpq
    have := p.2
    have := q.2
    split_ifs at hpq with h1 h2 h2
    · exact Fin.ext (by omega)
    · exact absurd hpq.symm (hcm _ (by omega))
    · exact absurd hpq (hcm _ (by omega))
    · have := hw.getVert_injOn (show (p : ℕ) - 1 ∈ {i | i ≤ w.length} by simp; omega)
        (show (q : ℕ) - 1 ∈ {i | i ≤ w.length} by simp; omega) hpq
      exact Fin.ext (by omega)
  obtain ⟨p, hp⟩ := Interval.exists_common_end k (fun i => M.interval h (c i)) (by omega)
    (fun i => by simp only [c, Nat.add_mod_right]) hadj
    ((M.linearIndependent_interval h).comp _ hinj)
  have hca : c 1 = a := by
    simp only [c, Nat.mod_eq_of_lt (show 1 < k by omega), one_ne_zero, if_false, Nat.sub_self,
      SimpleGraph.Walk.getVert_zero]
  have hcb : c (w.length + 1) = b := by
    simp only [c, Nat.mod_eq_of_lt (show w.length + 1 < k by omega)]
    rw [if_neg (by omega), Nat.add_sub_cancel, SimpleGraph.Walk.getVert_length]
  have h1 := hp 1
  have h2 := hp (w.length + 1)
  simp only [hca] at h1
  simp only [hcb] at h2
  exact Interval.abuts_of_hasEnd (M.interval_ne h hne) h1 h2

/-- An interval that avoids a position lies on one side of it, and abutting ones on the same. -/
theorem side_of_abuts {T T' : M.data.Interval} {z : ℕ} (hT : ¬(T.left ≤ z ∧ z < T.right))
    (hT' : ¬(T'.left ≤ z ∧ z < T'.right)) (ha : T.Abuts T') : T.right ≤ z ↔ T'.right ≤ z := by
  have := T.left_lt_right
  have := T'.left_lt_right
  obtain ⟨p, h1, h2⟩ := ha.exists_end
  simp only [Interval.HasEnd] at h1 h2
  omega

/-- An unbreakable standard vector other than `i` misses the heavy vertex of `i`. -/
theorem not_mem_heavy_vertex {i x : Idx n} (hne : x ≠ i) (hiu : h.Unbreakable i)
    (hxu : h.Unbreakable x) (hi3 : 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i) {z : ℕ}
    (hz : (M.interval h i).heavy = {z}) :
    ¬((M.interval h x).left ≤ z ∧ z < (M.interval h x).right) := by
  by_cases hx3 : 3 ≤ standardVector σ x ⬝ᵥ standardVector σ x
  · exact M.not_mem_of_heavy h hne.symm hiu hxu hi3 hx3 hz
  · intro hin
    have hzm : z ∈ (M.interval h i).heavy := by rw [hz]; exact mem_singleton_self z
    have hzi := mem_filter.1 hzm
    have hself := M.form_interval_self h x
    rw [Interval.form_self] at hself
    simp only [Interval.commonExcess, max_self, min_self] at hself
    have := single_le_sum (f := fun m => (M.data.excess m : ℤ))
      (fun m _ => Int.natCast_nonneg _) (mem_Ico.2 hin)
    omega

/-- The vertex of norm at least three of an unbreakable standard vector separates the indices
connected through other unbreakable ones. -/
theorem side_eq_of_connects {P : Idx n → Prop} {i a b : Idx n} (hP : ∀ x, P x → x ≠ i)
    (hPu : ∀ x, P x → h.Unbreakable x) (hiu : h.Unbreakable i)
    (hi3 : 3 ≤ standardVector σ i ⬝ᵥ standardVector σ i) {z : ℕ}
    (hz : (M.interval h i).heavy = {z}) (hab : M.Connects h P a b) :
    (M.interval h a).right ≤ z ↔ (M.interval h b).right ≤ z := by
  induction hab with
  | refl => exact Iff.rfl
  | tail _ hl ih =>
    refine ih.trans (M.side_of_abuts ?_ ?_ hl.1) <;>
      refine M.not_mem_heavy_vertex h (hP _ ?_) hiu (hPu _ ?_) hi3 hz <;>
      first | exact hl.2.1 | exact hl.2.2

/-- **There is no heavy triple**: three unbreakable vectors of norm at least three, each two
connected through unbreakable vectors other than the third (Greene, Lemma 4.12). -/
theorem not_heavyTriple {a b c : Idx n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hau : h.Unbreakable a) (hbu : h.Unbreakable b) (hcu : h.Unbreakable c)
    (ha3 : 3 ≤ standardVector σ a ⬝ᵥ standardVector σ a)
    (hb3 : 3 ≤ standardVector σ b ⬝ᵥ standardVector σ b)
    (hc3 : 3 ≤ standardVector σ c ⬝ᵥ standardVector σ c)
    (hcab : M.Connects h (fun x => h.Unbreakable x ∧ x ≠ c) a b)
    (hbac : M.Connects h (fun x => h.Unbreakable x ∧ x ≠ b) a c)
    (habc : M.Connects h (fun x => h.Unbreakable x ∧ x ≠ a) b c) : False := by
  obtain ⟨za, hza, -⟩ := M.exists_heavy h hau ha3
  obtain ⟨zb, hzb, -⟩ := M.exists_heavy h hbu hb3
  obtain ⟨zc, hzc, -⟩ := M.exists_heavy h hcu hc3
  have key : ∀ (i : Idx n) (z : ℕ), (M.interval h i).heavy = {z} →
      (M.interval h i).left ≤ z ∧ z < (M.interval h i).right := fun i z hz => by
    have hm : z ∈ (M.interval h i).heavy := by rw [hz]; exact mem_singleton_self z
    exact mem_Ico.1 (mem_filter.1 hm).1
  have := key a za hza
  have := key b zb hzb
  have := key c zc hzc
  have := M.not_mem_heavy_vertex h hab hbu hau hb3 hzb
  have := M.not_mem_heavy_vertex h hac hcu hau hc3 hzc
  have := M.not_mem_heavy_vertex h hab.symm hau hbu ha3 hza
  have := M.not_mem_heavy_vertex h hbc hcu hbu hc3 hzc
  have := M.not_mem_heavy_vertex h hac.symm hau hcu ha3 hza
  have := M.not_mem_heavy_vertex h hbc.symm hbu hcu hb3 hzb
  have := M.side_eq_of_connects h (fun _ hx => hx.2) (fun _ hx => hx.1) hcu hc3 hzc hcab
  have := M.side_eq_of_connects h (fun _ hx => hx.2) (fun _ hx => hx.1) hbu hb3 hzb hbac
  have := M.side_eq_of_connects h (fun _ hx => hx.2) (fun _ hx => hx.1) hau ha3 hza habc
  omega

/-- There is no triangle of unbreakable vectors of norm at least three. -/
theorem not_heavy_triangle {a b c : Idx n} (hau : h.Unbreakable a) (hbu : h.Unbreakable b)
    (hcu : h.Unbreakable c) (ha3 : 3 ≤ standardVector σ a ⬝ᵥ standardVector σ a)
    (hb3 : 3 ≤ standardVector σ b ⬝ᵥ standardVector σ b)
    (hc3 : 3 ≤ standardVector σ c ⬝ᵥ standardVector σ c) (hab : (M.graph h).Adj a b)
    (hac : (M.graph h).Adj a c) (hbc : (M.graph h).Adj b c) : False :=
  M.not_heavyTriple h hab.ne hac.ne hbc.ne hau hbu hcu ha3 hb3 hc3
    (.single M h hab ⟨hau, hac.ne⟩ ⟨hbu, hbc.ne⟩)
    (.single M h hac ⟨hau, hab.ne⟩ ⟨hcu, hbc.ne'⟩)
    (.single M h hbc ⟨hbu, hab.ne'⟩ ⟨hcu, hac.ne'⟩)

/-- **A triangle in which two intervals are consecutive is positive** (Greene, Lemma 4.15). -/
theorem sign_of_triangle {a b c : Idx n} (hab : (M.graph h).Adj a b) (hac : (M.graph h).Adj a c)
    (hbc : (M.graph h).Adj b c) (hcons : (M.interval h a).Consecutive (M.interval h b)) :
    0 < (standardVector σ a ⬝ᵥ standardVector σ b) * (standardVector σ b ⬝ᵥ standardVector σ c) *
      (standardVector σ c ⬝ᵥ standardVector σ a) := by
  obtain ⟨p, hp⟩ := Interval.exists_common_end 3
    (fun i => M.interval h (if i % 3 = 0 then a else if i % 3 = 1 then b else c)) (by omega)
    (fun i => by simp only [Nat.add_mod_right])
    (fun i => by
      rw [Nat.add_mod i 1]
      rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with e | e | e <;> rw [e]
      · exact hab
      · exact hbc
      · exact hac.symm)
    ((M.linearIndependent_interval h).comp _ (by
      intro x y hxy
      fin_cases x <;> fin_cases y <;>
        simp [hab.ne, hab.ne', hac.ne, hac.ne', hbc.ne, hbc.ne'] at hxy ⊢))
  have pa := hp 0
  have pb := hp 1
  have pc := hp 2
  simp only [Nat.zero_mod, if_true, Nat.one_mod, one_ne_zero, if_false,
    show 2 % 3 = 2 from rfl, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at pa pb pc
  rw [M.dotProduct_eq h a b, M.dotProduct_eq h b c, M.dotProduct_eq h c a]
  have hprod : ∀ A B C : ℤ, M.sign h a * M.sign h b * A * (M.sign h b * M.sign h c * B) *
      (M.sign h c * M.sign h a * C) = A * B * C := fun A B C => by
    linear_combination (A * B * C * M.sign h b * M.sign h b * M.sign h c * M.sign h c) *
      M.sign_mul_self h a + (A * B * C * M.sign h c * M.sign h c) * M.sign_mul_self h b +
      (A * B * C) * M.sign_mul_self h c
  rw [hprod]
  have la := (M.interval h a).left_lt_right
  have lb := (M.interval h b).left_lt_right
  have lc := (M.interval h c).left_lt_right
  have hcab := (M.interval h a).commonExcess_nonneg (M.interval h b)
  have hcbc := (M.interval h b).commonExcess_nonneg (M.interval h c)
  have hcca := (M.interval h c).commonExcess_nonneg (M.interval h a)
  simp only [Interval.Consecutive] at hcons
  simp only [Interval.HasEnd] at pa pb pc
  rcases Interval.relation_cases hab.1 with ⟨-, -, f1⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩ | ⟨-, hn, -⟩
  rotate_left
  all_goals try (simp only [Interval.Consecutive] at hn; exact absurd hcons hn)
  rcases Interval.relation_cases hbc.1 with ⟨r2, n2, f2⟩ | ⟨r2, n2, f2⟩ | ⟨r2, n2, f2⟩ |
      ⟨r2, n2, n2', f2⟩ <;>
    rcases Interval.relation_cases hac.symm.1 with ⟨r3, n3, f3⟩ | ⟨r3, n3, f3⟩ | ⟨r3, n3, f3⟩ |
      ⟨r3, n3, n3', f3⟩ <;>
    simp only [Interval.Crosses, Interval.Distant, Interval.Consecutive,
      Interval.SharesEnd] at * <;>
    first
      | omega
      | (rw [f1, f2, f3]; nlinarith)

end LinearModel

end Greene
