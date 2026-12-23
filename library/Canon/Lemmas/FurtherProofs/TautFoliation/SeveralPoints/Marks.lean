/-
Finite sets of points with prescribed residues that are balanced between two partitions.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Circulation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Marks

Every edge of a finite directed graph comes with an infinite set of points.  If the edges lie on
closed paths, a finite set of these points can be balanced, with as many points on the edges that
start at a vertex as on those that end there, while the numbers of points on the edges have
prescribed residues.

## Main results

* `FurtherProofs.TautFoliation.exists_marks`: a balanced set of points.
* `FurtherProofs.TautFoliation.exists_marks_of_crossings`: the graph of the quadrants at the short
  crossings.
-/

open Finset Relation

namespace FurtherProofs.TautFoliation

variable {V E S : Type*} [Fintype E]

/-- In finitely many infinite sets there are disjoint finite sets of prescribed sizes. -/
theorem exists_finset_sum_eq {P : E → Set S} (hP : ∀ e, (P e).Infinite) (n : E → ℕ) :
    ∃ z : Finset S, (∀ p ∈ z, ∃ e, p ∈ P e) ∧ ∀ (f : S → ℤ) (c : E → ℤ),
      (∀ e, ∀ p ∈ P e, f p = c e) → ∑ p ∈ z, f p = ∑ e, n e * c e := by
  classical
  suffices h : ∀ F : Finset E, ∃ z : Finset S, (∀ p ∈ z, ∃ e, p ∈ P e) ∧ ∀ (f : S → ℤ) (c : E → ℤ),
      (∀ e, ∀ p ∈ P e, f p = c e) → ∑ p ∈ z, f p = ∑ e ∈ F, n e * c e from h univ
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert e F he ih =>
    obtain ⟨z, hz, hs⟩ := ih
    obtain ⟨y, hy, hc⟩ := ((hP e).sdiff z.finite_toSet).exists_subset_card_eq (n e)
    have hd : Disjoint y z := disjoint_left.2 fun p hp => (hy hp).2
    refine ⟨y ∪ z, fun p hp => (mem_union.1 hp).elim (fun h => ⟨e, (hy h).1⟩) (hz p),
      fun f c hf => ?_⟩
    rw [sum_union hd, sum_insert he, hs f c hf, sum_congr rfl fun p hp => hf e p (hy hp).1,
      sum_const, hc, nsmul_eq_mul]

variable [DecidableEq V] {s t : E → V}

open Classical in
/-- **Marks.**  There is a finite set of points of the edges which is balanced at every vertex and
has prescribed residues on the edges. -/
theorem exists_marks (h : ∀ e, ReflTransGen (fun u v => ∃ a, s a = u ∧ t a = v) (t e) (s e))
    {r : E → ℤ} (hr : IsCirculation s t r) {m : ℕ} (hm : 0 < m) {P : E → Set S}
    (hP : ∀ e, (P e).Infinite) :
    ∃ z : Finset S, (∀ p ∈ z, ∃ e, p ∈ P e) ∧
      (∀ A B : V → Set S, (∀ e, ∀ p ∈ P e, ∀ v, (p ∈ A v ↔ s e = v) ∧ (p ∈ B v ↔ t e = v)) →
        ∀ v, #{p ∈ z | p ∈ A v} = #{p ∈ z | p ∈ B v}) ∧
      ∀ (f : S → ℤ) (c : E → ℤ), (∀ e, ∀ p ∈ P e, f p = c e) →
        ∑ p ∈ z, f p ≡ ∑ e, r e * c e [ZMOD m] := by
  obtain ⟨n, hn, hc⟩ := exists_isCirculation_modEq h hr hm
  obtain ⟨z, hz, hs⟩ := exists_finset_sum_eq hP n
  refine ⟨z, hz, fun A B hAB v => ?_, fun f c hf => ?_⟩
  · have key : ∀ (T : Set S) (u : E → V), (∀ e, ∀ p ∈ P e, p ∈ T ↔ u e = v) →
        (#{p ∈ z | p ∈ T} : ℤ) = ((∑ e with u e = v, n e : ℕ) : ℤ) := fun T u hT => by
      rw [card_filter, sum_filter]
      push_cast
      refine (hs _ (fun e => if u e = v then 1 else 0) fun e p hp => by
        simp only [hT e p hp]).trans (sum_congr rfl fun e _ => by split_ifs <;> simp)
    exact_mod_cast (key (A v) s fun e p hp => (hAB e p hp v).1).trans
      ((congrArg _ (hc v)).trans (key (B v) t fun e p hp => (hAB e p hp v).2).symm)
  · rw [hs f c hf, Int.modEq_iff_dvd, ← sum_sub_distrib]
    exact dvd_sum fun e _ => (sub_mul (r e) (n e) (c e)) ▸
      (Int.modEq_iff_dvd.1 (hn e).2).mul_right _

open Classical in
/-- **Marks at the short crossings.**  On the rim of the disc `i c` there is a short crossing `c`,
with a line from the disc `a c` at its first end and a line to the disc `b c` at its second one.
When every line lies on a closed path of lines, there is a balanced finite set of points with
residue `1` in the quadrant outside the rim, `-1` in the quadrants above and below the disc, and `0`
elsewhere. -/
theorem exists_marks_of_crossings [Finite V] {C : Type*} [Fintype C] {L : V → V → Prop}
    (hL : ∀ i j, L i j → ReflTransGen L j i) {i a b : C → V} (ha : ∀ c, L (a c) (i c))
    (hb : ∀ c, L (i c) (b c)) {m : ℕ} (hm : 0 < m) {Q : V → V → Set S} {line : V → V → Set S}
    (hline : ∀ i j, L i j → (line i j).Infinite ∧ line i j ⊆ Q i j) {out top bot : C → Set S}
    (hout : ∀ c, (out c).Infinite ∧ out c ⊆ Q (a c) (b c))
    (htop : ∀ c, (top c).Infinite ∧ top c ⊆ Q (i c) (b c))
    (hbot : ∀ c, (bot c).Infinite ∧ bot c ⊆ Q (a c) (i c)) :
    ∃ z : Finset S, (∀ p ∈ z, ∃ i j, p ∈ Q i j) ∧
      (∀ A B : V → Set S, (∀ i j, ∀ p ∈ Q i j, ∀ v, (p ∈ A v ↔ i = v) ∧ (p ∈ B v ↔ j = v)) →
        ∀ v, #{p ∈ z | p ∈ A v} = #{p ∈ z | p ∈ B v}) ∧
      ∀ (f : S → ℤ) (x y w : C → ℤ), (∀ c, (∀ p ∈ out c, f p = x c) ∧ (∀ p ∈ top c, f p = y c) ∧
          ∀ p ∈ bot c, f p = w c) →
        (∀ i j, L i j → ∀ p ∈ line i j, ∀ q ∈ line i j, f p = f q) →
          ∑ p ∈ z, f p ≡ ∑ c, (x c - y c - w c) [ZMOD m] := by
  have := Fintype.ofFinite {p : V × V // L p.1 p.2}
  set s : C ⊕ C ⊕ C ⊕ {p : V × V // L p.1 p.2} → V :=
    Sum.elim a (Sum.elim i (Sum.elim a fun p => p.1.1)) with hs
  set t : C ⊕ C ⊕ C ⊕ {p : V × V // L p.1 p.2} → V :=
    Sum.elim b (Sum.elim b (Sum.elim i fun p => p.1.2)) with ht
  set r : C ⊕ C ⊕ C ⊕ {p : V × V // L p.1 p.2} → ℤ :=
    Sum.elim 1 (Sum.elim (-1) (Sum.elim (-1) 0)) with hr
  set P : C ⊕ C ⊕ C ⊕ {p : V × V // L p.1 p.2} → Set S :=
    Sum.elim out (Sum.elim top (Sum.elim bot fun p => line p.1.1 p.1.2)) with hP
  have hPQ : ∀ e, (P e).Infinite ∧ P e ⊆ Q (s e) (t e) := by
    rintro (c | c | c | p)
    exacts [hout c, htop c, hbot c, hline _ _ p.2]
  have hle : ∀ {u v}, ReflTransGen L u v → ReflTransGen (fun u v => ∃ e, s e = u ∧ t e = v) u v :=
    ReflTransGen.mono (fun u v h => ⟨Sum.inr (Sum.inr (Sum.inr ⟨(u, v), h⟩)), rfl, rfl⟩) _ _
  have hcl : ∀ e, ReflTransGen (fun u v => ∃ e, s e = u ∧ t e = v) (t e) (s e) := by
    rintro (c | c | c | p)
    · exact hle ((hL _ _ (hb c)).trans (hL _ _ (ha c)))
    · exact hle (hL _ _ (hb c))
    · exact hle (hL _ _ (ha c))
    · exact hle (hL _ _ p.2)
  have hcirc : IsCirculation s t r := fun v => by
    have h1 : ∀ u : C ⊕ C ⊕ C ⊕ {p : V × V // L p.1 p.2} → V, ∑ e with u e = v, r e =
        ∑ c, ((if u (.inl c) = v then 1 else 0) + ((if u (.inr (.inl c)) = v then -1 else 0) +
          if u (.inr (.inr (.inl c))) = v then -1 else 0)) := fun u => by
      simp [sum_filter, Fintype.sum_sum_type, hr, sum_add_distrib]
    refine (h1 s).trans ((sum_congr rfl fun c _ => ?_).trans (h1 t).symm)
    change (if a c = v then (1 : ℤ) else 0) + ((if i c = v then -1 else 0) +
      if a c = v then -1 else 0) = (if b c = v then 1 else 0) + ((if b c = v then -1 else 0) +
        if i c = v then -1 else 0)
    split_ifs <;> simp
  obtain ⟨z, hz, hb', hf'⟩ := exists_marks hcl hcirc hm fun e => (hPQ e).1
  refine ⟨z, fun p hp => ?_, fun A B hAB => hb' A B fun e p hp => hAB _ _ p ((hPQ e).2 hp),
    fun f x y w hf hl => ?_⟩
  · obtain ⟨e, he⟩ := hz p hp
    exact ⟨_, _, (hPQ e).2 he⟩
  · have := hf' f (Sum.elim x (Sum.elim y (Sum.elim w fun p => f (hline _ _ p.2).1.nonempty.some)))
      (by
        rintro (c | c | c | p)
        exacts [(hf c).1, (hf c).2.1, (hf c).2.2, fun q hq => hl _ _ p.2 q hq _
          (hline _ _ p.2).1.nonempty.some_mem])
    simpa [Fintype.sum_sum_type, hr, sub_eq_add_neg, sum_add_distrib, add_assoc] using this

end FurtherProofs.TautFoliation
