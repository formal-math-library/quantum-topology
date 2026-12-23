/-
The search that decides link homotopy.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Answer
import Canon.Lemmas.LinkHomotopy.Decide.Primrec
import Canon.Lemmas.LinkHomotopy.Decide.TablePrimrec

/-!
# The search

Candidates are enumerated until one shows a link homotopy, refutes one, or shows that the input is
no pair of links.  One always does, and the test of a candidate is primitive recursive.

## Main results

* `LinkHomotopy.exists_computable_decides`.
-/

open Knot (RationalVertexList)
open Knot.PolygonCode (components IsLink)

namespace LinkHomotopy

/-- An input: the number of components and two lists of codes. -/
abbrev Input : Type := ℕ × List RationalVertexList × List RationalVertexList

/-- A candidate: a grid denominator, a certificate and a refutation. -/
abbrev Candidate : Type := ℕ × Certificate × Refutation

/-- The candidate shows a link homotopy. -/
def ShowsYes (q : Input) (a : Candidate) : Prop :=
  q.2.1.length = q.1 ∧ q.2.2.length = q.1 ∧ Homotopes a.2.1 q.2.1 q.2.2

/-- The candidate refutes a link homotopy or shows that the input is no pair of links. -/
def ShowsNo (q : Input) (a : Candidate) : Prop :=
  q.1 = 0 ∨ q.2.1.length ≠ q.1 ∨ q.2.2.length ≠ q.1 ∨ Meets a.1 (toGrid q.2.1 q.2.1) ∨
    Meets a.1 (toGrid q.2.2 q.2.2) ∨ Refutes q.1 q.2.1 q.2.2 a.2.2

open Classical in
/-- The answer that a candidate gives. -/
noncomputable def verdict (q : Input) (a : Candidate) : Option Bool :=
  if ShowsYes q a then some true else if ShowsNo q a then some false else none

section Computability

open Primrec

/-- Grid homotopy of two lists is primitive recursive. -/
theorem primrecPred_homotopes {α : Type*} [Primcodable α] {z : α → Certificate}
    {L L' : α → List RationalVertexList} (hz : Primrec z) (hL : Primrec L) (hL' : Primrec L') :
    PrimrecPred fun a => Homotopes (z a) (L a) (L' a) :=
  primrecPred_certifies.comp (hz.pair
    ((primrec_toGrid.comp (list_append.comp hL hL') hL).pair
      (primrec_toGrid.comp (list_append.comp hL hL') hL')))

set_option synthInstance.maxSize 2000 in
/-- The test of a candidate is primitive recursive. -/
theorem primrec_verdict : Primrec₂ verdict := by
  classical
  have n : Primrec fun x : Input × Candidate => x.1.1 := fst.comp fst
  have L : Primrec fun x : Input × Candidate => x.1.2.1 := fst.comp (snd.comp fst)
  have L' : Primrec fun x : Input × Candidate => x.1.2.2 := snd.comp (snd.comp fst)
  have N : Primrec fun x : Input × Candidate => x.2.1 := fst.comp snd
  have r : Primrec fun x : Input × Candidate => x.2.2.2 := snd.comp (snd.comp snd)
  have hlen := Primrec.eq.comp (list_length.comp L) n
  have hlen' := Primrec.eq.comp (list_length.comp L') n
  have w : Primrec fun x : Input × Candidate => x.2.2.2.1.1 := fst.comp (fst.comp r)
  have w' : Primrec fun x : Input × Candidate => x.2.2.2.2.1.1 := fst.comp (fst.comp (snd.comp r))
  have hyes : PrimrecPred fun x : Input × Candidate => ShowsYes x.1 x.2 :=
    (hlen.and (hlen'.and (primrecPred_homotopes (fst.comp (snd.comp snd)) L L'))).of_eq
      fun _ => Iff.rfl
  have href : PrimrecPred fun x : Input × Candidate =>
      Refutes x.1.1 x.1.2.1 x.1.2.2 x.2.2.2 :=
    ((primrecPred_validWord.comp (n.pair w)).and
      ((primrecPred_validWord.comp (n.pair w')).and
        ((primrecPred_homotopes (snd.comp (fst.comp r)) L (primrec_closureCode.comp n w)).and
          ((primrecPred_homotopes (snd.comp (fst.comp (snd.comp r))) L'
              (primrec_closureCode.comp n w')).and
            (primrecPred_separates.comp ((snd.comp (snd.comp r)).pair
              (n.pair (w.pair w')))))))).of_eq fun _ => Iff.rfl
  have hno : PrimrecPred fun x : Input × Candidate => ShowsNo x.1 x.2 :=
    ((Primrec.eq.comp n (const 0)).or (hlen.not.or (hlen'.not.or
      ((primrecPred_meets.comp (N.pair (primrec_toGrid.comp L L))).or
        ((primrecPred_meets.comp (N.pair (primrec_toGrid.comp L' L'))).or href))))).of_eq
      fun _ => Iff.rfl
  exact (Primrec.ite hyes (const (some true)) (Primrec.ite hno (const (some false))
    (const none))).to₂.of_eq fun q a => by simp [verdict]

end Computability

/-- An answer comes with a proof. -/
theorem verdict_spec {n : ℕ} {L L' : List RationalVertexList} (hn : 1 ≤ n) (hL : IsLink n L)
    (hL' : IsLink n L') {a : Candidate} {b : Bool} (h : verdict (n, L, L') a = some b) :
    b = true ↔ Knot.LinkHomotopic (components n L) (components n L') := by
  unfold verdict at h
  split_ifs at h with h1 h2
  · obtain ⟨-, -, hz⟩ := h1
    simp only [Option.some.injEq] at h
    exact iff_of_true h.symm ((linkHomotopic_components_iff hL.1 hL'.1).2 ⟨_, hz⟩)
  · simp only [Option.some.injEq] at h
    refine iff_of_false (by simp [← h]) ?_
    rcases h2 with h0 | h0 | h0 | h0 | h0 | h0
    · exact absurd h0 (show n ≠ 0 by omega)
    · exact absurd hL.1 h0
    · exact absurd hL'.1 h0
    · obtain ⟨i, j, hij, s, t, e⟩ := (not_disjoint_components_iff hL.1).2 ⟨_, h0⟩
      exact absurd (hL.2 i j s t e).1 hij
    · obtain ⟨i, j, hij, s, t, e⟩ := (not_disjoint_components_iff hL'.1).2 ⟨_, h0⟩
      exact absurd (hL'.2 i j s t e).1 hij
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact h0.not_linkHomotopic hL.1 hL'.1

/-- Every input gets an answer. -/
theorem exists_verdict (q : Input) : ∃ a b, verdict q a = some b := by
  classical
  obtain ⟨n, L, L'⟩ := q
  suffices h : ∃ a, ShowsYes (n, L, L') a ∨ ShowsNo (n, L, L') a by
    obtain ⟨a, h⟩ := h
    by_cases hy : ShowsYes (n, L, L') a
    · exact ⟨a, true, if_pos hy⟩
    · exact ⟨a, false, by rw [verdict, if_neg hy, if_pos (h.resolve_left hy)]⟩
  have z : Certificate := default
  have r : Refutation := default
  by_cases h0 : n = 0 ∨ L.length ≠ n ∨ L'.length ≠ n
  · rcases h0 with h | h | h
    exacts [⟨(0, z, r), Or.inr (Or.inl h)⟩, ⟨(0, z, r), Or.inr (Or.inr (Or.inl h))⟩,
      ⟨(0, z, r), Or.inr (Or.inr (Or.inr (Or.inl h)))⟩]
  simp only [not_or, not_not] at h0
  obtain ⟨hn, hL, hL'⟩ := h0
  by_cases hd : ∃ i j, i ≠ j ∧ ∃ s t, components n L i s = components n L j t
  · obtain ⟨N, hN⟩ := (not_disjoint_components_iff hL).1 hd
    exact ⟨(N, z, r), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hN))))⟩
  by_cases hd' : ∃ i j, i ≠ j ∧ ∃ s t, components n L' i s = components n L' j t
  · obtain ⟨N, hN⟩ := (not_disjoint_components_iff hL').1 hd'
    exact ⟨(N, z, r), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hN)))))⟩
  by_cases hh : Knot.LinkHomotopic (components n L) (components n L')
  · obtain ⟨z', hz'⟩ := (linkHomotopic_components_iff hL hL').1 hh
    exact ⟨(0, z', r), Or.inl ⟨hL, hL', hz'⟩⟩
  push Not at hd hd'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨c, hc⟩ := exists_refutes hL hL' hd hd' hh
  exact ⟨(0, z, c), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc)))))⟩

/-- A primitive recursive test with an answer for every input gives a computable function. -/
theorem exists_computable_search {ι κ : Type*} [Primcodable ι] [Primcodable κ]
    {v : ι → κ → Option Bool} (hv : Primrec₂ v) (h : ∀ q, ∃ a b, v q a = some b) :
    ∃ f : ι → Bool, Computable f ∧ ∀ q, ∃ a, v q a = some (f q) := by
  let g : ι → ℕ → Option Bool := fun q k => (Encodable.decode (α := κ) k).bind (v q)
  have hg : Computable₂ g :=
    (Primrec.option_bind (Primrec.decode.comp Primrec.snd)
      (hv.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to_comp.to₂
  have hdom : ∀ q, (Nat.rfindOpt (g q)).Dom := fun q => by
    obtain ⟨a, b, h⟩ := h q
    refine Nat.rfindOpt_dom.2 ⟨Encodable.encode a, b, ?_⟩
    show (Encodable.decode (α := κ) (Encodable.encode a)).bind (v q) = some b
    rw [Encodable.encodek, Option.bind_some, h]
  refine ⟨fun q => (Nat.rfindOpt (g q)).get (hdom q),
    (Partrec.rfindOpt hg).of_eq_tot fun q => Part.get_mem _, fun q => ?_⟩
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec (Part.get_mem (hdom q))
  simp only [g, Option.mem_def, Option.bind_eq_some_iff] at hk
  obtain ⟨a, -, ha⟩ := hk
  exact ⟨a, ha⟩

set_option synthInstance.maxSize 2000 in
/-- **Link homotopy of polygonal links is decidable.** -/
theorem exists_computable_decides :
    ∃ f : ℕ × List RationalVertexList × List RationalVertexList → Bool, Computable f ∧
      ∀ (n : ℕ) (L L' : List RationalVertexList), 1 ≤ n → IsLink n L → IsLink n L' →
        (f (n, L, L') = true ↔ Knot.LinkHomotopic (components n L) (components n L')) := by
  obtain ⟨f, hf, hspec⟩ := exists_computable_search primrec_verdict exists_verdict
  refine ⟨f, hf, fun n L L' hn hL hL' => ?_⟩
  obtain ⟨a, ha⟩ := hspec (n, L, L')
  exact verdict_spec hn hL hL' ha

end LinkHomotopy
