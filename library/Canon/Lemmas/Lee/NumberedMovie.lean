/-
Rasmussen's invariant along a movie whose components are numbered level by level.
-/
import Canon.Lemmas.Lee.MovieInvariance

/-!
# Rasmussen's invariant along a movie with numbered components

The levels of a movie of a surface come from geometry with their components numbered, level by
level, and with a relation between the numbers of consecutive levels: two numbers are related
when the two curves are parts of one component of the surface of the step.  The algebra wants
labels that a curve keeps as long as it is not involved in a saddle
(`Diagram.PD.IsLabelledStep`).  Here the labels are chosen, level after level, as natural
numbers, a new label being larger than all the labels used before, and Rasmussen's invariant is
shown to decrease at most by the Euler characteristic along a connected movie between knot
diagrams (`KhovanovB.rasmussenS_add_le_of_numberedSteps`).

The codes of a level are described by a predicate `Code k ℓ X`: the labelled code `X` is a code
of the level `k` in which the component of number `i` carries the label `ℓ i`.
-/

namespace KhovanovB

open Diagram Diagram.PD

/-- The data chosen at the level `k` of a numbered movie: a labelling of the numbers, a code of
the level with these labels, and a bound for the labels. -/
private abbrev NumberedState {N : ℕ} (n : Fin (N + 1) → ℕ)
    (Code : ∀ k : Fin (N + 1), (Fin (n k) → ℕ) → LabelledCode ℕ → Prop) (k : Fin (N + 1)) :
    Type :=
  {s : (Fin (n k) → ℕ) × LabelledCode ℕ × ℕ //
    Function.Injective s.1 ∧ (∀ i, s.1 i < s.2.2) ∧ Code k s.1 s.2.1}

/-- **The codes of a numbered movie.**  In the situation of
`KhovanovB.rasmussenS_add_le_of_numberedSteps`, with any number of components at the last level,
there are a movie of labelled codes with the given first code, connected and with the same
degrees, and a labelling for which its last code is a code of the last level. -/
theorem exists_isMovieStep_of_numberedSteps {N : ℕ} (n : Fin (N + 1) → ℕ)
    (R : ∀ k : Fin N, Fin (n k.castSucc) → Fin (n k.succ) → Prop) (e : Fin N → ℤ)
    (Code : ∀ k : Fin (N + 1), (Fin (n k) → ℕ) → LabelledCode ℕ → Prop)
    (hpl : ∀ k ℓ X, Code k ℓ X → X.code.IsPlanar)
    (hrange : ∀ k ℓ X, Code k ℓ X → Set.range X.label = Set.range ℓ)
    (hstep : ∀ (k : Fin N) (ℓ : Fin (n k.castSucc) → ℕ) (X : LabelledCode ℕ) (b : ℕ),
      Function.Injective ℓ → Code k.castSucc ℓ X → b ∉ Set.range ℓ →
      ∃ (κ : StepKind ℕ) (ℓ' : Fin (n k.succ) → ℕ) (Y : LabelledCode ℕ),
        Function.Injective ℓ' ∧ Set.range ℓ' ⊆ insert b (Set.range ℓ) ∧ Code k.succ ℓ' Y ∧
        IsMovieStep κ X Y ∧ κ.degree = e k ∧ ∀ i j, R k i j → κ.Rel (ℓ i) (ℓ' j))
    (hconn : ∀ S : ∀ k, Fin (n k) → Bool,
      (∀ (k : Fin N) a b, R k a b → S k.castSucc a = S k.succ b) →
      (∀ a, S 0 a = false) → ∀ k a, S k a = false)
    (h0 : n 0 = 1)
    {ℓ₀ : Fin (n 0) → ℕ} {X₀ : LabelledCode ℕ} (hℓ₀ : Function.Injective ℓ₀)
    (hX₀ : Code 0 ℓ₀ X₀) :
    ∃ (X : Fin (N + 1) → LabelledCode ℕ) (κ : Fin N → StepKind ℕ), X 0 = X₀ ∧
      (∀ k, (X k).code.IsPlanar) ∧ (∀ k, (X k).code.numComponentsB = n k) ∧
      (∀ k : Fin N, IsMovieStep (κ k) (X k.castSucc) (X k.succ)) ∧
      (∀ f : ∀ k, (X k).code.Component → ZMod 2,
        (∀ (k : Fin N) C C', (κ k).Rel ((X k.castSucc).label C) ((X k.succ).label C') →
          f k.castSucc C = f k.succ C') →
        ∀ k C k' C', f k C = f k' C') ∧
      ∑ k, (κ k).degree = ∑ k, e k ∧
      ∃ ℓ, Function.Injective ℓ ∧ Code (Fin.last N) ℓ (X (Fin.last N)) := by
  classical
  -- one step on the chosen data
  have H : ∀ (k : Fin N) (s : NumberedState n Code k.castSucc),
      ∃ (κ : StepKind ℕ) (s' : NumberedState n Code k.succ),
        IsMovieStep κ s.1.2.1 s'.1.2.1 ∧ κ.degree = e k ∧
          ∀ i j, R k i j → κ.Rel (s.1.1 i) (s'.1.1 j) := by
    rintro k ⟨⟨ℓ, X, m⟩, hinj, hlt, hcode⟩
    have hb : m ∉ Set.range ℓ := by
      rintro ⟨i, hi⟩
      exact absurd (hlt i) (by simp [hi])
    obtain ⟨κ, ℓ', Y, hinj', hsub, hcode', hmv, hdeg, hrel⟩ := hstep k ℓ X m hinj hcode hb
    refine ⟨κ, ⟨(ℓ', Y, m + 1), hinj', fun j => ?_, hcode'⟩, hmv, hdeg, hrel⟩
    rcases hsub (Set.mem_range_self j) with h | ⟨i, hi⟩
    · change ℓ' j < m + 1
      rw [h]
      exact Nat.lt_succ_self m
    · change ℓ' j < m + 1
      rw [← hi]
      exact Nat.lt_succ_of_lt (hlt i)
  choose κf next hnext using H
  -- the data at all levels
  let s₀ : NumberedState n Code 0 :=
    ⟨(ℓ₀, X₀, Finset.univ.sup ℓ₀ + 1), hℓ₀,
      fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)), hX₀⟩
  let st : ∀ k, NumberedState n Code k := Fin.induction s₀ next
  have hst0 : st 0 = s₀ := Fin.induction_zero _ _
  have hsts : ∀ k : Fin N, st k.succ = next k (st k.castSucc) := fun k =>
    Fin.induction_succ _ _ k
  have hcode : ∀ k, Code k (st k).1.1 (st k).1.2.1 := fun k => (st k).2.2.2
  have hinj : ∀ k, Function.Injective (st k).1.1 := fun k => (st k).2.1
  have hrg : ∀ k, Set.range (st k).1.2.1.label = Set.range (st k).1.1 := fun k =>
    hrange k _ _ (hcode k)
  have hcard : ∀ k, (st k).1.2.1.code.numComponentsB = n k := fun k => by
    rw [← (st k).1.2.1.code.card_component, ← Nat.card_eq_fintype_card,
      ← Nat.card_range_of_injective (st k).1.2.1.label_injective, hrg k,
      Nat.card_range_of_injective (hinj k), Nat.card_eq_fintype_card, Fintype.card_fin]
  -- the component of a level with a given number
  have hcomp : ∀ k (i : Fin (n k)), ∃ C : (st k).1.2.1.code.Component,
      (st k).1.2.1.label C = (st k).1.1 i := fun k i => by
    have hmem : (st k).1.1 i ∈ Set.range (st k).1.2.1.label := by
      rw [hrg]
      exact Set.mem_range_self i
    exact hmem
  choose comp hcompeq using hcomp
  have hnum : ∀ k (C : (st k).1.2.1.code.Component), ∃ i, comp k i = C := fun k C => by
    have hmem : (st k).1.2.1.label C ∈ Set.range (st k).1.1 := by
      rw [← hrg]
      exact Set.mem_range_self C
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, (st k).1.2.1.label_injective (by rw [hcompeq, hi])⟩
  -- the steps
  have hmv : ∀ k : Fin N, IsMovieStep (κf k (st k.castSucc)) (st k.castSucc).1.2.1
      (st k.succ).1.2.1 := fun k => by
    rw [hsts k]
    exact (hnext k (st k.castSucc)).1
  have hrel : ∀ (k : Fin N) i j, R k i j →
      (κf k (st k.castSucc)).Rel ((st k.castSucc).1.1 i) ((st k.succ).1.1 j) := fun k => by
    rw [hsts k]
    exact (hnext k (st k.castSucc)).2.2
  have hdeg : ∑ k, (κf k (st k.castSucc)).degree = ∑ k, e k :=
    Finset.sum_congr rfl fun k _ => (hnext k (st k.castSucc)).2.1
  refine ⟨fun k => (st k).1.2.1, fun k => κf k (st k.castSucc), ?_,
    fun k => hpl k _ _ (hcode k), hcard, hmv, ?_, hdeg, _, hinj _, hcode _⟩
  · show (st 0).1.2.1 = X₀
    rw [hst0]
  · -- connectedness
    intro f hf
    have i₀ : Fin (n 0) := ⟨0, by omega⟩
    have hall : ∀ k a, f k (comp k a) = f 0 (comp 0 i₀) := by
      have hS := hconn (fun k a => decide (f k (comp k a) ≠ f 0 (comp 0 i₀))) ?_ ?_
      · intro k a
        simpa using hS k a
      · intro k a b hab
        have h1 := hf k (comp k.castSucc a) (comp k.succ b) (by
          rw [hcompeq, hcompeq]
          exact hrel k a b hab)
        simp only [h1]
      · intro a
        have ha : a = i₀ := Fin.ext (by have := a.2; have := i₀.2; omega)
        subst ha
        simp
    intro k C k' C'
    obtain ⟨a, rfl⟩ := hnum k C
    obtain ⟨a', rfl⟩ := hnum k' C'
    exact (hall k a).trans (hall k' a').symm

/-- **Movies with numbered components.**  Let the levels `0, …, N` of a movie have `n k`
numbered components, the first and the last level one component, let `R k` relate the numbers of
the levels `k` and `k + 1`, and let `Code k ℓ X` say that `X` is a code of the level `k` whose
components are labelled through `ℓ`: such codes are planar and use exactly the labels `ℓ i`.
Suppose that every step can be followed on the codes: for every injective labelling `ℓ` of the
level `k`, every code `X` of this level and every unused label `b`, there are a labelling `ℓ'`
of the next level with labels among those of `ℓ` and `b`, a code `Y` of the next level and a
step of a movie from `X` to `Y` of degree `e k` that relates the labels of related numbers.  If
the movie is connected - a choice of components of the levels that is respected by the relations
and chooses no component of the first level chooses none at all - then Rasmussen's invariant of
some code of the last level is at least that of any code of the first level plus the sum of the
degrees `e k`. -/
theorem rasmussenS_add_le_of_numberedSteps {N : ℕ} (n : Fin (N + 1) → ℕ)
    (R : ∀ k : Fin N, Fin (n k.castSucc) → Fin (n k.succ) → Prop) (e : Fin N → ℤ)
    (Code : ∀ k : Fin (N + 1), (Fin (n k) → ℕ) → LabelledCode ℕ → Prop)
    (hpl : ∀ k ℓ X, Code k ℓ X → X.code.IsPlanar)
    (hrange : ∀ k ℓ X, Code k ℓ X → Set.range X.label = Set.range ℓ)
    (hstep : ∀ (k : Fin N) (ℓ : Fin (n k.castSucc) → ℕ) (X : LabelledCode ℕ) (b : ℕ),
      Function.Injective ℓ → Code k.castSucc ℓ X → b ∉ Set.range ℓ →
      ∃ (κ : StepKind ℕ) (ℓ' : Fin (n k.succ) → ℕ) (Y : LabelledCode ℕ),
        Function.Injective ℓ' ∧ Set.range ℓ' ⊆ insert b (Set.range ℓ) ∧ Code k.succ ℓ' Y ∧
        IsMovieStep κ X Y ∧ κ.degree = e k ∧ ∀ i j, R k i j → κ.Rel (ℓ i) (ℓ' j))
    (hconn : ∀ S : ∀ k, Fin (n k) → Bool,
      (∀ (k : Fin N) a b, R k a b → S k.castSucc a = S k.succ b) →
      (∀ a, S 0 a = false) → ∀ k a, S k a = false)
    (h0 : n 0 = 1) (hN : n (Fin.last N) = 1)
    {ℓ₀ : Fin (n 0) → ℕ} {X₀ : LabelledCode ℕ} (hℓ₀ : Function.Injective ℓ₀)
    (hX₀ : Code 0 ℓ₀ X₀) :
    ∃ ℓ X, Function.Injective ℓ ∧ Code (Fin.last N) ℓ X ∧
      rasmussenS X₀.code X₀.orient + ∑ k, e k ≤ rasmussenS X.code X.orient := by
  obtain ⟨X, κ, hX₀', hP, hcard, hmv, hc, hdeg, ℓ, hℓ, hcode⟩ :=
    exists_isMovieStep_of_numberedSteps n R e Code hpl hrange hstep hconn h0 hℓ₀ hX₀
  refine ⟨ℓ, X (Fin.last N), hℓ, hcode, ?_⟩
  rw [← hX₀', ← hdeg]
  exact rasmussenS_add_degree_le_of_isMovieStep X κ hP hmv hc ((hcard 0).trans h0)
    ((hcard (Fin.last N)).trans hN)

/-- **Classes at the end of a numbered movie.**  In the situation of
`KhovanovB.rasmussenS_add_le_of_numberedSteps`, with any number of components, at least one, at
the last level, the canonical classes on the oriented state of some code of the last level lie
in the term `s_min X₀ + ∑ e k` of the filtration. -/
theorem exists_leeCanonical_mem_of_numberedSteps {N : ℕ} (n : Fin (N + 1) → ℕ)
    (R : ∀ k : Fin N, Fin (n k.castSucc) → Fin (n k.succ) → Prop) (e : Fin N → ℤ)
    (Code : ∀ k : Fin (N + 1), (Fin (n k) → ℕ) → LabelledCode ℕ → Prop)
    (hpl : ∀ k ℓ X, Code k ℓ X → X.code.IsPlanar)
    (hrange : ∀ k ℓ X, Code k ℓ X → Set.range X.label = Set.range ℓ)
    (hstep : ∀ (k : Fin N) (ℓ : Fin (n k.castSucc) → ℕ) (X : LabelledCode ℕ) (b : ℕ),
      Function.Injective ℓ → Code k.castSucc ℓ X → b ∉ Set.range ℓ →
      ∃ (κ : StepKind ℕ) (ℓ' : Fin (n k.succ) → ℕ) (Y : LabelledCode ℕ),
        Function.Injective ℓ' ∧ Set.range ℓ' ⊆ insert b (Set.range ℓ) ∧ Code k.succ ℓ' Y ∧
        IsMovieStep κ X Y ∧ κ.degree = e k ∧ ∀ i j, R k i j → κ.Rel (ℓ i) (ℓ' j))
    (hconn : ∀ S : ∀ k, Fin (n k) → Bool,
      (∀ (k : Fin N) a b, R k a b → S k.castSucc a = S k.succ b) →
      (∀ a, S 0 a = false) → ∀ k a, S k a = false)
    (h0 : n 0 = 1) (hN : n (Fin.last N) ≠ 0)
    {ℓ₀ : Fin (n 0) → ℕ} {X₀ : LabelledCode ℕ} (hℓ₀ : Function.Injective ℓ₀)
    (hX₀ : Code 0 ℓ₀ X₀) :
    ∃ ℓ X, Function.Injective ℓ ∧ Code (Fin.last N) ℓ X ∧
      ∀ (h : X.code.IsPlanar) (x : {x : EnhancedState X.code // x.IsAlternating}),
        x.1.state = X.code.orientedState X.orient →
          leeCanonical h x ∈ leeFiltration X.code X.orient
            (sMin X₀.code X₀.orient + ∑ k, e k) := by
  obtain ⟨X, κ, hX₀', hP, hcard, hmv, hc, hdeg, ℓ, hℓ, hcode⟩ :=
    exists_isMovieStep_of_numberedSteps n R e Code hpl hrange hstep hconn h0 hℓ₀ hX₀
  refine ⟨ℓ, X (Fin.last N), hℓ, hcode, fun _ x hx => ?_⟩
  have : Nonempty (X (Fin.last N)).code.Component := Fintype.card_pos_iff.1 (by
    rw [(X (Fin.last N)).code.card_component, hcard]
    omega)
  rw [← hX₀', ← hdeg]
  exact leeCanonical_mem_leeFiltration_of_isMovieStep X κ hP hmv hc ((hcard 0).trans h0) x hx

end KhovanovB
