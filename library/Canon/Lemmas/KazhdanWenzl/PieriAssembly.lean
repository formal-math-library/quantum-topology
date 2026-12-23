/-
Assembling a Pieri system of cyclic type from the idempotents of its paths.
-/
import Canon.Lemmas.KazhdanWenzl.PieriChain
import Canon.Lemmas.KazhdanWenzl.PieriCyclicType
import Canon.Lemmas.Semisimple.SchurFamily

/-!
# Assembling a Pieri system of cyclic type from the idempotents of its paths

Let `P` be a Pieri system for an object `X`. Its paths `s` give idempotents
`P.proj m i s ≫ P.incl m i s` of the tensor powers of `X`. This file collects the steps that
turn a family of idempotents of the tensor powers, indexed by the paths of labels, into a Pieri
system of cyclic type whose column idempotent is known; none of them mentions quantum groups.

* `KazhdanWenzl.sum_sigma_pieriPath_eq_id`: idempotents `p s` of the tensor powers with
  `p s ▷ X = ∑ p (s + j)`, the sum over the edges out of the label of `s`, have sum `𝟙` at every
  level if they have at level `0`.
* `KazhdanWenzl.PieriSystem.incl_eq_ladder_incl`, `KazhdanWenzl.PieriSystem.z_eq_proj_comp_incl`:
  along a chain of labels the inclusions and projections of the paths are those of the ladder of
  the chain, so the idempotent `z j` of the ladder is the idempotent of the path.
* `KazhdanWenzl.PieriSystem.chainIdem_eq_of_lastTwo_eq`: an endomorphism `e` of `X ⊗ X` that,
  placed on the second tensor power, is the idempotent of the path to the label of level `2` of
  a chain, is the idempotent of the chain.
* `KazhdanWenzl.PieriSystem.isCyclicType_of_retract`: a Pieri system is of cyclic type when
  every simple object is a retract of a tensor power of `X`, the unit object is a retract of the
  `n`-th tensor power through the idempotent of a path to the determinant label, and there are
  nonzero morphisms only between tensor powers with exponents congruent modulo `n`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

variable {I : ℕ → Type} [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}
  {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] {X : C}

open Classical in
omit [Linear k C] in
/-- **The idempotents of the paths have sum `𝟙`.** Let `p s` be endomorphisms of the tensor
powers of `X`, one for every path `s` of labels, such that `p s ▷ X` is the sum of the `p` of
the paths that continue `s` by one edge. If the `p` of the paths of length `0` have sum `𝟙`, so
do those of the paths of every length. -/
theorem sum_sigma_pieriPath_eq_id
    (p : ∀ (m : ℕ) (i : I m), PieriPath edge m i → (lpow X m ⟶ lpow X m))
    (h0 : ∑ a : Σ i : I 0, PieriPath edge 0 i, p 0 a.1 a.2 = 𝟙 (lpow X 0))
    (hstep : ∀ (m : ℕ) (i : I m) (s : PieriPath edge m i),
      p m i s ▷ X = ∑ j : I (m + 1), if h : edge m i j then p (m + 1) j ⟨⟨i, h⟩, s⟩ else 0) :
    ∀ m, ∑ a : Σ i : I m, PieriPath edge m i, p m a.1 a.2 = 𝟙 (lpow X m)
  | 0 => h0
  | m + 1 => by
    have ih := sum_sigma_pieriPath_eq_id p h0 hstep m
    rw [Fintype.sum_sigma] at ih ⊢
    calc ∑ j : I (m + 1), ∑ q : PieriPath edge (m + 1) j, p (m + 1) j q
        = ∑ j : I (m + 1), ∑ i : I m,
            if h : edge m i j then ∑ s : PieriPath edge m i, p (m + 1) j ⟨⟨i, h⟩, s⟩ else 0 :=
          Finset.sum_congr rfl fun j _ => PieriPath.sum_succ _
      _ = ∑ i : I m, ∑ s : PieriPath edge m i, ∑ j : I (m + 1),
            if h : edge m i j then p (m + 1) j ⟨⟨i, h⟩, s⟩ else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : edge m i j
          · simp only [dif_pos h]
          · simp only [dif_neg h, Finset.sum_const_zero]
      _ = ∑ i : I m, ∑ s : PieriPath edge m i, p m i s ▷ X :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => (hstep m i s).symm
      _ = (∑ i : I m, ∑ s : PieriPath edge m i, p m i s) ▷ X := by
          rw [sum_whiskerRight]
          exact Finset.sum_congr rfl fun i _ => (sum_whiskerRight _ _ _).symm
      _ = 𝟙 (lpow X (m + 1)) := by rw [ih, id_whiskerRight]

namespace PieriSystem

variable (P : PieriSystem k X I edge)

section Chain

variable {M : ℕ∞}

omit [MonoidalPreadditive C] in
/-- Up to the level where a chain of labels stops, the inclusion and the projection along a
path to a label of the chain are those of the ladder of the chain. -/
theorem incl_eq_ladder_incl (lc : LabelChain edge M) :
    ∀ (j : ℕ), (j : ℕ∞) ≤ M → ∀ s : P.Path j (lc.c j),
      P.incl j (lc.c j) s = (P.ladder lc).incl j ∧ P.proj j (lc.c j) s = (P.ladder lc).proj j
  | 0, _, _ => ⟨rfl, rfl⟩
  | j + 1, hj, ⟨⟨i, h⟩, s⟩ => by
    have hj' : (j : ℕ∞) ≤ M := le_trans (by exact_mod_cast Nat.le_succ j) hj
    obtain rfl : i = lc.c j := (lc.pred j hj i).mp h
    obtain ⟨h1, h2⟩ := incl_eq_ladder_incl lc j hj' s
    exact ⟨by rw [incl_succ, h1, Ladder.incl_succ], by rw [proj_succ, h2, Ladder.proj_succ]⟩

omit [MonoidalPreadditive C] in
/-- Up to the level where a chain of labels stops, the idempotent `z j` of the ladder of the
chain is the idempotent of a path to the label of the chain. -/
theorem z_eq_proj_comp_incl (lc : LabelChain edge M) {j : ℕ} (hj : (j : ℕ∞) ≤ M)
    (s : P.Path j (lc.c j)) :
    (P.ladder lc).z j = P.proj j (lc.c j) s ≫ P.incl j (lc.c j) s := by
  obtain ⟨h1, h2⟩ := P.incl_eq_ladder_incl lc j hj s
  rw [(P.ladder lc).z_of_le hj, h1, h2]

omit [MonoidalPreadditive C] in
/-- **The idempotent of a chain of labels from the idempotent of its path.** Let the chain `lc`
reach the level `2`. An endomorphism `e` of `X ⊗ X` that, placed on the two factors of the
second tensor power, is the idempotent of a path to the label `lc.c 2`, is the idempotent of the
chain. -/
theorem chainIdem_eq_of_lastTwo_eq (lc : LabelChain edge M) (hM : 2 ≤ M) (s : P.Path 2 (lc.c 2))
    {e : X ⊗ X ⟶ X ⊗ X}
    (he : lastTwo e (lpow X 0) = P.proj 2 (lc.c 2) s ≫ P.incl 2 (lc.c 2) s) :
    P.chainIdem lc = e := by
  have h : ∀ f : X ⊗ X ⟶ X ⊗ X,
      (λ_ X).inv ▷ X ≫ lastTwo f (lpow X 0) ≫ (λ_ X).hom ▷ X = f := by
    intro f
    simp only [lastTwo]
    monoidal
  rw [← h (P.chainIdem lc), ← h e, P.lastTwo_chainIdem lc, he,
    P.z_eq_proj_comp_incl lc (by exact_mod_cast hM) s]

end Chain

/-- **A Pieri system of cyclic type from retracts.** A Pieri system for `X` all of whose labels
are reached by paths is of cyclic type `n` with determinant label `c` when every simple object
is a retract of a tensor power of `X`, the unit object is a retract of the `n`-th tensor power
through the idempotent of a path to `c`, and there are nonzero morphisms only between tensor
powers whose exponents are congruent modulo `n`. -/
theorem isCyclicType_of_retract {n : ℕ} {c : I n}
    (hpath : ∀ (m : ℕ) (i : I m), Nonempty (P.Path m i))
    (hex : ∀ Z : C, Simple Z → ∃ (m : ℕ) (i : Z ⟶ lpow X m) (r : lpow X m ⟶ Z), i ≫ r = 𝟙 Z)
    (hdet : ∃ (s : P.Path n c) (ν : 𝟙_ C ⟶ lpow X n) (ν' : lpow X n ⟶ 𝟙_ C),
      ν ≫ ν' = 𝟙 (𝟙_ C) ∧ ν' ≫ ν = P.proj n c s ≫ P.incl n c s)
    (hlevel : ∀ (m m' : ℕ) (f : lpow X m ⟶ lpow X m'), f ≠ 0 → m ≡ m' [MOD n]) :
    P.IsCyclicType n c := by
  refine ⟨fun Z hZ => ?_, ?_, fun m m' μ μ' f hf => ?_⟩
  · obtain ⟨m, i, r, hir⟩ := hex Z hZ
    obtain ⟨D⟩ := P.nonempty_decomposition m
    obtain ⟨D'⟩ := D.nonempty_of_retract (P.scalar m) i r hir
    obtain ⟨μ, ⟨φ⟩⟩ := Semisimple.exists_iso_of_simple D'
    exact ⟨m, μ, ⟨φ.symm⟩⟩
  · obtain ⟨s, ν, ν', hν, hs⟩ := hdet
    refine ⟨⟨P.incl n c s ≫ ν', ν ≫ P.proj n c s, ?_, ?_⟩⟩
    · rw [Category.assoc, ← Category.assoc ν' ν, hs, Category.assoc, incl_proj_self,
        Category.comp_id, incl_proj_self]
    · rw [Category.assoc, ← Category.assoc (P.proj n c s), ← hs, Category.assoc, hν,
        Category.comp_id, hν]
  · obtain ⟨s⟩ := hpath m μ
    obtain ⟨s'⟩ := hpath m' μ'
    refine hlevel m m' (P.proj m μ s ≫ f ≫ P.incl m' μ' s') fun h0 => hf ?_
    calc f = P.incl m μ s ≫ (P.proj m μ s ≫ f ≫ P.incl m' μ' s') ≫ P.proj m' μ' s' := by
          rw [Category.assoc, Category.assoc, incl_proj_self, Category.comp_id,
            ← Category.assoc, incl_proj_self, Category.id_comp]
      _ = 0 := by rw [h0, Limits.zero_comp, Limits.comp_zero]

end PieriSystem

end KazhdanWenzl
