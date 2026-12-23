/-
Certificates for the grid homology groups of a given grid diagram over the field with two elements.
-/
import Canon.Grid.Homology
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.RectSum
import Canon.Lemmas.Homology.Subquotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# Computing a grid homology group from explicit lists

To compute `Grid.Diagram.blockedHomology` of a given diagram in a given bidegree one needs the
generators of two bidegrees, the rectangles leaving them, and a splitting of the resulting
matrices.  This file turns such data into a proof, in a form whose hypotheses are closed decidable
statements:

* `Grid.Diagram.blockedBoundary_single_columns`: the blocked differential on a generator, as a sum
  over the pairs of columns `(a, b)` satisfying `Grid.Diagram.RectAllowed`;
* `Grid.Diagram.HintOK` and `Grid.Diagram.blockedBoundary_single_of_hintOK`: over the field with
  two elements, the same sum read off a list of hints;
* `Grid.Diagram.range_eq_generators_of_table`: the generators of a bidegree, for a diagram of a
  knot whose Maslov and Alexander functions are tabulated;
* `Grid.Diagram.nonempty_blockedHomology_linearEquiv_of_hints`: the resulting certificate.
-/

/-- A sum over a finite type of a function that vanishes off a decidable condition, as a sum along
a list without repetition that contains exactly the elements satisfying the condition. -/
theorem Finset.sum_ite_eq_list_sum {P M : Type*} [Fintype P] [DecidableEq P] [AddCommMonoid M]
    (C : P → Prop) [DecidablePred C] (f : P → M) (L : List P) (hL : L.Nodup)
    (h1 : ∀ p ∈ L, C p) (h2 : ∀ p, C p → p ∈ L) :
    ∑ p, (if C p then f p else 0) = (L.map f).sum := by
  rw [← Finset.sum_filter, ← List.sum_toFinset f hL]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
  exact ⟨h2 p, h1 p⟩

namespace Grid

variable {n : ℕ}

/-- Over the field with two elements every sign is `1`. -/
theorem colSign_zmod_two (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n)) (a b : Fin n)
    (hab : a ≠ b) (h : EmptyAt x a b) : colSign (ZMod 2) S x a b = 1 := by
  rw [colSign_ofCols (ZMod 2) S x a b hab h]
  rcases Int.units_eq_one_or (S (EmptyRectB.ofCols x a b hab h)) with h' | h'
  · rw [h']
    simp
  · rw [h']
    decide

namespace Diagram

variable (G : Diagram n)

/-- `G.RectAllowed Z x a b`: the columns `a`, `b` bound a rectangle leaving the grid state `x`
that the blocked differential counts: `a ≠ b`, no point of `x` lies inside the rectangle with
corners `(a, x a)` and `(b, x b)`, it contains no `X` and no `O` of a column of `Z`. -/
def RectAllowed (Z : Finset (Fin n)) (x : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
    ((∀ i, ¬ (InArc a b i ∧ InArc (x a) (x b) (G.X i))) ∧
      ∀ i ∈ Z, ¬ (InArc a b i ∧ InArc (x a) (x b) (G.O i)))

instance (Z : Finset (Fin n)) (x : Equiv.Perm (Fin n)) (a b : Fin n) :
    Decidable (G.RectAllowed Z x a b) := by
  unfold RectAllowed
  infer_instance

/-- The generator reached from the generator `g = (x, m)` through the rectangle with columns `a`,
`b`: the state `x * Equiv.swap a b`, with the exponents of the `O`s in the rectangle raised. -/
def rectTarget (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (a b : Fin n) :
    Equiv.Perm (Fin n) × (Fin n → ℕ) :=
  (g.1 * Equiv.swap a b,
    g.2 + fun i => if InArc a b i ∧ InArc (g.1 a) (g.1 b) (G.O i) then 1 else 0)

/-- The blocked differential on a generator, as a sum over pairs of columns. -/
theorem blockedBoundary_single_columns (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.blockedBoundary k S Z (Finsupp.single g 1) =
      ∑ a, ∑ b, if G.RectAllowed Z g.1 a b then
        Finsupp.single (G.rectTarget g a b) (colSign k S g.1 a b) else 0 :=
  linearCombination_sum_emptyRect_single k G.O G.X S Z g.1 g.2

/-- `G.HintOK Z b g L`: the list `L` of triples `((a₁, a₂), j)` is a complete account of the
rectangles leaving the generator `g` that the blocked differential counts: the pairs of columns
`(a₁, a₂)` in it are distinct, each bounds such a rectangle, through which `g` reaches the
generator `b j`, and every such pair of columns occurs. -/
def HintOK (Z : Finset (Fin n)) {q : ℕ} (b : Fin q → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (L : List ((Fin n × Fin n) × Fin q)) : Prop :=
  (L.map Prod.fst).Nodup ∧
    (∀ e ∈ L, G.RectAllowed Z g.1 e.1.1 e.1.2 ∧ G.rectTarget g e.1.1 e.1.2 = b e.2) ∧
    ∀ p : Fin n × Fin n, G.RectAllowed Z g.1 p.1 p.2 → p ∈ L.map Prod.fst

instance (Z : Finset (Fin n)) {q : ℕ} (b : Fin q → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (L : List ((Fin n × Fin n) × Fin q)) :
    Decidable (G.HintOK Z b g L) := by
  unfold HintOK
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)

/-- Over the field with two elements, the blocked differential of a generator whose rectangles
are accounted for by the list `L`: the generator `b j` appears as many times as `j` occurs in
`L`. -/
theorem blockedBoundary_single_of_hintOK (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) {q : ℕ}
    (b : Fin q → Equiv.Perm (Fin n) × (Fin n → ℕ)) (g : Equiv.Perm (Fin n) × (Fin n → ℕ))
    (L : List ((Fin n × Fin n) × Fin q)) (h : G.HintOK Z b g L) :
    G.blockedBoundary (ZMod 2) S Z (Finsupp.single g 1) =
      ∑ j, Finsupp.single (b j) ((((L.map Prod.snd).count j : ℕ) : ZMod 2)) := by
  obtain ⟨hnd, hL, hall⟩ := h
  rw [blockedBoundary_single_columns, ← Finset.sum_product']
  have h1 : ∀ p : Fin n × Fin n,
      (if G.RectAllowed Z g.1 p.1 p.2 then
        Finsupp.single (G.rectTarget g p.1 p.2) (colSign (ZMod 2) S g.1 p.1 p.2) else 0) =
      if G.RectAllowed Z g.1 p.1 p.2 then
        Finsupp.single (G.rectTarget g p.1 p.2) (1 : ZMod 2) else 0 := by
    intro p
    split_ifs with hp
    · rw [colSign_zmod_two S g.1 p.1 p.2 hp.1 hp.2.1]
    · rfl
  rw [Finset.univ_product_univ, Finset.sum_congr rfl fun p _ => h1 p,
    Finset.sum_ite_eq_list_sum (fun p : Fin n × Fin n => G.RectAllowed Z g.1 p.1 p.2) _
      (L.map Prod.fst) hnd ?_ hall, List.map_map,
    ← Finsupp.sum_map_single_one_eq_sum_count, List.map_map]
  · congr 1
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp_apply]
    rw [(hL e he).2]
  · intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact (hL e he).1

/-- The bidegree of a generator of a diagram of a knot whose Maslov and Alexander functions are
given by the integer-valued tables `tM`, `tA`. -/
theorem generatorDegree_eq_iff_of_table [Nonempty G.Component] (tM tA : Equiv.Perm (Fin n) → ℤ)
    (hM : ∀ x, G.maslov x = tM x) (hA : ∀ x c, G.alexander x c = tA x)
    (hcol : ∀ c, G.columns c = Finset.univ) (d s : ℤ) (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.generatorDegree (x, m) = (d, fun _ => (s : ℚ)) ↔
      tM x - 2 * ∑ i, (m i : ℤ) = d ∧ tA x - ∑ i, (m i : ℤ) = s := by
  unfold generatorDegree
  simp only [hM, hA, hcol, Prod.mk.injEq]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h
    have h' := congrFun h (Classical.arbitrary _)
    have h'' : ((tA x - ∑ i, (m i : ℤ) : ℤ) : ℚ) = (s : ℚ) := by
      push_cast
      exact h'
    exact_mod_cast h''
  · intro h
    funext c
    rw [← h]
    push_cast
    rfl

/-- **Listing the generators of a bidegree.**  For a diagram of a knot whose Maslov and Alexander
functions are given by the tables `tM`, `tA`, the generators `U^m x` of bidegree `(d, s)` with
exponents vanishing on `Z` are exactly the members of the family `b`, provided each member is
such a generator and every state `x` with `M(x) - 2 (A(x) - s) = d` and `A(x) ≥ s`, with every
exponent vector of total degree `A(x) - s` vanishing on `Z`, occurs in `b`. -/
theorem range_eq_generators_of_table [Nonempty G.Component] (tM tA : Equiv.Perm (Fin n) → ℤ)
    (hM : ∀ x, G.maslov x = tM x) (hA : ∀ x c, G.alexander x c = tA x)
    (hcol : ∀ c, G.columns c = Finset.univ) (Z : Finset (Fin n)) (d s : ℤ) {q : ℕ}
    (b : Fin q → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (h1 : ∀ j, (∀ i ∈ Z, (b j).2 i = 0) ∧ tM (b j).1 - 2 * ∑ i, ((b j).2 i : ℤ) = d ∧
      tA (b j).1 - ∑ i, ((b j).2 i : ℤ) = s)
    (h2 : ∀ x, tM x - 2 * (tA x - s) = d → 0 ≤ tA x - s →
      ∀ m ∈ List.Nat.antidiagonalTuple n (tA x - s).toNat, (∀ i ∈ Z, m i = 0) →
        ∃ j, b j = (x, m)) :
    Set.range b =
      {g | (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, fun _ => (s : ℚ))} := by
  ext ⟨x, m⟩
  simp only [Set.mem_range, Set.mem_ofPred_eq,
    G.generatorDegree_eq_iff_of_table tM tA hM hA hcol d s x m]
  constructor
  · rintro ⟨j, hj⟩
    have := h1 j
    rw [hj] at this
    exact this
  · rintro ⟨hZ, hd, hs⟩
    have hsum : tA x - s = ((∑ i, m i : ℕ) : ℤ) := by
      push_cast
      omega
    refine h2 x ?_ ?_ m ?_ hZ
    · rw [hsum]
      push_cast
      omega
    · rw [hsum]
      exact Int.natCast_nonneg _
    · rw [List.Nat.mem_antidiagonalTuple, hsum, Int.toNat_natCast]

/-- The matrix, over the field with two elements, recorded by lists of hints: its entry at
`(j, i)` is the number of occurrences of `j` in the `i`-th list. -/
def hintMatrix {p q : ℕ} (R : Fin p → List ((Fin n × Fin n) × Fin q)) :
    Matrix (Fin q) (Fin p) (ZMod 2) :=
  Matrix.of fun j i => ((((R i).map Prod.snd).count j : ℕ) : ZMod 2)

/-- **Certificate for a grid homology group over the field with two elements.**  Suppose the
generators of bidegree `(d + 1, s)` and `(d, s)` are listed without repetition by `b'` and `b`,
that the rectangles leaving them are accounted for by the hints `R'` (into `b`) and `R` (into a
further list `b''` without repetition), and that matrices `Zm`, `Φ`, `H`, `T` satisfy
`D' Zm = 0`, `Φ D = 0`, `Φ Zm = 1` and `Zm Φ + D H + T D' = 1` for the matrices `D`, `D'` of the
hints.  Then the group of bidegree `(d, s)` is a vector space of dimension the number of columns
of `Zm`. -/
theorem nonempty_blockedHomology_linearEquiv_of_hints (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (d d' : ℤ) (hd' : d + 1 = d') (s : G.Component → ℚ) {p q r ρ : ℕ}
    (b' : Fin p → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (b : Fin q → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (b'' : Fin r → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (hb' : Function.Injective b') (hb : Function.Injective b) (hb'' : Function.Injective b'')
    (hS' : Set.range b' = {g | (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d', s)})
    (hS : Set.range b = {g | (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)})
    (R' : Fin p → List ((Fin n × Fin n) × Fin q)) (R : Fin q → List ((Fin n × Fin n) × Fin r))
    (hR' : ∀ i, G.HintOK Z b (b' i) (R' i)) (hR : ∀ j, G.HintOK Z b'' (b j) (R j))
    (Zm : Matrix (Fin q) (Fin ρ) (ZMod 2)) (Φ : Matrix (Fin ρ) (Fin q) (ZMod 2))
    (H : Matrix (Fin p) (Fin q) (ZMod 2)) (T : Matrix (Fin q) (Fin r) (ZMod 2))
    (h1 : hintMatrix R * Zm = 0) (h2 : Φ * hintMatrix R' = 0) (h3 : Φ * Zm = 1)
    (h4 : Zm * Φ + hintMatrix R' * H + T * hintMatrix R = 1) :
    Nonempty (G.blockedHomology (ZMod 2) S Z d s ≃ₗ[ZMod 2] (Fin ρ → ZMod 2)) := by
  subst hd'
  refine Finsupp.nonempty_subquotient_linearEquiv_of_matrices (G.blockedBoundary (ZMod 2) S Z)
    _ _ ?_ ?_ b' b b'' hb' hb hb'' hS' hS (hintMatrix R') (hintMatrix R) ?_ ?_ Zm Φ H T
    h1 h2 h3 h4
  · intro w
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    exact and_comm
  · intro w
    exact Submodule.mem_map
  · intro i
    exact G.blockedBoundary_single_of_hintOK S Z b (b' i) (R' i) (hR' i)
  · intro j
    exact G.blockedBoundary_single_of_hintOK S Z b'' (b j) (R j) (hR j)

/-- The blocked differential kills a generator that no counted rectangle leaves. -/
theorem blockedBoundary_single_eq_zero (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (g : Equiv.Perm (Fin n) × (Fin n → ℕ))
    (h : ∀ a b, ¬ G.RectAllowed Z g.1 a b) :
    G.blockedBoundary k S Z (Finsupp.single g 1) = 0 := by
  rw [blockedBoundary_single_columns]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg (h a b)

/-- The grid homology group of a bidegree without generators is trivial. -/
theorem blockedHomology_subsingleton_of_forall_ne (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ)
    (h : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ),
      (∀ i ∈ Z, g.2 i = 0) → G.generatorDegree g ≠ (d, s)) :
    Subsingleton (G.blockedHomology k S Z d s) := by
  refine Submodule.subsingleton_subquotient fun w hw => ?_
  have hw0 : w = 0 := by
    have hA : w ∈ G.gradedPiece k Z d s := hw.2
    rw [gradedPiece, Finsupp.mem_supported] at hA
    rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro g hg
    exact h g (hA hg).1 (hA hg).2
  rw [hw0]
  exact Submodule.zero_mem _

/-- **Isolated generators.**  If there is no generator of bidegree `(d + 1, s)`, and no counted
rectangle leaves the generators of bidegree `(d, s)`, listed without repetition by `b`, then the
grid homology group of bidegree `(d, s)` is free on these generators, over any commutative ring
and for any sign function. -/
theorem nonempty_blockedHomology_linearEquiv_of_isolated (k : Type*) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) {q : ℕ}
    (b : Fin q → Equiv.Perm (Fin n) × (Fin n → ℕ)) (hb : Function.Injective b)
    (hS' : ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ),
      (∀ i ∈ Z, g.2 i = 0) → G.generatorDegree g ≠ (d + 1, s))
    (hS : Set.range b = {g | (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)})
    (h0 : ∀ j a c, ¬ G.RectAllowed Z (b j).1 a c) :
    Nonempty (G.blockedHomology k S Z d s ≃ₗ[k] (Fin q → k)) := by
  have hS'' : Set.range (Fin.elim0 : Fin 0 → Equiv.Perm (Fin n) × (Fin n → ℕ)) =
      {g | (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d + 1, s)} := by
    ext g
    simp only [Set.mem_range, IsEmpty.exists_iff, Set.mem_ofPred_eq, false_iff, not_and]
    exact hS' g
  refine Finsupp.nonempty_subquotient_linearEquiv_of_matrices (G.blockedBoundary k S Z)
    _ _ ?_ ?_ Fin.elim0 b (Fin.elim0 : Fin 0 → Equiv.Perm (Fin n) × (Fin n → ℕ))
    (fun i => i.elim0) hb (fun i => i.elim0) hS'' hS 0 0 (fun i => i.elim0) ?_ 1 1 0 0
    ?_ ?_ (one_mul 1) ?_
  · intro w
    rw [Submodule.mem_inf, LinearMap.mem_ker]
    exact and_comm
  · intro w
    exact Submodule.mem_map
  · intro j
    rw [G.blockedBoundary_single_eq_zero k S Z (b j) (h0 j)]
    simp
  · simp
  · simp
  · simp

/-- For a diagram of a knot whose Maslov and Alexander functions are given by the tables `tM`,
`tA`, there is no generator of bidegree `(d, s)` when no state `x` with `A(x) ≥ s` has
`M(x) - 2 (A(x) - s) = d`. -/
theorem generatorDegree_ne_of_table [Nonempty G.Component]
    (tM tA : Equiv.Perm (Fin n) → ℤ) (hM : ∀ x, G.maslov x = tM x)
    (hA : ∀ x c, G.alexander x c = tA x) (hcol : ∀ c, G.columns c = Finset.univ) (d s : ℤ)
    (h : ∀ x, 0 ≤ tA x - s → tM x - 2 * (tA x - s) ≠ d)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.generatorDegree g ≠ (d, fun _ => (s : ℚ)) := by
  obtain ⟨x, m⟩ := g
  intro hdeg
  rw [G.generatorDegree_eq_iff_of_table tM tA hM hA hcol d s x m] at hdeg
  obtain ⟨hd, hs⟩ := hdeg
  have hsum : tA x - s = ((∑ i, m i : ℕ) : ℤ) := by
    push_cast
    omega
  refine h x ?_ ?_
  · rw [hsum]
    exact Int.natCast_nonneg _
  · rw [hsum]
    push_cast
    omega

/-- For a diagram of a knot whose Maslov and Alexander functions are given by the tables `tM`,
`tA`, the grid homology group of bidegree `(d, s)` is trivial when no state `x` with `A(x) ≥ s`
has `M(x) - 2 (A(x) - s) = d`. -/
theorem blockedHomology_subsingleton_of_table [Nonempty G.Component]
    (tM tA : Equiv.Perm (Fin n) → ℤ) (hM : ∀ x, G.maslov x = tM x)
    (hA : ∀ x c, G.alexander x c = tA x) (hcol : ∀ c, G.columns c = Finset.univ)
    (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (d s : ℤ)
    (h : ∀ x, 0 ≤ tA x - s → tM x - 2 * (tA x - s) ≠ d) :
    Subsingleton (G.blockedHomology k S Z d (fun _ => (s : ℚ))) :=
  G.blockedHomology_subsingleton_of_forall_ne k S Z d _
    fun g _ => G.generatorDegree_ne_of_table tM tA hM hA hcol d s h g

end Diagram

end Grid
