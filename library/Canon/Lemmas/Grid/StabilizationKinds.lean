/-
The empty rectangles of a grid diagram sorted by their multiplicities at a block of four cells.
-/
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.SignedCountOp
import Canon.Lemmas.Grid.WeightedChainOp

/-!
# Counting empty rectangles by their multiplicities at four cells

Let `G` be a grid diagram, `p` and `q` two of its columns.  The rows of the `O` and of the `X` of
the column `p` meet the columns `p` and `q` in four cells: the cells of the `O` and of the `X` of
`p`, and the cells `(q, G.O p)` and `(q, G.X p)`.  In a stabilization these are the four cells
around the new lattice point: `p` is the new column, `q` the column of the old `X`, which stands
in the cell `(q, G.O p)`, and the cell `(q, G.X p)` is empty.

The operator `Grid.Diagram.stabOp` counts, with signs, the empty rectangles with prescribed
multiplicities at these four cells; every `X` may lie in them, and the variable of the column `p`
is not recorded.

## Main results

* `Grid.Diagram.stabOp_comp_sum`: for signs that can serve, the sum of the composites of two such
  operators with a prescribed total of multiplicities is one of five operators
  (`Grid.Diagram.stabConst`): the identity for the row of the `O` of `p`, the variable of the `O`
  in the row of the `X` of `p` for that row, minus the identity for the column `p`, minus the
  variable of `q` for the column `q`, the difference of these two variables for the total zero,
  and zero otherwise.
* `Grid.Diagram.rectOp_empty_eq_sum`: the count of all empty rectangles is the sum of these
  operators, those through the `O` of `p` multiplied by the variable of `p`.
* `Grid.Diagram.mulVar_comp_stabOp`: they commute with the variables.
-/

open Finset MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-- The multiplicities of a 2-chain at the four cells in the columns `p`, `q` and the rows of the
`O` and of the `X` of `p`, in the order: the `O` of `p`, the `X` of `p`, the cell of `q` in the
row of that `O`, the cell of `q` in the row of that `X`. -/
def kindOf (p q : Fin n) (ch : Fin n × Fin n → ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (ch (p, G.O p), ch (p, G.X p), ch (q, G.O p), ch (q, G.X p))

/-- The sixteen families of multiplicities `0` or `1` at four cells. -/
def kinds : Finset (ℤ × ℤ × ℤ × ℤ) :=
  ({0, 1} : Finset ℤ) ×ˢ (({0, 1} : Finset ℤ) ×ˢ (({0, 1} : Finset ℤ) ×ˢ ({0, 1} : Finset ℤ)))

/-- The operator sending the generator `U^m x` to the sum of `S r · U^(m + O'(r)) y` over the
empty rectangles `r` from `x` to `y` whose multiplicities at the four cells are `a`; here
`O'(r)` is the vector of the multiplicities of `r` at the `O`s of the columns other than `p`, so
the variable of `p` is not recorded, and every `X` may lie in `r`. -/
noncomputable def stabOp (S : EmptyRectB n → ℤˣ) (p q : Fin n) (a : ℤ × ℤ × ℤ × ℤ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) (fun r => G.kindOf p q r.chain = a)
    (fun r => Function.update r.chain (p, G.O p) 0)

/-- The operators on the right-hand side of the identity for the composites of two operators
`stabOp` with total multiplicities `α`. -/
noncomputable def stabConst (p q : Fin n) (α : ℤ × ℤ × ℤ × ℤ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  if α = (1, 0, 1, 0) then LinearMap.id
  else if α = (0, 1, 0, 1) then mulVar k (Equiv.Perm (Fin n)) (G.O.symm (G.X p))
  else if α = (1, 1, 0, 0) then -LinearMap.id
  else if α = (0, 0, 1, 1) then -mulVar k (Equiv.Perm (Fin n)) q
  else if α = 0 then
    mulVar k (Equiv.Perm (Fin n)) q - mulVar k (Equiv.Perm (Fin n)) (G.O.symm (G.X p))
  else 0

variable {k}

/-- The value of `stabOp` on a generator. -/
theorem stabOp_single (S : EmptyRectB n → ℤˣ) (p q : Fin n) (a : ℤ × ℤ × ℤ × ℤ)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.stabOp k S p q a (Finsupp.single (x, m) 1) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.kindOf p q r.rect.chain = a then
          Finsupp.single (r.tgt, m + G.chainExponent (Function.update r.rect.chain (p, G.O p) 0))
            ((((S r : ℤˣ) : ℤ) : k))
        else 0 := by
  rw [stabOp, weightedChainOp_single]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [chainTermOn, if_pos fun c hc => absurd hc (Finset.notMem_empty c), Finsupp.smul_single,
      smul_eq_mul, mul_one]
  · rfl

/-- The operators `stabOp` commute with multiplication by the variables. -/
theorem mulVar_comp_stabOp (S : EmptyRectB n → ℤˣ) (p q : Fin n) (a : ℤ × ℤ × ℤ × ℤ)
    (l : Fin n) :
    mulVar k (Equiv.Perm (Fin n)) l ∘ₗ G.stabOp k S p q a =
      G.stabOp k S p q a ∘ₗ mulVar k (Equiv.Perm (Fin n)) l :=
  G.mulVar_comp_weightedChainOp ∅ _ _ _ l

/-- The multiplicities at the four cells are additive. -/
theorem kindOf_add (p q : Fin n) (ch₁ ch₂ : Fin n × Fin n → ℤ) :
    G.kindOf p q (ch₁ + ch₂) = G.kindOf p q ch₁ + G.kindOf p q ch₂ :=
  rfl

/-- The multiplicities of a rectangle at the four cells are `0` or `1`. -/
theorem kindOf_chain_mem_kinds (p q : Fin n) (r : RectB n) : G.kindOf p q r.chain ∈ kinds := by
  have h := r.chain_eq_zero_or_eq_one
  simp only [kinds, kindOf, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨h _, h _, h _, h _⟩

/-- Removing the multiplicity at one cell is additive. -/
theorem update_add_zero (c : Fin n × Fin n) (ch₁ ch₂ : Fin n × Fin n → ℤ) :
    Function.update ch₁ c 0 + Function.update ch₂ c 0 = Function.update (ch₁ + ch₂) c 0 := by
  funext d
  by_cases h : d = c
  · subst h
    simp
  · simp [Function.update_of_ne h]

/-- The multiplicities of a row at the four cells. -/
theorem kindOf_hAnnulus (hn : 2 ≤ n) (p q i : Fin n) :
    G.kindOf p q (hAnnulus i (finRotate n i)) =
      (if G.O p = i then 1 else 0, if G.X p = i then 1 else 0, if G.O p = i then 1 else 0,
        if G.X p = i then 1 else 0) := by
  simp only [kindOf, hAnnulus_finRotate_apply hn]

/-- The multiplicities of a column at the four cells. -/
theorem kindOf_vAnnulus (hn : 2 ≤ n) (p q i : Fin n) :
    G.kindOf p q (vAnnulus i (finRotate n i)) =
      (if p = i then 1 else 0, if p = i then 1 else 0, if q = i then 1 else 0,
        if q = i then 1 else 0) := by
  simp only [kindOf, vAnnulus_finRotate_apply hn]

/-- The exponents of a row, the variable of the column `p` left out. -/
theorem chainExponent_update_hAnnulus (hn : 2 ≤ n) (p i : Fin n) :
    G.chainExponent (Function.update (hAnnulus i (finRotate n i)) (p, G.O p) 0) =
      if i = G.O p then 0 else Pi.single (G.O.symm i) 1 := by
  funext c
  rw [chainExponent]
  by_cases hc : c = p
  · subst hc
    rw [Function.update_self]
    split_ifs with h
    · rfl
    · rw [Pi.single_apply, if_neg]
      · rfl
      · intro h'
        exact h (by rw [h', Equiv.apply_symm_apply])
  · have hne : (c, G.O c) ≠ (p, G.O p) := fun h => hc (congrArg Prod.fst h)
    rw [Function.update_of_ne hne, hAnnulus_finRotate_apply hn]
    split_ifs with h1 h2 h2
    · exact absurd (G.O.injective (h1.trans h2)) hc
    · rw [Pi.single_apply, if_pos ((Equiv.eq_symm_apply G.O).2 h1)]
      rfl
    · rfl
    · rw [Pi.single_apply, if_neg fun h' => h1 ((Equiv.eq_symm_apply G.O).1 h')]
      rfl

/-- The exponents of a column, the variable of the column `p` left out. -/
theorem chainExponent_update_vAnnulus (hn : 2 ≤ n) (p i : Fin n) :
    G.chainExponent (Function.update (vAnnulus i (finRotate n i)) (p, G.O p) 0) =
      if i = p then 0 else Pi.single i 1 := by
  funext c
  rw [chainExponent]
  by_cases hc : c = p
  · subst hc
    rw [Function.update_self]
    split_ifs with h
    · rfl
    · rw [Pi.single_apply, if_neg fun h' => h h'.symm]
      rfl
  · have hne : (c, G.O c) ≠ (p, G.O p) := fun h => hc (congrArg Prod.fst h)
    rw [Function.update_of_ne hne, vAnnulus_finRotate_apply hn]
    split_ifs with h1 h2 h2
    · exact absurd (h1.trans h2) hc
    · rw [Pi.single_apply, if_pos h1]
      rfl
    · rfl
    · rw [Pi.single_apply, if_neg h1]
      rfl

/-- The composite of two operators `stabOp` on a generator, as a sum over the pairs of empty
rectangles that can be juxtaposed. -/
theorem stabOp_stabOp_single (S : EmptyRectB n → ℤˣ) (p q : Fin n) (a b : ℤ × ℤ × ℤ × ℤ)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.stabOp k S p q b (G.stabOp k S p q a (Finsupp.single (x, m) 1)) =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          if G.kindOf p q r₁.rect.chain = a ∧ G.kindOf p q r₂.rect.chain = b then
            ((S r₁ * S r₂ : ℤˣ) : ℤ) •
              (Finsupp.single (r₂.tgt, m + G.chainExponent
                (Function.update (juxt r₁ r₂) (p, G.O p) 0)) (1 : k) :
                  (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
          else 0 := by
  have hnn : ∀ r : RectB n, ∀ c, 0 ≤ Function.update r.chain (p, G.O p) 0 c := fun r c => by
    by_cases h : c = (p, G.O p)
    · rw [h, Function.update_self]
    · rw [Function.update_of_ne h]
      rcases r.chain_eq_zero_or_eq_one c with h0 | h1
      · rw [h0]
      · rw [h1]
        exact zero_le_one
  rw [stabOp, stabOp, G.weightedChainOp_weightedChainOp_single ∅ _ _ _ _ _ _ (fun r _ => hnn r)
    (fun r _ => hnn r)]
  refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
  split_ifs
  · rw [chainTermOn, if_pos fun c hc => absurd hc (Finset.notMem_empty c), update_add_zero,
      Units.val_mul, ← Int.cast_mul, Int.cast_smul_eq_zsmul]
    rfl
  · rfl

/-- **The composites of two operators `stabOp` with a prescribed total of multiplicities**, on a
generator: their sum is the sum, over the rows and the columns with these multiplicities at the
four cells, of the generator multiplied by the variables of the row, respectively minus the
generator multiplied by the variable of the column, the variable of `p` left out. -/
theorem sum_stabOp_stabOp_single {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) (p q : Fin n)
    (α : ℤ × ℤ × ℤ × ℤ) (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    ∑ β ∈ kinds, G.stabOp k S p q (α - β) (G.stabOp k S p q β (Finsupp.single (x, m) 1)) =
      ∑ i : Fin n,
        ((if G.kindOf p q (hAnnulus i (finRotate n i)) = α then
            Finsupp.single (x, m + G.chainExponent
              (Function.update (hAnnulus i (finRotate n i)) (p, G.O p) 0)) (1 : k) else 0) -
          (if G.kindOf p q (vAnnulus i (finRotate n i)) = α then
            Finsupp.single (x, m + G.chainExponent
              (Function.update (vAnnulus i (finRotate n i)) (p, G.O p) 0)) (1 : k) else 0)) := by
  have hS' : (∀ m : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k, m + m = 0) ∨
      ∃ T : SignAssignment n, T.sign = S := by
    rcases hS with h2 | hT
    · exact Or.inl fun m => by rw [← two_smul k m, h2, zero_smul]
    · exact Or.inr hT
  have key := sum_juxt_of_add_self_or_signAssignment S hS'
    (fun ch z => if G.kindOf p q ch = α then
      Finsupp.single (z, m + G.chainExponent (Function.update ch (p, G.O p) 0)) (1 : k) else 0) x
  rw [← key]
  simp only [stabOp_stabOp_single]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  have hmem := G.kindOf_chain_mem_kinds p q r₁.rect
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · by_cases h : G.kindOf p q (juxt r₁ r₂) = α
    · rw [if_pos h, if_pos]
      refine ⟨rfl, ?_⟩
      rw [← h]
      change _ = G.kindOf p q (r₁.rect.chain + r₂.rect.chain) - _
      rw [kindOf_add, add_sub_cancel_left]
    · rw [if_neg h, if_neg, smul_zero]
      rintro ⟨-, h2⟩
      apply h
      change G.kindOf p q (r₁.rect.chain + r₂.rect.chain) = α
      rw [kindOf_add, h2, add_sub_cancel]
  · intro b _ hb
    rw [if_neg fun h => hb h.1.symm]

/-- A sum over the rows, sorted by the multiplicities of the rows at four cells that lie in two
different rows `a` and `b`, two in each. -/
theorem sum_ite_row_kind {M : Type*} [AddCommGroup M] (f : Fin n → M) {a b : Fin n}
    (hab : a ≠ b) (α : ℤ × ℤ × ℤ × ℤ) :
    ∑ i, (if ((if a = i then (1 : ℤ) else 0, if b = i then (1 : ℤ) else 0,
        if a = i then (1 : ℤ) else 0, if b = i then (1 : ℤ) else 0) : ℤ × ℤ × ℤ × ℤ) = α
        then f i else 0) =
      (if α = (1, 0, 1, 0) then f a else 0) + (if α = (0, 1, 0, 1) then f b else 0) +
        if α = 0 then ∑ i ∈ (univ.erase a).erase b, f i else 0 := by
  have hb : b ∈ univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [if_pos rfl, if_neg hab.symm]
      exact if_congr eq_comm rfl rfl
    · rw [if_pos rfl, if_neg hab]
      exact if_congr eq_comm rfl rfl
  · by_cases h : α = 0
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := (Finset.mem_erase.1 hi).1
      have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      rw [if_neg h1.symm, if_neg h2.symm,
        if_pos (show ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) = α from h.symm)]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun i hi => ?_
      have h1 := (Finset.mem_erase.1 hi).1
      have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      rw [if_neg h1.symm, if_neg h2.symm,
        if_neg (show ¬ ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) = α from fun h' => h h'.symm)]

/-- A sum over the columns, sorted by the multiplicities of the columns at four cells that lie
in two different columns `a` and `b`, two in each. -/
theorem sum_ite_column_kind {M : Type*} [AddCommGroup M] (f : Fin n → M) {a b : Fin n}
    (hab : a ≠ b) (α : ℤ × ℤ × ℤ × ℤ) :
    ∑ i, (if ((if a = i then (1 : ℤ) else 0, if a = i then (1 : ℤ) else 0,
        if b = i then (1 : ℤ) else 0, if b = i then (1 : ℤ) else 0) : ℤ × ℤ × ℤ × ℤ) = α
        then f i else 0) =
      (if α = (1, 1, 0, 0) then f a else 0) + (if α = (0, 0, 1, 1) then f b else 0) +
        if α = 0 then ∑ i ∈ (univ.erase a).erase b, f i else 0 := by
  have hb : b ∈ univ.erase a := Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb,
    ← add_assoc]
  congr 1
  · congr 1
    · rw [if_pos rfl, if_neg hab.symm]
      exact if_congr eq_comm rfl rfl
    · rw [if_pos rfl, if_neg hab]
      exact if_congr eq_comm rfl rfl
  · by_cases h : α = 0
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun i hi => ?_
      have h1 := (Finset.mem_erase.1 hi).1
      have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      rw [if_neg h1.symm, if_neg h2.symm,
        if_pos (show ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) = α from h.symm)]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun i hi => ?_
      have h1 := (Finset.mem_erase.1 hi).1
      have h2 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      rw [if_neg h1.symm, if_neg h2.symm,
        if_neg (show ¬ ((0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) = α from fun h' => h h'.symm)]

/-- **The composites of two operators `stabOp` with a prescribed total of multiplicities.**  For
signs that can serve and two different columns `p`, `q`, the sum over the sixteen families `β` of
multiplicities of the composites of the operator with multiplicities `β` followed by the one with
multiplicities `α - β` is the operator `stabConst` of `α`. -/
theorem stabOp_comp_sum {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S) {p q : Fin n}
    (hpq : p ≠ q) (α : ℤ × ℤ × ℤ × ℤ) :
    ∑ β ∈ kinds, G.stabOp k S p q (α - β) ∘ₗ G.stabOp k S p q β = G.stabConst k p q α := by
  have hn := G.two_le_of_column p
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ a
  rw [single_eq_smul_single_one, map_smul, map_smul]
  congr 1
  rw [LinearMap.sum_apply]
  simp only [LinearMap.comp_apply]
  rw [G.sum_stabOp_stabOp_single hS, Finset.sum_sub_distrib]
  simp only [kindOf_hAnnulus G hn, kindOf_vAnnulus G hn, chainExponent_update_hAnnulus G hn,
    chainExponent_update_vAnnulus G hn]
  rw [sum_ite_row_kind _ (G.O_ne_X p) α, sum_ite_column_kind _ hpq α, if_pos rfl, if_pos rfl,
    if_neg hpq.symm, if_neg (G.O_ne_X p).symm]
  -- the rows and the columns without any of the four cells
  set T : Fin n → (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k := fun c =>
    Finsupp.single (x, m + Pi.single c 1) 1 with hT
  have hrow : ∑ i ∈ (univ.erase (G.O p)).erase (G.X p),
      (Finsupp.single (x, m + if i = G.O p then 0 else Pi.single (G.O.symm i) 1) (1 : k) :
        (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) =
      ∑ c, T c - T p - T (G.O.symm (G.X p)) := by
    have hb : G.X p ∈ univ.erase (G.O p) :=
      Finset.mem_erase.2 ⟨(G.O_ne_X p).symm, Finset.mem_univ _⟩
    have h1 : ∑ i ∈ (univ.erase (G.O p)).erase (G.X p),
        (Finsupp.single (x, m + if i = G.O p then 0 else Pi.single (G.O.symm i) 1) (1 : k) :
          (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) =
        ∑ i ∈ (univ.erase (G.O p)).erase (G.X p), T (G.O.symm i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [if_neg (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1]
    rw [h1, Finset.sum_erase_eq_sub hb, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      Equiv.symm_apply_apply, Equiv.sum_comp G.O.symm T]
  have hcol : ∑ i ∈ (univ.erase p).erase q,
      (Finsupp.single (x, m + if i = p then 0 else Pi.single i 1) (1 : k) :
        (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) = ∑ c, T c - T p - T q := by
    have hb : q ∈ univ.erase p := Finset.mem_erase.2 ⟨hpq.symm, Finset.mem_univ _⟩
    have h1 : ∑ i ∈ (univ.erase p).erase q,
        (Finsupp.single (x, m + if i = p then 0 else Pi.single i 1) (1 : k) :
          (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) = ∑ i ∈ (univ.erase p).erase q, T i :=
      Finset.sum_congr rfl fun i hi => by
        rw [if_neg (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1]
    rw [h1, Finset.sum_erase_eq_sub hb, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
  rw [hrow, hcol]
  unfold stabConst
  by_cases h1 : α = (1, 0, 1, 0)
  · subst h1
    simp
  by_cases h2 : α = (0, 1, 0, 1)
  · subst h2
    simp [mulVar_single]
  by_cases h3 : α = (1, 1, 0, 0)
  · subst h3
    simp
  by_cases h4 : α = (0, 0, 1, 1)
  · subst h4
    simp [mulVar_single]
  by_cases h5 : α = 0
  · subst h5
    simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_true, LinearMap.sub_apply,
      mulVar_single, zero_add, hT]
    abel
  · simp [h1, h2, h3, h4, h5]

/-- The exponents of a 2-chain through the `O` of the column `p`, with multiplicity one: those
with the variable of `p` left out, and one more for `p`. -/
theorem chainExponent_update_add_single (p : Fin n) {ch : Fin n × Fin n → ℤ}
    (h : ch (p, G.O p) = 1) :
    G.chainExponent (Function.update ch (p, G.O p) 0) + Pi.single p 1 = G.chainExponent ch := by
  funext c
  rw [Pi.add_apply, chainExponent, chainExponent]
  by_cases hc : c = p
  · subst hc
    rw [Function.update_self, Pi.single_eq_same, h]
    rfl
  · have hne : (c, G.O c) ≠ (p, G.O p) := fun h' => hc (congrArg Prod.fst h')
    rw [Function.update_of_ne hne, Pi.single_eq_of_ne hc, add_zero]

/-- **Sorting all empty rectangles by their multiplicities at the four cells.**  The signed count
of all empty rectangles is the sum of the sixteen operators `stabOp`, those counting the
rectangles through the `O` of the column `p` multiplied by the variable of `p`. -/
theorem rectOp_empty_eq_sum (S : EmptyRectB n → ℤˣ) (p q : Fin n) :
    G.rectOp k S ∅ = ∑ β ∈ kinds,
      if β.1 = 1 then mulVar k (Equiv.Perm (Fin n)) p ∘ₗ G.stabOp k S p q β
      else G.stabOp k S p q β := by
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ a
  rw [single_eq_smul_single_one, map_smul, map_smul]
  congr 1
  rw [LinearMap.sum_apply, rectOp, weightedChainOp_single]
  have h : ∀ β ∈ kinds,
      (if β.1 = 1 then mulVar k (Equiv.Perm (Fin n)) p ∘ₗ G.stabOp k S p q β
        else G.stabOp k S p q β) (Finsupp.single (x, m) 1) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.kindOf p q r.rect.chain = β then
          Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain) ((((S r : ℤˣ) : ℤ) : k))
        else 0 := by
    intro β _
    split_ifs with h1
    · rw [LinearMap.comp_apply, stabOp_single, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with h2
      · have h3 : r.rect.chain (p, G.O p) = 1 := (congrArg Prod.fst h2).trans h1
        rw [mulVar_single, add_assoc, G.chainExponent_update_add_single p h3]
      · rw [map_zero]
    · rw [stabOp_single]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with h2
      · have h3 : r.rect.chain (p, G.O p) = 0 := by
          rcases r.rect.chain_eq_zero_or_eq_one (p, G.O p) with h0 | h0
          · exact h0
          · exact absurd ((congrArg Prod.fst h2).symm.trans h0) h1
        rw [← h3, Function.update_eq_self]
      · rfl
  rw [Finset.sum_congr rfl h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_ite_eq, if_pos (G.kindOf_chain_mem_kinds p q r.rect), if_pos trivial,
    chainTermOn, if_pos fun c hc => absurd hc (Finset.notMem_empty c), Finsupp.smul_single,
    smul_eq_mul, mul_one]

end Diagram

end Grid
