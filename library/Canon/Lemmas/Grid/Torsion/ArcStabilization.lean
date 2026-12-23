/-
The weighted counts of rectangles on the associated graded complexes of a diagram and of a
stabilization of it next to an `X`.
-/
import Canon.Lemmas.Grid.Concordance.Death
import Canon.Lemmas.Grid.StabilizationGradedMaps
import Canon.Lemmas.Grid.Torsion.CellWeight
import Canon.Lemmas.Grid.Torsion.Collapse

/-!
# Weighted counts and stabilizations

Let `G'` be a stabilization of `G` next to an `X`, with the centre `(c.succ, j.succ)` of its block
and the new column `p`.  A function on the cells of `G` is pushed to the cells of `G'` off the
inserted column and row.  Then the maps of the associated graded complexes that induce the
bijections on homology intertwine the counts weighted by the two functions:

* for a block of the second pattern the inclusion does so exactly
  (`Grid.Diagram.StabX.cellOp_stabEmbed_of_blockTwo`);
* for a block of the first pattern the inclusion followed by the count of the rectangles through
  the `O` of the new column does so up to the commutator of the differentials with that count
  weighted (`Grid.Diagram.StabX.cellOp_stabEmbed_of_blockOne`): this is the derivative by the
  variable of `p` of the fact that the weighted count is a chain map.
-/

open Finset MonomialGenerators

namespace Grid

variable {n : ℕ}

/-- The weight of a rectangle between states through an inserted point, for a function pushed to
the cells off the inserted column and row. -/
theorem chainWeight_colChain_insertPoint {c j : Fin n} (x : Equiv.Perm (Fin n)) (a b : Fin n)
    {f : Fin n × Fin n → ZMod 2} {f' : Fin (n + 1) × Fin (n + 1) → ZMod 2}
    (hf : ∀ i r, f' (c.succ.succAbove i, j.succ.succAbove r) = f (i, r))
    (hcol : ∀ r, f' (c.succ, r) = 0) (hrow : ∀ i, f' (i, j.succ) = 0) :
    chainWeight f' (Function.uncurry (colChain (insertPoint c.succ j.succ x)
        (c.succ.succAbove a) (c.succ.succAbove b))) =
      chainWeight f (Function.uncurry (colChain x a b)) := by
  simp only [chainWeight, Fintype.sum_prod_type]
  rw [Fin.sum_univ_succAbove _ c.succ]
  simp only [hcol, zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succAbove _ j.succ, hrow, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hf, Function.uncurry_apply_pair, Function.uncurry_apply_pair,
    colChain_insertPoint x a b (Or.inl rfl) (Or.inl rfl)]

namespace Diagram

/-- The count weighted by cells on a generator, as a sum over the columns of the sides. -/
theorem cellOp_single_eq_sum_columns (G : Diagram n) (f : Fin n × Fin n → ZMod 2)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) (t : ZMod 2) :
    G.cellOp ∅ f (Finsupp.single (x, m) t) =
      t • ∑ a, ∑ b, if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          G.ChainCond ∅ 0 (Function.uncurry (colChain x a b)) then
        Finsupp.single (x * Equiv.swap a b,
            m + G.chainExponent (Function.uncurry (colChain x a b)))
          (chainWeight f (Function.uncurry (colChain x a b)))
      else 0 := by
  rw [single_eq_smul_single_one, map_smul, cellOp, markOp_single]
  congr 1
  refine Eq.trans ?_ (EmptyRectB.sum_filter_src x (fun r => G.ChainCond ∅ 0 r.rect.chain)
    (fun r => Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain)
      (chainWeight f r.rect.chain))
    (fun a b => G.ChainCond ∅ 0 (Function.uncurry (colChain x a b)))
    (fun a b => Finsupp.single (x * Equiv.swap a b,
      m + G.chainExponent (Function.uncurry (colChain x a b)))
        (chainWeight f (Function.uncurry (colChain x a b)))) ?_ ?_)
  · conv_rhs => rw [← Finset.filter_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [if_pos trivial, markTerm_eq_ite, smul_ite, smul_zero, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  · intro a b hab h
    rw [show (EmptyRectB.ofCols x a b hab h).rect.chain = Function.uncurry (colChain x a b) from
      funext fun q => RectB.chain_apply _ q]
  · intro a b hab h
    rw [show (EmptyRectB.ofCols x a b hab h).rect.chain = Function.uncurry (colChain x a b) from
      funext fun q => RectB.chain_apply _ q]
    rfl

variable {G : Diagram n} {G' : Diagram (n + 1)} {j : Fin n} {p rO rX : Fin (n + 1)}

/-- **The weighted count on the states through the centre.**  The part ending at them of the
weighted count of the stabilization is the weighted count of the original diagram. -/
theorem StabX.filter_cellOp_stabEmbed (h : G.StabX G' j p rO rX)
    {f : Fin n × Fin n → ZMod 2} {f' : Fin (n + 1) × Fin (n + 1) → ZMod 2}
    (hf : ∀ i r, f' ((G.X.symm j).succ.succAbove i, j.succ.succAbove r) = f (i, r))
    (hcol : ∀ r, f' ((G.X.symm j).succ, r) = 0) (hrow : ∀ i, f' (i, j.succ) = 0) (u : Gens n) :
    Finsupp.filter
        (fun g : Equiv.Perm (Fin (n + 1)) × (Fin (n + 1) → ℕ) =>
          g.1 (G.X.symm j).succ = j.succ)
        (G'.cellOp ∅ f' (stabEmbed (ZMod 2) p (G.X.symm j) j u)) =
      stabEmbed (ZMod 2) p (G.X.symm j) j (G.cellOp ∅ f u) := by
  have hr := h.rows
  have hp := h.val_add_one_eq_or
  have hO := h.O_succAbove
  have hX := h.X_succAbove
  have hc : G.X (G.X.symm j) = j := G.X.apply_symm_apply j
  set c := G.X.symm j with hcdef
  induction u using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.filter_zero]
  | add u₁ u₂ h₁ h₂ => simp only [map_add, Finsupp.filter_add, h₁, h₂]
  | single g t =>
    obtain ⟨x, m⟩ := g
    rw [stabEmbed_single, cellOp_single_eq_sum_columns, cellOp_single_eq_sum_columns,
      Finsupp.filter_smul, map_smul, Finsupp.filter_sum, map_sum,
      Fin.sum_univ_succAbove _ c.succ]
    congr 1
    rw [Finsupp.filter_sum, Finset.sum_eq_zero fun b' _ => ?_, zero_add]
    swap
    · split_ifs with h
      · exact Finsupp.filter_single_of_neg _
          (insertPoint_mul_swap_left_apply_ne _ _ _ (Ne.symm h.1))
      · exact Finsupp.filter_zero _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.filter_sum, map_sum, Fin.sum_univ_succAbove _ c.succ]
    rw [show Finsupp.filter _ _ = (0 : Gens (n + 1)) from ?_, zero_add]
    swap
    · split_ifs with h
      · exact Finsupp.filter_single_of_neg _
          (insertPoint_mul_swap_right_apply_ne _ _ _ h.1)
      · exact Finsupp.filter_zero _
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcond : (c.succ.succAbove a ≠ c.succ.succAbove b ∧
        (∀ i, InOpenArc (c.succ.succAbove a) (c.succ.succAbove b) i →
          ¬ InOpenArc (insertPoint c.succ j.succ x (c.succ.succAbove a))
            (insertPoint c.succ j.succ x (c.succ.succAbove b))
            (insertPoint c.succ j.succ x i)) ∧
        G'.ChainCond ∅ 0 (Function.uncurry (colChain (insertPoint c.succ j.succ x)
          (c.succ.succAbove a) (c.succ.succAbove b)))) ↔
        (a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
          G.ChainCond ∅ 0 (Function.uncurry (colChain x a b))) := by
      rw [chainCond_insertPoint hr hp hO hX h.O_new h.X_new x a b hc ∅ ∅ (fun i => by simp),
        Fin.succAbove_right_injective.ne_iff]
      have he := emptyAt_insertPoint (c := c) (j := j) (x := x) (a := a) (b := b)
      unfold EmptyAt at he
      rw [he]
      refine and_congr_right fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
      have h0 : colChain x a b c j = 0 := by
        have := congr_fun h.2.1 c
        rwa [Function.uncurry_apply_pair, hc] at this
      intro hin
      simp only [colChain, arcInd, if_pos hin.1, if_pos hin.2] at h0
      exact absurd h0 (by norm_num)
    by_cases hcd : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        G.ChainCond ∅ 0 (Function.uncurry (colChain x a b))
    · have hcd' := hcond.2 hcd
      rw [if_pos hcd, if_pos hcd', stabEmbed_single]
      have h0 : colChain x a b c j = 0 := by
        have := congr_fun hcd.2.2.1 c
        rwa [Function.uncurry_apply_pair, hc] at this
      rw [chainExponent_insertPoint hr hp hO h.O_new x a b h0, ← insertPoint_mul_swap,
        ← Fin.insertNth_add, add_zero, chainWeight_colChain_insertPoint x a b hf hcol hrow]
      exact Finsupp.filter_single_of_pos _ (insertPoint_apply_self _ _ _)
    · rw [if_neg hcd, if_neg (fun h => hcd (hcond.1 h)), map_zero, Finsupp.filter_zero]

/-- The anticommutator of the derivative by the variable of a column and a weighted count is the
weighted count of the rectangles through the `O` of that column, its variable not recorded. -/
theorem derivVar_markOp_single (G : Diagram n) (p : Fin n) (w : EmptyRectB n → ZMod 2)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    derivVar p (G.markOp ∅ w (fun _ => True) RectB.chain (Finsupp.single (x, m) 1)) +
        G.markOp ∅ w (fun _ => True) RectB.chain (derivVar p (Finsupp.single (x, m) 1)) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        if G.ThroughCond p 0 r.rect.chain then
          w r • Finsupp.single (r.tgt, m + G.reducedExponent p r.rect.chain) 1 else 0 := by
  rw [derivVar_single, single_eq_smul_single_one (x, m - _), map_smul, markOp_single,
    markOp_single, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [if_pos trivial, if_pos trivial, markTerm_eq_ite, markTerm_eq_ite, map_smul]
  by_cases hX : (fun i => r.rect.chain (i, G.X i)) = 0
  swap
  · rw [if_neg fun h => hX h.1, if_neg fun h => hX h.1, if_neg fun h => hX h.1]
    simp
  have hc : G.ChainCond ∅ 0 r.rect.chain := ⟨hX, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  rw [if_pos hc, if_pos hc, derivVar_single, smul_comm (m p : ZMod 2) (w r),
    Finsupp.smul_single (m p : ZMod 2), smul_eq_mul, mul_one]
  rcases r.rect.chain_eq_zero_or_eq_one (p, G.O p) with h0 | h1
  · have hnt : ¬ G.ThroughCond p 0 r.rect.chain := fun h => by simp [h.2] at h0
    have he : G.chainExponent r.rect.chain p = 0 := by
      simp [chainExponent, h0]
    rw [if_neg hnt, Pi.add_apply, he, add_zero, ← smul_add]
    rcases Nat.eq_zero_or_pos (m p) with hm | hm
    · simp [hm]
    · have hexp : m + G.chainExponent r.rect.chain - Pi.single p 1 =
          m - Pi.single p 1 + G.chainExponent r.rect.chain := funext fun i => by
        rcases eq_or_ne i p with rfl | hi
        · simp [he]
        · simp [hi]
      rw [hexp, single_add_self, smul_zero]
  · have ht : G.ThroughCond p 0 r.rect.chain := ⟨hX, h1⟩
    rw [if_pos ht, G.chainExponent_eq_reducedExponent_add ht, ← smul_add]
    congr 1
    have hexp : m + (G.reducedExponent p r.rect.chain + Pi.single p 1) - Pi.single p 1 =
        m + G.reducedExponent p r.rect.chain := funext fun i => by
      simp [← add_assoc]
    have h0 : G.reducedExponent p r.rect.chain p = 0 := Function.update_self ..
    rw [hexp, Pi.add_apply, Pi.add_apply, h0, Pi.single_eq_same, zero_add, Nat.cast_add,
      Nat.cast_one]
    rcases Nat.eq_zero_or_pos (m p) with hm | hm
    · simp [hm]
    · have hexp' : m - Pi.single p 1 + (G.reducedExponent p r.rect.chain + Pi.single p 1) =
          m + G.reducedExponent p r.rect.chain := funext fun i => by
        rcases eq_or_ne i p with rfl | hi
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [hi]
      rw [hexp', ← Finsupp.single_add, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

/-- The count through the `O` of a column, its variable not recorded, is the anticommutator of the
differential with the derivative by that variable. -/
theorem signedCountOpThrough_eq_derivVar (G : Diagram n) (S : EmptyRectB n → ℤˣ) (p : Fin n)
    (z : Gens n) :
    G.signedCountOpThrough (ZMod 2) S p 0 z =
      derivVar p (G.countOp (ZMod 2) ∅ 0 z) + G.countOp (ZMod 2) ∅ 0 (derivVar p z) := by
  suffices h : G.signedCountOpThrough (ZMod 2) S p 0 =
      derivVar p ∘ₗ G.countOp (ZMod 2) ∅ 0 + G.countOp (ZMod 2) ∅ 0 ∘ₗ derivVar p from
    LinearMap.congr_fun h z
  refine lhom_ext_single_one fun x m => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← blockedBoundary_one_eq_countOp, blockedBoundary_one_eq_markOp, derivVar_markOp_single,
    signedCountOpThrough_single]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rcases Int.units_eq_one_or (S r) with h | h <;> simp [h]
  · rfl

/-- The weighted count through the `O` of a column vanishes on the states at which no rectangle
without `X` through that `O` begins. -/
theorem derivVar_cellOp_eq_zero (G : Diagram n) (p : Fin n) (f : Fin n × Fin n → ZMod 2)
    {A : Set (Equiv.Perm (Fin n))}
    (h : ∀ r : EmptyRectB n, G.ThroughCond p 0 r.rect.chain → r.src ∉ A) {z : Gens n}
    (hz : z ∈ Finsupp.supported (ZMod 2) (ZMod 2) {g | g.1 ∈ A}) :
    derivVar p (G.cellOp ∅ f z) + G.cellOp ∅ f (derivVar p z) = 0 := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, map_sum, map_sum, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun g hg => ?_
  obtain ⟨x, m⟩ := g
  rw [single_eq_smul_single_one, map_smul, map_smul, map_smul, map_smul, ← smul_add, cellOp,
    derivVar_markOp_single]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r hr => if_neg fun ht => ?_)
  exact h r ht ((Finset.mem_filter.1 hr).2 ▸ hz hg)

variable {f : Fin n × Fin n → ZMod 2} {f' : Fin (n + 1) × Fin (n + 1) → ZMod 2}

/-- **Second pattern.**  The inclusion intertwines the weighted counts. -/
theorem StabX.cellOp_stabEmbed_of_blockTwo (h : G.StabX G' j p rO rX)
    (hB : G'.BlockTwo p (G.X.symm j) j)
    (hf : ∀ i r, f' ((G.X.symm j).succ.succAbove i, j.succ.succAbove r) = f (i, r))
    (hcol : ∀ r, f' ((G.X.symm j).succ, r) = 0) (hrow : ∀ i, f' (i, j.succ) = 0) (u : Gens n) :
    G'.cellOp ∅ f' (stabEmbed (ZMod 2) p (G.X.symm j) j u) =
      stabEmbed (ZMod 2) p (G.X.symm j) j (G.cellOp ∅ f u) := by
  rw [← h.filter_cellOp_stabEmbed hf hcol hrow u, eq_comm, Finsupp.filter_eq_self_iff]
  intro g hg
  by_contra hne
  have hu := stabEmbed_mem_pointSubmodule (k := ZMod 2) p (G.X.symm j) j u
  refine hg ?_
  rw [← Finsupp.sum_single (stabEmbed (ZMod 2) p (G.X.symm j) j u), Finsupp.sum, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun a ha => ?_
  obtain ⟨x, m⟩ := a
  rw [single_eq_smul_single_one, map_smul, cellOp, markOp_single, Finsupp.smul_apply,
    Finsupp.finsetSum_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r hr => ?_)
  rw [if_pos trivial, markTerm_eq_ite]
  split_ifs with hc
  · rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
    rintro rfl
    exact hne (tgt_apply_eq_of_chainCond_zero (by simp) (by simp) hB.1 hB.2.1 hc
      ((Finset.mem_filter.1 hr).2 ▸ hu ha))
  · rw [smul_zero, Finsupp.zero_apply]

/-- **First pattern.**  The inclusion followed by the count of the rectangles through the `O` of
the new column intertwines the weighted counts, up to the commutator of the differentials with
that count weighted. -/
theorem StabX.cellOp_stabEmbed_of_blockOne (h : G.StabX G' j p rO rX)
    (hB : G'.BlockOne p (G.X.symm j) j)
    (hf : ∀ i r, f' ((G.X.symm j).succ.succAbove i, j.succ.succAbove r) = f (i, r))
    (hcol : ∀ r, f' ((G.X.symm j).succ, r) = 0) (hrow : ∀ i, f' (i, j.succ) = 0)
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB (n + 1) → ℤˣ}
    (hSS' : IsSignRestriction (G.X.symm j).succ j.succ S S') (u : Gens n) :
    let e := stabEmbed (ZMod 2) p (G.X.symm j) j
    let H : Gens (n + 1) →ₗ[ZMod 2] Gens (n + 1) :=
      derivVar p ∘ₗ G'.cellOp ∅ f' + G'.cellOp ∅ f' ∘ₗ derivVar p
    G'.cellOp ∅ f' (G'.signedCountOpThrough (ZMod 2) S' p 0 (e u)) +
        G'.signedCountOpThrough (ZMod 2) S' p 0 (e (G.cellOp ∅ f u)) +
      (G'.countOp (ZMod 2) ∅ 0 (H (e u)) + H (e (G.countOp (ZMod 2) ∅ 0 u))) = 0 := by
  intro e H
  set c := G.X.symm j
  have hS' : IsSignFunction (ZMod 2) S' := Or.inl (by decide)
  have hO : (p = c.succ ∧ G'.O c.succ = j.succ) ∨
      (p = c.castSucc ∧ G'.O c.castSucc = j.castSucc) := by
    obtain ⟨-, -, ⟨h1, h3⟩ | ⟨h1, h3⟩⟩ := hB
    · exact Or.inl ⟨h1, h1 ▸ h3⟩
    · exact Or.inr ⟨h1, h1 ▸ h3⟩
  have hkill : ∀ w : Gens (n + 1), w ∈ pointComplement (ZMod 2) c.succ j.succ →
      G'.signedCountOpThrough (ZMod 2) S' p 0 w = 0 ∧ H w = 0 := fun w hw => by
    refine ⟨signedCountOpThrough_zero_eq_zero_of_supported_ne S' (by simp) (by simp) hB.1 hB.2.1
      hO hw, ?_⟩
    simp only [H, LinearMap.add_apply, LinearMap.comp_apply]
    exact G'.derivVar_cellOp_eq_zero p f' (A := {x | x c.succ ≠ j.succ}) (fun r ht hne =>
      hne (src_apply_eq_and_tgt_apply_ne_of_throughCond_zero (by simp) (by simp) hB.1 hB.2.1
        hO ht).1) hw
  -- what leaves the states through the centre is killed
  have hN : G'.cellOp ∅ f' (e u) - e (G.cellOp ∅ f u) ∈
      pointComplement (ZMod 2) c.succ j.succ := by
    rw [← h.filter_cellOp_stabEmbed hf hcol hrow u, pointComplement, Finsupp.mem_supported']
    intro g hg
    rw [Finsupp.sub_apply, Finsupp.filter_apply, if_pos (not_not.1 hg), sub_self]
  have hA := h.signedStabAlgebra (k := ZMod 2) hS' hSS'
  have hd : G'.countOp (ZMod 2) ∅ 0 (e u) - e (G.countOp (ZMod 2) ∅ 0 u) -
      mulVar (ZMod 2) _ p (G'.signedCountOpThrough (ZMod 2) S' p 0 (e u)) ∈
      pointComplement (ZMod 2) c.succ j.succ := by
    have h1 : ∀ (N : ℕ) (K : Diagram N) (T : EmptyRectB N → ℤˣ),
        K.signedCountOp (ZMod 2) T ∅ 0 = K.countOp (ZMod 2) ∅ 0 := fun N K T => by
      rw [← blockedBoundary_eq_signedCountOp, ← K.blockedBoundary_one_eq_countOp]
      unfold blockedBoundary
      simp only [intCast_units_eq_one_of_two_eq_zero (rfl : (2 : ZMod 2) = 0)]
    have h2 := hA.D0_s u
    have h3 := hA.d'_eq (e u)
    rw [h1] at h2 h3
    rwa [h3, sub_right_comm, add_sub_assoc, sub_self, add_zero]
  have hQN : G'.signedCountOpThrough (ZMod 2) S' p 0 (e u) ∈
      pointComplement (ZMod 2) c.succ j.succ :=
    signedCountOpThrough_zero_mem_supported_ne S' (by simp) (by simp) hB.1 hB.2.1 hO _
  have hdN : G'.countOp (ZMod 2) ∅ 0 (e u) - e (G.countOp (ZMod 2) ∅ 0 u) ∈
      pointComplement (ZMod 2) c.succ j.succ := by
    have := add_mem hd (mulVar_mem_pointComplement c.succ j.succ p _ hQN)
    rwa [sub_add_cancel] at this
  have e1 := (hkill _ hN).1
  have e2 := (hkill _ hdN).2
  rw [map_sub, sub_eq_zero] at e1 e2
  rw [← e1, ← e2]
  simp only [H, LinearMap.add_apply, LinearMap.comp_apply, G'.signedCountOpThrough_eq_derivVar,
    map_add]
  have hcomm : ∀ w, G'.countOp (ZMod 2) ∅ 0 (G'.cellOp ∅ f' w) =
      G'.cellOp ∅ f' (G'.countOp (ZMod 2) ∅ 0 w) := fun w => by
    have h := LinearMap.congr_fun (G'.blockedBoundary_comp_cellOp ∅ f') w
    rw [blockedBoundary_one_eq_countOp, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.zero_apply, ← ZModModule.sub_eq_add, sub_eq_zero] at h
    exact h
  simp only [hcomm]
  generalize G'.cellOp ∅ f' (derivVar p (G'.countOp (ZMod 2) ∅ 0 (e u))) = q₁,
    G'.cellOp ∅ f' (G'.countOp (ZMod 2) ∅ 0 (derivVar p (e u))) = q₂,
    derivVar p (G'.cellOp ∅ f' (G'.countOp (ZMod 2) ∅ 0 (e u))) = q₃,
    G'.countOp (ZMod 2) ∅ 0 (derivVar p (G'.cellOp ∅ f' (e u))) = q₄
  abel_nf
  simp [two_zsmul, ZModModule.add_self]

end Diagram

end Grid
