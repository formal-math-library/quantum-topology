import Canon.Grid.Homology
import Canon.Grid.SignAssignment
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Homology.MonomialGenerators

/-!
# Operators counting empty rectangles

On the free module on the generators `U^m x` of a grid diagram `G`, this file studies the
operators `Grid.Diagram.countOp`: the generator `U^m x` is sent to the sum of the generators
`U^(m + O(r)) y` over the empty rectangles `r` from `x` to `y` whose multiplicities at the `X`s
form a prescribed vector `v` and that contain no `O` of a given set `Z` of columns.

* For `v = 0` this is the differential `Grid.Diagram.blockedBoundary` of the associated graded
  complex with the variables of `Z` set to zero (all signs equal to `1`).
* For `v` the basis vector of a column it is the homotopy of Lemma 2.11 of Manolescu, Ozsváth,
  Szabó and Thurston, in its associated graded form.

The operators commute with multiplication by the variables, are compatible with setting one more
variable to zero, and are homogeneous for the bidegree of the generators.
-/

namespace Grid

variable {n : ℕ}

/-- The multiplicity of a rectangle at a cell is `0` or `1`. -/
theorem RectB.chain_eq_zero_or_eq_one (r : RectB n) (p : Fin n × Fin n) :
    r.chain p = 0 ∨ r.chain p = 1 := by
  unfold RectB.chain
  split_ifs <;> simp

namespace Diagram

variable (G : Diagram n)

/-- A 2-chain on the grid has multiplicities `v` at the `X`s and multiplicity `0` at the `O`s of
the columns in `Z`. -/
def ChainCond (Z : Finset (Fin n)) (v : Fin n → ℤ) (ch : Fin n × Fin n → ℤ) : Prop :=
  (fun i => ch (i, G.X i)) = v ∧ ∀ i ∈ Z, ch (i, G.O i) = 0

instance (Z : Finset (Fin n)) (v : Fin n → ℤ) : DecidablePred (G.ChainCond Z v) := fun ch => by
  unfold ChainCond
  infer_instance

/-- The exponent vector of a 2-chain: its multiplicities at the `O`s. -/
def chainExponent (ch : Fin n × Fin n → ℤ) : Fin n → ℕ := fun i => (ch (i, G.O i)).toNat

theorem rectExponent_eq_chainExponent (r : RectB n) :
    G.rectExponent r = G.chainExponent r.chain := rfl

/-- Multiplying a generator by the variable `U_j` lowers its Maslov grading by two and the
Alexander grading of the component of the column `j` by one. -/
theorem generatorDegree_add_single (j : Fin n)
    (p : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.generatorDegree (p.1, p.2 + Pi.single j 1) =
      G.generatorDegree p + (-2, -Pi.single (G.comp j) 1) := by
  unfold generatorDegree
  refine Prod.ext ?_ (funext fun comp => ?_)
  · simp only [Prod.fst_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    have h : ∑ i : Fin n, (((Pi.single j 1 : Fin n → ℕ) i : ℕ) : ℤ) = 1 := by
      rw [Finset.sum_eq_single j]
      · rw [Pi.single_eq_same, Nat.cast_one]
      · intro i _ hi
        rw [Pi.single_eq_of_ne hi, Nat.cast_zero]
      · intro h
        exact absurd (Finset.mem_univ j) h
    rw [h]
    ring
  · simp only [Prod.snd_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, Pi.neg_apply]
    have h : ∑ i ∈ G.columns comp, (((Pi.single j 1 : Fin n → ℕ) i : ℕ) : ℚ) =
        (Pi.single (G.comp j) 1 : G.Component → ℚ) comp := by
      rw [Pi.single_apply]
      by_cases hc : comp = G.comp j
      · rw [if_pos hc, Finset.sum_eq_single j]
        · rw [Pi.single_eq_same, Nat.cast_one]
        · intro i _ hi
          rw [Pi.single_eq_of_ne hi, Nat.cast_zero]
        · intro h
          exact absurd (G.mem_columns.2 hc.symm) h
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i ≠ j := by
          rintro rfl
          exact hc (G.mem_columns.1 hi).symm
        rw [Pi.single_eq_of_ne hi', Nat.cast_zero]
    rw [h]
    ring

variable (k : Type*) [CommRing k]

/-- The operator sending the generator `U^m x` to the sum of `U^(m + O(r)) y` over the empty
rectangles `r` from `x` to `y` with multiplicities `v` at the `X`s and containing no `O` of a
column in `Z`. -/
noncomputable def countOp (Z : Finset (Fin n)) (v : Fin n → ℤ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.linearCombination k fun g =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1),
      if G.ChainCond Z v r.rect.chain then
        Finsupp.single (r.tgt, g.2 + G.chainExponent r.rect.chain) (1 : k)
      else 0

variable {k}

/-- The value of `countOp` on a generator. -/
theorem countOp_single (Z : Finset (Fin n)) (v : Fin n → ℤ)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (c : k) :
    G.countOp k Z v (Finsupp.single g c) =
      c • ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1),
        if G.ChainCond Z v r.rect.chain then
          Finsupp.single (r.tgt, g.2 + G.chainExponent r.rect.chain) (1 : k)
        else 0 := by
  rw [countOp, Finsupp.linearCombination_single]

/-- The differential of the associated graded complex with the variables of `Z` set to zero and
all signs equal to `1` counts the rectangles without `X` and without `O` of `Z`. -/
theorem blockedBoundary_one_eq_countOp (Z : Finset (Fin n)) :
    G.blockedBoundary k (fun _ => 1) Z = G.countOp k Z 0 := by
  unfold blockedBoundary countOp
  congr 1
  funext g
  rw [← Finset.sum_filter, Finset.filter_filter]
  refine Finset.sum_congr ?_ fun r _ => ?_
  · ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ChainCond, funext_iff,
      Pi.zero_apply]
  · simp [rectExponent_eq_chainExponent]

open MonomialGenerators in
/-- The counting operators commute with multiplication by the variables. -/
theorem mulVar_comp_countOp (Z : Finset (Fin n)) (v : Fin n → ℤ) (j : Fin n) :
    mulVar k (Equiv.Perm (Fin n)) j ∘ₗ G.countOp k Z v =
      G.countOp k Z v ∘ₗ mulVar k (Equiv.Perm (Fin n)) j := by
  apply Finsupp.lhom_ext
  intro g c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single, countOp_single, countOp_single,
    map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [mulVar_single, add_right_comm]
  · rw [map_zero]

omit [CommRing k] in
/-- The exponent of a rectangle at a column, as an integer, is its multiplicity at the `O` of
that column. -/
theorem coe_chainExponent_chain (r : RectB n) (i : Fin n) :
    ((G.chainExponent r.chain i : ℕ) : ℤ) = r.chain (i, G.O i) := by
  unfold chainExponent
  rcases r.chain_eq_zero_or_eq_one (i, G.O i) with h | h <;> rw [h] <;> rfl

open MonomialGenerators in
/-- Setting the variable `U_j` to zero after a counting operator is the counting operator that
also avoids the `O` of column `j`, after setting `U_j` to zero. -/
theorem killVar_comp_countOp (Z : Finset (Fin n)) (v : Fin n → ℤ) (j : Fin n) :
    killVar k (Equiv.Perm (Fin n)) j ∘ₗ G.countOp k Z v =
      G.countOp k (insert j Z) v ∘ₗ killVar k (Equiv.Perm (Fin n)) j := by
  apply Finsupp.lhom_ext
  intro g c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, killVar_single, countOp_single, map_smul,
    map_sum]
  by_cases hg : g.2 j = 0
  · rw [if_pos hg, countOp_single]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have he := G.coe_chainExponent_chain r.rect j
    by_cases hZ : G.ChainCond Z v r.rect.chain
    · rw [if_pos hZ, killVar_single]
      by_cases hj : r.rect.chain (j, G.O j) = 0
      · have hZ' : G.ChainCond (insert j Z) v r.rect.chain :=
          ⟨hZ.1, fun i hi => by
            rcases Finset.mem_insert.1 hi with rfl | hi
            · exact hj
            · exact hZ.2 i hi⟩
        rw [if_pos hZ', if_pos]
        rw [hj] at he
        simp only [Pi.add_apply]
        omega
      · have hZ' : ¬ G.ChainCond (insert j Z) v r.rect.chain :=
          fun h => hj (h.2 j (Finset.mem_insert_self j Z))
        rw [if_neg hZ', if_neg]
        simp only [Pi.add_apply]
        omega
    · have hZ' : ¬ G.ChainCond (insert j Z) v r.rect.chain :=
        fun h => hZ ⟨h.1, fun i hi => h.2 i (Finset.mem_insert_of_mem hi)⟩
      rw [if_neg hZ, if_neg hZ', map_zero]
  · rw [if_neg hg, map_zero, Finset.sum_eq_zero, smul_zero]
    intro r _
    split_ifs
    · rw [killVar_single, if_neg]
      simp only [Pi.add_apply]
      omega
    · rw [map_zero]

/-- The counting operators are homogeneous: the rectangles with multiplicities `v` at the `X`s
lower the Maslov grading by one and the Alexander grading of a component by the sum of `v` over
the columns of that component. -/
theorem countOp_mem_piece (Z : Finset (Fin n)) (v : Fin n → ℤ) (g : ℤ × (G.Component → ℚ))
    (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (hc : c ∈ MonomialGenerators.piece k G.generatorDegree Z g) :
    G.countOp k Z v c ∈ MonomialGenerators.piece k G.generatorDegree Z
      (g + (-1, fun comp => -∑ i ∈ G.columns comp, (v i : ℚ))) := by
  unfold countOp
  rw [Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r hr => ?_)
  split_ifs with hcond
  · obtain ⟨hpZ, hpdeg⟩ := hc hp
    have hsrc : r.src = p.1 := (Finset.mem_filter.1 hr).2
    have he := G.coe_chainExponent_chain r.rect
    refine Finsupp.single_mem_supported k _ ⟨fun i hi => ?_, ?_⟩
    · have h1 := he i
      rw [hcond.2 i hi] at h1
      have h2 := hpZ i hi
      simp only [Pi.add_apply]
      omega
    · rw [← hpdeg]
      unfold generatorDegree
      refine Prod.ext ?_ (funext fun comp => ?_)
      · have hM := G.maslov_src r
        rw [hsrc] at hM
        simp only [Prod.fst_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, he]
        linarith
      · have hA := G.alexander_src_sub_tgt r comp
        rw [hsrc] at hA
        have hX : ∀ i, r.rect.chain (i, G.X i) = v i := fun i => congrFun hcond.1 i
        have he' : ∀ i, ((G.chainExponent r.rect.chain i : ℕ) : ℚ) =
            ((r.rect.chain (i, G.O i) : ℤ) : ℚ) := fun i => by rw [← he i]; rfl
        simp only [Prod.snd_add, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, he']
        simp only [hX, Int.cast_sum, Int.cast_sub, Finset.sum_sub_distrib] at hA
        linarith
  · exact zero_mem _

/-- The composite of two counting operators on a generator, as a sum over the pairs of empty
rectangles that can be juxtaposed. -/
theorem countOp_countOp_single (Z : Finset (Fin n)) (v₁ v₂ : Fin n → ℤ)
    (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.countOp k Z v₂ (G.countOp k Z v₁ (Finsupp.single (x, m) 1)) =
      ∑ r₁ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          if G.ChainCond Z v₁ r₁.rect.chain ∧ G.ChainCond Z v₂ r₂.rect.chain then
            Finsupp.single (r₂.tgt,
              m + G.chainExponent r₁.rect.chain + G.chainExponent r₂.rect.chain) (1 : k)
          else 0 := by
  rw [countOp_single, one_smul, map_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  by_cases h1 : G.ChainCond Z v₁ r₁.rect.chain
  · rw [if_pos h1, countOp_single, one_smul]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    simp only [h1, true_and]
  · rw [if_neg h1, map_zero]
    symm
    refine Finset.sum_eq_zero fun r₂ _ => ?_
    rw [if_neg]
    exact fun h => h1 h.1

end Diagram

end Grid
