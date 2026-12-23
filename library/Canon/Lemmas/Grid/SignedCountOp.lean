/-
Signed operators counting empty rectangles on the associated graded grid complex.
-/
import Canon.Lemmas.Grid.BlockedSq

/-!
# Signed operators counting empty rectangles

On the free module on the generators `U^m x` of a grid diagram `G`, the operator
`Grid.Diagram.signedCountOp` sends `U^m x` to the sum of `S r · U^(m + O(r)) y` over the empty
rectangles `r` from `x` to `y` whose multiplicities at the `X`s form a prescribed vector and
that contain no `O` of a set `Z` of columns; `S` gives a sign to every empty rectangle.

* For the vector `0` it is the differential `Grid.Diagram.blockedBoundary` of the associated
  graded complex with the variables of `Z` set to zero.
* For the basis vector of a column it is the homotopy of Lemma 2.11 of Manolescu, Ozsváth, Szabó
  and Thurston, in its associated graded form, with the signs of their Section 4.

The signs can be those of a sign assignment over any ring of coefficients, or arbitrary when
`2 = 0` in the ring (`Grid.IsSignFunction`).

## Main results

* `Grid.sum_juxt_of_add_self_or_signAssignment`: the count of juxtapositions, in both cases.
* `Grid.Diagram.signedCountOp_homotopy`: the operator counting the rectangles through one `X` is
  a homotopy between the variable of the `O` in the row of that `X` and the variable of the `O`
  in its column.
* `Grid.Diagram.exists_nullHomotopy_blockedBoundary`: if `Z` contains a column of the component
  of the column `j`, multiplication by `U_j` is null-homotopic.
* `Grid.Diagram.nonempty_blockedHomology_prod_equiv_insert_of_isSignFunction`: then setting the
  variable of `j` to zero as well replaces the homology by two copies of it, one of them shifted.
* `Grid.Diagram.finite_setOf_nontrivial_blockedHomology_of_isSignFunction`: if `Z` contains a
  column of every component, the homology is not zero in finitely many bidegrees only
  (Lemma 2.13 of the paper).
-/

open Finset

namespace Grid

variable {n : ℕ}

section Sum

variable {M : Type*} [AddCommGroup M]

/-- In a group where `m + m = 0` for all `m`, multiplication by a sign changes nothing. -/
theorem units_zsmul_of_add_self (h2 : ∀ m : M, m + m = 0) (u : ℤˣ) (m : M) :
    ((u : ℤˣ) : ℤ) • m = m := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simpa using neg_eq_of_add_eq_zero_left (h2 m)

/-- **Counting juxtapositions with signs that can serve.** Let `S` give a sign to every empty
rectangle, and suppose that `S` is the sign function of a sign assignment or that `m + m = 0`
for all `m` in the group of values.  The sum, over all pairs `r₁`, `r₂` of empty rectangles with
`r₁` starting at `x` and `r₂` starting where `r₁` ends, of the product of their signs times
`F (r₁ ∗ r₂) r₂.tgt`, equals the sum over `i` of `F` at the row above the horizontal circle `i`
minus `F` at the column to the right of the vertical circle `i`, both at the state `x`. -/
theorem sum_juxt_of_add_self_or_signAssignment (S : EmptyRectB n → ℤˣ)
    (hS : (∀ m : M, m + m = 0) ∨ ∃ T : SignAssignment n, T.sign = S)
    (F : (Fin n × Fin n → ℤ) → Equiv.Perm (Fin n) → M) (x : Equiv.Perm (Fin n)) :
    ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
        ((S r₁ * S r₂ : ℤˣ) : ℤ) • F (juxt r₁ r₂) r₂.tgt =
    ∑ i : Fin n, (F (hAnnulus i (finRotate n i)) x - F (vAnnulus i (finRotate n i)) x) := by
  rcases hS with h2 | ⟨T, rfl⟩
  · simp only [units_zsmul_of_add_self h2]
    rw [sum_juxt_of_add_self h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_left (h2 _)]
  · exact T.sum_juxt F x

end Sum

namespace Diagram

variable (G : Diagram n) (k : Type*) [CommRing k]

/-- The operator sending the generator `U^m x` to the sum of `S r · U^(m + O(r)) y` over the
empty rectangles `r` from `x` to `y` with multiplicities `v` at the `X`s and containing no `O`
of a column in `Z`; the sign `S r` is read in `k`. -/
noncomputable def signedCountOp (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (v : Fin n → ℤ) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  Finsupp.linearCombination k fun g =>
    ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = g.1),
      if G.ChainCond Z v r.rect.chain then
        Finsupp.single (r.tgt, g.2 + G.chainExponent r.rect.chain) (((S r : ℤˣ) : ℤ) : k)
      else 0

variable {k}

/-- The value of `signedCountOp` on a generator. -/
theorem signedCountOp_single (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (v : Fin n → ℤ)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (a : k) :
    G.signedCountOp k S Z v (Finsupp.single g a) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = g.1),
        if G.ChainCond Z v r.rect.chain then
          Finsupp.single (r.tgt, g.2 + G.chainExponent r.rect.chain)
            (a * (((S r : ℤˣ) : ℤ) : k))
        else 0 := by
  rw [signedCountOp, Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [Finsupp.smul_single, smul_eq_mul]
  · rw [smul_zero]

/-- The differential of the associated graded complex with the variables of `Z` set to zero is
the signed count of the rectangles without `X` and without `O` of `Z`. -/
theorem blockedBoundary_eq_signedCountOp (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) :
    G.blockedBoundary k S Z = G.signedCountOp k S Z 0 := by
  apply Finsupp.lhom_ext
  intro g a
  rw [blockedBoundary_single_eq_sum_ite, signedCountOp_single]

open MonomialGenerators in
/-- The signed counting operators commute with multiplication by the variables. -/
theorem mulVar_comp_signedCountOp (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (v : Fin n → ℤ)
    (j : Fin n) :
    mulVar k (Equiv.Perm (Fin n)) j ∘ₗ G.signedCountOp k S Z v =
      G.signedCountOp k S Z v ∘ₗ mulVar k (Equiv.Perm (Fin n)) j := by
  apply Finsupp.lhom_ext
  intro g c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, mulVar_single, signedCountOp_single,
    signedCountOp_single, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rw [mulVar_single, add_right_comm]
  · rw [map_zero]

open MonomialGenerators in
/-- Setting the variable `U_j` to zero after a signed counting operator is the signed counting
operator that also avoids the `O` of column `j`, after setting `U_j` to zero. -/
theorem killVar_comp_signedCountOp (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (v : Fin n → ℤ)
    (j : Fin n) :
    killVar k (Equiv.Perm (Fin n)) j ∘ₗ G.signedCountOp k S Z v =
      G.signedCountOp k S (insert j Z) v ∘ₗ killVar k (Equiv.Perm (Fin n)) j := by
  apply Finsupp.lhom_ext
  intro g c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, killVar_single, signedCountOp_single, map_sum]
  by_cases hg : g.2 j = 0
  · rw [if_pos hg, signedCountOp_single]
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
  · rw [if_neg hg, map_zero, Finset.sum_eq_zero]
    intro r _
    split_ifs
    · rw [killVar_single, if_neg]
      simp only [Pi.add_apply]
      omega
    · rw [map_zero]

/-- The signed counting operators are homogeneous: the rectangles with multiplicities `v` at the
`X`s lower the Maslov grading by one and the Alexander grading of a component by the sum of `v`
over the columns of that component. -/
theorem signedCountOp_mem_piece (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (v : Fin n → ℤ)
    (g : ℤ × (G.Component → ℚ)) (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (hc : c ∈ MonomialGenerators.piece k G.generatorDegree Z g) :
    G.signedCountOp k S Z v c ∈ MonomialGenerators.piece k G.generatorDegree Z
      (g + (-1, fun comp => -∑ i ∈ G.columns comp, (v i : ℚ))) := by
  unfold signedCountOp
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

/-- The composite of two signed counting operators on a generator, as a sum over the pairs of
empty rectangles that can be juxtaposed. -/
theorem signedCountOp_signedCountOp_single (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (v₁ v₂ : Fin n → ℤ) (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    G.signedCountOp k S Z v₂ (G.signedCountOp k S Z v₁ (Finsupp.single (x, m) 1)) =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          ((S r₁ * S r₂ : ℤˣ) : ℤ) •
            (if G.ChainCond Z v₁ r₁.rect.chain ∧ G.ChainCond Z v₂ r₂.rect.chain then
              (Finsupp.single (r₂.tgt, m + G.chainExponent (juxt r₁ r₂)) (1 : k) :
                (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
            else 0) := by
  rw [signedCountOp_single, map_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  by_cases h1 : G.ChainCond Z v₁ r₁.rect.chain
  · rw [if_pos h1, signedCountOp_single]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    by_cases h2 : G.ChainCond Z v₂ r₂.rect.chain
    · rw [if_pos h2, if_pos ⟨h1, h2⟩, Finsupp.smul_single, zsmul_eq_mul]
      unfold juxt
      rw [chainExponent_add (RectB.chain_eq_zero_or_eq_one _) (RectB.chain_eq_zero_or_eq_one _),
        add_assoc]
      push_cast
      ring_nf
    · rw [if_neg h2, if_neg fun h => h2 h.2, smul_zero]
  · rw [if_neg h1, map_zero]
    symm
    refine Finset.sum_eq_zero fun r₂ _ => ?_
    rw [if_neg fun h => h1 h.1, smul_zero]

/-- **The homotopy of Lemma 2.11 with signs, on the associated graded complex.** For signs that
can serve over `k`, the signed count of the empty rectangles that contain the `X` of column `c`
and no other `X` is a homotopy between multiplication by the variable of the `O` in the row of
that `X` and multiplication by the variable of the `O` in its column, with the variables of `Z`
set to zero. -/
theorem signedCountOp_homotopy {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) (c : Fin n) :
    G.signedCountOp k S Z 0 ∘ₗ G.signedCountOp k S Z (Pi.single c 1)
        + G.signedCountOp k S Z (Pi.single c 1) ∘ₗ G.signedCountOp k S Z 0 =
      blockedMulVar k Z (G.O.symm (G.X c)) - blockedMulVar k Z c := by
  have hS' : (∀ m : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k, m + m = 0) ∨
      ∃ T : SignAssignment n, T.sign = S := by
    rcases hS with h2 | hT
    · exact Or.inl fun m => by rw [← two_smul k m, h2, zero_smul]
    · exact Or.inr hT
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ a
  rw [single_eq_smul_single_one, map_smul, map_smul]
  congr 1
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    signedCountOp_signedCountOp_single, signedCountOp_signedCountOp_single,
    ← Finset.sum_add_distrib, LinearMap.sub_apply, blockedMulVar_single, blockedMulVar_single]
  have key := sum_juxt_of_add_self_or_signAssignment S hS'
    (fun ch z => if G.ChainCond Z (Pi.single c 1) ch then
      Finsupp.single (z, m + G.chainExponent ch) (1 : k) else 0) x
  refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => ?_) (key.trans ?_)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    rw [← smul_add]
    congr 1
    change _ = if G.ChainCond Z (Pi.single c 1) (r₁.rect.chain + r₂.rect.chain) then _ else _
    rw [if_congr (chainCond_add_single (RectB.chain_eq_zero_or_eq_one _)
        (RectB.chain_eq_zero_or_eq_one _) c) rfl rfl]
    have hex : ¬ (G.ChainCond Z (Pi.single c 1) r₁.rect.chain ∧ G.ChainCond Z 0 r₁.rect.chain) := by
      rintro ⟨h1, h2⟩
      have h3 := congrFun (h1.1.symm.trans h2.1) c
      rw [Pi.single_eq_same] at h3
      exact one_ne_zero h3
    by_cases hA : G.ChainCond Z (Pi.single c 1) r₁.rect.chain ∧ G.ChainCond Z 0 r₂.rect.chain
    · have hB : ¬ (G.ChainCond Z 0 r₁.rect.chain ∧ G.ChainCond Z (Pi.single c 1) r₂.rect.chain) :=
        fun hB => hex ⟨hA.1, hB.1⟩
      rw [if_pos hA, if_neg hB, add_zero, if_pos (Or.inl hA)]
    · by_cases hB : G.ChainCond Z 0 r₁.rect.chain ∧ G.ChainCond Z (Pi.single c 1) r₂.rect.chain
      · rw [if_neg hA, if_pos hB, zero_add, if_pos (Or.inr hB)]
      · rw [if_neg hA, if_neg hB, add_zero, if_neg (not_or.2 ⟨hA, hB⟩)]
  · rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Fintype.sum_eq_single (G.X c)]
      · have hn := G.two_le_of_column c
        rw [chainExponent_hAnnulus G hn]
        refine if_congr ?_ rfl rfl
        rw [chainCond_hAnnulus G hn, Equiv.symm_apply_apply]
        exact and_iff_right rfl
      · intro i hi
        have hn := G.two_le_of_column c
        rw [if_neg]
        rw [chainCond_hAnnulus G hn, single_one_eq_single_one_iff]
        rintro ⟨h1, -⟩
        rw [h1, Equiv.apply_symm_apply] at hi
        exact hi rfl
    · rw [Fintype.sum_eq_single c]
      · have hn := G.two_le_of_column c
        rw [chainExponent_vAnnulus G hn]
        refine if_congr ?_ rfl rfl
        rw [chainCond_vAnnulus G hn]
        exact and_iff_right rfl
      · intro i hi
        have hn := G.two_le_of_column c
        rw [if_neg]
        rw [chainCond_vAnnulus G hn, single_one_eq_single_one_iff]
        rintro ⟨h1, -⟩
        exact hi h1.symm

/-- The signed homotopies along a stretch of a component add up: the variable of the last column
is homotopic to the variable of the first one. -/
theorem signedCountOp_homotopy_sum {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) (j : Fin n) (t : ℕ) :
    G.signedCountOp k S Z 0 ∘ₗ
          (∑ s ∈ Finset.range t, G.signedCountOp k S Z (Pi.single ((G.next ^ (s + 1)) j) 1))
        + (∑ s ∈ Finset.range t, G.signedCountOp k S Z (Pi.single ((G.next ^ (s + 1)) j) 1)) ∘ₗ
          G.signedCountOp k S Z 0 =
      blockedMulVar k Z j - blockedMulVar k Z ((G.next ^ t) j) := by
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, LinearMap.comp_zero, LinearMap.zero_comp, add_zero,
      pow_zero, Equiv.Perm.one_apply]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.zero_apply, LinearMap.sub_apply, sub_self]
  | succ t ih =>
    have hnext : G.O.symm (G.X ((G.next ^ (t + 1)) j)) = (G.next ^ t) j := by
      rw [pow_succ', Equiv.Perm.mul_apply, G.next_apply, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]
    rw [Finset.sum_range_succ, LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, ih,
      signedCountOp_homotopy G hS, hnext]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      sub_add_sub_cancel]

/-- **Multiplication by a variable is null-homotopic, with signs.** For signs that can serve
over `k`: if the set `Z` of variables set to zero contains a column `z` of the component of the
column `j ∉ Z`, then multiplication by `U_j` is null-homotopic on the associated graded complex,
by a homotopy that lowers the Maslov grading by one and the Alexander grading of that component
by one. -/
theorem exists_nullHomotopy_blockedBoundary {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) (j z : Fin n) (hj : j ∉ Z) (hz : z ∈ Z) (hcomp : G.comp z = G.comp j) :
    ∃ H : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
        ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      G.blockedBoundary k S Z ∘ₗ H + H ∘ₗ G.blockedBoundary k S Z =
          MonomialGenerators.mulVar k (Equiv.Perm (Fin n)) j ∧
        ∀ g, ∀ c ∈ MonomialGenerators.piece k G.generatorDegree Z g,
          H c ∈ MonomialGenerators.piece k G.generatorDegree Z
            (g + (-1, -Pi.single (G.comp j) 1)) := by
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 hcomp.symm).exists_nat_pow_eq
  refine ⟨∑ s ∈ Finset.range t, G.signedCountOp k S Z (Pi.single ((G.next ^ (s + 1)) j) 1),
    ?_, ?_⟩
  · rw [blockedBoundary_eq_signedCountOp, signedCountOp_homotopy_sum G hS, ht]
    unfold blockedMulVar
    rw [if_neg hj, if_pos hz]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sub_apply, LinearMap.zero_apply, sub_zero]
  · intro g c hc
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    have h1 := G.signedCountOp_mem_piece S Z (Pi.single ((G.next ^ (s + 1)) j) 1) g c hc
    rwa [sum_columns_single, comp_pow_next] at h1

section Marking

open MonomialGenerators SubquotientHomology

variable (k) {S : EmptyRectB n → ℤˣ}

/-- For signs that can serve over `k`, the differential of the associated graded complex with
the variables of `Z` set to zero squares to zero. -/
theorem blockedBoundary_comp_blockedBoundary_of_isSignFunction (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) : G.blockedBoundary k S Z ∘ₗ G.blockedBoundary k S Z = 0 := by
  rcases hS with h2 | ⟨T, rfl⟩
  · exact G.blockedBoundary_comp_blockedBoundary_of_two_eq_zero k h2 S Z
  · exact G.blockedBoundary_comp_blockedBoundary k T Z

/-- The differential of the associated graded complex lowers the Maslov grading by one and keeps
the Alexander gradings. -/
theorem blockedBoundary_mem_piece (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (g : ℤ × (G.Component → ℚ)) (c : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (hc : c ∈ piece k G.generatorDegree Z g) :
    G.blockedBoundary k S Z c ∈ piece k G.generatorDegree Z (g + (-1, 0)) := by
  have h1 := G.signedCountOp_mem_piece S Z 0 g c hc
  have h2 : (fun comp : G.Component =>
      -∑ i ∈ G.columns comp, (((0 : Fin n → ℤ) i : ℤ) : ℚ)) = 0 := by
    funext comp
    simp
  rwa [h2, ← blockedBoundary_eq_signedCountOp] at h1

/-- **Setting one more variable to zero**, for signs that can serve over `k`.  If the set `Z` of
variables set to zero contains a column `z` of the component of the column `j ∉ Z`, then the
homology with the variable of `j` set to zero as well is, in every bidegree `(d, s)`, the direct
sum of the homology for `Z` in bidegree `(d, s)` and in bidegree `(d + 1, s + e)`, where `e` is
the basis vector of that component. -/
theorem nonempty_blockedHomology_prod_equiv_insert_of_isSignFunction (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) (j z : Fin n) (hj : j ∉ Z) (hz : z ∈ Z) (hcomp : G.comp z = G.comp j)
    (d : ℤ) (s : G.Component → ℚ) :
    Nonempty ((G.blockedHomology k S Z d s ×
        G.blockedHomology k S Z (d + 1) (s + Pi.single (G.comp j) 1)) ≃ₗ[k]
      G.blockedHomology k S (insert j Z) d s) := by
  obtain ⟨H, hH, hHdeg⟩ := G.exists_nullHomotopy_blockedBoundary (k := k) hS Z j z hj hz hcomp
  have hHdeg' : ∀ g, ∀ c ∈ piece k G.generatorDegree Z g,
      H c ∈ piece k G.generatorDegree Z
        (g + (((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0))) := by
    intro g c hc
    have h1 := hHdeg g c hc
    have h2 : ((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0) =
        (-1, -Pi.single (G.comp j) 1) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp
    rwa [h2]
  have hU : mulVar k (Equiv.Perm (Fin n)) j ∘ₗ G.blockedBoundary k S Z =
      G.blockedBoundary k S Z ∘ₗ mulVar k (Equiv.Perm (Fin n)) j := by
    rw [blockedBoundary_eq_signedCountOp]
    exact G.mulVar_comp_signedCountOp S Z 0 j
  have hπ : killVar k (Equiv.Perm (Fin n)) j ∘ₗ G.blockedBoundary k S Z =
      G.blockedBoundary k S (insert j Z) ∘ₗ killVar k (Equiv.Perm (Fin n)) j := by
    rw [blockedBoundary_eq_signedCountOp, blockedBoundary_eq_signedCountOp]
    exact G.killVar_comp_signedCountOp S Z 0 j
  have hsplit := splitData_mulVar_killVar (k := k) (deg := G.generatorDegree)
    (fun p => G.generatorDegree_add_single j p)
    (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction k hS Z) hU hH hπ
    (G.blockedBoundary_mem_piece k S Z) hHdeg' (d, s)
  have e := splitEquiv hsplit
  obtain ⟨e₀⟩ := G.nonempty_blockedHomology_equiv_pieceHomology k S Z d s
  obtain ⟨e₁⟩ := G.nonempty_blockedHomology_equiv_pieceHomology k S Z (d + 1)
    (s + Pi.single (G.comp j) 1)
  obtain ⟨e₂⟩ := G.nonempty_blockedHomology_equiv_pieceHomology k S (insert j Z) d s
  have h : ((d, s) : ℤ × (G.Component → ℚ)) -
      (((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0)) =
      (d + 1, s + Pi.single (G.comp j) 1) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  obtain ⟨e₃⟩ := nonempty_pieceHomology_congr (deg := G.generatorDegree)
    (G.blockedBoundary k S Z) (-1, 0) Z h
  exact ⟨((LinearEquiv.prodCongr e₀ (e₁.trans e₃.symm)).trans e).trans e₂.symm⟩

/-- For signs that can serve over `k`, setting to zero one more variable of a component that
already has a variable set to zero keeps the non-zero homology groups non-zero. -/
theorem nontrivial_blockedHomology_insert_of_isSignFunction (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) (j z : Fin n) (hj : j ∉ Z) (hz : z ∈ Z) (hcomp : G.comp z = G.comp j)
    (d : ℤ) (s : G.Component → ℚ) [Nontrivial (G.blockedHomology k S Z d s)] :
    Nontrivial (G.blockedHomology k S (insert j Z) d s) := by
  obtain ⟨e⟩ :=
    G.nonempty_blockedHomology_prod_equiv_insert_of_isSignFunction k hS Z j z hj hz hcomp d s
  exact e.symm.toEquiv.nontrivial

/-- For signs that can serve over `k`, if a variable of every component is set to zero, a
bidegree in which the homology is not zero is one in which the homology with all variables set
to zero is not zero. -/
theorem nontrivial_blockedHomology_univ_of_isSignFunction (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) (d : ℤ)
    (s : G.Component → ℚ) (h : Nontrivial (G.blockedHomology k S Z d s)) :
    Nontrivial (G.blockedHomology k S Finset.univ d s) := by
  classical
  induction hm : Zᶜ.card generalizing Z with
  | zero =>
    rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hm
    rw [← hm]
    exact h
  | succ m ih =>
    obtain ⟨j, hj⟩ : Zᶜ.Nonempty := Finset.card_pos.1 (by omega)
    have hj' : j ∉ Z := Finset.mem_compl.1 hj
    obtain ⟨z, hz, hcomp⟩ := hZ (G.comp j)
    refine ih (insert j Z) (fun c => ?_)
      (G.nontrivial_blockedHomology_insert_of_isSignFunction k hS Z j z hj' hz hcomp d s) ?_
    · obtain ⟨z', hz', h'⟩ := hZ c
      exact ⟨z', Finset.mem_insert_of_mem hz', h'⟩
    · rw [Finset.compl_insert, Finset.card_erase_of_mem hj, hm]
      rfl

/-- For signs that can serve over `k`, if a variable of every component is set to zero, a
bidegree in which the homology is not zero is the bidegree of a grid state. -/
theorem exists_generatorDegree_eq_of_nontrivial_blockedHomology_of_isSignFunction
    (hS : IsSignFunction k S) (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) (d : ℤ) (s : G.Component → ℚ)
    (h : Nontrivial (G.blockedHomology k S Z d s)) :
    ∃ x : Equiv.Perm (Fin n), G.generatorDegree (x, 0) = (d, s) := by
  have h1 := G.nontrivial_blockedHomology_univ_of_isSignFunction k hS Z hZ d s h
  obtain ⟨g, hg0, hg⟩ :=
    G.exists_generatorDegree_eq_of_nontrivial_blockedHomology k S Finset.univ d s
  have h2 : g.2 = 0 := funext fun i => hg0 i (Finset.mem_univ i)
  exact ⟨g.1, by rw [← hg, ← h2]⟩

/-- **The hat homology is finitely generated** (Lemma 2.13 of Manolescu, Ozsváth, Szabó and
Thurston), for signs that can serve over `k`: if a variable of every component is set to zero,
the homology is not zero in finitely many bidegrees only, those of the grid states. -/
theorem finite_setOf_nontrivial_blockedHomology_of_isSignFunction (hS : IsSignFunction k S)
    (Z : Finset (Fin n)) (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) :
    {p : ℤ × (G.Component → ℚ) | Nontrivial (G.blockedHomology k S Z p.1 p.2)}.Finite := by
  refine (Set.finite_range fun x : Equiv.Perm (Fin n) => G.generatorDegree (x, 0)).subset ?_
  rintro ⟨d, s⟩ h
  exact G.exists_generatorDegree_eq_of_nontrivial_blockedHomology_of_isSignFunction k hS Z hZ d s
    h

end Marking

end Diagram

end Grid
