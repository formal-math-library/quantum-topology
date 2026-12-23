import Canon.Lemmas.Grid.CountOp
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.Arc
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.Juxt
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.Grid.HomologyCertificate
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The homotopy between two variables of one component

For a grid diagram `G`, coefficients of characteristic two, and a set `Z` of columns whose
variables are set to zero, this file proves on the associated graded complex:

* `Grid.Diagram.countOp_zero_comp_self`: the differential squares to zero;
* `Grid.Diagram.countOp_homotopy`: the operator counting the empty rectangles that contain
  exactly the `X` of one column is a homotopy between multiplication by the variable of the `O`
  in the row of that `X` and multiplication by the variable of the `O` in its column
  (Lemma 2.11 of Manolescu, Ozsváth, Szabó and Thurston);
* `Grid.Diagram.exists_nullHomotopy`: if `Z` contains a column of the component of the column
  `j`, multiplication by `U_j` is null-homotopic;
* `Grid.Diagram.nonempty_blockedHomology_prod_equiv_insert`: then setting the variable of `j` to
  zero as well replaces the homology by two copies of it, one of them shifted;
* `Grid.Diagram.finite_setOf_nontrivial_blockedHomology`: if `Z` contains a column of every
  component, the homology is not zero in finitely many bidegrees only (Lemma 2.13 of the same
  paper);
* `Grid.Diagram.nonempty_gridHomology_univ_equiv_pi_subsets`: with all variables set to zero the
  homology is the sum, over the sets of columns that a choice of one column on every component
  leaves out, of shifted copies of the homology with the chosen variables set to zero
  (Proposition 2.15 of the same paper);
* `Grid.Diagram.nonempty_gridHomology_linearEquiv_insert_erase`: over a field of characteristic
  two, the homology does not change when the variable of `j` is set to zero in place of the
  variable of a column of `Z` on the same component.

The last part treats the grid complex itself, with the differential counting all empty
rectangles, over a ring in which `2 = 0`:

* `Grid.Diagram.differential_comp_markedDifferential_add`: the operator counting the empty
  rectangles that contain the `X` of one column is a homotopy between multiplication by the
  variable of the `O` in the row of that `X` and multiplication by the variable of the `O` in its
  column, so the variables of one component are homotopic
  (`Grid.Diagram.exists_differential_homotopy`);
* `Grid.exists_sub_eq_X_smul_of_homotopic`: for a differential on chains with polynomial
  coefficients all of whose variables are homotopic to `U_i`, a chain whose differential is a
  multiple of `U_i` and which is a boundary up to terms without constant coefficient is a
  boundary up to a multiple of `U_i`;
* `Grid.Diagram.exists_sub_differential_eq_X_smul`: this holds on the grid complex of a diagram of
  a knot.
-/

open scoped DirectSum

namespace Grid

variable {n : ℕ}

/-- A direct sum of finitely generated modules, all but finitely many of them zero, is finitely
generated. -/
theorem finite_directSum_of_finite_nontrivial {R ι : Type*} [Ring R] [DecidableEq ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Finite R (M i)] (h : {i | Nontrivial (M i)}.Finite) :
    Module.Finite R (⨁ i, M i) := by
  classical
  let f : (⨁ i : h.toFinset, M i.1) →ₗ[R] ⨁ i, M i :=
    DirectSum.toModule R h.toFinset _ fun i => DirectSum.lof R ι M i.1
  refine Module.Finite.of_surjective f fun y => ?_
  induction y using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero f⟩
  | of i x =>
    by_cases hi : Nontrivial (M i)
    · refine ⟨DirectSum.lof R h.toFinset (fun i => M i.1) ⟨i, h.mem_toFinset.2 hi⟩ x, ?_⟩
      exact DirectSum.toModule_lof (M := fun i : h.toFinset => M i.1) R
        (⟨i, h.mem_toFinset.2 hi⟩ : h.toFinset) x
    · rw [not_nontrivial_iff_subsingleton] at hi
      exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add f a' b'⟩

namespace Diagram

/-- A grid diagram with a column has grid number at least two. -/
theorem two_le_of_column (G : Diagram n) (i : Fin n) : 2 ≤ n := by
  have h := G.O_ne_X i
  have h1 := (G.O i).isLt
  have h2 := (G.X i).isLt
  have h3 : (G.O i : ℕ) ≠ G.X i := fun h' => h (Fin.ext h')
  omega

section Chains

variable {G : Diagram n} {Z : Finset (Fin n)} {ch₁ ch₂ : Fin n × Fin n → ℤ}

/-- The sum of two chains with multiplicities `0` or `1` has no `X` and no `O` of `Z` exactly
when both have none. -/
theorem chainCond_add_zero (h₁ : ∀ p, ch₁ p = 0 ∨ ch₁ p = 1) (h₂ : ∀ p, ch₂ p = 0 ∨ ch₂ p = 1) :
    G.ChainCond Z 0 (ch₁ + ch₂) ↔ G.ChainCond Z 0 ch₁ ∧ G.ChainCond Z 0 ch₂ := by
  simp only [ChainCond, funext_iff, Pi.add_apply, Pi.zero_apply]
  constructor
  · rintro ⟨hX, hO⟩
    refine ⟨⟨fun i => ?_, fun i hi => ?_⟩, ⟨fun i => ?_, fun i hi => ?_⟩⟩
    · have e1 := hX i; have e2 := h₁ (i, G.X i); have e3 := h₂ (i, G.X i); omega
    · have e1 := hO i hi; have e2 := h₁ (i, G.O i); have e3 := h₂ (i, G.O i); omega
    · have e1 := hX i; have e2 := h₁ (i, G.X i); have e3 := h₂ (i, G.X i); omega
    · have e1 := hO i hi; have e2 := h₁ (i, G.O i); have e3 := h₂ (i, G.O i); omega
  · rintro ⟨⟨hX₁, hO₁⟩, ⟨hX₂, hO₂⟩⟩
    exact ⟨fun i => by rw [hX₁ i, hX₂ i, add_zero], fun i hi => by
      rw [hO₁ i hi, hO₂ i hi, add_zero]⟩

/-- The sum of two chains with multiplicities `0` or `1` contains exactly the `X` of column `c`
and no `O` of `Z` exactly when one of them does and the other has no `X` and no `O` of `Z`. -/
theorem chainCond_add_single (h₁ : ∀ p, ch₁ p = 0 ∨ ch₁ p = 1) (h₂ : ∀ p, ch₂ p = 0 ∨ ch₂ p = 1)
    (c : Fin n) :
    G.ChainCond Z (Pi.single c 1) (ch₁ + ch₂) ↔
      (G.ChainCond Z (Pi.single c 1) ch₁ ∧ G.ChainCond Z 0 ch₂) ∨
        (G.ChainCond Z 0 ch₁ ∧ G.ChainCond Z (Pi.single c 1) ch₂) := by
  simp only [ChainCond, funext_iff, Pi.add_apply, Pi.zero_apply, Pi.single_apply]
  constructor
  · rintro ⟨hX, hO⟩
    have hO₁ : ∀ i ∈ Z, ch₁ (i, G.O i) = 0 := fun i hi => by
      have e1 := hO i hi; have e2 := h₁ (i, G.O i); have e3 := h₂ (i, G.O i); omega
    have hO₂ : ∀ i ∈ Z, ch₂ (i, G.O i) = 0 := fun i hi => by
      have e1 := hO i hi; have e2 := h₁ (i, G.O i); have e3 := h₂ (i, G.O i); omega
    have hc := hX c
    rw [if_pos rfl] at hc
    have hc2 := h₂ (c, G.X c)
    have key : ∀ i, i ≠ c → ch₁ (i, G.X i) = 0 ∧ ch₂ (i, G.X i) = 0 := fun i hi => by
      have e1 := hX i
      rw [if_neg hi] at e1
      have e2 := h₁ (i, G.X i)
      have e3 := h₂ (i, G.X i)
      omega
    rcases h₁ (c, G.X c) with h | h
    · right
      refine ⟨⟨fun i => ?_, hO₁⟩, ⟨fun i => ?_, hO₂⟩⟩
      · by_cases hi : i = c
        · rw [hi]; exact h
        · exact (key i hi).1
      · by_cases hi : i = c
        · rw [hi, if_pos rfl]; omega
        · rw [if_neg hi]; exact (key i hi).2
    · left
      refine ⟨⟨fun i => ?_, hO₁⟩, ⟨fun i => ?_, hO₂⟩⟩
      · by_cases hi : i = c
        · rw [hi, if_pos rfl]; exact h
        · rw [if_neg hi]; exact (key i hi).1
      · by_cases hi : i = c
        · rw [hi]; omega
        · exact (key i hi).2
  · rintro (⟨⟨hX₁, hO₁⟩, ⟨hX₂, hO₂⟩⟩ | ⟨⟨hX₁, hO₁⟩, ⟨hX₂, hO₂⟩⟩)
    · exact ⟨fun i => by rw [hX₁ i, hX₂ i, add_zero], fun i hi => by
        rw [hO₁ i hi, hO₂ i hi, add_zero]⟩
    · exact ⟨fun i => by rw [hX₁ i, hX₂ i, zero_add], fun i hi => by
        rw [hO₁ i hi, hO₂ i hi, add_zero]⟩

/-- The exponent vector is additive on chains with multiplicities `0` or `1`. -/
theorem chainExponent_add (h₁ : ∀ p, ch₁ p = 0 ∨ ch₁ p = 1) (h₂ : ∀ p, ch₂ p = 0 ∨ ch₂ p = 1) :
    G.chainExponent (ch₁ + ch₂) = G.chainExponent ch₁ + G.chainExponent ch₂ := by
  funext i
  simp only [chainExponent, Pi.add_apply]
  have e1 := h₁ (i, G.O i)
  have e2 := h₂ (i, G.O i)
  omega

end Chains

section Annuli

variable (G : Diagram n)

/-- Two basis vectors with the same entry `1` are equal exactly when their indices are. -/
theorem single_one_eq_single_one_iff (c i : Fin n) :
    (Pi.single c 1 : Fin n → ℤ) = Pi.single i 1 ↔ c = i := by
  constructor
  · intro h
    have h1 := congrFun h c
    rw [Pi.single_eq_same, Pi.single_apply] at h1
    by_contra hne
    rw [if_neg hne] at h1
    exact one_ne_zero h1
  · rintro rfl
    rfl

/-- The column `i` contains exactly the `X` of column `i` and the `O` of column `i`. -/
theorem chainCond_vAnnulus (hn : 2 ≤ n) (Z : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) :
    G.ChainCond Z v (vAnnulus i (finRotate n i)) ↔ v = Pi.single i 1 ∧ i ∉ Z := by
  unfold ChainCond
  simp only [vAnnulus_finRotate_apply hn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun hi => ?_⟩
    · rw [← h1]
      funext j
      rw [Pi.single_apply]
    · have h3 := h2 i hi
      rw [if_pos rfl] at h3
      exact one_ne_zero h3
  · rintro ⟨rfl, h2⟩
    refine ⟨?_, fun j hj => ?_⟩
    · funext j
      rw [Pi.single_apply]
    · rw [if_neg]
      rintro rfl
      exact h2 hj

/-- The row `i` contains exactly the `X` and the `O` of that row. -/
theorem chainCond_hAnnulus (hn : 2 ≤ n) (Z : Finset (Fin n)) (v : Fin n → ℤ) (i : Fin n) :
    G.ChainCond Z v (hAnnulus i (finRotate n i)) ↔
      v = Pi.single (G.X.symm i) 1 ∧ G.O.symm i ∉ Z := by
  unfold ChainCond
  simp only [hAnnulus_finRotate_apply hn]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun hi => ?_⟩
    · rw [← h1]
      funext j
      rw [Pi.single_apply]
      exact if_congr (Equiv.eq_symm_apply G.X).symm rfl rfl
    · have h3 := h2 _ hi
      rw [Equiv.apply_symm_apply, if_pos rfl] at h3
      exact one_ne_zero h3
  · rintro ⟨rfl, h2⟩
    refine ⟨?_, fun j hj => ?_⟩
    · funext j
      rw [Pi.single_apply]
      exact if_congr (Equiv.eq_symm_apply G.X).symm rfl rfl
    · rw [if_neg]
      intro h
      rw [← h, Equiv.symm_apply_apply] at h2
      exact h2 hj

/-- The exponent vector of the column `i`. -/
theorem chainExponent_vAnnulus (hn : 2 ≤ n) (i : Fin n) :
    G.chainExponent (vAnnulus i (finRotate n i)) = Pi.single i 1 := by
  funext j
  rw [chainExponent, vAnnulus_finRotate_apply hn, Pi.single_apply]
  split_ifs <;> rfl

/-- The exponent vector of the row `i`. -/
theorem chainExponent_hAnnulus (hn : 2 ≤ n) (i : Fin n) :
    G.chainExponent (hAnnulus i (finRotate n i)) = Pi.single (G.O.symm i) 1 := by
  funext j
  rw [chainExponent, hAnnulus_finRotate_apply hn, Pi.single_apply]
  rw [if_congr (Equiv.eq_symm_apply G.O) rfl rfl]
  split_ifs <;> rfl

end Annuli

section Homotopy

variable (G : Diagram n) {k : Type*} [CommRing k] [CharP k 2]

omit [CharP k 2] in
/-- A generator with coefficient `c` is `c` times the generator. -/
theorem single_eq_smul_single_one (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (c : k) :
    Finsupp.single g c = c • Finsupp.single g (1 : k) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

omit [CommRing k] [CharP k 2] in
/-- In characteristic two every element of a module is its own opposite. -/
theorem add_self_eq_zero_of_charTwo [CommRing k] [CharP k 2] {M : Type*} [AddCommGroup M]
    [Module k M] (m : M) : m + m = 0 := by
  rw [← two_smul k m, CharTwo.two_eq_zero, zero_smul]

/-- **The differential squares to zero.** On the associated graded complex with the variables
of `Z` set to zero, in characteristic two. -/
theorem countOp_zero_comp_self (Z : Finset (Fin n)) :
    G.countOp k Z 0 ∘ₗ G.countOp k Z 0 = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ c
  rw [single_eq_smul_single_one, map_smul, LinearMap.zero_apply, LinearMap.comp_apply,
    countOp_countOp_single]
  have key := sum_juxt_of_add_self (add_self_eq_zero_of_charTwo (k := k))
    (fun ch z => if G.ChainCond Z 0 ch then
      Finsupp.single (z, m + G.chainExponent ch) (1 : k) else 0) x
  have hsum : (∑ r₁ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
      ∑ r₂ ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
        if G.ChainCond Z 0 r₁.rect.chain ∧ G.ChainCond Z 0 r₂.rect.chain then
          Finsupp.single (r₂.tgt,
            m + G.chainExponent r₁.rect.chain + G.chainExponent r₂.rect.chain) (1 : k)
        else 0) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_)
      (key.trans (Finset.sum_eq_zero fun i _ => ?_))
    · change _ = if G.ChainCond Z 0 (r₁.rect.chain + r₂.rect.chain) then
        Finsupp.single (r₂.tgt, m + G.chainExponent (r₁.rect.chain + r₂.rect.chain)) (1 : k)
        else 0
      rw [chainExponent_add (RectB.chain_eq_zero_or_eq_one _) (RectB.chain_eq_zero_or_eq_one _),
        add_assoc]
      exact if_congr (chainCond_add_zero (RectB.chain_eq_zero_or_eq_one _)
        (RectB.chain_eq_zero_or_eq_one _)).symm rfl rfl
    · have hn := G.two_le_of_column i
      have h1 : ¬ G.ChainCond Z 0 (hAnnulus i (finRotate n i)) := fun h => by
        have h2 := congrFun ((G.chainCond_hAnnulus hn Z 0 i).1 h).1 (G.X.symm i)
        rw [Pi.single_eq_same] at h2
        exact zero_ne_one h2
      have h3 : ¬ G.ChainCond Z 0 (vAnnulus i (finRotate n i)) := fun h => by
        have h2 := congrFun ((G.chainCond_vAnnulus hn Z 0 i).1 h).1 i
        rw [Pi.single_eq_same] at h2
        exact zero_ne_one h2
      rw [if_neg h1, if_neg h3, add_zero]
  rw [hsum, smul_zero]

/-- Multiplication by the variable `U_j` on the complex in which the variables of `Z` are set
to zero: it is zero when `j` lies in `Z`. -/
noncomputable def blockedMulVar (k : Type*) [CommRing k] (Z : Finset (Fin n)) (j : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  if j ∈ Z then 0 else MonomialGenerators.mulVar k (Equiv.Perm (Fin n)) j

omit [CharP k 2] in
/-- The value of `blockedMulVar` on a generator. -/
theorem blockedMulVar_single (Z : Finset (Fin n)) (j : Fin n) (x : Equiv.Perm (Fin n))
    (m : Fin n → ℕ) :
    blockedMulVar k Z j (Finsupp.single (x, m) 1) =
      if j ∉ Z then Finsupp.single (x, m + Pi.single j 1) (1 : k) else 0 := by
  unfold blockedMulVar
  split_ifs with h
  · rfl
  · rw [MonomialGenerators.mulVar, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- **The homotopy of Lemma 2.11, on the associated graded complex.** The operator counting the
empty rectangles that contain the `X` of column `c` and no other `X` is a homotopy between
multiplication by the variable of the `O` in the row of that `X` and multiplication by the
variable of the `O` in its column; in characteristic two, with the variables of `Z` set to
zero. -/
theorem countOp_homotopy (Z : Finset (Fin n)) (c : Fin n) :
    G.countOp k Z 0 ∘ₗ G.countOp k Z (Pi.single c 1)
        + G.countOp k Z (Pi.single c 1) ∘ₗ G.countOp k Z 0 =
      blockedMulVar k Z (G.O.symm (G.X c)) + blockedMulVar k Z c := by
  apply Finsupp.lhom_ext
  rintro ⟨x, m⟩ a
  rw [single_eq_smul_single_one, map_smul, map_smul]
  congr 1
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, countOp_countOp_single,
    countOp_countOp_single, ← Finset.sum_add_distrib, LinearMap.add_apply,
    blockedMulVar_single, blockedMulVar_single]
  have key := sum_juxt_of_add_self (add_self_eq_zero_of_charTwo (k := k))
    (fun ch z => if G.ChainCond Z (Pi.single c 1) ch then
      Finsupp.single (z, m + G.chainExponent ch) (1 : k) else 0) x
  refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => ?_) (key.trans ?_)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    change _ = if G.ChainCond Z (Pi.single c 1) (r₁.rect.chain + r₂.rect.chain) then
      Finsupp.single (r₂.tgt, m + G.chainExponent (r₁.rect.chain + r₂.rect.chain)) (1 : k)
      else 0
    rw [chainExponent_add (RectB.chain_eq_zero_or_eq_one _) (RectB.chain_eq_zero_or_eq_one _),
      add_assoc, if_congr (chainCond_add_single (RectB.chain_eq_zero_or_eq_one _)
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
  · rw [Finset.sum_add_distrib]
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

omit [CommRing k] [CharP k 2] in
/-- Following the link from a column stays on the same component. -/
theorem comp_pow_next (t : ℕ) (j : Fin n) : G.comp ((G.next ^ t) j) = G.comp j := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, G.comp_next, ih]

/-- The homotopies along a stretch of a component add up: the variable of the first column is
homotopic to the variable of the last one. -/
theorem countOp_homotopy_sum (Z : Finset (Fin n)) (j : Fin n) (t : ℕ) :
    G.countOp k Z 0 ∘ₗ
          (∑ s ∈ Finset.range t, G.countOp k Z (Pi.single ((G.next ^ (s + 1)) j) 1))
        + (∑ s ∈ Finset.range t, G.countOp k Z (Pi.single ((G.next ^ (s + 1)) j) 1)) ∘ₗ
          G.countOp k Z 0 =
      blockedMulVar k Z j + blockedMulVar k Z ((G.next ^ t) j) := by
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, LinearMap.comp_zero, LinearMap.zero_comp, add_zero,
      pow_zero, Equiv.Perm.one_apply, add_self_eq_zero_of_charTwo (k := k) (blockedMulVar k Z j)]
  | succ t ih =>
    have hnext : G.O.symm (G.X ((G.next ^ (t + 1)) j)) = (G.next ^ t) j := by
      rw [pow_succ', Equiv.Perm.mul_apply, G.next_apply, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]
    rw [Finset.sum_range_succ, LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, ih,
      countOp_homotopy, hnext, add_assoc, ← add_assoc (blockedMulVar k Z ((G.next ^ t) j)),
      add_self_eq_zero_of_charTwo (k := k) (blockedMulVar k Z ((G.next ^ t) j)), zero_add]

omit [CommRing k] [CharP k 2] in
/-- The sum over the columns of a component of a basis vector is the indicator of the component
of its index. -/
theorem sum_columns_single (c : Fin n) :
    (fun comp : G.Component => -∑ i ∈ G.columns comp, (((Pi.single c 1 : Fin n → ℤ) i : ℤ) : ℚ)) =
      -Pi.single (G.comp c) 1 := by
  funext comp
  rw [Pi.neg_apply, neg_inj, Pi.single_apply]
  by_cases h : comp = G.comp c
  · rw [if_pos h, Finset.sum_eq_single c]
    · rw [Pi.single_eq_same, Int.cast_one]
    · intro i _ hi
      rw [Pi.single_eq_of_ne hi, Int.cast_zero]
    · intro hc
      exact absurd (G.mem_columns.2 h.symm) hc
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≠ c := by
      rintro rfl
      exact h (G.mem_columns.1 hi).symm
    rw [Pi.single_eq_of_ne hi', Int.cast_zero]

/-- **Multiplication by a variable is null-homotopic.** If the set `Z` of variables set to zero
contains a column `z` of the component of the column `j ∉ Z`, then multiplication by `U_j` is
null-homotopic on the associated graded complex, by a homotopy that lowers the Maslov grading
by one and the Alexander grading of that component by one. -/
theorem exists_nullHomotopy (Z : Finset (Fin n)) (j z : Fin n) (hj : j ∉ Z) (hz : z ∈ Z)
    (hcomp : G.comp z = G.comp j) :
    ∃ H : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
        ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      G.countOp k Z 0 ∘ₗ H + H ∘ₗ G.countOp k Z 0 =
          MonomialGenerators.mulVar k (Equiv.Perm (Fin n)) j ∧
        ∀ g, ∀ c ∈ MonomialGenerators.piece k G.generatorDegree Z g,
          H c ∈ MonomialGenerators.piece k G.generatorDegree Z
            (g + (-1, -Pi.single (G.comp j) 1)) := by
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 hcomp.symm).exists_nat_pow_eq
  refine ⟨∑ s ∈ Finset.range t, G.countOp k Z (Pi.single ((G.next ^ (s + 1)) j) 1), ?_, ?_⟩
  · rw [countOp_homotopy_sum, ht]
    unfold blockedMulVar
    rw [if_neg hj, if_pos hz, add_zero]
  · intro g c hc
    rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    have h1 := G.countOp_mem_piece Z (Pi.single ((G.next ^ (s + 1)) j) 1) g c hc
    rwa [sum_columns_single, comp_pow_next] at h1

end Homotopy

/-- Grid homology in one bidegree is the homology of the blocked differential on the pieces of
the generators of that bidegree. -/
theorem nonempty_blockedHomology_equiv_pieceHomology (G : Diagram n) (k : Type*) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.blockedHomology k S Z d s ≃ₗ[k]
      MonomialGenerators.pieceHomology (G.blockedBoundary k S Z) G.generatorDegree (-1, 0) Z
        (d, s)) := by
  have h : ((d, s) : ℤ × (G.Component → ℚ)) - (-1, 0) = (d + 1, s) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  unfold MonomialGenerators.pieceHomology
  rw [h]
  exact ⟨LinearEquiv.refl k _⟩

/-- Grid homology in one bidegree, for signs that come from a sign assignment or over a ring in
which `2 = 0`, is the homology of the blocked differential on the pieces of the generators of that
bidegree. -/
theorem nonempty_gridHomology_equiv_pieceHomology (G : Diagram n) (k : Type*) [CommRing k]
    (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (hS : IsSignFunction k S) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k S Z d s ≃ₗ[k]
      MonomialGenerators.pieceHomology (G.blockedBoundary k S Z) G.generatorDegree (-1, 0) Z
        (d, s)) := by
  rw [G.gridHomology_eq k S Z hS]
  exact G.nonempty_blockedHomology_equiv_pieceHomology k S Z d s

/-- A homology group of the signed count of rectangles that is not zero has a generator of its
bidegree. -/
theorem exists_generatorDegree_eq_of_nontrivial_blockedHomology (G : Diagram n) (k : Type*)
    [CommRing k] (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ)
    [Nontrivial (G.blockedHomology k S Z d s)] :
    ∃ g : Equiv.Perm (Fin n) × (Fin n → ℕ),
      (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s) := by
  by_contra hno
  have hbot : G.gradedPiece k Z d s = ⊥ := by
    unfold gradedPiece
    have hempty : {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
        (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hg => hno ⟨g, hg⟩
    rw [hempty, Finsupp.supported_empty]
  have hsub : Subsingleton (G.blockedHomology k S Z d s) := by
    unfold blockedHomology cyclesModBoundaries
    rw [hbot, inf_bot_eq]
    have : Subsingleton (⊥ : Submodule k ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)) :=
      inferInstance
    exact Quotient.instSubsingletonQuotient _
  exact not_subsingleton _ hsub

section Marking

open MonomialGenerators SubquotientHomology

variable (G : Diagram n) (k : Type*) [CommRing k] [CharP k 2]

/-- **Setting one more variable to zero**, in characteristic two.  If the set `Z` of variables set
to zero contains a column `z` of the component of the column `j ∉ Z`, then the homology with the
variable of `j` set to zero as well is, in every bidegree `(d, s)`, the direct sum of the
homology for `Z` in bidegree `(d, s)` and in bidegree `(d + 1, s + e)`, where `e` is the basis
vector of that component. -/
theorem nonempty_blockedHomology_prod_equiv_insert (Z : Finset (Fin n)) (j z : Fin n)
    (hj : j ∉ Z) (hz : z ∈ Z) (hcomp : G.comp z = G.comp j) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty ((G.blockedHomology k (fun _ => 1) Z d s ×
        G.blockedHomology k (fun _ => 1) Z (d + 1) (s + Pi.single (G.comp j) 1)) ≃ₗ[k]
      G.blockedHomology k (fun _ => 1) (insert j Z) d s) := by
  obtain ⟨H, hH, hHdeg⟩ := G.exists_nullHomotopy (k := k) Z j z hj hz hcomp
  have hd : ∀ g, ∀ c ∈ piece k G.generatorDegree Z g,
      G.countOp k Z 0 c ∈ piece k G.generatorDegree Z (g + (-1, 0)) := by
    intro g c hc
    have h1 := G.countOp_mem_piece Z 0 g c hc
    have h2 : (fun comp : G.Component =>
        -∑ i ∈ G.columns comp, (((0 : Fin n → ℤ) i : ℤ) : ℚ)) = 0 := by
      funext comp
      simp
    rwa [h2] at h1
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
  have hsplit := splitData_mulVar_killVar (k := k) (deg := G.generatorDegree)
    (fun p => G.generatorDegree_add_single j p) (G.countOp_zero_comp_self Z)
    (G.mulVar_comp_countOp Z 0 j) hH (G.killVar_comp_countOp Z 0 j) hd hHdeg' (d, s)
  have e := splitEquiv hsplit
  obtain ⟨e₀⟩ := G.nonempty_blockedHomology_equiv_pieceHomology k (fun _ => 1) Z d s
  obtain ⟨e₁⟩ := G.nonempty_blockedHomology_equiv_pieceHomology k (fun _ => 1) Z (d + 1)
    (s + Pi.single (G.comp j) 1)
  obtain ⟨e₂⟩ := G.nonempty_blockedHomology_equiv_pieceHomology k (fun _ => 1) (insert j Z) d s
  have h : ((d, s) : ℤ × (G.Component → ℚ)) -
      (((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0)) =
      (d + 1, s + Pi.single (G.comp j) 1) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp
  obtain ⟨e₃⟩ := nonempty_pieceHomology_congr (deg := G.generatorDegree)
    (G.blockedBoundary k (fun _ => 1) Z) (-1, 0) Z h
  rw [blockedBoundary_one_eq_countOp] at e₀ e₁ e₂ e₃
  exact ⟨((LinearEquiv.prodCongr e₀ (e₁.trans e₃.symm)).trans e).trans e₂.symm⟩

/-- In characteristic two, setting to zero one more variable of a component that already has a
variable set to zero keeps the non-zero homology groups non-zero. -/
theorem nontrivial_blockedHomology_insert (Z : Finset (Fin n)) (j z : Fin n)
    (hj : j ∉ Z) (hz : z ∈ Z) (hcomp : G.comp z = G.comp j) (d : ℤ) (s : G.Component → ℚ)
    [Nontrivial (G.blockedHomology k (fun _ => 1) Z d s)] :
    Nontrivial (G.blockedHomology k (fun _ => 1) (insert j Z) d s) := by
  obtain ⟨e⟩ := G.nonempty_blockedHomology_prod_equiv_insert k Z j z hj hz hcomp d s
  exact e.symm.toEquiv.nontrivial

/-- In characteristic two, if a variable of every component is set to zero, a bidegree in which
the homology is not zero is one in which the homology with all variables set to zero is not
zero. -/
theorem nontrivial_blockedHomology_univ (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) (d : ℤ) (s : G.Component → ℚ)
    (h : Nontrivial (G.blockedHomology k (fun _ => 1) Z d s)) :
    Nontrivial (G.blockedHomology k (fun _ => 1) Finset.univ d s) := by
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
      (G.nontrivial_blockedHomology_insert k Z j z hj' hz hcomp d s) ?_
    · obtain ⟨z', hz', h'⟩ := hZ c
      exact ⟨z', Finset.mem_insert_of_mem hz', h'⟩
    · rw [Finset.compl_insert, Finset.card_erase_of_mem hj, hm]
      rfl

/-- **The hat homology is finitely generated** (Lemma 2.13 of Manolescu, Ozsváth, Szabó and
Thurston), in characteristic two: if a variable of every component is set to zero, the homology
is not zero in finitely many bidegrees only, those of the grid states. -/
theorem finite_setOf_nontrivial_blockedHomology (Z : Finset (Fin n))
    (hZ : ∀ c : G.Component, ∃ z ∈ Z, G.comp z = c) :
    {p : ℤ × (G.Component → ℚ) |
      Nontrivial (G.blockedHomology k (fun _ => 1) Z p.1 p.2)}.Finite := by
  refine (Set.finite_range fun x : Equiv.Perm (Fin n) => G.generatorDegree (x, 0)).subset ?_
  rintro ⟨d, s⟩ h
  have h1 := G.nontrivial_blockedHomology_univ k Z hZ d s h
  obtain ⟨g, hg0, hg⟩ :=
    G.exists_generatorDegree_eq_of_nontrivial_blockedHomology k (fun _ => 1) Finset.univ d s
  refine ⟨g.1, ?_⟩
  have h2 : g.2 = 0 := funext fun i => hg0 i (Finset.mem_univ i)
  change G.generatorDegree (g.1, 0) = (d, s)
  rw [← hg, ← h2]

/-- **The tilde version is determined by the hat version** (Proposition 2.15 of Manolescu,
Ozsváth, Szabó and Thurston), in characteristic two, as a sum over sets of columns.  If `u`
chooses one column on every component, the homology with all variables set to zero is, in
bidegree `(d, s)`, the product over the sets `T` of columns that are not chosen of the homology
with the chosen variables set to zero in bidegree `(d + |T|, s + ∑ i ∈ T, e_(comp i))`, where
`e_c` is the basis vector of the component `c`. -/
theorem nonempty_gridHomology_univ_equiv_pi_subsets (u : G.Component → Fin n)
    (hu : ∀ c, G.comp (u c) = c) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k (fun _ => 1) Finset.univ d s ≃ₗ[k]
      ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ},
        G.gridHomology k (fun _ => 1) (Finset.univ.image u) (d + T.1.card)
          (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) := by
  have key := nonempty_linearEquiv_pi_subsets (k := k) (deg := G.generatorDegree)
    (G.blockedBoundary k (fun _ => 1)) (fun j => (-2, -Pi.single (G.comp j) 1)) (-1, 0)
    (fun j p => G.generatorDegree_add_single j p) (Finset.univ.image u)
    (fun Z hZ j hj => by
      rw [blockedBoundary_one_eq_countOp, blockedBoundary_one_eq_countOp]
      refine ⟨G.countOp_zero_comp_self Z, G.mulVar_comp_countOp Z 0 j,
        G.killVar_comp_countOp Z 0 j, fun g c hc => ?_, ?_⟩
      · have h1 := G.countOp_mem_piece Z 0 g c hc
        have h2 : (fun comp : G.Component =>
            -∑ i ∈ G.columns comp, (((0 : Fin n → ℤ) i : ℤ) : ℚ)) = 0 := by
          funext comp
          simp
        rwa [h2] at h1
      · obtain ⟨H, hH, hHdeg⟩ := G.exists_nullHomotopy (k := k) Z j (u (G.comp j)) hj
          (hZ (Finset.mem_image_of_mem u (Finset.mem_univ _))) (hu (G.comp j))
        refine ⟨H, hH, fun g c hc => ?_⟩
        have h1 := hHdeg g c hc
        have h2 : ((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0) =
            (-1, -Pi.single (G.comp j) 1) := by
          refine Prod.ext ?_ ?_
          · simp
          · simp
        rwa [h2])
    (Finset.univ.image u)ᶜ disjoint_compl_right (d, s)
  rw [Finset.union_compl] at key
  obtain ⟨e⟩ := key
  have hS : IsSignFunction k (fun _ : EmptyRectB n => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero CharTwo.two_eq_zero _
  obtain ⟨e₀⟩ := G.nonempty_gridHomology_equiv_pieceHomology k (fun _ => 1) Finset.univ hS d s
  have hfib : ∀ T : {T : Finset (Fin n) // T ⊆ (Finset.univ.image u)ᶜ},
      Nonempty (pieceHomology (G.blockedBoundary k (fun _ => 1) (Finset.univ.image u))
          G.generatorDegree (-1, 0) (Finset.univ.image u)
          ((d, s) - ∑ j ∈ T.1, (((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0)))
        ≃ₗ[k]
        G.gridHomology k (fun _ => 1) (Finset.univ.image u) (d + T.1.card)
          (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)) := by
    intro T
    have h : ((d, s) : ℤ × (G.Component → ℚ))
        - ∑ j ∈ T.1, (((-2, -Pi.single (G.comp j) 1) : ℤ × (G.Component → ℚ)) - (-1, 0)) =
        (d + T.1.card, s + ∑ i ∈ T.1, Pi.single (G.comp i) 1) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · simp [Prod.snd_sum]
    obtain ⟨e₁⟩ := nonempty_pieceHomology_congr (deg := G.generatorDegree)
      (G.blockedBoundary k (fun _ => 1) (Finset.univ.image u)) (-1, 0)
      (Finset.univ.image u) h
    obtain ⟨e₂⟩ := G.nonempty_gridHomology_equiv_pieceHomology k (fun _ => 1)
      (Finset.univ.image u) hS (d + T.1.card) (s + ∑ i ∈ T.1, Pi.single (G.comp i) 1)
    exact ⟨e₁.trans e₂.symm⟩
  exact ⟨e₀.trans (e.trans (LinearEquiv.piCongrRight fun T => (hfib T).some))⟩

end Marking

section MarkingField

open MonomialGenerators SubquotientHomology

variable (G : Diagram n) (k : Type*) [Field k] [CharP k 2]

/-- **The hat version does not depend on the marking**, over a field of characteristic two.  If
the set `Z` of variables set to zero contains the column `z`, and the column `j ∉ Z` lies on the
component of `z`, then setting the variable of `j` to zero in place of that of `z` gives
isomorphic homology groups in every bidegree. -/
theorem nonempty_gridHomology_linearEquiv_insert_erase (Z : Finset (Fin n)) (j z : Fin n)
    (hj : j ∉ Z) (hz : z ∈ Z) (hcomp : G.comp z = G.comp j) (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.gridHomology k (fun _ => 1) Z d s ≃ₗ[k]
      G.gridHomology k (fun _ => 1) (insert j (Z.erase z)) d s) := by
  classical
  have hS : IsSignFunction k (fun _ : EmptyRectB n => (1 : ℤˣ)) :=
    isSignFunction_of_two_eq_zero CharTwo.two_eq_zero _
  have hfin : ∀ (W : Finset (Fin n)) (d : ℤ) (s : G.Component → ℚ),
      Module.Finite k (G.blockedHomology k (fun _ => 1) W d s) := by
    intro W d s
    rw [← G.gridHomology_eq k _ W hS]
    exact G.finite_gridHomology k _ W d s
  have hzj : z ≠ j := fun h => hj (h ▸ hz)
  have hz' : z ∉ insert j (Z.erase z) := by
    rw [Finset.mem_insert, not_or]
    exact ⟨hzj, Finset.notMem_erase z Z⟩
  have hj' : j ∈ insert j (Z.erase z) := Finset.mem_insert_self _ _
  have hins : insert z (insert j (Z.erase z)) = insert j Z := by
    rw [Finset.insert_comm, Finset.insert_erase hz]
  -- the dimensions along the ray through `(d, s)` in the direction `(1, e)`
  let a : ℕ → ℕ := fun N => Module.finrank k
    (G.blockedHomology k (fun _ => 1) Z (d + N) (s + (N : ℚ) • Pi.single (G.comp j) 1))
  let b : ℕ → ℕ := fun N => Module.finrank k
    (G.blockedHomology k (fun _ => 1) (insert j (Z.erase z)) (d + N)
      (s + (N : ℚ) • Pi.single (G.comp j) 1))
  have hdeg : ∀ N : ℕ, (d + (N : ℤ) + 1 = d + ((N + 1 : ℕ) : ℤ)) ∧
      (s + (N : ℚ) • (Pi.single (G.comp j) 1 : G.Component → ℚ) + Pi.single (G.comp j) 1 =
        s + ((N + 1 : ℕ) : ℚ) • Pi.single (G.comp j) 1) := by
    intro N
    refine ⟨by push_cast; ring, ?_⟩
    push_cast
    rw [add_smul, one_smul, add_assoc]
  have hkey : ∀ N, a N + a (N + 1) = b N + b (N + 1) := by
    intro N
    obtain ⟨e₁⟩ := G.nonempty_blockedHomology_prod_equiv_insert k Z j z hj hz hcomp (d + N)
      (s + (N : ℚ) • Pi.single (G.comp j) 1)
    obtain ⟨e₂⟩ := G.nonempty_blockedHomology_prod_equiv_insert k (insert j (Z.erase z)) z j
      hz' hj' hcomp.symm (d + N) (s + (N : ℚ) • Pi.single (G.comp j) 1)
    rw [hins, hcomp] at e₂
    rw [(hdeg N).1, (hdeg N).2] at e₁ e₂
    have h1 := (e₁.trans e₂.symm).finrank_eq
    rwa [Module.finrank_prod, Module.finrank_prod] at h1
  -- far along the ray there are no generators
  obtain ⟨B, hB⟩ := (Finset.univ.image fun x : Equiv.Perm (Fin n) =>
    G.alexander x (G.comp j)).exists_le
  have hvanish : ∀ (W : Finset (Fin n)) (N : ℕ), B - s (G.comp j) < N →
      Module.finrank k (G.blockedHomology k (fun _ => 1) W (d + N)
        (s + (N : ℚ) • Pi.single (G.comp j) 1)) = 0 := by
    intro W N hN
    have hsub := G.blockedHomology_subsingleton_of_forall_ne k (fun _ => 1) W (d + N)
      (s + (N : ℚ) • Pi.single (G.comp j) 1) (fun g _ hg => by
        have h1 := congrFun (congrArg Prod.snd hg) (G.comp j)
        have h2 := hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ g.1))
        have h3 : (0 : ℚ) ≤ ∑ i ∈ G.columns (G.comp j), (g.2 i : ℚ) :=
          Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
        simp only [generatorDegree, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one] at h1
        linarith)
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B - s (G.comp j))
  have hind : ∀ M N : ℕ, N₀ ≤ N + M → a N = b N := by
    intro M
    induction M with
    | zero =>
      intro N hN
      have hlt : B - s (G.comp j) < N := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
      change Module.finrank k _ = Module.finrank k _
      rw [hvanish Z N hlt, hvanish (insert j (Z.erase z)) N hlt]
    | succ M ih =>
      intro N hN
      have h1 := ih (N + 1) (by omega)
      have h2 := hkey N
      omega
  have h0 := hind N₀ 0 (by omega)
  have h0' : Module.finrank k (G.blockedHomology k (fun _ => 1) Z d s) =
      Module.finrank k (G.blockedHomology k (fun _ => 1) (insert j (Z.erase z)) d s) := by
    have h1 : Module.finrank k (G.blockedHomology k (fun _ => 1) Z (d + ((0 : ℕ) : ℤ))
        (s + ((0 : ℕ) : ℚ) • Pi.single (G.comp j) 1)) =
        Module.finrank k (G.blockedHomology k (fun _ => 1) (insert j (Z.erase z))
          (d + ((0 : ℕ) : ℤ)) (s + ((0 : ℕ) : ℚ) • Pi.single (G.comp j) 1)) := h0
    have hd0 : d + ((0 : ℕ) : ℤ) = d := by simp
    have hs0 : s + ((0 : ℕ) : ℚ) • (Pi.single (G.comp j) 1 : G.Component → ℚ) = s := by simp
    rwa [hd0, hs0] at h1
  rw [G.gridHomology_eq k _ Z hS, G.gridHomology_eq k _ (insert j (Z.erase z)) hS]
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq h0'

end MarkingField

end Diagram

/-! ### Boundaries modulo all the variables and modulo one of them -/

section Reduction

variable {σ ι k : Type*} [CommRing k]

/-- Multiplication by a variable outside `T` is injective modulo the ideal generated by the
variables of `T`. -/
theorem mem_span_X_image_of_X_mul_mem {T : Set σ} {j : σ} (hj : j ∉ T) {p : MvPolynomial σ k}
    (h : MvPolynomial.X j * p ∈ Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' T)) :
    p ∈ Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' T) := by
  classical
  rw [MvPolynomial.mem_ideal_span_X_image] at h ⊢
  intro m hm
  have hm' : Finsupp.single j 1 + m ∈ (MvPolynomial.X j * p).support := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X_mul]
    exact MvPolynomial.mem_support_iff.1 hm
  obtain ⟨t, ht, hne⟩ := h _ hm'
  refine ⟨t, ht, ?_⟩
  have htj : j ≠ t := fun h' => hj (h' ▸ ht)
  rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne' htj, zero_add] at hne

/-- The part of a polynomial of the ideal generated by the variables of `T` and `U_j` that is
not divisible by `U_j` lies in the ideal generated by the variables of `T`. -/
theorem modMonomial_single_mem_span_X_image {T : Set σ} (j : σ) {p : MvPolynomial σ k}
    (h : p ∈ Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' insert j T)) :
    p.modMonomial (Finsupp.single j 1) ∈
      Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' T) := by
  classical
  rw [MvPolynomial.mem_ideal_span_X_image] at h ⊢
  intro m hm
  have hle : ¬ Finsupp.single j 1 ≤ m := fun hle => by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_modMonomial_of_le _ hle] at hm
    exact hm rfl
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_modMonomial_of_not_le _ hle,
    ← MvPolynomial.mem_support_iff] at hm
  obtain ⟨t, ht, hne⟩ := h m hm
  rcases ht with rfl | ht
  · exfalso
    apply hle
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 hne
  · exact ⟨t, ht, hne⟩

/-- A chain whose coefficients lie in the ideal generated by the variables of `T` and `U_j`
differs from `U_j` times its coefficientwise quotient by `U_j` by a chain whose coefficients lie
in the ideal generated by the variables of `T`. -/
theorem sub_X_smul_mapRange_divMonomial_mem {T : Set σ} (j : σ)
    {c : ι →₀ MvPolynomial σ k}
    (hc : c ∈ Finsupp.submodule fun _ : ι =>
      Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' insert j T)) :
    c - (MvPolynomial.X j : MvPolynomial σ k) •
        c.mapRange (fun p => p.divMonomial (Finsupp.single j 1))
          (MvPolynomial.zero_divMonomial _) ∈
      Finsupp.submodule fun _ : ι =>
        Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' T) := by
  rw [Finsupp.mem_submodule_iff] at hc ⊢
  intro x
  have h1 : (c - (MvPolynomial.X j : MvPolynomial σ k) •
      c.mapRange (fun p => p.divMonomial (Finsupp.single j 1))
        (MvPolynomial.zero_divMonomial _)) x = (c x).modMonomial (Finsupp.single j 1) := by
    rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
      sub_eq_iff_eq_add, add_comm]
    exact (MvPolynomial.divMonomial_add_modMonomial_single _ _).symm
  rw [h1]
  exact modMonomial_single_mem_span_X_image j (hc x)

/-- A linear map between free modules preserves the chains whose coefficients lie in a given
ideal. -/
theorem map_mem_submodule_ideal {R ι' : Type*} [CommRing R] (I : Ideal R)
    (H : (ι →₀ R) →ₗ[R] (ι' →₀ R)) {c : ι →₀ R} (hc : c ∈ Finsupp.submodule fun _ : ι => I) :
    H c ∈ Finsupp.submodule fun _ : ι' => I := by
  classical
  rw [Finsupp.mem_submodule_iff] at hc ⊢
  intro y
  have hsum : c = c.sum fun x p => p • Finsupp.single x (1 : R) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsum, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Ideal.sum_mem _ fun x _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (hc x)

variable (d : (ι →₀ MvPolynomial σ k) →ₗ[MvPolynomial σ k] (ι →₀ MvPolynomial σ k))

/-- **Removing one variable.**  Let `d` be a differential on chains with polynomial coefficients
and let the variables `U_j` and `U_i` be homotopic, with `i` in `T` and `j` outside.  If the
differential of `z` has its coefficients in the ideal of the variables of `T` and `z` is a
boundary up to a chain with coefficients in the ideal of the variables of `T` and `U_j`, then
`z` is a boundary up to a chain with coefficients in the ideal of the variables of `T`. -/
theorem exists_sub_mem_of_insert (hd : ∀ c, d (d c) = 0) {T : Set σ} {i j : σ} (hi : i ∈ T)
    (hj : j ∉ T)
    (H : (ι →₀ MvPolynomial σ k) →ₗ[MvPolynomial σ k] (ι →₀ MvPolynomial σ k))
    (hH : ∀ c, d (H c) + H (d c) =
      ((MvPolynomial.X j : MvPolynomial σ k) - MvPolynomial.X i) • c)
    {z : ι →₀ MvPolynomial σ k}
    (hz : d z ∈ Finsupp.submodule fun _ : ι =>
      Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' T))
    (hb : ∃ w, z - d w ∈ Finsupp.submodule fun _ : ι =>
      Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' insert j T)) :
    ∃ w, z - d w ∈ Finsupp.submodule fun _ : ι =>
      Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' T) := by
  obtain ⟨w, hw⟩ := hb
  have ht := sub_X_smul_mapRange_divMonomial_mem j hw
  set v := (z - d w).mapRange (fun p => p.divMonomial (Finsupp.single j 1))
    (MvPolynomial.zero_divMonomial _) with hv
  set N := Finsupp.submodule fun _ : ι =>
    Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' T) with hN
  have hdv : d v ∈ N := by
    have h1 : (MvPolynomial.X j : MvPolynomial σ k) • d v ∈ N := by
      have h2 : (MvPolynomial.X j : MvPolynomial σ k) • d v =
          d z - d (z - d w - (MvPolynomial.X j : MvPolynomial σ k) • v) := by
        rw [map_sub, map_sub, hd, map_smul]
        abel
      rw [h2]
      exact N.sub_mem hz (map_mem_submodule_ideal _ d ht)
    rw [hN, Finsupp.mem_submodule_iff] at h1 ⊢
    intro x
    have h3 := h1 x
    rw [Finsupp.smul_apply, smul_eq_mul] at h3
    exact mem_span_X_image_of_X_mul_mem hj h3
  have hXi : (MvPolynomial.X i : MvPolynomial σ k) • v ∈ N := by
    rw [hN, Finsupp.mem_submodule_iff]
    intro x
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  refine ⟨w + H v, ?_⟩
  have h4 : z - d (w + H v) = (z - d w - (MvPolynomial.X j : MvPolynomial σ k) • v) +
      H (d v) + (MvPolynomial.X i : MvPolynomial σ k) • v := by
    have h5 := hH v
    rw [sub_smul] at h5
    rw [map_add]
    have h6 : d (H v) = (MvPolynomial.X j : MvPolynomial σ k) • v -
        (MvPolynomial.X i : MvPolynomial σ k) • v - H (d v) := by
      rw [← h5]
      abel
    rw [h6]
    abel
  rw [h4]
  exact N.add_mem (N.add_mem ht (map_mem_submodule_ideal _ H hdv)) hXi

/-- **Boundaries modulo all the variables and modulo one of them.**  Let `d` be a differential
on chains with coefficients in a polynomial ring in finitely many variables, and suppose that
every variable `U_j` is homotopic to the variable `U_i`.  If the differential of a chain `z` is
a multiple of `U_i` and `z` differs from a boundary by a chain whose coefficients have no
constant term, then `z` differs from a boundary by a multiple of `U_i`.

The variables are removed one at a time (`Grid.exists_sub_mem_of_insert`). -/
theorem exists_sub_eq_X_smul_of_homotopic [Finite σ] (hd : ∀ c, d (d c) = 0) (i : σ)
    (hH : ∀ j, ∃ H : (ι →₀ MvPolynomial σ k) →ₗ[MvPolynomial σ k] (ι →₀ MvPolynomial σ k),
      ∀ c, d (H c) + H (d c) = ((MvPolynomial.X j : MvPolynomial σ k) - MvPolynomial.X i) • c)
    {z : ι →₀ MvPolynomial σ k}
    (hz : ∃ f, d z = (MvPolynomial.X i : MvPolynomial σ k) • f)
    (hb : ∃ w, ∀ x, MvPolynomial.constantCoeff ((z - d w) x) = 0) :
    ∃ e f, z - d e = (MvPolynomial.X i : MvPolynomial σ k) • f := by
  classical
  have hzi : d z ∈ Finsupp.submodule fun _ : ι =>
      Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' {i}) := by
    obtain ⟨f, hf⟩ := hz
    rw [hf, Finsupp.mem_submodule_iff]
    intro x
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl, rfl⟩)
  have key : ∀ S : Finset σ, ∀ z : ι →₀ MvPolynomial σ k,
      (d z ∈ Finsupp.submodule fun _ : ι =>
        Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' {i})) →
      (∃ w, z - d w ∈ Finsupp.submodule fun _ : ι =>
        Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' insert i (S : Set σ))) →
      ∃ w, z - d w ∈ Finsupp.submodule fun _ : ι =>
        Ideal.span ((MvPolynomial.X : σ → MvPolynomial σ k) '' {i}) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro z _ hb
      rwa [Finset.coe_empty, insert_empty_eq] at hb
    | insert j S hjS ih =>
      intro z hz hb
      by_cases hji : j = i
      · refine ih z hz ?_
        rwa [Finset.coe_insert, hji, Set.insert_eq_of_mem (Set.mem_insert i _)] at hb
      · obtain ⟨H, hH⟩ := hH j
        refine ih z hz (exists_sub_mem_of_insert d hd (Set.mem_insert i _) ?_ H hH ?_ ?_)
        · rintro (h | h)
          · exact hji h
          · exact hjS (Finset.mem_coe.1 h)
        · rw [Finsupp.mem_submodule_iff] at hz ⊢
          intro x
          exact Ideal.span_mono (Set.image_mono (Set.singleton_subset_iff.2
            (Set.mem_insert i _))) (hz x)
        · rwa [Finset.coe_insert, Set.insert_comm] at hb
  have hfin : Fintype σ := Fintype.ofFinite σ
  obtain ⟨w, hw⟩ := hb
  obtain ⟨e, he⟩ := key Finset.univ z hzi ⟨w, by
    rw [Finsupp.mem_submodule_iff]
    intro x
    rw [MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 hm (hw x)
    obtain ⟨t, ht⟩ := Finsupp.ne_iff.1 hm0
    exact ⟨t, by simp, ht⟩⟩
  refine ⟨e, (z - d e).mapRange (fun p => p.divMonomial (Finsupp.single i 1))
    (MvPolynomial.zero_divMonomial _), ?_⟩
  have h1 := sub_X_smul_mapRange_divMonomial_mem (T := (∅ : Set σ)) i (c := z - d e) (by
    rwa [insert_empty_eq])
  rw [Finsupp.mem_submodule_iff] at h1
  rw [← sub_eq_zero]
  ext x : 1
  have h2 := h1 x
  rwa [Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at h2

end Reduction

namespace Diagram

/-! ### The homotopy between two variables for the differential counting all rectangles -/

section FullComplex

variable (G : Diagram n) (k : Type*) [CommRing k]

/-- The operator on the grid complex counting the empty rectangles that contain the `X` of the
column `c`: the linear map over the polynomial ring sending a grid state `x` to the sum, over the
empty rectangles `r` starting at `x` that contain this `X`, of `U_1^{O_1(r)} ⋯ U_n^{O_n(r)} · y`,
where `y` is the state at which `r` ends. -/
noncomputable def markedDifferential (c : Fin n) :
    (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
      (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) :=
  Finsupp.linearCombination (MvPolynomial (Fin n) k) fun x =>
    ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
      r.rect.chain (c, G.X c) •
        (Finsupp.single r.tgt (G.chainMonomial k r.rect.chain) :
          Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)

/-- `Grid.Diagram.markedDifferential` on a multiple `p · x` of a grid state. -/
theorem markedDifferential_single (c : Fin n) (x : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) k) :
    G.markedDifferential k c (Finsupp.single x p) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        r.rect.chain (c, G.X c) •
          (Finsupp.single r.tgt (p * G.chainMonomial k r.rect.chain) :
            Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) := by
  unfold markedDifferential
  rw [Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [smul_comm, Finsupp.smul_single, smul_eq_mul]

/-- **The homotopy between two variables on the grid complex.**  When `2 = 0` in `k`, the
operator counting the empty rectangles that contain the `X` of the column `c` is a homotopy, for
the differential counting all empty rectangles, between multiplication by the variable of the `O`
in the row of that `X` and multiplication by the variable of the `O` in its column. -/
theorem differential_comp_markedDifferential_add (h2 : (2 : k) = 0) (c : Fin n) :
    G.differential k (fun _ => 1) ∘ₗ G.markedDifferential k c +
        G.markedDifferential k c ∘ₗ G.differential k (fun _ => 1) =
      ((MvPolynomial.X (G.O.symm (G.X c)) : MvPolynomial (Fin n) k) + MvPolynomial.X c) •
        LinearMap.id := by
  have hM : ∀ m : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k, m + m = 0 := by
    intro m
    have h2' : (2 : MvPolynomial (Fin n) k) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := k)) 2, h2, map_zero]
    rw [← two_smul (MvPolynomial (Fin n) k) m, h2', zero_smul]
  have hone : (((1 : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) = 1 := by simp
  have hn := G.two_le_of_column c
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply]
  rw [markedDifferential_single, map_sum, differential_single, map_sum,
    ← Finset.sum_add_distrib]
  have key := sum_juxt_of_add_self hM
    (fun ch z => ch (c, G.X c) •
      (Finsupp.single z (G.chainMonomial k ch) :
        Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)) x
  refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => ?_) (key.trans ?_)
  · rw [map_zsmul, differential_single, markedDifferential_single, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    simp only [chainMonomial_juxt, hone, one_mul]
    rw [juxt, Pi.add_apply, add_smul]
  · simp only [hAnnulus_finRotate_apply hn, vAnnulus_finRotate_apply hn,
      G.chainMonomial_hAnnulus k hn, G.chainMonomial_vAnnulus k hn, Finset.sum_add_distrib]
    rw [Finset.sum_eq_single (G.X c), Finset.sum_eq_single c]
    · rw [if_pos rfl, if_pos rfl, one_smul, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_add]
    · intro i _ hi
      rw [if_neg (Ne.symm hi), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      rw [if_neg (Ne.symm hi), zero_smul]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The homotopies along a stretch of a component add up: on the grid complex, when `2 = 0` in
`k`, the variable of a column is homotopic to the variable of every column reached from it by
following the link. -/
theorem differential_comp_sum_markedDifferential_add (h2 : (2 : k) = 0) (j : Fin n) (t : ℕ) :
    G.differential k (fun _ => 1) ∘ₗ
          (∑ s ∈ Finset.range t, G.markedDifferential k ((G.next ^ (s + 1)) j)) +
        (∑ s ∈ Finset.range t, G.markedDifferential k ((G.next ^ (s + 1)) j)) ∘ₗ
          G.differential k (fun _ => 1) =
      ((MvPolynomial.X j : MvPolynomial (Fin n) k) + MvPolynomial.X ((G.next ^ t) j)) •
        LinearMap.id := by
  have h2' : ∀ p : MvPolynomial (Fin n) k, p + p = 0 := by
    intro p
    have h3 : (2 : MvPolynomial (Fin n) k) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := k)) 2, h2, map_zero]
    rw [← two_mul, h3, zero_mul]
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, LinearMap.comp_zero, LinearMap.zero_comp, add_zero,
      pow_zero, Equiv.Perm.one_apply, h2', zero_smul]
  | succ t ih =>
    have hnext : G.O.symm (G.X ((G.next ^ (t + 1)) j)) = (G.next ^ t) j := by
      rw [pow_succ', Equiv.Perm.mul_apply, G.next_apply, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]
    rw [Finset.sum_range_succ, LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, ih,
      differential_comp_markedDifferential_add G k h2, hnext, ← add_smul]
    congr 1
    rw [add_assoc, ← add_assoc (MvPolynomial.X ((G.next ^ t) j)), h2', zero_add]

/-- **The variables of one component are homotopic on the grid complex.**  When `2 = 0` in `k`
and the columns `i` and `j` lie on the same component, multiplication by `U_j` and by `U_i` are
homotopic for the differential counting all empty rectangles. -/
theorem exists_differential_homotopy (h2 : (2 : k) = 0) {i j : Fin n}
    (hcomp : G.comp i = G.comp j) :
    ∃ H : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      ∀ c, G.differential k (fun _ => 1) (H c) + H (G.differential k (fun _ => 1) c) =
        ((MvPolynomial.X j : MvPolynomial (Fin n) k) - MvPolynomial.X i) • c := by
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 hcomp.symm).exists_nat_pow_eq
  refine ⟨∑ s ∈ Finset.range t, G.markedDifferential k ((G.next ^ (s + 1)) j), fun c => ?_⟩
  have h := LinearMap.congr_fun (G.differential_comp_sum_markedDifferential_add k h2 j t) c
  have hneg : -(MvPolynomial.X i : MvPolynomial (Fin n) k) = MvPolynomial.X i := by
    have h3 : (2 : MvPolynomial (Fin n) k) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := k)) 2, h2, map_zero]
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h3, zero_mul]
  rw [ht] at h
  rw [sub_eq_add_neg, hneg]
  exact h

/-- **Boundaries modulo all the variables and modulo one of them, for a knot.**  Let `G` be a
grid diagram of a knot and let `2 = 0` in `k`.  If the differential of a chain `z` of the grid
complex is a multiple of the variable `U_i` and `z` differs from a boundary by a chain whose
coefficients have no constant term, then `z` differs from a boundary by a multiple of `U_i`. -/
theorem exists_sub_differential_eq_X_smul (h2 : (2 : k) = 0) (hG : ∀ j j', G.comp j = G.comp j')
    (i : Fin n) {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k}
    (hz : ∃ f, G.differential k (fun _ => 1) z = (MvPolynomial.X i : MvPolynomial (Fin n) k) • f)
    (hb : ∃ w, ∀ x,
      MvPolynomial.constantCoeff ((z - G.differential k (fun _ => 1) w) x) = 0) :
    ∃ e f, z - G.differential k (fun _ => 1) e =
      (MvPolynomial.X i : MvPolynomial (Fin n) k) • f :=
  exists_sub_eq_X_smul_of_homotopic (G.differential k fun _ => 1)
    (fun c => LinearMap.congr_fun
      (G.differential_comp_differential_of_two_eq_zero k h2 fun _ => 1) c)
    i (fun j => G.exists_differential_homotopy k h2 (hG i j)) hz hb

end FullComplex

end Diagram

end Grid
