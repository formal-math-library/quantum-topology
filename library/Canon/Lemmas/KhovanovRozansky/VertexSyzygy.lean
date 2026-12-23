import Canon.Lemmas.KhovanovRozansky.ElementarySyzygy
import Canon.Lemmas.KhovanovRozansky.MOYUnknot
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Relations between the differences `σ_i(out) - σ_i(in)` at a vertex of a MOY graph

The factorization `C_v` of a vertex `v` of a MOY graph depends on a choice of elements
`g_1, g_2, …` of the ring `R_v` with `w_v = ∑ g_i (σ_i(out) - σ_i(in))`. Two choices differ by a
relation `∑ c_i (σ_i(out) - σ_i(in)) = 0`, and over a ring of coefficients that contains the
rational numbers every such relation with homogeneous `c_i` is of the form `c = A σ` for a
skew-symmetric matrix `A` of homogeneous elements of `R_v`
(`MOYGraph.vertexDuplex.exists_skew_of_sum_mul_sigma`): the differences form a regular sequence
in the ring of all polynomials (`MOYGraph.vertexDuplex.exists_skew_sigmaOf`), the homogeneous
components of a matrix that gives a relation give it again, and the average over the
permutations of the variables of each edge maps the polynomials onto `R_v`. The homogeneous
components of the members of a choice are a choice
(`MOYGraph.vertexDuplex.exists_mem_evenGrading_of_sum_eq`).
-/

open Finset MvPolynomial

namespace MvPolynomial

/-- The component of weight `d` of the product with a polynomial that is homogeneous of weight
`e` is the product with the component of weight `d - e`. -/
theorem weightedHomogeneousComponent_mul_of_isWeightedHomogeneous {R σ M : Type*} [CommRing R]
    [AddCommGroup M] (w : σ → M) {p s : MvPolynomial σ R} {e : M}
    (hs : IsWeightedHomogeneous w s e) (d : M) :
    weightedHomogeneousComponent w d (p * s) = weightedHomogeneousComponent w (d - e) p * s := by
  classical
  ext x
  rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
  have hterm : ∀ y ∈ antidiagonal x, (if Finsupp.weight w x = d then coeff y.1 p * coeff y.2 s
      else 0) = coeff y.1 (weightedHomogeneousComponent w (d - e) p) * coeff y.2 s := by
    intro y hy
    rw [coeff_weightedHomogeneousComponent]
    by_cases hb : coeff y.2 s = 0
    · simp [hb]
    · have h1 : Finsupp.weight w x = Finsupp.weight w y.1 + e := by
        rw [← Finset.mem_antidiagonal.1 hy, map_add, hs hb]
      have h2 : Finsupp.weight w x = d ↔ Finsupp.weight w y.1 = d - e := by
        rw [h1, eq_sub_iff_add_eq]
      by_cases h3 : Finsupp.weight w x = d
      · rw [if_pos h3, if_pos (h2.1 h3)]
      · rw [if_neg h3, if_neg fun h => h3 (h2.2 h), zero_mul]
  rw [← Finset.sum_congr rfl hterm]
  by_cases h3 : Finsupp.weight w x = d
  · simp [h3]
  · simp [h3]

/-- The power sum of degree `m` is homogeneous of degree `2m`, every variable having degree
`2`. -/
theorem isWeightedHomogeneous_psum (σ : Type*) [Fintype σ] (R : Type*) [CommRing R] (m : ℕ) :
    IsWeightedHomogeneous (fun _ : σ => (2 : ℤ)) (psum σ R m) (2 * m) :=
  IsWeightedHomogeneous.sum _ _ _ fun x _ => by
    have h := (isWeightedHomogeneous_X R (fun _ : σ => (2 : ℤ)) x).pow m
    rwa [nsmul_eq_mul, mul_comm] at h

/-- Renaming the variables commutes with taking the component of a given weight, when all
variables have the same weight. -/
theorem rename_weightedHomogeneousComponent {R σ τ M : Type*} [CommRing R] [AddCommMonoid M]
    (f : σ → τ) (c d : M) (p : MvPolynomial σ R) :
    rename f (weightedHomogeneousComponent (fun _ : σ => c) d p) =
      weightedHomogeneousComponent (fun _ : τ => c) d (rename f p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial x a =>
    have hw : Finsupp.weight (fun _ : τ => c) (Finsupp.mapDomain f x) =
        Finsupp.weight (fun _ : σ => c) x := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply,
        Finsupp.sum_mapDomain_index (fun _ => zero_smul ℕ c) (fun _ _ _ => add_smul _ _ _)]
    by_cases h : Finsupp.weight (fun _ : σ => c) x = d
    · rw [(isWeightedHomogeneous_monomial _ x a h).weightedHomogeneousComponent_same,
        rename_monomial,
        (isWeightedHomogeneous_monomial _ _ a (hw.trans h)).weightedHomogeneousComponent_same]
    · rw [(isWeightedHomogeneous_monomial _ x a rfl).weightedHomogeneousComponent_ne d
          (fun h' => h h'.symm), map_zero, rename_monomial,
        (isWeightedHomogeneous_monomial _ _ a rfl).weightedHomogeneousComponent_ne
          d (fun h' => h (hw.symm.trans h'.symm))]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

end MvPolynomial

namespace MOYGraph.vertexDuplex

section Generic

variable (k : Type*) [CommRing k] {ι : Type} [Fintype ι] [DecidableEq ι] (out : ι → Bool)

/-- Relations between the differences `σ_i`, `1 ≤ i ≤ m`, of the elementary symmetric polynomials
in the variables marked `true` and in those marked `false`, when `m` is the number of the
variables with one of the two marks: they are given by skew-symmetric matrices. -/
theorem exists_skew_sigmaOf_aux (b₀ : Bool) (s : Finset ι)
    (hs : s = univ.filter fun x => out x = b₀) (m : ℕ) (hm : s.card = m)
    (c : Fin m → MvPolynomial ι k) (hc : ∑ i, c i * sigmaOf k out (i + 1) = 0) :
    ∃ B : Matrix (Fin m) (Fin m) (MvPolynomial ι k), B.transpose = -B ∧
      ∀ i, c i = ∑ j, B i j * sigmaOf k out (j + 1) := by
  subst hm
  have hmem : ∀ x ∈ s, out x = b₀ := by
    intro x hx
    rw [hs] at hx
    exact (Finset.mem_filter.1 hx).2
  have hes : ∀ j : ℕ, ∑ t ∈ powersetCard j s, ∏ x ∈ t, (X x : MvPolynomial ι k) =
      esymmOf k out b₀ j := fun j => by rw [hs]; rfl
  have hzinj : Function.Injective fun i : Fin s.card => (s.equivFin.symm i).1 :=
    fun i j h => s.equivFin.symm.injective (Subtype.ext h)
  have hzU : ∀ i : Fin s.card, (s.equivFin.symm i).1 ∉ univ.filter fun x => out x = !b₀ := by
    intro i hi
    have h1 : out (s.equivFin.symm i).1 = b₀ := hmem _ (s.equivFin.symm i).2
    have h2 : out (s.equivFin.symm i).1 = !b₀ := (Finset.mem_filter.1 hi).2
    rw [h1] at h2
    cases b₀ <;> simp at h2
  have hprod : ∏ i : Fin s.card, ElementarySyzygy.lin (k := k) (s.equivFin.symm i).1 =
      ∏ x ∈ s, ElementarySyzygy.lin x := by
    rw [← Finset.prod_coe_sort s]
    exact Fintype.prod_equiv s.equivFin.symm _ _ fun i => rfl
  have hdif : ∀ i, ElementarySyzygy.dif (k := k) (fun i : Fin s.card => (s.equivFin.symm i).1)
      (univ.filter fun x => out x = !b₀) i =
      esymmOf k out (!b₀) (i + 1) - esymmOf k out b₀ (i + 1) := by
    intro i
    rw [ElementarySyzygy.dif, hprod, Polynomial.coeff_sub, ElementarySyzygy.coeff_prod_lin,
      ElementarySyzygy.coeff_prod_lin, hes]
    rfl
  obtain ⟨ε, hεσ⟩ : ∃ ε : MvPolynomial ι k,
      ∀ i, ElementarySyzygy.dif (k := k) (fun i : Fin s.card => (s.equivFin.symm i).1)
        (univ.filter fun x => out x = !b₀) i = ε * sigmaOf k out (i + 1) := by
    cases b₀
    · exact ⟨1, fun i => by rw [hdif, one_mul]; rfl⟩
    · exact ⟨-1, fun i => by rw [hdif, sigmaOf]; simp⟩
  have hc' : c ⬝ᵥ ElementarySyzygy.dif (k := k) (fun i : Fin s.card => (s.equivFin.symm i).1)
      (univ.filter fun x => out x = !b₀) = 0 := by
    simp only [dotProduct, hεσ]
    rw [Finset.sum_congr rfl fun i _ => mul_left_comm (c i) ε _, ← Finset.mul_sum, hc, mul_zero]
  obtain ⟨B, hB, hcB⟩ := ElementarySyzygy.exists_skew_dif hzinj hzU c hc'
  refine ⟨ε • B, by rw [Matrix.transpose_smul, hB, smul_neg], fun i => ?_⟩
  rw [hcB]
  simp only [Matrix.mulVec, dotProduct, hεσ, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Every relation `∑ c_i σ_{i+1} = 0` between the differences of the elementary symmetric
polynomials in two sets of variables, up to the larger number of variables, has the form
`c = B σ` for a skew-symmetric matrix `B`. -/
theorem exists_skew_sigmaOf (c : Fin (lengthOf out) → MvPolynomial ι k)
    (hc : ∑ i, c i * sigmaOf k out (i + 1) = 0) :
    ∃ B : Matrix (Fin (lengthOf out)) (Fin (lengthOf out)) (MvPolynomial ι k),
      B.transpose = -B ∧ ∀ i, c i = ∑ j, B i j * sigmaOf k out (j + 1) := by
  rcases le_total (univ.filter fun x => out x = true).card
    (univ.filter fun x => out x = false).card with h | h
  · exact exists_skew_sigmaOf_aux k out false _ rfl _ (by rw [lengthOf, max_eq_right h]) c hc
  · exact exists_skew_sigmaOf_aux k out true _ rfl _ (by rw [lengthOf, max_eq_left h]) c hc

/-- A relation `∑ c_i σ_{i+1} = 0` with `c_i` homogeneous of degree `2(N - i)`, every variable
having degree `2`, has the form `c = B σ` for a skew-symmetric matrix `B` whose entry `B i j` is
homogeneous of degree `2(N - 1 - i - j)`. -/
theorem exists_skew_sigmaOf_of_isWeightedHomogeneous (N : ℤ)
    (c : Fin (lengthOf out) → MvPolynomial ι k)
    (hc : ∑ i, c i * sigmaOf k out (i + 1) = 0)
    (hdeg : ∀ i, IsWeightedHomogeneous (fun _ : ι => (2 : ℤ)) (c i) (2 * (N - (i : ℕ)))) :
    ∃ B : Matrix (Fin (lengthOf out)) (Fin (lengthOf out)) (MvPolynomial ι k),
      B.transpose = -B ∧
      (∀ i j, IsWeightedHomogeneous (fun _ : ι => (2 : ℤ)) (B i j)
        (2 * (N - 1 - (i : ℕ) - (j : ℕ)))) ∧
      ∀ i, c i = ∑ j, B i j * sigmaOf k out (j + 1) := by
  obtain ⟨B, hB, hcB⟩ := exists_skew_sigmaOf k out c hc
  refine ⟨Matrix.of fun i j => weightedHomogeneousComponent (fun _ : ι => (2 : ℤ))
    (2 * (N - 1 - (i : ℕ) - (j : ℕ))) (B i j), ?_, fun i j => ?_, fun i => ?_⟩
  · ext i j
    have h1 : B j i = -B i j := congrFun (congrFun hB i) j
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.of_apply, h1, map_neg,
      show (2 : ℤ) * (N - 1 - ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) =
        2 * (N - 1 - ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) by ring]
  · exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  · have h1 := (hdeg i).weightedHomogeneousComponent_same
    rw [← h1, hcB i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous _
      (isWeightedHomogeneous_sigmaOf k out (j + 1)), Matrix.of_apply]
    rw [show (2 : ℤ) * (N - ((i : ℕ) : ℤ)) - 2 * (((j : ℕ) + 1 : ℕ) : ℤ) =
      2 * (N - 1 - ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) by push_cast; ring]

end Generic

section Average

variable (k : Type*) [CommRing k] [Algebra ℚ k] {ι' : Type} [Fintype ι'] [DecidableEq ι']
  (m : ι' → ℕ)

/-- The average of a polynomial over the permutations of the variables inside the blocks. -/
noncomputable def blockAverage :
    MvPolynomial (Σ i, Fin (m i)) k →ₗ[k] MvPolynomial (Σ i, Fin (m i)) k :=
  algebraMap ℚ k (Fintype.card (∀ i, Equiv.Perm (Fin (m i))) : ℚ)⁻¹ •
    ∑ g : ∀ i, Equiv.Perm (Fin (m i)), (rename (Equiv.sigmaCongrRight g)).toLinearMap

/-- The average as a multiple of the sum over the permutations. -/
theorem blockAverage_apply (p : MvPolynomial (Σ i, Fin (m i)) k) :
    blockAverage k m p = algebraMap ℚ k (Fintype.card (∀ i, Equiv.Perm (Fin (m i))) : ℚ)⁻¹ •
      ∑ g : ∀ i, Equiv.Perm (Fin (m i)), rename (Equiv.sigmaCongrRight g) p := by
  simp [blockAverage]

/-- The average is symmetric in the variables of each block. -/
theorem blockAverage_mem (p : MvPolynomial (Σ i, Fin (m i)) k) :
    blockAverage k m p ∈ blockSymmetric k m := by
  refine mem_blockSymmetric_of_rename_eq fun h => ?_
  rw [blockAverage_apply, map_smul, map_sum]
  congr 1
  simp only [rename_rename]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  congr 1

/-- The average is linear over the polynomials that are symmetric in the variables of each
block. -/
theorem blockAverage_mul_of_mem {r : MvPolynomial (Σ i, Fin (m i)) k}
    (hr : r ∈ blockSymmetric k m) (p : MvPolynomial (Σ i, Fin (m i)) k) :
    blockAverage k m (p * r) = blockAverage k m p * r := by
  simp only [blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply] at hr
  simp only [blockAverage_apply, map_mul, hr, ← Finset.sum_mul, smul_mul_assoc]

/-- The average fixes the polynomials that are symmetric in the variables of each block. -/
theorem blockAverage_of_mem {r : MvPolynomial (Σ i, Fin (m i)) k}
    (hr : r ∈ blockSymmetric k m) : blockAverage k m r = r := by
  simp only [blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer, AlgHom.id_apply] at hr
  simp only [blockAverage_apply, hr, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), map_one, one_smul]

/-- The average of a homogeneous polynomial is homogeneous of the same degree. -/
theorem isWeightedHomogeneous_blockAverage {p : MvPolynomial (Σ i, Fin (m i)) k} {d : ℤ}
    (hp : IsWeightedHomogeneous (fun _ => (2 : ℤ)) p d) :
    IsWeightedHomogeneous (fun _ => (2 : ℤ)) (blockAverage k m p) d := by
  rw [blockAverage_apply]
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 (Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun g _ => (mem_weightedHomogeneousSubmodule _ _ _ _).2
      (isWeightedHomogeneous_rename hp)))

end Average

section Vertex

universe u

variable {n : ℕ} (Γ : MOYGraph n) (k : Type u) [CommRing k] [Algebra ℚ k] (v : Γ.V)

/-- Over a ring that contains the rational numbers, a relation `∑ c_i σ_{i+1} = 0` in the ring of
a vertex, with `c_i` homogeneous of degree `2(n - i)`, has the form `c = a σ` for a skew-symmetric
family `a` of homogeneous elements of the ring of the vertex. -/
theorem exists_skew_of_sum_mul_sigma (c : Fin (length Γ v) → Γ.vertexRing k v)
    (hc : ∑ i, c i * sigma Γ k v (i + 1) = 0)
    (hdeg : ∀ i : Fin (length Γ v),
      c i ∈ evenGrading (Γ.vertexRing k v) (2 * ((n : ℤ) - (i : ℕ)))) :
    ∃ a : Fin (length Γ v) → Fin (length Γ v) → Γ.vertexRing k v,
      (∀ i j, a j i = -a i j) ∧
      (∀ i j : Fin (length Γ v), a i j ∈ evenGrading (Γ.vertexRing k v)
        (2 * ((n : ℤ) - 1 - (i : ℕ) - (j : ℕ)))) ∧
      ∀ i, c i = ∑ j, a i j * sigma Γ k v (j + 1) := by
  classical
  have hc' : ∑ i : Fin (lengthOf (isOut Γ v)), (c i).1 * sigmaOf k (isOut Γ v) (i + 1) = 0 := by
    have h := congrArg Subtype.val hc
    rw [AddSubmonoidClass.coe_finsetSum] at h
    exact h
  obtain ⟨B, hB, hBdeg, hcB⟩ := exists_skew_sigmaOf_of_isWeightedHomogeneous k (isOut Γ v) n
    (fun i => (c i).1) hc' (fun i => (mem_weightedHomogeneousSubmodule _ _ _ _).1 (hdeg i))
  refine ⟨fun i j => ⟨blockAverage k _ (B i j), blockAverage_mem k _ _⟩, fun i j => ?_,
    fun i j => ?_, fun i => ?_⟩
  · apply Subtype.ext
    show blockAverage k _ (B j i) = -blockAverage k _ (B i j)
    rw [← map_neg]
    exact congrArg _ (congrFun (congrFun hB i) j)
  · exact (mem_weightedHomogeneousSubmodule _ _ _ _).2
      (isWeightedHomogeneous_blockAverage k _ (hBdeg i j))
  · apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have h := congrArg (blockAverage k _) (hcB i)
    rw [blockAverage_of_mem k _ (c i).2, map_sum] at h
    rw [h]
    exact Finset.sum_congr rfl fun j _ =>
      blockAverage_mul_of_mem k _ (sigma Γ k v (j + 1)).2 _

/-- The signed sum of the `N`-th powers is homogeneous of degree `2N`, every variable having
degree `2`. -/
theorem isWeightedHomogeneous_potentialOf (k : Type*) [CommRing k] {ι : Type} [Fintype ι]
    (out : ι → Bool) (N : ℕ) :
    IsWeightedHomogeneous (fun _ : ι => (2 : ℤ)) (potentialOf k out N) (2 * N) := by
  have key : ∀ b, IsWeightedHomogeneous (fun _ : ι => (2 : ℤ))
      (∑ x ∈ Finset.univ.filter (fun x => out x = b), (X x : MvPolynomial ι k) ^ N) (2 * N) :=
    fun b => IsWeightedHomogeneous.sum _ _ _ fun x _ => by
      have h := (isWeightedHomogeneous_X k (fun _ : ι => (2 : ℤ)) x).pow N
      rwa [nsmul_eq_mul, mul_comm] at h
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).1 (sub_mem
    ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (key true))
    ((mem_weightedHomogeneousSubmodule _ _ _ _).2 (key false)))

/-- The signed sum of the `N`-th powers of the variables is not zero, when there is a variable,
`N` is not zero and the ring of coefficients is not zero. -/
theorem potentialOf_ne_zero (k : Type*) [CommRing k] [Nontrivial k] {ι : Type} [Fintype ι]
    (out : ι → Bool) {N : ℕ} (hN : N ≠ 0) (x : ι) : potentialOf k out N ≠ 0 := by
  classical
  intro h
  have hc : ∀ y : ι, coeff (Finsupp.single x N) ((X y : MvPolynomial ι k) ^ N) =
      if y = x then 1 else 0 := fun y => by
    rw [X_pow_eq_monomial, coeff_monomial]
    exact if_congr (Finsupp.single_left_inj hN) rfl rfl
  have h1 := congrArg (coeff (Finsupp.single x N)) h
  rw [potentialOf, coeff_sub, coeff_sum, coeff_sum] at h1
  simp only [hc, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and,
    coeff_zero] at h1
  cases hx : out x <;> simp [hx] at h1

omit [Algebra ℚ k] in
/-- If the potential of a vertex is a combination `∑ c_i σ_{i+1}` with `c_i` homogeneous of a
degree `d_i` for which `d_i + 2(i + 1)` is not the degree `2(n + 1)` of the potential, for every
`i`, then the potential is zero. -/
theorem potential_eq_zero_of_sum_eq (d : Fin (length Γ v) → ℤ)
    (c : Fin (length Γ v) → Γ.vertexRing k v)
    (hc : ∑ i, c i * sigma Γ k v (i + 1) = potential Γ k v)
    (hdeg : ∀ i, c i ∈ evenGrading (Γ.vertexRing k v) (d i))
    (hd : ∀ i : Fin (length Γ v), 2 * ((n : ℤ) + 1) ≠ d i + 2 * (((i : ℕ) + 1 : ℕ) : ℤ)) :
    potential Γ k v = 0 := by
  apply Subtype.ext
  have h := congrArg Subtype.val hc
  rw [AddSubmonoidClass.coe_finsetSum] at h
  have hpot : IsWeightedHomogeneous (fun _ => (2 : ℤ)) (potential Γ k v).1
      (2 * ((n : ℤ) + 1)) := by
    have h1 := isWeightedHomogeneous_potentialOf k (isOut Γ v) (n + 1)
    rwa [Nat.cast_add, Nat.cast_one] at h1
  have h2 := congrArg (weightedHomogeneousComponent (fun _ => (2 : ℤ)) (2 * ((n : ℤ) + 1))) h
  rw [map_sum, hpot.weightedHomogeneousComponent_same] at h2
  rw [← h2]
  exact Finset.sum_eq_zero fun i _ =>
    IsWeightedHomogeneous.weightedHomogeneousComponent_ne _
      (((mem_weightedHomogeneousSubmodule _ _ _ _).1 (hdeg i)).mul
        (isWeightedHomogeneous_sigmaOf k (isOut Γ v) (i + 1))) (hd i)

omit [Algebra ℚ k] in
/-- If the potential of a vertex is `∑ g_i σ_{i+1}`, then it is also `∑ g'_i σ_{i+1}` for the
homogeneous components `g'_i` of degree `2(n - i)` of the `g_i`. -/
theorem exists_mem_evenGrading_of_sum_eq (g : Fin (length Γ v) → Γ.vertexRing k v)
    (hg : ∑ i, g i * sigma Γ k v (i + 1) = potential Γ k v) :
    ∃ g' : Fin (length Γ v) → Γ.vertexRing k v,
      (∀ i : Fin (length Γ v),
        g' i ∈ evenGrading (Γ.vertexRing k v) (2 * ((n : ℤ) - (i : ℕ)))) ∧
        ∑ i, g' i * sigma Γ k v (i + 1) = potential Γ k v := by
  refine ⟨fun i => ⟨weightedHomogeneousComponent (fun _ => (2 : ℤ)) (2 * ((n : ℤ) - (i : ℕ)))
    (g i).1, mem_blockSymmetric_of_rename_eq fun φ => ?_⟩, fun i => ?_, ?_⟩
  · rw [rename_weightedHomogeneousComponent]
    have h := (g i).2
    simp only [vertexRing, blockSymmetric, Algebra.mem_iInf, AlgHom.mem_equalizer,
      AlgHom.id_apply] at h
    rw [h φ]
  · exact (mem_weightedHomogeneousSubmodule _ _ _ _).2
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  · apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    have h := congrArg Subtype.val hg
    rw [AddSubmonoidClass.coe_finsetSum] at h
    have hpot : IsWeightedHomogeneous (fun _ => (2 : ℤ)) (potential Γ k v).1
        (2 * ((n : ℤ) + 1)) := by
      have h1 := isWeightedHomogeneous_potentialOf k (isOut Γ v) (n + 1)
      rwa [Nat.cast_add, Nat.cast_one] at h1
    have h2 := congrArg (weightedHomogeneousComponent (fun _ => (2 : ℤ)) (2 * ((n : ℤ) + 1))) h
    rw [map_sum, hpot.weightedHomogeneousComponent_same] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    show weightedHomogeneousComponent (fun _ => (2 : ℤ)) (2 * ((n : ℤ) - (i : ℕ))) (g i).1 *
      sigmaOf k (isOut Γ v) (i + 1) = weightedHomogeneousComponent (fun _ => (2 : ℤ))
        (2 * ((n : ℤ) + 1)) ((g i).1 * sigmaOf k (isOut Γ v) (i + 1))
    rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous _
      (isWeightedHomogeneous_sigmaOf k (isOut Γ v) (i + 1)),
      show (2 : ℤ) * ((n : ℤ) + 1) - 2 * (((i : ℕ) + 1 : ℕ) : ℤ) =
        2 * ((n : ℤ) - ((i : ℕ) : ℤ)) by push_cast; ring]

end Vertex

end MOYGraph.vertexDuplex
