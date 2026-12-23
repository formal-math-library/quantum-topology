/-
Graded modules without torsion over a polynomial ring in one variable.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.QuotSMulTop

/-!
# Graded modules over a polynomial ring

Let a module over the polynomials in one variable be graded by a group, the variable being
homogeneous and acting without torsion.  If no homogeneous vector is divisible by all powers of the
variable for reasons of degree, then the module is free, and every set of homogeneous generators
contains a basis.

## Main results

* `FurtherNotions.GradedFree.linearIndependent_of_mod_X`: vectors that are independent modulo the
  variable are independent over the polynomials.
* `FurtherNotions.GradedFree.exists_basis`: homogeneous generators contain a basis.
* `FurtherNotions.GradedFree.exists_eq_bot_of_finite`: the degrees of a finitely generated module are
  bounded below.
* `FurtherNotions.GradedFree.finite_quotSMulTop_iff`: a basis is finite exactly when the value of the
  module at zero has finite dimension.
-/

namespace FurtherNotions.GradedFree

open Polynomial

universe u

variable {K : Type*} {M : Type u} [Field K] [AddCommGroup M] [Module K M] [Module K[X] M]
  [IsScalarTower K K[X] M]

/-- A polynomial acts by its constant term, up to a multiple of the variable. -/
theorem smul_eq_X_smul_add (p : K[X]) (u : M) :
    p • u = (X : K[X]) • divX p • u + p.coeff 0 • u := by
  conv_lhs => rw [← X_mul_divX_add p]
  rw [add_smul, mul_smul]
  exact congrArg _ (algebraMap_smul K[X] (p.coeff 0) u)

/-- A combination of vectors is the one with the constant terms of its coefficients, up to a
multiple of the variable. -/
theorem linearCombination_eq {ι : Type*} (b : ι → M) (l : ι →₀ K[X]) :
    Finsupp.linearCombination K[X] b l =
      (X : K[X]) • Finsupp.linearCombination K[X] b (l.mapRange divX divX_zero) +
        Finsupp.linearCombination K b (l.mapRange (coeff · 0) (coeff_zero 0)) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp),
    Finsupp.sum_mapRange_index (by simp), Finsupp.smul_sum, ← Finsupp.sum_add]
  exact Finsupp.sum_congr fun i _ => smul_eq_X_smul_add _ _

/-- Vectors that are independent modulo the variable are independent over the polynomials, if the
variable acts without torsion. -/
theorem linearIndependent_of_mod_X {ι : Type*} {b : ι → M}
    (htf : ∀ u : M, (X : K[X]) • u = 0 → u = 0)
    (hb : ∀ (c : ι →₀ K) (u : M), Finsupp.linearCombination K b c = (X : K[X]) • u → c = 0) :
    LinearIndependent K[X] b := by
  rw [linearIndependent_iff]
  suffices ∀ n (l : ι →₀ K[X]), Finsupp.linearCombination K[X] b l = 0 → ∀ i, (l i).coeff n = 0 from
    fun l hl => Finsupp.ext fun i => Polynomial.ext fun n => this n l hl i
  have zero : ∀ l : ι →₀ K[X], Finsupp.linearCombination K[X] b l = 0 →
      l.mapRange (coeff · 0) (coeff_zero 0) = 0 := fun l hl =>
    hb _ (-Finsupp.linearCombination K[X] b (l.mapRange divX divX_zero)) <| by
      rw [linearCombination_eq, add_eq_zero_iff_eq_neg'] at hl
      rw [hl, smul_neg]
  intro n
  induction n with
  | zero => exact fun l hl i => DFunLike.congr_fun (zero l hl) i
  | succ n ih =>
    intro l hl i
    have h := hl
    rw [linearCombination_eq, zero l hl, map_zero, add_zero] at h
    simpa [coeff_divX] using ih _ (htf _ h) i

omit [IsScalarTower K K[X] M] in
/-- The parts of a multiple by the variable. -/
theorem decompose_X_smul {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {𝓜 : Γ → Submodule K M}
    [DirectSum.Decomposition 𝓜] {γ : Γ} (hX : ∀ i, ∀ u ∈ 𝓜 i, (X : K[X]) • u ∈ 𝓜 (i + γ)) (u : M)
    (i : Γ) : (DirectSum.decompose 𝓜 ((X : K[X]) • u) i : M) =
      (X : K[X]) • (DirectSum.decompose 𝓜 u (i - γ) : M) := by
  induction u using DirectSum.Decomposition.inductionOn 𝓜 with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | @homogeneous j u =>
    by_cases h : j = i - γ
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝓜 u.2, DirectSum.decompose_of_mem_same 𝓜]
      simpa using hX _ _ u.2
    · rw [DirectSum.decompose_of_mem_ne 𝓜 u.2 h, DirectSum.decompose_of_mem_ne 𝓜 (hX _ _ u.2),
        smul_zero]
      exact fun e => h (eq_sub_of_add_eq e)

/-- **A graded module without torsion is free.**  The variable has degree `γ`, and there is nothing
in the degrees `i - n • γ` for large `n`.  Then homogeneous generators contain a basis. -/
theorem exists_basis {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {𝓜 : Γ → Submodule K M}
    (h𝓜 : DirectSum.IsInternal 𝓜) {γ : Γ} (hX : ∀ i, ∀ u ∈ 𝓜 i, (X : K[X]) • u ∈ 𝓜 (i + γ))
    (htf : ∀ u : M, (X : K[X]) • u = 0 → u = 0) (hbdd : ∀ i, ∃ n : ℕ, 𝓜 (i - n • γ) = ⊥)
    {H : Set M} (hH : ∀ u ∈ H, ∃ i, u ∈ 𝓜 i) (hspan : Submodule.span K[X] H = ⊤) :
    ∃ (ι : Type u) (b : Module.Basis ι K[X] M), ∀ j, b j ∈ H := by
  classical
  let := h𝓜.chooseDecomposition
  let D : Submodule K M := LinearMap.range ((LinearMap.lsmul K[X] M X).restrictScalars K)
  have hD : ∀ u, (X : K[X]) • u ∈ D := fun u => ⟨u, rfl⟩
  -- choose generators that are a basis modulo the variable
  obtain ⟨Q, hQ, hQs, hQi⟩ := exists_linearIndependent K (D.mkQ '' H)
  have hQt : Submodule.span K Q = ⊤ := by
    rw [hQs, ← Submodule.map_span, Submodule.map_mkQ_eq_top, eq_top_iff]
    rintro u -
    have hu : u ∈ Submodule.span K[X] H := hspan ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem u hu => exact Submodule.mem_sup_right (Submodule.subset_span hu)
    | zero => exact zero_mem _
    | add u w _ _ hu hw => exact add_mem hu hw
    | smul p u _ hu =>
      rw [smul_eq_X_smul_add]
      exact add_mem (Submodule.mem_sup_left (hD _)) (Submodule.smul_mem _ _ hu)
  choose f hf hfQ using hQ
  let b : Q → M := fun q => f q.2
  have hb : ∀ c : Q →₀ K, D.mkQ (Finsupp.linearCombination K b c) =
      Finsupp.linearCombination K (Subtype.val : Q → M ⧸ D) c := fun c => by
    rw [Finsupp.apply_linearCombination]
    exact congrArg (Finsupp.linearCombination K · c) (funext fun q => hfQ q.2)
  have hli : LinearIndependent K[X] b := linearIndependent_of_mod_X htf fun c u h =>
    linearIndependent_iff.1 hQi c <| by
      rw [← hb, h]
      exact (Submodule.Quotient.mk_eq_zero D).2 (hD u)
  -- they generate by induction on the degree
  let N : Submodule K M := (Submodule.span K[X] (Set.range b)).restrictScalars K
  have part_b : ∀ (c : Q →₀ K) i,
      (DirectSum.decompose 𝓜 (Finsupp.linearCombination K b c) i : M) ∈ N := fun c i => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simpa using add_mem hc hd
    | single q r =>
      obtain ⟨j, hj⟩ := hH _ (hf q.2)
      rw [Finsupp.linearCombination_single, DirectSum.decompose_smul]
      refine N.smul_mem r ?_
      by_cases h : j = i
      · subst h
        rw [DirectSum.decompose_of_mem_same 𝓜 hj]
        exact Submodule.subset_span ⟨q, rfl⟩
      · rw [DirectSum.decompose_of_mem_ne 𝓜 hj h]
        exact zero_mem N
  have key : ∀ (n : ℕ) i, 𝓜 (i - n • γ) = ⊥ → 𝓜 i ≤ N := fun n => by
    induction n with
    | zero => exact fun i hi => by simpa using hi.le.trans bot_le
    | succ n ih =>
      intro i hi u hu
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_iff_linearCombination K Q (D.mkQ u)).1
        (hQt ▸ Submodule.mem_top)
      obtain ⟨w, hw⟩ := (Submodule.Quotient.eq D).1 (hc.symm.trans (hb c).symm)
      change (X : K[X]) • w = _ at hw
      rw [succ_nsmul', ← sub_sub] at hi
      rw [← DirectSum.decompose_of_mem_same 𝓜 hu, eq_add_of_sub_eq' hw.symm,
        DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, decompose_X_smul hX]
      exact add_mem (part_b c i)
        (Submodule.smul_mem _ X (ih _ hi (DirectSum.decompose 𝓜 w (i - γ)).2))
  refine ⟨Q, .mk hli fun u _ => ?_, fun q => by simpa using hf q.2⟩
  rw [← DirectSum.sum_support_decompose 𝓜 u]
  exact sum_mem fun i _ => (hbdd i).elim fun n hn => key n i hn (DirectSum.decompose 𝓜 u i).2

omit [IsScalarTower K K[X] M] in
/-- The degree of a multiple by a power of the variable. -/
theorem X_pow_smul_mem {Γ : Type*} [AddMonoid Γ] {𝓜 : Γ → Submodule K M} {γ : Γ}
    (hX : ∀ i, ∀ u ∈ 𝓜 i, (X : K[X]) • u ∈ 𝓜 (i + γ)) {i : Γ} {u : M} (hu : u ∈ 𝓜 i) (n : ℕ) :
    (X ^ n : K[X]) • u ∈ 𝓜 (i + n • γ) := by
  induction n with
  | zero => simpa using hu
  | succ n ih => simpa [pow_succ', mul_smul, succ_nsmul, add_assoc] using hX _ _ ih

/-- The degrees of the terms of a homogeneous vector in a basis of homogeneous vectors. -/
theorem degree_of_coeff_ne_zero {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {𝓜 : Γ → Submodule K M} (h𝓜 : DirectSum.IsInternal 𝓜) {γ : Γ}
    (hX : ∀ i, ∀ u ∈ 𝓜 i, (X : K[X]) • u ∈ 𝓜 (i + γ)) {ι : Type*} (b : Module.Basis ι K[X] M)
    {deg : ι → Γ} (hb : ∀ j, b j ∈ 𝓜 (deg j)) {i : Γ} {u : M} (hu : u ∈ 𝓜 i) {j : ι} {n : ℕ}
    (h : (b.repr u j).coeff n ≠ 0) : deg j + n • γ = i := by
  classical
  let := h𝓜.chooseDecomposition
  suffices ∀ l : ι →₀ K[X], (b.repr (DirectSum.decompose 𝓜 (b.repr.symm l) i) j).coeff n =
      if deg j + n • γ = i then (l j).coeff n else 0 by
    have := this (b.repr u)
    rw [LinearEquiv.symm_apply_apply, DirectSum.decompose_of_mem_same 𝓜 hu] at this
    exact of_not_not fun hne => h (this.trans (if_neg hne))
  have add : ∀ l l' : ι →₀ K[X],
      (b.repr (DirectSum.decompose 𝓜 (b.repr.symm l) i) j).coeff n =
        (if deg j + n • γ = i then (l j).coeff n else 0) →
      (b.repr (DirectSum.decompose 𝓜 (b.repr.symm l') i) j).coeff n =
        (if deg j + n • γ = i then (l' j).coeff n else 0) →
      (b.repr (DirectSum.decompose 𝓜 (b.repr.symm (l + l')) i) j).coeff n =
        if deg j + n • γ = i then ((l + l') j).coeff n else 0 := fun l l' hl hl' => by
    simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      Finsupp.add_apply, coeff_add, hl, hl']
    split_ifs <;> simp
  intro l
  induction l using Finsupp.induction_linear with
  | zero => simp
  | add l l' hl hl' => exact add l l' hl hl'
  | single z p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact (Finsupp.single_add z p q).symm ▸ add _ _ hp hq
    | monomial e r =>
      have hm : b.repr.symm (Finsupp.single z (monomial e r)) ∈ 𝓜 (deg z + e • γ) := by
        have := (𝓜 (deg z + e • γ)).smul_mem r (X_pow_smul_mem hX (hb z) e)
        rwa [← smul_assoc, ← monomial_one_right_eq_X_pow, smul_monomial, smul_eq_mul, mul_one,
          ← b.repr_symm_single] at this
      have term (h : (Finsupp.single z (monomial e r) j).coeff n ≠ 0) :
          deg j + n • γ = deg z + e • γ := by
        obtain rfl : z = j := of_not_not fun hne => h (by simp [Ne.symm hne])
        rw [Finsupp.single_eq_same, coeff_monomial, ite_ne_right_iff] at h
        rw [h.1]
      by_cases hi : deg z + e • γ = i
      · subst hi
        rw [DirectSum.decompose_of_mem_same 𝓜 hm, LinearEquiv.apply_symm_apply]
        split_ifs with h
        · rfl
        · exact of_not_not fun hne => h (term hne)
      · rw [DirectSum.decompose_of_mem_ne 𝓜 hm hi, map_zero, Finsupp.zero_apply, coeff_zero]
        split_ifs with h
        · exact of_not_not fun hne => hi ((term (Ne.symm hne)).symm.trans h)
        · rfl

/-- If the variable has infinite order in the grading group, then a finitely generated module has
nothing in the degrees far below a given one. -/
theorem exists_eq_bot_of_finite {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] [Module.Finite K[X] M]
    {𝓜 : Γ → Submodule K M} (h𝓜 : DirectSum.IsInternal 𝓜) {γ : Γ}
    (hγ : Function.Injective fun n : ℕ => n • γ)
    (hX : ∀ i, ∀ u ∈ 𝓜 i, (X : K[X]) • u ∈ 𝓜 (i + γ)) (i : Γ) : ∃ n : ℕ, 𝓜 (i - n • γ) = ⊥ := by
  classical
  let := h𝓜.chooseDecomposition
  obtain ⟨G, hG⟩ := Module.Finite.fg_top (R := K[X]) (M := M)
  obtain ⟨N, hN⟩ := (G.finite_toSet.biUnion fun g _ =>
    ((DirectSum.decompose 𝓜 g).support.finite_toSet.preimage
      ((sub_right_injective (b := i)).comp hγ).injOn)).bddAbove
  have key : ∀ u : M, ∀ n > N, (DirectSum.decompose 𝓜 u (i - n • γ) : M) = 0 := fun u => by
    have hu : u ∈ Submodule.span K[X] (G : Set M) := hG ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | zero => simp
    | add u w _ _ hu hw => exact fun n hn => by simp [hu n hn, hw n hn]
    | mem u hu =>
      intro n hn
      by_contra hne
      exact hn.not_ge (hN (Set.mem_biUnion hu (by simpa using hne)))
    | smul p u _ hu =>
      have hXe : ∀ e, ∀ n > N,
          (DirectSum.decompose 𝓜 ((X ^ e : K[X]) • u) (i - n • γ) : M) = 0 := fun e => by
        induction e with
        | zero => simpa using hu
        | succ e ih =>
          intro n hn
          rw [pow_succ', mul_smul, decompose_X_smul hX, sub_sub, ← succ_nsmul, ih _ (by omega),
            smul_zero]
      intro n hn
      induction p using Polynomial.induction_on' with
      | add p q hp hq => simp [add_smul, hp, hq]
      | monomial e r =>
        rw [← mul_one r, ← smul_eq_mul, ← smul_monomial, monomial_one_right_eq_X_pow, smul_assoc,
          DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul, hXe e n hn, smul_zero]
  exact ⟨N + 1, (Submodule.eq_bot_iff _).2 fun u hu =>
    (DirectSum.decompose_of_mem_same 𝓜 hu).symm.trans (key u _ N.lt_succ_self)⟩

/-- A basis is finite exactly when the value of the module at zero has finite dimension. -/
theorem finite_quotSMulTop_iff {ι : Type*} (b : Module.Basis ι K[X] M) :
    Module.Finite K (QuotSMulTop (X : K[X]) M) ↔ Finite ι := by
  let π : M →ₗ[K] QuotSMulTop (X : K[X]) M := (Submodule.mkQ _).restrictScalars K
  have hπ : ∀ u, π u = 0 ↔ ∃ w, (X : K[X]) • w = u := fun u => by
    simp [π, Submodule.mem_smul_pointwise_iff_exists]
  have hli : LinearIndependent K (π ∘ b) := linearIndependent_iff.2 fun l hl => by
    rw [← Finsupp.apply_linearCombination, hπ] at hl
    obtain ⟨w, hw⟩ := hl
    have hC : Finsupp.linearCombination K b l =
        Finsupp.linearCombination K[X] b (l.mapRange C C_0) := by
      rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (by simp)]
      exact Finsupp.sum_congr fun j _ => (algebraMap_smul K[X] (l j) (b j)).symm
    have := congrArg b.repr (hw.trans hC)
    rw [map_smul, b.repr_linearCombination] at this
    exact Finsupp.ext fun j => by
      simpa using (congrArg (coeff · 0) (DFunLike.congr_fun this j)).symm
  have hs : ⊤ ≤ Submodule.span K (Set.range (π ∘ b)) := fun u _ => by
    obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective _ u
    change π u ∈ _
    rw [← b.linearCombination_repr u, linearCombination_eq, map_add, (hπ _).2 ⟨_, rfl⟩, zero_add,
      Finsupp.apply_linearCombination, ← Finsupp.range_linearCombination]
    exact ⟨_, rfl⟩
  exact ⟨fun _ => Module.Finite.finite_basis (Module.Basis.mk hli hs),
    fun _ => Module.Finite.of_basis (Module.Basis.mk hli hs)⟩

end FurtherNotions.GradedFree
