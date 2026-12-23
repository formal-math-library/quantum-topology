import Canon.Lemmas.FoamCategories.Bending.DemazureChain
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Polynomials with coefficients symmetric in two blocks of variables

The bent square webs have a block of strands of one colour and a block of strands of the other.
This file collects what is needed about the polynomials with coefficients symmetric in both
blocks: they are closed under the residue operations, and a polynomial symmetric in all but the
first variable of a block is the value at that variable of one with coefficients symmetric in the
whole block.

## Main results

* `FoamCat.exists_eval_eq`: splitting off the first variable of a block.
-/

open Polynomial

namespace FoamCat

variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

/-- Kernels commute with ring homomorphisms. -/
theorem map_kernel (F : A[X]) (l : ℕ) : (kernel F l).map φ = kernel (F.map φ) l := by
  rw [kernel, kernel, map_divByMonic φ (monic_X_pow _)]
  simp

/-- Transfers commute with ring homomorphisms. -/
theorem map_transfer [Nontrivial B] {F G : A[X]} (hF : F.Monic) (hG : G.Monic) (h : A[X]) :
    (transfer F G h).map φ = transfer (F.map φ) (G.map φ) (h.map φ) := by
  rw [transfer_apply, transfer_apply, Polynomial.map_sum, hG.natDegree_map φ]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_monomial, map_res φ hF, Polynomial.map_mul, map_kernel]

variable {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]

/-- The exchange of two variables, as a ring homomorphism. -/
noncomputable def swapHom (p q : σ) : MvPolynomial σ k →+* MvPolynomial σ k :=
  (MvPolynomial.rename (Equiv.swap p q)).toRingHom

/-- The exchange sends a variable to the exchanged variable. -/
@[simp]
theorem swapHom_X (p q r : σ) :
    swapHom (k := k) p q (MvPolynomial.X r) = MvPolynomial.X (Equiv.swap p q r) :=
  MvPolynomial.rename_X _ _

/-- The exchanges of neighbours in the blocks `x 0, …, x (a - 1)` and `y 0, …, y (b - 1)` fix
the coefficients of the polynomial. -/
structure IsSymmetricCoeff (x y : ℕ → σ) (a b : ℕ) (P : (MvPolynomial σ k)[X]) : Prop where
  left : ∀ i, i + 1 < a → P.map (swapHom (x i) (x (i + 1))) = P
  right : ∀ i, i + 1 < b → P.map (swapHom (y i) (y (i + 1))) = P

/-- Two disjoint blocks of different variables. -/
structure IsBlockPair (x y : ℕ → σ) (a b : ℕ) : Prop where
  left : ∀ i < a, ∀ j < a, x i = x j → i = j
  right : ∀ i < b, ∀ j < b, y i = y j → i = j
  disjoint : ∀ i < a, ∀ j < b, x i ≠ y j

variable {x y : ℕ → σ} {a b : ℕ}

omit [DecidableEq σ] in
/-- Two blocks can be exchanged. -/
theorem IsBlockPair.symm (h : IsBlockPair x y a b) : IsBlockPair y x b a :=
  ⟨h.right, h.left, fun i hi j hj e => h.disjoint j hj i hi e.symm⟩

omit [DecidableEq σ] in
/-- The polynomial of a block does not change under an exchange of two of its neighbours. -/
theorem prod_swap_succ {M : Type*} [CommMonoid M] (f : ℕ → M) {i n : ℕ} (hi : i + 1 < n) :
    ∏ j ∈ Finset.range n, f (Equiv.swap i (i + 1) j) = ∏ j ∈ Finset.range n, f j := by
  refine Equiv.Perm.prod_comp (Equiv.swap i (i + 1)) (Finset.range n) f fun j hj => ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hc
  exact hj (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))

/-- An exchange of neighbours of a block fixes its polynomial. -/
theorem map_blockPoly_swap_self (hx : ∀ i < a, ∀ j < a, x i = x j → i = j) {i : ℕ}
    (hi : i + 1 < a) :
    (blockPoly (k := k) x a).map (swapHom (x i) (x (i + 1))) = blockPoly x a := by
  rw [blockPoly, Polynomial.map_prod]
  conv_rhs => rw [← prod_swap_succ _ hi]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Polynomial.map_sub, map_X, map_C, swapHom_X]
  have hj' := Finset.mem_range.1 hj
  congr 3
  rcases eq_or_ne j i with rfl | h1
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  rcases eq_or_ne j (i + 1) with rfl | h2
  · rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
    (fun e => h1 (hx j hj' i (by omega) e)) (fun e => h2 (hx j hj' (i + 1) hi e))]

/-- An exchange of neighbours of one block fixes the polynomial of the other. -/
theorem map_blockPoly_swap_other (h : IsBlockPair x y a b) {i : ℕ} (hi : i + 1 < a) :
    (blockPoly (k := k) y b).map (swapHom (x i) (x (i + 1))) = blockPoly y b := by
  rw [blockPoly, Polynomial.map_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  simp only [Polynomial.map_sub, map_X, map_C, swapHom_X]
  have hj' := Finset.mem_range.1 hj
  rw [Equiv.swap_apply_of_ne_of_ne (fun e => h.disjoint i (by omega) j hj' e.symm)
    (fun e => h.disjoint (i + 1) hi j hj' e.symm)]

namespace IsSymmetricCoeff

variable {P Q : (MvPolynomial σ k)[X]}

/-- Symmetry is symmetric in the two blocks. -/
theorem symm (hP : IsSymmetricCoeff x y a b P) : IsSymmetricCoeff y x b a P :=
  ⟨hP.right, hP.left⟩

/-- Products of polynomials with symmetric coefficients have symmetric coefficients. -/
theorem mul (hP : IsSymmetricCoeff x y a b P) (hQ : IsSymmetricCoeff x y a b Q) :
    IsSymmetricCoeff x y a b (P * Q) :=
  ⟨fun i hi => by rw [Polynomial.map_mul, hP.left i hi, hQ.left i hi],
    fun i hi => by rw [Polynomial.map_mul, hP.right i hi, hQ.right i hi]⟩

/-- The powers of the variable have symmetric coefficients. -/
theorem X_pow (n : ℕ) : IsSymmetricCoeff x y a b (X ^ n : (MvPolynomial σ k)[X]) :=
  ⟨fun i _ => by simp, fun i _ => by simp⟩

/-- The polynomial of the first block has symmetric coefficients. -/
theorem blockPoly_left (h : IsBlockPair x y a b) :
    IsSymmetricCoeff x y a b (blockPoly (k := k) x a) :=
  ⟨fun _ hi => map_blockPoly_swap_self h.left hi,
    fun _ hi => map_blockPoly_swap_other h.symm hi⟩

/-- The polynomial of the second block has symmetric coefficients. -/
theorem blockPoly_right (h : IsBlockPair x y a b) :
    IsSymmetricCoeff x y a b (blockPoly (k := k) y b) :=
  (blockPoly_left h.symm).symm

/-- Quotients by monic polynomials with symmetric coefficients have symmetric coefficients. -/
theorem divByMonic (hP : IsSymmetricCoeff x y a b P) (hQ : IsSymmetricCoeff x y a b Q)
    (hm : Q.Monic) : IsSymmetricCoeff x y a b (P /ₘ Q) :=
  ⟨fun i hi => by rw [map_divByMonic _ hm, hP.left i hi, hQ.left i hi],
    fun i hi => by rw [map_divByMonic _ hm, hP.right i hi, hQ.right i hi]⟩

/-- Kernels of polynomials with symmetric coefficients have symmetric coefficients. -/
theorem kernel (hP : IsSymmetricCoeff x y a b P) (l : ℕ) :
    IsSymmetricCoeff x y a b (FoamCat.kernel P l) :=
  ⟨fun i hi => by rw [map_kernel, hP.left i hi],
    fun i hi => by rw [map_kernel, hP.right i hi]⟩

/-- Transfers of polynomials with symmetric coefficients have symmetric coefficients. -/
theorem transfer [Nontrivial k] {R : (MvPolynomial σ k)[X]} (hP : IsSymmetricCoeff x y a b P)
    (hQ : IsSymmetricCoeff x y a b Q) (hR : IsSymmetricCoeff x y a b R) (hPm : P.Monic)
    (hQm : Q.Monic) : IsSymmetricCoeff x y a b (FoamCat.transfer P Q R) :=
  ⟨fun i hi => by rw [map_transfer _ hPm hQm, hP.left i hi, hQ.left i hi, hR.left i hi],
    fun i hi => by rw [map_transfer _ hPm hQm, hP.right i hi, hQ.right i hi, hR.right i hi]⟩

/-- A constant fixed by the exchanges has symmetric coefficients. -/
theorem C {c : MvPolynomial σ k} (hl : ∀ i, i + 1 < a → swapHom (x i) (x (i + 1)) c = c)
    (hr : ∀ i, i + 1 < b → swapHom (y i) (y (i + 1)) c = c) :
    IsSymmetricCoeff x y a b (Polynomial.C c) :=
  ⟨fun i hi => by rw [map_C, hl i hi], fun i hi => by rw [map_C, hr i hi]⟩

end IsSymmetricCoeff

section Split

open scoped Classical

omit [DecidableEq σ] in
/-- The polynomial of a block without its first variable. -/
theorem blockPoly_div_first (x : ℕ → σ) (n : ℕ) :
    blockPoly (k := k) x (n + 1) /ₘ (X - Polynomial.C (MvPolynomial.X (x 0))) =
      ∏ i ∈ Finset.range n, (X - Polynomial.C (MvPolynomial.X (x (i + 1)))) := by
  rw [blockPoly, Finset.prod_range_succ', mul_comm, mul_divByMonic_cancel_left _ (monic_X_sub_C _)]

/-- A polynomial symmetric in the variables `x 1, …, x n` is the value at `x 0` of one with
coefficients symmetric in `x 0, …, x n`. -/
theorem exists_left_eval_eq (x : ℕ → σ) (n : ℕ)
    (hx : ∀ i ≤ n, ∀ j ≤ n, x i = x j → i = j) (f : MvPolynomial σ k)
    (hf : ∀ i, 1 ≤ i → i + 1 ≤ n → swapHom (x i) (x (i + 1)) f = f) :
    ∃ P : (MvPolynomial σ k)[X], (∀ i < n, P.map (swapHom (x i) (x (i + 1))) = P) ∧
      P.eval (MvPolynomial.X (x 0)) = f := by
  let z : Fin n → σ := fun i => x (i + 1)
  have hz : Function.Injective z := fun i j h => Fin.ext (by
    have := hx (i + 1) i.2 (j + 1) j.2 h
    omega)
  let ρ := {v : σ // ∀ i, z i ≠ v}
  let R := MvPolynomial ρ k
  let θ : MvPolynomial σ k →ₐ[k] MvPolynomial (Fin n) R :=
    MvPolynomial.aeval fun v => if h : ∃ i, z i = v then MvPolynomial.X h.choose
      else MvPolynomial.C (MvPolynomial.X ⟨v, not_exists.1 h⟩)
  let ψ : MvPolynomial (Fin n) R →+* MvPolynomial σ k :=
    MvPolynomial.eval₂Hom (MvPolynomial.rename (fun v : ρ => v.1)).toRingHom
      fun i => MvPolynomial.X (z i)
  have hθz : ∀ i, θ (MvPolynomial.X (z i)) = MvPolynomial.X i := fun i => by
    have h : ∃ j, z j = z i := ⟨i, rfl⟩
    simp only [θ, MvPolynomial.aeval_X, dif_pos h, hz h.choose_spec]
  have hθo : ∀ v : ρ, θ (MvPolynomial.X v.1) = MvPolynomial.C (MvPolynomial.X v) := fun v => by
    simp only [θ, MvPolynomial.aeval_X, dif_neg (not_exists.2 v.2)]
    rfl
  have hψθ : ∀ g, ψ (θ g) = g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C c => simp [θ, ψ]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p v hp =>
      rw [map_mul, map_mul, hp]
      congr 1
      by_cases h : ∃ i, z i = v
      · obtain ⟨i, rfl⟩ := h
        simp [hθz, ψ]
      · rw [show v = (⟨v, not_exists.1 h⟩ : ρ).1 from rfl, hθo]
        simp only [ψ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        exact MvPolynomial.rename_X _ _
  have hsym : (θ f).IsSymmetric := by
    have hadj : ∀ π : Equiv.Perm (Fin n), (∃ i : ℕ, ∃ h : i + 1 < n,
        π = Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩) →
        MvPolynomial.rename π (θ f) = θ f := by
      rintro π ⟨i, hi, rfl⟩
      have key : ∀ g, MvPolynomial.rename (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩) (θ g) =
          θ (MvPolynomial.rename (Equiv.swap (x (i + 1)) (x (i + 2))) g) := by
        intro g
        induction g using MvPolynomial.induction_on with
        | C c =>
          simp only [θ, MvPolynomial.rename_C, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq, IsScalarTower.algebraMap_apply k R (MvPolynomial (Fin n) R),
            MvPolynomial.rename_C]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p v hp =>
          simp only [map_mul, hp, MvPolynomial.rename_X]
          congr 1
          by_cases h : ∃ j, z j = v
          · obtain ⟨j, rfl⟩ := h
            have e : Equiv.swap (x (i + 1)) (x (i + 2)) (z j) =
                z (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ j) := by
              rcases eq_or_ne j (⟨i, by omega⟩ : Fin n) with rfl | h1
              · simp [z]
              rcases eq_or_ne j (⟨i + 1, hi⟩ : Fin n) with rfl | h2
              · simp [z]
              rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
              · exact fun e => h1 (hz e)
              · exact fun e => h2 (hz e)
            rw [e, hθz, hθz, MvPolynomial.rename_X]
          · have h' := not_exists.1 h
            rw [Equiv.swap_apply_of_ne_of_ne
              (fun e => h' ⟨i, by omega⟩ e.symm) (fun e => h' ⟨i + 1, hi⟩ e.symm),
              show v = (⟨v, h'⟩ : ρ).1 from rfl, hθo, MvPolynomial.rename_C]
      rw [key]
      exact congrArg θ (hf (i + 1) (by omega) (by omega))
    intro π
    obtain _ | m := n
    · rw [Subsingleton.elim π (Equiv.refl _)]
      simp
    have hmem : π ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hmem using Submonoid.closure_induction with
    | mem π hπ =>
      obtain ⟨i, rfl⟩ := hπ
      exact hadj _ ⟨i, by omega, by congr⟩
    | one => simp
    | mul π₁ π₂ _ _ h₁ h₂ =>
      rw [Equiv.Perm.coe_mul, ← MvPolynomial.rename_rename, h₂, h₁]
  obtain ⟨g, hg⟩ := MvPolynomial.esymmAlgHom_fin_surjective R (le_refl n) ⟨θ f, hsym⟩
  have hg' : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) R (i + 1)) g =
      θ f := by
    rw [← MvPolynomial.esymmAlgHom_apply, hg]
  rw [← hψθ f, ← hg']
  clear hg hg'
  induction g using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_C]
    induction c using MvPolynomial.induction_on with
    | C c => exact ⟨Polynomial.C (MvPolynomial.C c), fun i _ => by simp [swapHom],
      by rw [eval_C]; exact (MvPolynomial.rename_C _ _).symm⟩
    | add p q hp hq =>
      obtain ⟨P, hP, hP'⟩ := hp
      obtain ⟨Q, hQ, hQ'⟩ := hq
      exact ⟨P + Q, fun i hi => by rw [Polynomial.map_add, hP i hi, hQ i hi],
        by rw [eval_add, hP', hQ', map_add]⟩
    | mul_X p v hp =>
      obtain ⟨P, hP, hP'⟩ := hp
      rw [map_mul]
      by_cases h : v.1 = x 0
      · refine ⟨P * X, fun i hi => by rw [Polynomial.map_mul, hP i hi, map_X], ?_⟩
        rw [eval_mul, eval_X, hP', ← h]
        exact congrArg _ (MvPolynomial.rename_X _ _).symm
      · refine ⟨P * Polynomial.C (MvPolynomial.X v.1), fun i hi => ?_, by
          rw [eval_mul, eval_C, hP']; exact congrArg _ (MvPolynomial.rename_X _ _).symm⟩
        rw [Polynomial.map_mul, hP i hi, map_C, swapHom_X, Equiv.swap_apply_of_ne_of_ne]
        · intro e
          rcases Nat.eq_zero_or_pos i with rfl | hi'
          · exact h e
          · exact v.2 ⟨i - 1, by omega⟩ (by rw [e]; exact congrArg x (by simp; omega))
        · intro e
          exact v.2 ⟨i, hi⟩ (by rw [e])
  | add p q hp hq =>
    obtain ⟨P, hP, hP'⟩ := hp
    obtain ⟨Q, hQ, hQ'⟩ := hq
    exact ⟨P + Q, fun i hi => by rw [Polynomial.map_add, hP i hi, hQ i hi],
      by rw [eval_add, hP', hQ', map_add, map_add]⟩
  | mul_X p j hp =>
    obtain ⟨P, hP, hP'⟩ := hp
    let s : Multiset (MvPolynomial σ k) := Finset.univ.val.map fun i => MvPolynomial.X (z i)
    have hs : Multiset.card s = n := by simp [s]
    have hψe : ψ (MvPolynomial.esymm (Fin n) R (j + 1)) = s.esymm (j + 1) := by
      simp only [s, Finset.esymm_map_val, MvPolynomial.esymm, map_sum, map_prod]
      simp [ψ]
    have hF : (s.map fun t => X - Polynomial.C t).prod =
        blockPoly x (n + 1) /ₘ (X - Polynomial.C (MvPolynomial.X (x 0))) := by
      rw [blockPoly_div_first]
      simp only [s, Multiset.map_map, Finset.prod_range, z]
      rfl
    refine ⟨P * (Polynomial.C ((-1) ^ (j.1 + 1)) * kernel (blockPoly x (n + 1)) (n - (j + 1))),
      fun i hi => ?_, ?_⟩
    · rw [Polynomial.map_mul, Polynomial.map_mul, hP i hi, map_C, map_kernel,
        map_blockPoly_swap_self (fun i hi j hj => hx i (by omega) j (by omega)) (by omega)]
      simp
    · rw [eval_mul, eval_mul, eval_C, hP', map_mul, map_mul, MvPolynomial.aeval_X, hψe]
      congr 1
      have hc : (kernel (blockPoly (k := k) x (n + 1)) (n - (j + 1))).eval (MvPolynomial.X (x 0)) =
          (blockPoly x (n + 1) /ₘ (X - Polynomial.C (MvPolynomial.X (x 0)))).coeff
            (n - (j + 1)) := by
        nontriviality MvPolynomial σ k
        have : Nontrivial k := by
          by_contra hk
          rw [not_nontrivial_iff_subsingleton] at hk
          exact false_of_nontrivial_of_subsingleton (MvPolynomial σ k)
        rw [← sum_eval_kernel, finsetSum_coeff, natDegree_blockPoly]
        simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
        rw [if_pos (by omega)]
      rw [hc, ← hF, Multiset.prod_X_sub_C_coeff s (by omega), hs,
        show n - (n - (j.1 + 1)) = j + 1 by omega, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
        one_pow, one_mul]

/-- A polynomial symmetric in all but the first variable of the first block and in the second
block is the value at that variable of a polynomial with coefficients symmetric in both blocks. -/
theorem exists_eval_eq [Nontrivial k] (x y : ℕ → σ) (a b : ℕ) (ha : 0 < a)
    (h : IsBlockPair x y a b) (f : MvPolynomial σ k)
    (hl : ∀ i, 1 ≤ i → i + 1 < a → swapHom (x i) (x (i + 1)) f = f)
    (hr : ∀ i, i + 1 < b → swapHom (y i) (y (i + 1)) f = f) :
    ∃ P : (MvPolynomial σ k)[X], IsSymmetricCoeff x y a b P ∧
      P.eval (MvPolynomial.X (x 0)) = f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 ha)
  have hx : ∀ i ≤ n, ∀ j ≤ n, x i = x j → i = j :=
    fun i hi j hj => h.left i (by omega) j (by omega)
  obtain ⟨P, hP, hP'⟩ := exists_left_eval_eq x n hx f fun i h1 h2 => hl i h1 (by omega)
  have hF := monic_blockPoly (k := k) x (n + 1)
  refine ⟨P %ₘ blockPoly x (n + 1), ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_⟩
  · rw [map_modByMonic _ hF, map_blockPoly_swap_self h.left hi, hP i (by omega)]
  · rw [← transfer_self hF, map_transfer _ hF hF, map_blockPoly_swap_other h.symm hi,
      transfer_apply, transfer_apply]
    refine Finset.sum_congr rfl fun l _ => congrArg _ ?_
    have hk : ∀ j < n, (kernel (blockPoly (k := k) x (n + 1)) l).map
        (swapHom (x j) (x (j + 1))) = kernel (blockPoly x (n + 1)) l := fun j hj => by
      rw [map_kernel, map_blockPoly_swap_self h.left (by omega)]
    rw [← chain_eval x n _ hx, ← chain_eval x n _ hx]
    · congr 1
      rw [eval_mul, eval_mul, hP']
      congr 1
      have e : swapHom (k := k) (y i) (y (i + 1)) (MvPolynomial.X (x 0)) =
          MvPolynomial.X (x 0) := by
        rw [swapHom_X, Equiv.swap_apply_of_ne_of_ne (h.disjoint 0 (by omega) i (by omega))
          (h.disjoint 0 (by omega) (i + 1) hi)]
      conv_lhs => rw [← e]
      rw [eval_map, eval₂_hom, hP', hr i hi]
    · exact fun j hj => by
        show (P * kernel _ l).map (swapHom (x j) (x (j + 1))) = _
        rw [Polynomial.map_mul, hP j hj, hk j hj]
    · intro j hj
      have hcomm : ((P.map (swapHom (y i) (y (i + 1)))).map (swapHom (x j) (x (j + 1)))) =
          (P.map (swapHom (x j) (x (j + 1)))).map (swapHom (y i) (y (i + 1))) := by
        rw [Polynomial.map_map, Polynomial.map_map]
        congr 1
        refine MvPolynomial.ringHom_ext (fun c => by simp [swapHom]) fun v => ?_
        simp only [RingHom.comp_apply, swapHom_X]
        congr 1
        rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ((Equiv.Perm.disjoint_iff_eq_or_eq).2
          fun w => ?_).commute.eq]
        rcases eq_or_ne w (x j) with rfl | h1
        · exact Or.inr (Equiv.swap_apply_of_ne_of_ne (h.disjoint j (by omega) i (by omega))
            (h.disjoint j (by omega) (i + 1) hi))
        rcases eq_or_ne w (x (j + 1)) with rfl | h2
        · exact Or.inr (Equiv.swap_apply_of_ne_of_ne (h.disjoint _ (by omega) i (by omega))
            (h.disjoint _ (by omega) (i + 1) hi))
        exact Or.inl (Equiv.swap_apply_of_ne_of_ne h1 h2)
      show ((P.map (swapHom (y i) (y (i + 1)))) * kernel _ l).map
        (swapHom (x j) (x (j + 1))) = _
      rw [Polynomial.map_mul, hcomm, hP j hj, hk j hj]
  · rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul, hP', blockPoly, eval_prod,
      Finset.prod_eq_zero (Finset.mem_range.2 n.succ_pos) (by simp), zero_mul, sub_zero]

end Split

end FoamCat
