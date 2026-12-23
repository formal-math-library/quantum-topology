import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.OneOperator
import Mathlib.Algebra.MvPolynomial.Expand

/-!
# Cycles of the derivation of a shift in several blocks

For the derivation `D` of `k[x(i, a) : a < p]`, `x(i, a) ↦ x(i, a + 1)`, in characteristic `p`:
the cycles of `D` are the image of `D ^ (p - 1)` plus the image of `x i ↦ x(i, 0) ^ p`, and the
cycles of `D ^ (p - 1)` are the image of `D` plus the same subalgebra.

The cycles of weight `position p a` are those in the place `a` of the complex.

## Main definitions

* `GarsideBaxter.FiniteGeneration.position`: `2 j ↦ j p`, `2 j + 1 ↦ j p + 1`.
* `GarsideBaxter.FiniteGeneration.frobeniusZero`: `x i ↦ x(i, 0) ^ p`.

## Main statements

* `exists_eq_shiftDerivation_iterate_add`, `exists_eq_shiftDerivation_add`.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter.FiniteGeneration

/-- The weight of a position: `j p` at `2 j` and `j p + 1` at `2 j + 1`. -/
def position (p a : ℕ) : ℕ :=
  a / 2 * p + a % 2

/-- The weights of the positions `2 j + n`. -/
theorem position_two_mul_add (p j n : ℕ) : position p (2 * j + n) = j * p + position p n := by
  rw [position, position, Nat.mul_add_div two_pos, Nat.mul_add_mod]
  ring

/-- The weight of the next position. -/
theorem position_succ {p : ℕ} [Fact p.Prime] (a : ℕ) :
    position p (a + 1) = position p a + if Even a then 1 else p - 1 := by
  have hp := (Fact.out : p.Prime).one_le
  rcases Nat.even_or_odd a with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [if_pos ⟨j, rfl⟩, position, position, show (j + j + 1) / 2 = j by omega,
      show (j + j) / 2 = j by omega, show (j + j + 1) % 2 = 1 by omega,
      show (j + j) % 2 = 0 by omega, add_zero]
  · rw [if_neg (Nat.not_even_iff_odd.2 ⟨j, rfl⟩), position, position,
      show (2 * j + 1 + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega,
      show (2 * j + 1 + 1) % 2 = 0 by omega, show (2 * j + 1) % 2 = 1 by omega, add_one_mul]
    omega

variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (k ι) in
/-- The map `x i ↦ x(i, 0) ^ p`. -/
def frobeniusZero : MvPolynomial ι k →ₐ[k] MvPolynomial (ι × Fin p) k :=
  aeval fun i => X (i, ⟨0, (Fact.out : p.Prime).pos⟩) ^ p

omit [Fintype ι] [DecidableEq ι] in
/-- A linear map which keeps every weighted piece commutes with the projections. -/
theorem weightedHomogeneousComponent_comm {σ : Type*} {w : σ → ℕ}
    (T : MvPolynomial σ k →ₗ[k] MvPolynomial σ k)
    (hT : ∀ m q, IsWeightedHomogeneous w q m → IsWeightedHomogeneous w (T q) m) (m : ℕ)
    (f : MvPolynomial σ k) :
    weightedHomogeneousComponent w m (T f) = T (weightedHomogeneousComponent w m f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    have hd : IsWeightedHomogeneous w (monomial d a) (Finsupp.weight w d) :=
      isWeightedHomogeneous_monomial w d a rfl
    by_cases h : Finsupp.weight w d = m
    · subst h
      rw [hd.weightedHomogeneousComponent_same, (hT _ _ hd).weightedHomogeneousComponent_same]
    · rw [hd.weightedHomogeneousComponent_ne m (Ne.symm h),
        (hT _ _ hd).weightedHomogeneousComponent_ne m (Ne.symm h),
        map_zero]
  | add f g hf hg => simp only [map_add, hf, hg]

omit [CharP k p] in
/-- The restriction to some blocks commutes with the derivation. -/
theorem restrictVars_shiftDerivation (s : ι → Prop) [DecidablePred s]
    (f : MvPolynomial (ι × Fin p) k) :
    restrictVars (fun x => s x.1) (shiftDerivation k p ι f) =
      shiftDerivation k p ι (restrictVars (fun x => s x.1) f) := by
  refine restrictVars_comm _ _ _ (fun x => ?_) f
  obtain ⟨i, a⟩ := x
  simp only [restrictVars, aeval_X]
  by_cases hi : s i
  · rw [if_pos hi, shiftDerivation_X]
    split_ifs with h
    · rw [aeval_X, if_pos hi]
    · exact map_zero _
  · rw [if_neg hi, map_zero, shiftDerivation_X]
    split_ifs with h
    · rw [aeval_X, if_neg hi]
    · exact map_zero _

omit [CharP k p] in
/-- The iterates commute with restriction to some blocks. -/
theorem restrictVars_iterate (s : ι → Prop) [DecidablePred s] (n : ℕ)
    (f : MvPolynomial (ι × Fin p) k) :
    restrictVars (fun x => s x.1) ((shiftDerivation k p ι)^[n] f) =
      (shiftDerivation k p ι)^[n] (restrictVars (fun x => s x.1) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', restrictVars_shiftDerivation, ih,
      Function.iterate_succ_apply']

omit [Fact p.Prime] [CharP k p] [Fintype ι] in
/-- A polynomial of degree zero in a block does not use it. -/
theorem restrictVars_eq_self_of_blockDegree_eq_zero (i₀ : ι) {f : MvPolynomial (ι × Fin p) k}
    (hf : IsWeightedHomogeneous (blockDegree p i₀) f 0) :
    restrictVars (fun x : ι × Fin p => x.1 ≠ i₀) f = f := by
  refine MvPolynomial.ext _ _ fun d => ?_
  rw [coeff_restrictVars]
  split_ifs with h
  · rfl
  · by_contra hd
    push Not at h
    obtain ⟨x, hx, hx₀⟩ := h
    have hw := hf (Ne.symm hd)
    have := Finsupp.le_weight (blockDegree p i₀) (s := x) (by simp [blockDegree, hx₀]) d
    rw [hw, Nat.le_zero] at this
    exact Finsupp.mem_support_iff.1 hx this

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
/-- The derivative of a `p`-divisible power is zero. -/
theorem derivation_pow_eq_zero {R : Type*} [CommRing R] [Algebra k R] (D : Derivation k R R)
    (a : R) {m : ℕ} (hm : p ∣ m) : D (a ^ m) = 0 := by
  rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k m, (CharP.cast_eq_zero_iff k p m).2 hm,
    zero_smul]

/-- The derivation passes constants. -/
theorem iterate_derivation_mul {R : Type*} [CommRing R] [Algebra k R] (D : Derivation k R R)
    {c : R} (hc : D c = 0) (n : ℕ) (u : R) : D^[n] (c * u) = c * D^[n] u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, hc, smul_zero, add_zero,
      smul_eq_mul, Function.iterate_succ_apply']

variable (i₀ : ι)

/-- In a block degree `m` divisible by `p` the cycles are the multiples of `x(i₀, 0) ^ m` by cycles
without that block, up to boundaries. -/
theorem exists_eq_cut_cycle {m : ℕ} (hm : m ≠ 0) (hpm : p ∣ m) :
    ∀ {L : ℕ}, 1 ≤ L → L ≤ p → ∀ {f : MvPolynomial (ι × Fin p) k}, IsInCut p i₀ L m f →
      cutDerivation p i₀ L f = 0 →
      ∃ t u, restrictVars (fun x : ι × Fin p => x.1 ≠ i₀) t = t ∧
        shiftDerivation k p ι t = 0 ∧ IsWeightedHomogeneous (blockDegree p i₀) t 0 ∧
        IsInCut p i₀ L m u ∧
        f = X (i₀, ⟨0, (Fact.out : p.Prime).pos⟩) ^ m * t + (cutDerivation p i₀ L)^[p - 1] u := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
    intro h1p f hf h0
    have hpow : ∀ {n : ℕ} {q : MvPolynomial (ι × Fin p) k}, IsInCut p i₀ 1 n q →
        ∃ t, IsInCut p i₀ 1 0 t ∧ q = X (i₀, ⟨0, (Fact.out : p.Prime).pos⟩) ^ n * t := by
      intro n
      induction n with
      | zero => exact fun {q} hq => ⟨q, hq, by rw [pow_zero, one_mul]⟩
      | succ n ih =>
        intro q hq
        obtain ⟨q', hq', e⟩ := exists_eq_X_mul p i₀ h1p hq (by
          refine MvPolynomial.ext _ _ fun d => ?_
          rw [coeff_restrictVars, coeff_zero]
          split_ifs with h
          · by_contra hd
            have hw := hq.1 hd
            rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero fun x hx => by
              have hne : x.1 ≠ i₀ := fun e => Nat.not_lt_zero _ (h x hx e)
              simp [blockDegree, hne]] at hw
            omega
          · rfl)
        obtain ⟨t, ht, e'⟩ := ih hq'
        exact ⟨t, ht, by rw [e, e', pow_succ', mul_assoc]⟩
    obtain ⟨t, ht, rfl⟩ := hpow hf
    have ht0 := restrictVars_eq_self_of_blockDegree_eq_zero p i₀ ht.1
    rw [Derivation.leibniz, derivation_pow_eq_zero p _ _ hpm, smul_zero, add_zero,
      smul_eq_mul] at h0
    have h1 : cutDerivation p i₀ 1 t = 0 :=
      (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ (X_ne_zero _))
    refine ⟨t, 0, ht0, ?_, ht.1, ⟨isWeightedHomogeneous_zero k _ m, map_zero _⟩, ?_⟩
    · have hfix : restrictVars (fun y : ι × Fin p => y.1 = i₀ → (y.2 : ℕ) < 1)
          (shiftDerivation k p ι t) = shiftDerivation k p ι t := by
        rw [← ht0, ← restrictVars_shiftDerivation p (fun i => i ≠ i₀), restrictVars_idem]
        exact restrictVars_congr _ (fun x => ⟨fun h => h.2, fun h => ⟨fun e => absurd e h, h⟩⟩) _
      rw [← hfix, ← cutDerivation_top p i₀, cutDerivation_restrictVars p i₀ h1p, ht.2, h1]
    · rw [expDerivation_iterate, map_zero, add_zero]
  | succ L hL ih =>
    intro hLp f hf h0
    let π := restrictVars (k := k) (fun y : ι × Fin p => y.1 = i₀ → (y.2 : ℕ) < L)
    let x₀ : MvPolynomial (ι × Fin p) k := X (i₀, ⟨0, (Fact.out : p.Prime).pos⟩)
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨t, u, ht0, htD, htw, hu, e⟩ := ih (by omega) (f := π f)
      ⟨isWeightedHomogeneous_restrictVars _ hf.1, by
        rw [restrictVars_idem]
        exact restrictVars_congr _ (fun y => ⟨fun h => h.1, fun h => ⟨h, h⟩⟩) f⟩
      (by rw [← cutDerivation_restrictVars p i₀ (Nat.le_succ L), h0, map_zero])
    have htfix : ∀ L', 1 ≤ L' →
        restrictVars (fun y : ι × Fin p => y.1 = i₀ → (y.2 : ℕ) < L') t = t := fun L' hL' => by
      conv_lhs => rw [← ht0]
      conv_rhs => rw [← ht0]
      rw [restrictVars_idem]
      exact restrictVars_congr _ (fun y => ⟨fun h => h.2, fun h => ⟨fun e => absurd e h, h⟩⟩) t
    have htcut : cutDerivation p i₀ (L + 1) t = 0 := by
      rw [← htfix (L + 1) (by omega), ← cutDerivation_restrictVars p i₀ hLp, cutDerivation_top,
        htD, map_zero]
    have hx : ∀ L', 1 ≤ L' →
        restrictVars (fun y : ι × Fin p => y.1 = i₀ → (y.2 : ℕ) < L') x₀ = x₀ := fun L' hL' => by
      simp only [x₀, restrictVars, aeval_X]
      exact if_pos fun _ => hL'
    have hxt : IsInCut p i₀ (L + 1) (m + 1) (x₀ ^ (m + 1) * t) := by
      refine ⟨?_, by rw [map_mul, map_pow, hx _ (by omega), htfix _ (by omega)]⟩
      have h := ((isWeightedHomogeneous_X k (blockDegree p i₀)
        (i₀, (⟨0, (Fact.out : p.Prime).pos⟩ : Fin p))).pow (m + 1)).mul htw
      simpa [blockDegree, x₀] using h
    have hu' : IsInCut p i₀ (L + 1) (m + 1) u := ⟨hu.1, by
      conv_lhs => rw [← hu.2]
      conv_rhs => rw [← hu.2]
      rw [restrictVars_idem]
      exact restrictVars_congr _ (fun y => ⟨fun h => h.2,
        fun h => ⟨fun e => Nat.lt_succ_of_lt (h e), h⟩⟩) u⟩
    set g := f - x₀ ^ (m + 1) * t - (cutDerivation p i₀ (L + 1))^[p - 1] u with hg
    have hgin : IsInCut p i₀ (L + 1) (m + 1) g := by
      have hd := isInCut_iterate p i₀ (p - 1) hu'
      refine ⟨Submodule.sub_mem (weightedHomogeneousSubmodule k _ _)
        (Submodule.sub_mem _ hf.1 hxt.1) hd.1, ?_⟩
      rw [hg, map_sub, map_sub, hf.2, hxt.2, hd.2]
    have hπit : ∀ n q, π ((cutDerivation p i₀ (L + 1))^[n] q) =
        (cutDerivation p i₀ L)^[n] (π q) := fun n q => by
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihn]
        exact cutDerivation_restrictVars p i₀ (Nat.le_succ L) _
    have hπg : π g = 0 := by
      rw [hg, map_sub, map_sub, hπit, map_mul, map_pow, show π u = u from hu.2,
        show π t = t from htfix L hL, show π x₀ = x₀ from hx L hL, e]
      ring
    obtain ⟨g', hg'in, hg'⟩ := exists_eq_X_mul p i₀ (by omega : L < p) hgin hπg
    have hpow : expOp p (cutShift (k := k) p i₀ (L + 1)) 1 ^ p = 0 := by
      simpa using expOp_pow_char p (pow_eq_zero_of_shift p (N := cutShift (k := k) p i₀ (L + 1))
        fun y x h => by
          by_contra e
          simp [cutShift, e] at h) 0
    have hg0 : cutDerivation p i₀ (L + 1) g = 0 := by
      rw [hg, map_sub, map_sub, h0, Derivation.leibniz, htcut,
        derivation_pow_eq_zero p _ _ hpm, ← Function.iterate_succ_apply'
          (cutDerivation (k := k) p i₀ (L + 1)), expDerivation_iterate,
        show (p - 1).succ = p by have := (Fact.out : p.Prime).pos; omega, hpow]
      simp
    have hg'0 : cutDerivation p i₀ (L + 1) g' = 0 := by
      rw [hg', Derivation.leibniz, cutDerivation_last p i₀ (by omega : L < p), smul_zero, add_zero,
        smul_eq_mul] at hg0
      exact (mul_eq_zero.1 hg0).resolve_left (X_ne_zero _)
    have hmod : m % p = p - 1 := by
      obtain ⟨c, hc⟩ := hpm
      obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := c) (by rintro rfl; simp at hc)
      rw [show m = c * p + (p - 1) by
        rw [Nat.mul_succ, mul_comm] at hc; have := (Fact.out : p.Prime).pos; omega,
        Nat.mul_add_mod_of_lt (Nat.sub_lt (Fact.out : p.Prime).pos one_pos)]
    obtain ⟨v, hv, hgv⟩ := exists_eq_iterate_cut p i₀ hLp (m := m) (by omega) 1 le_rfl
      (Fact.out : p.Prime).one_lt hg'in hg'0
    refine ⟨t, u + X (i₀, (⟨L, by omega⟩ : Fin p)) * v, ht0, htD, htw,
      ⟨hu'.1.add (isInCut_X_mul p i₀ _ hv).1, ?_⟩, ?_⟩
    · rw [map_add, hu'.2, (isInCut_X_mul p i₀ _ hv).2]
    · rw [expDerivation_iterate, map_add, ← expDerivation_iterate, ← expDerivation_iterate,
        iterate_derivation_mul _ (cutDerivation_last p i₀ (by omega : L < p)), ← hgv, ← hg', hg]
      ring

/-- **The cycles of the derivation.** -/
theorem exists_eq_shiftDerivation_iterate_add {f : MvPolynomial (ι × Fin p) k}
    (h0 : shiftDerivation k p ι f = 0) :
    ∃ u g, f = (shiftDerivation k p ι)^[p - 1] u + frobeniusZero k p ι g := by
  classical
  suffices h : ∀ (s : Finset ι) (f : MvPolynomial (ι × Fin p) k),
      restrictVars (fun x : ι × Fin p => x.1 ∈ s) f = f → shiftDerivation k p ι f = 0 →
      ∃ u g, f = (shiftDerivation k p ι)^[p - 1] u + frobeniusZero k p ι g by
    refine h Finset.univ f ?_ h0
    refine MvPolynomial.ext _ _ fun d => ?_
    simp [coeff_restrictVars]
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro f hf _
    refine ⟨0, C (coeff 0 f), ?_⟩
    rw [expDerivation_iterate, map_zero, zero_add, ← algebraMap_eq, AlgHom.commutes,
      algebraMap_eq]
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_C]
    split_ifs with hd
    · rw [hd]
    · obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 (Ne.symm hd)
      rw [← hf, coeff_restrictVars, if_neg fun h => Finset.notMem_empty _ (h x hx)]
  | insert i₀ s hi₀ ih =>
    intro f hf hf0
    let b := blockDegree (ι := ι) p i₀
    have hcomp : ∀ m, ∃ u g, weightedHomogeneousComponent b m f =
        (shiftDerivation k p ι)^[p - 1] u + frobeniusZero k p ι g := by
      intro m
      set fm := weightedHomogeneousComponent b m f with hfm
      have hw : IsWeightedHomogeneous b fm m :=
        weightedHomogeneousComponent_isWeightedHomogeneous m f
      have hres : restrictVars (fun x : ι × Fin p => x.1 ∈ insert i₀ s) fm = fm := by
        refine MvPolynomial.ext _ _ fun d => ?_
        rw [coeff_restrictVars, hfm, coeff_weightedHomogeneousComponent]
        by_cases hd : Finsupp.weight b d = m
        · rw [if_pos hd]
          conv_rhs => rw [← hf, coeff_restrictVars]
        · simp [hd]
      have hD : shiftDerivation k p ι fm = 0 := by
        rw [hfm, ← Derivation.coeFn_coe, ← weightedHomogeneousComponent_comm,
          Derivation.coeFn_coe, hf0, map_zero]
        exact fun m q hq => isWeightedHomogeneous_expDerivation p i₀ (fun y x h => by
          by_contra e
          simp [shiftMatrix, e] at h) hq
      by_cases hpm : p ∣ m
      · rcases eq_or_ne m 0 with rfl | hm
        · refine ih fm ?_ hD
          conv_rhs => rw [← restrictVars_eq_self_of_blockDegree_eq_zero p i₀ hw, ← hres]
          rw [restrictVars_idem]
          conv_lhs => rw [← hres]
          rw [restrictVars_idem]
          refine restrictVars_congr _ (fun x => ?_) fm
          simp only [Finset.mem_insert]
          constructor
          · rintro ⟨h₁, -⟩
            exact ⟨fun e => hi₀ (e ▸ h₁), Or.inr h₁⟩
          · rintro ⟨h₁, h₂⟩
            exact ⟨h₂.resolve_left h₁, h₂⟩
        · obtain ⟨t, u, ht0, htD, -, -, e⟩ := exists_eq_cut_cycle p i₀ hm hpm
            (Fact.out : p.Prime).pos le_rfl (f := fm) ⟨hw, restrictVars_top p i₀ fm⟩
            (by rw [cutDerivation_top]; exact hD)
          rw [cutDerivation_top] at e
          let ρ := restrictVars (k := k) (fun x : ι × Fin p => x.1 ∈ insert i₀ s)
          obtain ⟨u', g, e'⟩ := ih (ρ t) (by
              conv_lhs => rw [← ht0]
              conv_rhs => rw [← ht0]
              rw [restrictVars_idem, restrictVars_idem, restrictVars_idem]
              refine restrictVars_congr _ (fun x => ?_) t
              simp only [Finset.mem_insert]
              tauto) (by
              rw [← restrictVars_shiftDerivation p (fun i => i ∈ insert i₀ s), htD, map_zero])
          obtain ⟨c, rfl⟩ := hpm
          let x₀ : MvPolynomial (ι × Fin p) k := X (i₀, ⟨0, (Fact.out : p.Prime).pos⟩)
          refine ⟨x₀ ^ (p * c) * u' + ρ u, X i₀ ^ c * g, ?_⟩
          rw [map_mul, map_pow, show frobeniusZero k p ι (X i₀) = x₀ ^ p from aeval_X _ i₀,
            ← pow_mul,
            expDerivation_iterate, map_add, ← expDerivation_iterate, ← expDerivation_iterate,
            iterate_derivation_mul _ (derivation_pow_eq_zero p _ _ (dvd_mul_right p c)),
            ← restrictVars_iterate p (fun i => i ∈ insert i₀ s), ← hres, e, map_add, map_mul,
            map_pow, show restrictVars (fun x : ι × Fin p => x.1 ∈ insert i₀ s) x₀ = x₀ by
              simp [x₀, restrictVars], show restrictVars _ t = _ from e']
          ring
      · obtain ⟨u, -, e⟩ := exists_eq_iterate_top p i₀ hpm hw hD
        exact ⟨u, 0, by rw [map_zero, add_zero, e]⟩
    choose u g hug using hcomp
    let S := f.support.image fun d => Finsupp.weight b d
    refine ⟨∑ m ∈ S, u m, ∑ m ∈ S, g m, ?_⟩
    rw [expDerivation_iterate, map_sum, map_sum, ← Finset.sum_add_distrib]
    simp only [← expDerivation_iterate, ← hug]
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_sum]
    simp only [coeff_weightedHomogeneousComponent, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact notMem_support_iff.1 fun hd => h (Finset.mem_image_of_mem _ hd)

/-- **The cycles of the `(p - 1)`-th iterate.** -/
theorem exists_eq_shiftDerivation_add {f : MvPolynomial (ι × Fin p) k}
    (h0 : (shiftDerivation k p ι)^[p - 1] f = 0) :
    ∃ u g, f = shiftDerivation k p ι u + frobeniusZero k p ι g := by
  let ρ : MvPolynomial (ι × Fin p) k →ₐ[k] MvPolynomial ι k :=
    aeval fun x => if (x.2 : ℕ) = 0 then X x.1 else 0
  have hρD : ∀ q, ρ (shiftDerivation k p ι q) = 0 := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | mul_X f x hf =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hf, mul_zero,
        add_zero, shiftDerivation_X]
      split_ifs with h
      · simp [ρ]
      · rw [map_zero, mul_zero]
  have hρα : ∀ g, ρ (frobeniusZero k p ι g) = expand p g := fun g => by
    have h : ρ.comp (frobeniusZero k p ι) = expand p :=
      MvPolynomial.algHom_ext fun i => by simp [ρ, frobeniusZero]
    exact DFunLike.congr_fun h g
  suffices H : ∀ j, 1 ≤ j → j ≤ p - 1 → ∀ f, (shiftDerivation k p ι)^[j] f = 0 →
      ∃ u g, f = (shiftDerivation k p ι)^[p - j] u + frobeniusZero k p ι g by
    have h2 := (Fact.out : p.Prime).two_le
    obtain ⟨u, g, e⟩ := H (p - 1) (by omega) le_rfl f h0
    exact ⟨u, g, by rwa [show p - (p - 1) = 1 by omega, Function.iterate_one] at e⟩
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact fun _ f hf => exists_eq_shiftDerivation_iterate_add p hf
  | succ j hj ih =>
    intro hjp f hf
    rw [Function.iterate_succ_apply'] at hf
    obtain ⟨u, g, e⟩ := exists_eq_shiftDerivation_iterate_add p hf
    have hg : g = 0 := by
      refine expand_injective (Fact.out : p.Prime).pos ?_
      rw [map_zero, ← hρα]
      have h1 := congrArg ρ e
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply', map_add, hρD,
        show p - 1 = p - 2 + 1 by have := (Fact.out : p.Prime).two_le; omega,
        Function.iterate_succ_apply', hρD, zero_add] at h1
      exact h1.symm
    rw [hg, map_zero, add_zero] at e
    obtain ⟨y, g', hy⟩ := ih (by omega) (f - (shiftDerivation k p ι)^[p - (j + 1)] u) (by
      rw [expDerivation_iterate, map_sub, ← expDerivation_iterate, ← expDerivation_iterate,
        ← Function.iterate_add_apply, show j + (p - (j + 1)) = p - 1 by omega, ← e, sub_self])
    refine ⟨shiftDerivation k p ι y + u, g', ?_⟩
    rw [expDerivation_iterate, map_add, ← expDerivation_iterate, ← expDerivation_iterate,
      ← Function.iterate_succ_apply, show (p - (j + 1)).succ = p - j by omega,
      add_right_comm, ← hy, sub_add_cancel]

end GarsideBaxter.FiniteGeneration
