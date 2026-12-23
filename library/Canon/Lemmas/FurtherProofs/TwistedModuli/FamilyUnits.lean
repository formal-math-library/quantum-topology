/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Centre.FlagEndomorphisms
import Canon.Lemmas.FurtherProofs.TwistedModuli.GeneratedBundles
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-!
# Units on a family of extensions

The extensions that are isomorphic to one bundle belong to the tuples of its sections that are
independent at every point.  These tuples are the complement of an irreducible hypersurface or of a
smaller closed set, so that invertible functions are constant along the isomorphic extensions if
they do not change under multiplication by constants.

## Main results

* `TwistedModuli.exists_eq_mul_zpow`: units on the complement of an irreducible hypersurface.
* `TwistedModuli.eval_mul_eval_eq`: **invertible functions are constant** along isomorphic
  extensions.
-/

open Matrix ClassicalLanglands.Picard

noncomputable section

namespace TwistedModuli

universe u

variable {k : Type u} [Field k]

/-- **Units on the complement of an irreducible hypersurface** are powers of the equation, up to
constants. -/
theorem exists_eq_mul_zpow [IsAlgClosed k] {σ : Type*} [Finite σ] {f : MvPolynomial σ k}
    (hf : Irreducible f) {p : Localization.Away f}
    (hp : ∀ y : Localization.Away f →ₐ[k] k, y p ≠ 0) :
    ∃ (c : k) (i : ℤ), ∀ y : Localization.Away f →ₐ[k] k, y p = c * y (algebraMap _ _ f) ^ i := by
  have hu : IsUnit p := by
    by_contra h
    obtain ⟨J, hJ, hpJ⟩ := exists_max_ideal_of_mem_nonunits h
    obtain ⟨y, rfl⟩ := Unicity.exists_algHom_ker_eq (k := k) J
    exact hp y hpJ
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj f p
  have hf' : IsUnit (algebraMap (MvPolynomial σ k) (Localization.Away f) f) :=
    IsLocalization.Away.algebraMap_isUnit f
  obtain ⟨n', hn'⟩ := (IsLocalization.Away.algebraMap_isUnit_iff f).1 (ha ▸ hu.mul (hf'.pow n))
  obtain ⟨i, -, b, hb⟩ := (dvd_prime_pow hf.prime _).1 hn'
  obtain ⟨c, hc, hcb⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 b.isUnit
  refine ⟨c⁻¹, i - n, fun y => ?_⟩
  have hy : y (algebraMap _ _ f) ≠ 0 := (hf'.map y).ne_zero
  have h1 := congrArg (fun g => y (algebraMap _ _ g)) hb
  have h2 := congrArg y ha
  have h3 : y (algebraMap _ _ (MvPolynomial.C c : MvPolynomial σ k)) = c :=
    (congrArg y (IsScalarTower.algebraMap_apply k (MvPolynomial σ k) _ c).symm).trans (y.commutes c)
  simp only [map_mul, map_pow, hcb] at h1 h2
  rw [← h2, h3] at h1
  rw [zpow_sub₀ hy, zpow_natCast, zpow_natCast, ← h1]
  field_simp [hc.ne_zero]

/-- A polynomial with a zero, some power of which has only one non-zero value. -/
theorem eq_zero_of_eval_zpow_eq [Infinite k] {g : Polynomial k} (h0 : g.eval 0 = 0)
    (h1 : g.eval 1 ≠ 0) {i : ℤ} (h : ∀ r ≠ 0, g.eval r ≠ 0 → g.eval r ^ i = g.eval 1 ^ i) :
    i = 0 := by
  have h2 (r : k) (hr : r ≠ 0) (hg : g.eval r ≠ 0) :
      g.eval r ^ i.natAbs = g.eval 1 ^ i.natAbs := by
    obtain hi | hi := i.natAbs_eq <;> have h3 := h r hr hg <;> rw [hi] at h3
    · exact_mod_cast h3
    · rw [zpow_neg, zpow_neg, _root_.inv_inj] at h3
      exact_mod_cast h3
  have h3 : (g ^ i.natAbs - .C (g.eval 1 ^ i.natAbs)) * (g * .X) = 0 := by
    refine Polynomial.funext fun r => ?_
    by_cases hr : r = 0
    · simp [hr]
    · by_cases hg : g.eval r = 0
      · simp [hg]
      · simp [h2 r hr hg]
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h1
  have h4 := congrArg (Polynomial.eval 0)
    ((mul_eq_zero.1 h3).resolve_right (mul_ne_zero hg Polynomial.X_ne_zero))
  by_contra hi
  simp [h0, Int.natAbs_ne_zero.2 hi, h1] at h4

/-- Two points outside an irreducible closed set lie outside one irreducible hypersurface that
contains it. -/
theorem exists_irreducible {σ : Type*} {I : Ideal (MvPolynomial σ k)} (hI : I.IsPrime) {a b : σ → k}
    (ha : ∃ f ∈ I, f.eval a ≠ 0) (hb : ∃ f ∈ I, f.eval b ≠ 0) :
    ∃ f ∈ I, Irreducible f ∧ f.eval a ≠ 0 ∧ f.eval b ≠ 0 := by
  obtain ⟨g, hg, hga, hgb⟩ : ∃ g ∈ I, g.eval a ≠ 0 ∧ g.eval b ≠ 0 := by
    obtain ⟨f, hf, hfa⟩ := ha
    obtain ⟨g, hg, hgb⟩ := hb
    by_cases h1 : f.eval b = 0
    · by_cases h2 : g.eval a = 0
      · exact ⟨f + g, add_mem hf hg, by simpa [h2] using hfa, by simpa [h1] using hgb⟩
      · exact ⟨g, hg, h2, hgb⟩
    · exact ⟨f, hf, hfa, h1⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hga (map_zero _)
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hg0
  rw [← hu, Ideal.mul_unit_mem_iff_mem _ u.isUnit, hI.multiset_prod_mem_iff_exists_mem] at hg
  obtain ⟨f, hf, hfI⟩ := hg
  obtain ⟨q, rfl⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hf
  rw [map_mul] at hga hgb
  exact ⟨f, hfI, UniqueFactorizationMonoid.irreducible_of_factor f hf, left_ne_zero_of_mul hga,
    left_ne_zero_of_mul hgb⟩

variable {C : TwoChartCurve k} {m N h : ℕ} {τ : C.A} {w : Fin N → C.A}
  {M M' : Matrix (Fin (m + 1)) (Fin (m + 1)) C.A} {B₀ : Matrix (Fin (m + 1)) (Fin h) C.A₀}
  {B₁ : Matrix (Fin (m + 1)) (Fin h) C.A₁}

theorem linearIndependent_col_of_det_eq_one {A : Type*} [CommRing A] [Algebra k A]
    {U : Matrix (Fin (m + 1)) (Fin (m + 1)) A} (hU : U.det = 1) {B : Matrix (Fin (m + 1)) (Fin h) A}
    {S : Matrix (Fin h) (Fin m) k} (hS : U.submatrix id Fin.castSucc = B * S.map (algebraMap k A))
    (x : A →ₐ[k] k) : LinearIndependent k (B.map x * S).col := by
  have h1 : IsUnit (U.map x) :=
    IsUnit.map x.mapMatrix ((isUnit_iff_isUnit_det U).2 (hU ▸ isUnit_one))
  have h2 : B.map x * S = (U.map x).submatrix id Fin.castSucc := by
    rw [submatrix_map, hS, Matrix.map_mul, Matrix.map_map]
    congr 1
    ext
    simp
  rw [h2]
  exact (linearIndependent_cols_iff_isUnit.2 h1).comp _ (Fin.castSucc_injective m)

theorem IsExtension.isIndependent {S : Matrix (Fin h) (Fin m) k}
    (hS : IsExtension M M' (B₀ * S.map (algebraMap k _)) (B₁ * S.map (algebraMap k _))) :
    IsIndependent B₀ B₁ S := by
  obtain ⟨u₀, u₁, h₀, h₁, hS₀, hS₁, -⟩ := hS
  exact ⟨linearIndependent_col_of_det_eq_one h₀ hS₀, linearIndependent_col_of_det_eq_one h₁ hS₁⟩

/-- **A polynomial without zeros at the extensions that are isomorphic to a bundle**, as a function
of their standard sections, on the complement of an irreducible hypersurface. -/
theorem exists_eval_eq_mul_zpow [IsAlgClosed k] (hw : IsComplementBasis M.det w)
    (hB : B₀.map C.i₀ = M * B₁.map C.i₁) {f : MvPolynomial (Fin h × Fin m) k} (hf : Irreducible f)
    (hfS : ∀ S : Matrix (Fin h) (Fin m) k, f.eval (fun p => S p.1 p.2) ≠ 0 → IsIndependent B₀ B₁ S)
    {P : MvPolynomial (Fin m × Fin N) k}
    (hP : ∀ x, IsEquivalent M (familyMatrix M.det w x) → P.eval x ≠ 0) :
    ∃ (c : k) (i : ℤ), ∀ (S : Matrix (Fin h) (Fin m) k) (x : Fin m × Fin N → k),
      f.eval (fun p => S p.1 p.2) ≠ 0 → IsExtension M (familyMatrix M.det w x)
        (B₀ * S.map (algebraMap k _)) (B₁ * S.map (algebraMap k _)) →
          P.eval x = c * f.eval (fun p => S p.1 p.2) ^ i := by
  let S' : Matrix (Fin h) (Fin m) (Localization.Away f) := of fun a j =>
    algebraMap _ _ (MvPolynomial.X (a, j) : MvPolynomial (Fin h × Fin m) k)
  have hy (y : Localization.Away f →ₐ[k] k) (g : MvPolynomial (Fin h × Fin m) k) :
      g.eval (fun p => S'.map y p.1 p.2) = y (algebraMap _ _ g) := by
    have h1 : MvPolynomial.aeval (fun p : Fin h × Fin m => S'.map y p.1 p.2) =
        y.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin h × Fin m) k) (Localization.Away f)) :=
      MvPolynomial.algHom_ext fun p => MvPolynomial.aeval_X _ _
    exact congrArg (· g) h1
  have hyf (y : Localization.Away f →ₐ[k] k) : y (algebraMap _ _ f) ≠ 0 :=
    ((IsLocalization.Away.algebraMap_isUnit f).map y).ne_zero
  obtain ⟨x, hx⟩ := exists_forall_isExtension hw hB (S := S') fun y => hfS _ (hy y f ▸ hyf y)
  have hyP (y : Localization.Away f →ₐ[k] k) : y (MvPolynomial.aeval x P) = P.eval (y ∘ x) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  obtain ⟨c, i, hc⟩ := exists_eq_mul_zpow hf (p := MvPolynomial.aeval x P) fun y =>
    hyP y ▸ hP _ (hx y).isEquivalent
  refine ⟨c, i, fun S z hS hz => ?_⟩
  let y : Localization.Away f →ₐ[k] k := IsLocalization.liftAlgHom (M := .powers f)
    (f := MvPolynomial.aeval fun p : Fin h × Fin m => S p.1 p.2) (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow]
      exact (isUnit_iff_ne_zero.2 hS).pow n)
  have hyS : S'.map y = S := by
    ext a j
    exact (IsLocalization.lift_eq _ _).trans (MvPolynomial.aeval_X _ _)
  have hz' : y ∘ x = z := (hx y).ext hw (hyS ▸ hz)
  rw [← hz', ← hyP, hc, ← hy, hyS]

/-- Isomorphic extensions are extensions with given standard sections, up to constants. -/
theorem IsEquivalent.exists_isExtension [IsAlgClosed k] {x : Fin m × Fin N → k} (hM : IsUnit M.det)
    (h : IsEquivalent M (familyMatrix M.det w x)) :
    ∃ c : k, c ≠ 0 ∧ ∃ S₀ S₁, IsExtension M (familyMatrix M.det w (c • x)) S₀ S₁ := by
  obtain ⟨u₀, u₁, hu⟩ := h
  obtain ⟨r, hr₀, hr₁⟩ := MainEquivalence.exists_algebraMap_eq_of_global (C := C) (a := u₀.1.det)
    (b := u₁.1.det) (by
      have h1 := congrArg det hu
      rw [det_mul, det_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det,
        ← AlgHom.map_det, familyMatrix, det_extensionMatrix, mul_comm (C.i₀ _)] at h1
      exact (hM.mul_left_cancel h1).symm)
  have hr : r ≠ 0 := by
    rintro rfl
    exact ((isUnit_iff_isUnit_det _).1 u₀.isUnit).ne_zero (hr₀.symm.trans (map_zero _))
  exact ⟨r⁻¹, inv_ne_zero hr, _, _, .of_det_eq hr hr₀.symm hr₁.symm hu⟩

/-- The values at two extensions with given standard sections. -/
theorem eval_mul_eval_eq_of_isExtension [IsAlgClosed k]
    {M : Matrix (Fin (m + 2)) (Fin (m + 2)) C.A} (hM : IsUnit M.det) (hM' : IsGenerated M)
    (hw : IsComplementBasis M.det w) {P Q : MvPolynomial (Fin (m + 1) × Fin N) k}
    (hP : ∀ x, IsEquivalent M (familyMatrix M.det w x) → P.eval x ≠ 0)
    (hQ : ∀ x, IsEquivalent M (familyMatrix M.det w x) → Q.eval x ≠ 0)
    (h : ∀ x (c : k), IsEquivalent M (familyMatrix M.det w x) → c ≠ 0 →
      P.eval (c • x) * Q.eval x = P.eval x * Q.eval (c • x))
    {x : Bool → Fin (m + 1) × Fin N → k} {S₀ : Bool → Matrix (Fin (m + 2)) (Fin (m + 1)) C.A₀}
    {S₁ : Bool → Matrix (Fin (m + 2)) (Fin (m + 1)) C.A₁}
    (hS : ∀ i, IsExtension M (familyMatrix M.det w (x i)) (S₀ i) (S₁ i)) :
    P.eval (x true) * Q.eval (x false) = P.eval (x false) * Q.eval (x true) := by
  have : Infinite k := IsAlgClosed.instInfinite
  have := C.finiteType₀
  obtain ⟨N', B₀, B₁, l, hB, hB₀, hB₁, hl⟩ := exists_matrix_rank_eq hM'
    (t := fun p : Bool × Fin (m + 1) => ((S₀ p.1).col p.2, (S₁ p.1).col p.2))
    fun p => (hS p.1).mem_globalSections p.2
  let S (i : Bool) : Matrix (Fin N') (Fin (m + 1)) k :=
    (1 : Matrix (Fin N') (Fin N') k).submatrix id fun j => l (i, j)
  have hSl {A : Type u} [CommRing A] [Algebra k A] (B : Matrix (Fin (m + 2)) (Fin N') A)
      (i : Bool) : B * (S i).map (algebraMap k A) = B.submatrix id fun j => l (i, j) := by
    rw [← submatrix_map, Matrix.map_one _ (map_zero _) (map_one _)]
    exact congrArg (fun U => U.submatrix id fun j => l (i, j)) (Matrix.mul_one B)
  replace hS (i : Bool) : IsExtension M (familyMatrix M.det w (x i))
      (B₀ * (S i).map (algebraMap k _)) (B₁ * (S i).map (algebraMap k _)) := by
    rw [hSl, hSl]
    convert hS i using 1
    · ext a j
      exact congrFun (congrArg Prod.fst (hl (i, j))) a
    · ext a j
      exact congrFun (congrArg Prod.snd (hl (i, j))) a
  obtain ⟨I, hI, -, hIS⟩ := exists_isPrime_isIndependent_iff ((isUnit_iff_isUnit_det M).2 hM) hB hB₀
    hB₁ (Nat.lt_succ_self (m + 1))
  obtain ⟨f, hfI, hf, hf₁, hf₂⟩ := exists_irreducible hI ((hIS _).1 (hS true).isIndependent)
    ((hIS _).1 (hS false).isIndependent)
  have hfS (S : Matrix (Fin N') (Fin (m + 1)) k) (hS : f.eval (fun p => S p.1 p.2) ≠ 0) :
      IsIndependent B₀ B₁ S := (hIS S).2 ⟨f, hfI, hS⟩
  obtain ⟨c, i, hc⟩ := exists_eval_eq_mul_zpow hw hB hf hfS hP
  obtain ⟨d, j, hd⟩ := exists_eval_eq_mul_zpow hw hB hf hfS hQ
  have hf0 : f.eval 0 = 0 := by
    by_contra h0
    obtain ⟨J, hJ⟩ := Ideal.exists_maximal C.A₀
    obtain ⟨y, -⟩ := Unicity.exists_algHom_ker_eq (k := k) J
    exact ((hfS 0 h0).1 y).ne_zero 0
      (congrArg (fun U : Matrix _ _ k => U.col 0) (Matrix.mul_zero _))
  have h1 := hc _ _ hf₁ (hS true)
  have h2 := hd _ _ hf₁ (hS true)
  have hij : i - j = 0 := by
    -- the line through the tuple and zero
    let g : Polynomial k := MvPolynomial.aeval (fun p => .C (S true p.1 p.2) * .X) f
    have hg (r : k) : g.eval r = f.eval fun p => (r • S true) p.1 p.2 := by
      rw [← Polynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe,
        ← AlgHom.comp_apply]
      congr 1
      refine MvPolynomial.algHom_ext fun p => ?_
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul,
        Polynomial.aeval_X, Polynomial.aeval_C, mul_comm]
      rfl
    refine eq_zero_of_eval_zpow_eq (g := g) ?_ ?_ fun r hr hgr => ?_
    · rw [hg, zero_smul]
      exact hf0
    · rw [hg, one_smul]
      exact hf₁
    · rw [hg] at hgr
      have hr' : IsExtension M (familyMatrix M.det w ((r ^ (m + 2))⁻¹ • x true))
          (B₀ * (r • S true).map (algebraMap k _)) (B₁ * (r • S true).map (algebraMap k _)) := by
        rw [Matrix.map_smul _ r (fun a => by simp [Algebra.smul_def]),
          Matrix.map_smul _ r (fun a => by simp [Algebra.smul_def]), Matrix.mul_smul,
          Matrix.mul_smul]
        exact (hS true).smul hr
      have hP' := hP _ (hS true).isEquivalent
      have hQ' := hQ _ (hS true).isEquivalent
      have h3 := h _ _ (hS true).isEquivalent (inv_ne_zero (pow_ne_zero (m + 2) hr))
      rw [h1] at hP'
      rw [h2] at hQ'
      rw [hc _ _ hgr hr', hd _ _ hgr hr', h1, h2] at h3
      rw [hg, hg, one_smul, zpow_sub₀ hgr, zpow_sub₀ hf₁,
        div_eq_div_iff (zpow_ne_zero _ hgr) (zpow_ne_zero _ hf₁)]
      refine mul_left_cancel₀
        (mul_ne_zero (left_ne_zero_of_mul hP') (left_ne_zero_of_mul hQ')) ?_
      linear_combination h3
  rw [h1, h2, hc _ _ hf₂ (hS false), hd _ _ hf₂ (hS false), sub_eq_zero.1 hij]
  ring

/-- **Invertible functions are constant along isomorphic extensions**, if the bundle is generated by
global sections and they do not change under multiplication by constants. -/
theorem eval_mul_eval_eq [IsAlgClosed k] (hτ : IsUnit τ) (hw : IsComplementBasis τ w)
    {v v' : Fin m × Fin N → k} (hv : IsGenerated (familyMatrix τ w v))
    {P Q : MvPolynomial (Fin m × Fin N) k}
    (hP : ∀ x, IsEquivalent (familyMatrix τ w v) (familyMatrix τ w x) → P.eval x ≠ 0)
    (hQ : ∀ x, IsEquivalent (familyMatrix τ w v) (familyMatrix τ w x) → Q.eval x ≠ 0)
    (h : ∀ x (c : k), IsEquivalent (familyMatrix τ w v) (familyMatrix τ w x) → c ≠ 0 →
      P.eval (c • x) * Q.eval x = P.eval x * Q.eval (c • x))
    (hv' : IsEquivalent (familyMatrix τ w v) (familyMatrix τ w v')) :
    P.eval v * Q.eval v' = P.eval v' * Q.eval v := by
  obtain _ | m := m
  · rw [Subsingleton.elim v' v]
  obtain ⟨M, hM⟩ : ∃ M, M = familyMatrix τ w v := ⟨_, rfl⟩
  obtain rfl : M.det = τ := hM ▸ det_extensionMatrix ..
  have hv₀ : IsEquivalent M (familyMatrix M.det w v) := hM ▸ ⟨1, 1, by simp⟩
  rw [← hM] at hv hv' hP hQ h
  obtain ⟨c, hc, S₀, S₁, hS⟩ := hv₀.exists_isExtension hτ
  obtain ⟨c', hc', S₀', S₁', hS'⟩ := hv'.exists_isExtension hτ
  have h1 := eval_mul_eval_eq_of_isExtension hτ hv hw hP hQ h
    (x := fun i => cond i (c • v) (c' • v')) (S₀ := fun i => cond i S₀ S₀')
    (S₁ := fun i => cond i S₁ S₁') (Bool.rec hS' hS)
  dsimp only [cond] at h1
  refine mul_left_cancel₀ (mul_ne_zero (hQ _ hS.isEquivalent) (hQ _ hS'.isEquivalent)) ?_
  linear_combination Q.eval v * Q.eval v' * h1 - Q.eval (c' • v') * Q.eval v' * h v c hv₀ hc +
    Q.eval (c • v) * Q.eval v * h v' c' hv' hc'

end TwistedModuli
