/-
Maps of `CF⁻` on the basis `[x, i]` of `CFK^∞`.
-/
import Canon.KnotFloer.Upsilon
import Canon.Lemmas.HeegaardFloer.MonomialSpan
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Extending maps of `CF⁻` to `CFK^∞`

A chain of the free module over `F₂[U]` on `G` has, for every integer `i`, an image in the space on
the pairs `[x, i]`: the image of `U^{-i}` times the chain.  A map linear over `F₂[U]` thereby
extends to the space on the pairs, functorially, and the differential of `CFK^∞` is the extension
of the differential of `CF⁻`.

## Main results

* `KnotFloer.IsUpsilon.infTerms_apply`: the coefficients of `U^{-i}` times a chain.
* `KnotFloer.IsUpsilon.infMap_infTerms`, `KnotFloer.IsUpsilon.infMap_comp`: functoriality.
* `KnotFloer.IsUpsilon.infDifferential_eq_infMap`: the differential is an extension.
* `KnotFloer.IsUpsilon.exists_infTerms_eq`: the chains with all levels at most `i`.
* `KnotFloer.IsUpsilon.mem_maslovPiece_iff`, `KnotFloer.IsUpsilon.mem_alexanderLevel_iff`: the
  Maslov pieces and the Alexander levels by their monomials.
-/

open HeegaardFloer MvPolynomial

noncomputable section

namespace KnotFloer.IsUpsilon

variable {G G' G'' : Type*}

/-- The chain `U^{-i}` times a chain of `CF⁻`, in the basis `[x, l]` of `CFK^∞`. -/
def infTerms (i : ℤ) :
    (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2) :=
  Finsupp.lsum (ZMod 2) fun y => (MvPolynomial.basisMonomials (Fin 1) (ZMod 2)).constr (ZMod 2)
    fun k => Finsupp.single (y, i - (k 0 : ℤ)) 1

/-- The map `infTerms` written as a sum over the monomials. -/
theorem infTerms_eq_sum (i : ℤ) (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    infTerms i c =
      c.sum fun y p => ∑ k ∈ p.support, Finsupp.single (y, i - (k 0 : ℤ)) (p.coeff k) := by
  rw [infTerms, Finsupp.lsum_apply]
  refine Finsupp.sum_congr fun y _ => ?_
  rw [Module.Basis.constr_apply]
  simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  rfl

/-- A monomial goes to one basis element. -/
theorem infTerms_single_monomial (i : ℤ) (y : G) (k : Fin 1 →₀ ℕ) (a : ZMod 2) :
    infTerms i (Finsupp.single y (monomial k a)) = Finsupp.single (y, i - (k 0 : ℤ)) a := by
  rw [infTerms, Finsupp.lsum_single, show monomial k a = a • monomial k (1 : ZMod 2) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul,
    show monomial k (1 : ZMod 2) = basisMonomials (Fin 1) (ZMod 2) k from rfl,
    Module.Basis.constr_basis, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- A generator goes to `[x, i]`. -/
theorem infTerms_single_one (i : ℤ) (y : G) :
    infTerms i (Finsupp.single y 1) = Finsupp.single (y, i) 1 := by
  simpa using infTerms_single_monomial i y 0 1

/-- Two elements agree when they agree on the monomials. -/
theorem linearMap_ext_monomial {V : Type*} [AddCommMonoid V] [Module (ZMod 2) V]
    {f g : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[ZMod 2] V}
    (h : ∀ y k a, f (Finsupp.single y (monomial k a)) = g (Finsupp.single y (monomial k a)))
    (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) : f c = g c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw]
  | single y p =>
    induction p using MvPolynomial.induction_on' with
    | monomial k a => exact h y k a
    | add p q hp hq => rw [Finsupp.single_add, map_add, map_add, hp, hq]

/-- Multiplication by `U^k` lowers every `i` by `k`. -/
theorem infTerms_monomial_smul (i : ℤ) (k : Fin 1 →₀ ℕ) (a : ZMod 2)
    (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    infTerms i (monomial k a • c) = a • infTerms (i - (k 0 : ℤ)) c := by
  refine linearMap_ext_monomial (f := infTerms i ∘ₗ
      (LinearMap.lsmul (MvPolynomial (Fin 1) (ZMod 2))
        (G →₀ MvPolynomial (Fin 1) (ZMod 2)) (monomial k a)).restrictScalars (ZMod 2))
    (g := a • infTerms (i - (k 0 : ℤ))) (fun y l b => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.lsmul_apply,
    LinearMap.smul_apply, Finsupp.smul_single, smul_eq_mul, monomial_mul,
    infTerms_single_monomial, Finsupp.add_apply, Nat.cast_add, sub_sub]

/-- The coefficient of `U^{-i}` times a chain at `[y, l]`. -/
theorem infTerms_apply (i : ℤ) (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) (y : G) (l : ℤ) :
    infTerms i c (y, l) =
      if l ≤ i then coeff (Finsupp.single 0 (i - l).toNat) (c y) else 0 := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    simp only [map_add, Finsupp.add_apply, hv, hw, coeff_add]
    split_ifs <;> simp
  | single y' p =>
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq =>
      simp only [Finsupp.single_add, map_add, Finsupp.add_apply, hp, hq, coeff_add]
      split_ifs <;> simp
    | monomial k a =>
      rw [infTerms_single_monomial]
      simp only [Finsupp.single_apply, Prod.mk.injEq]
      by_cases hy : y' = y
      · subst hy
        by_cases hk : i - (k 0 : ℤ) = l
        · have h1 : l ≤ i := by omega
          have h2 : Finsupp.single (0 : Fin 1) (i - l).toNat = k := Finsupp.ext fun j => by
            rw [Subsingleton.elim j 0, Finsupp.single_eq_same]; omega
          simp [hk, h1, h2]
        · rw [if_neg (fun h => hk h.2), if_pos rfl, coeff_monomial]
          split_ifs with h1 h2 <;> try rfl
          exact absurd (by rw [h2, Finsupp.single_eq_same]; omega) hk
      · simp [hy]

/-- The coefficient at `[y, i - k]` is that of `U^k y`. -/
theorem infTerms_apply_sub (i : ℤ) (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) (y : G)
    (k : Fin 1 →₀ ℕ) : infTerms i c (y, i - (k 0 : ℤ)) = coeff k (c y) := by
  rw [infTerms_apply, if_pos (by omega)]
  refine congrArg (fun m => coeff m (c y)) (Finsupp.ext fun j => ?_)
  rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  omega

/-- The basis elements of `U^{-i}` times a chain come from its monomials. -/
theorem exists_of_infTerms_apply_ne_zero {i : ℤ} {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    {e : G × ℤ} (h : infTerms i c e ≠ 0) :
    ∃ k : Fin 1 →₀ ℕ, e.2 = i - (k 0 : ℤ) ∧ coeff k (c e.1) ≠ 0 := by
  obtain ⟨y, l⟩ := e
  rw [infTerms_apply] at h
  by_cases hl : l ≤ i
  · rw [if_pos hl] at h
    exact ⟨_, by simp; omega, h⟩
  · simp [hl] at h

/-- A chain is determined by `U^{-i}` times it. -/
theorem infTerms_injective (i : ℤ) :
    Function.Injective (infTerms (G := G) i) := fun c c' h => by
  refine Finsupp.ext fun y => MvPolynomial.ext _ _ fun k => ?_
  rw [← infTerms_apply_sub i c y k, h, infTerms_apply_sub]

/-- The chains with all `l ≤ i` are `U^{-i}` times chains of `CF⁻`. -/
theorem exists_infTerms_eq (i : ℤ) (c : G × ℤ →₀ ZMod 2) (h : ∀ e ∈ c.support, e.2 ≤ i) :
    ∃ c' : G →₀ MvPolynomial (Fin 1) (ZMod 2), infTerms i c' = c := by
  refine ⟨∑ e ∈ c.support, Finsupp.single e.1
    (monomial (Finsupp.single 0 (i - e.2).toNat) (c e)), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← Finsupp.sum_single c]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [infTerms_single_monomial, Finsupp.single_eq_same]
  have := h e he
  exact congrArg₂ _ (Prod.ext rfl (by simp only; omega)) rfl

/-- The extension to `CFK^∞` of a map of `CF⁻` that is linear over `F₂[U]`. -/
def infMap (φ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G' × ℤ →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun e => infTerms e.2 (φ (Finsupp.single e.1 1))

/-- The differential of `CFK^∞` is the extension of that of `CF⁻`. -/
theorem infDifferential_eq_infMap
    (δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))) : IsUpsilon.infDifferential δ = infMap δ := by
  rw [IsUpsilon.infDifferential, infMap]
  simp only [infTerms_eq_sum]

/-- The extension on a basis element. -/
theorem infMap_single (φ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) (e : G × ℤ) :
    infMap φ (Finsupp.single e 1) = infTerms e.2 (φ (Finsupp.single e.1 1)) := by
  rw [infMap, Finsupp.linearCombination_single, one_smul]

/-- The extension commutes with `U^{-i}`. -/
theorem infMap_infTerms (φ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) (i : ℤ)
    (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) : infMap φ (infTerms i c) = infTerms i (φ c) := by
  refine linearMap_ext_monomial (f := infMap φ ∘ₗ infTerms i)
    (g := infTerms i ∘ₗ φ.restrictScalars (ZMod 2)) (fun y k a => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, infTerms_single_monomial]
  rw [show Finsupp.single y (monomial k a) = monomial k a • Finsupp.single y (1 :
      MvPolynomial (Fin 1) (ZMod 2)) by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, infTerms_monomial_smul, ← Finsupp.smul_single_one, map_smul, infMap_single]

/-- The extension of the identity is the identity. -/
theorem infMap_id : infMap (LinearMap.id : (G →₀ MvPolynomial (Fin 1) (ZMod 2))
    →ₗ[MvPolynomial (Fin 1) (ZMod 2)] _) = LinearMap.id := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  simp [infMap_single, infTerms_single_one]

/-- The extension of a composite. -/
theorem infMap_comp
    (ψ : (G' →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G'' →₀ MvPolynomial (Fin 1) (ZMod 2)))
    (φ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    infMap (ψ ∘ₗ φ) = infMap ψ ∘ₗ infMap φ := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  simp [infMap_single, infMap_infTerms]

/-- The extension of a sum. -/
theorem infMap_add (φ ψ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) : infMap (φ + ψ) = infMap φ + infMap ψ := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  simp [infMap_single]

/-- The extension of a difference. -/
theorem infMap_sub (φ ψ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin 1) (ZMod 2))) : infMap (φ - ψ) = infMap φ - infMap ψ := by
  refine Finsupp.lhom_ext' fun e => LinearMap.ext_ring ?_
  simp [infMap_single]

/-- The Maslov piece consists of the chains whose monomials have that grading. -/
theorem mem_maslovPiece_iff {M : G → ℤ} {d : ℤ} {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)} :
    c ∈ maslovPiece M d ↔ ∀ y k, coeff k (c y) ≠ 0 → M y - 2 * (k 0 : ℤ) = d := by
  classical
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨x, m, hm, rfl⟩ := hv
      intro y k hk
      rw [Finsupp.single_apply] at hk
      split_ifs at hk with hy
      · rw [coeff_monomial] at hk
        split_ifs at hk with hmk
        · subst hy hmk; simpa using hm
        · exact absurd rfl hk
      · simp at hk
    | zero => simp
    | add v w _ _ hv hw =>
      intro y k hk
      rw [Finsupp.add_apply, coeff_add] at hk
      by_contra hne
      rw [of_not_not fun h => hne (hv y k h), of_not_not fun h => hne (hw y k h), add_zero] at hk
      exact hk rfl
    | neg v _ hv =>
      intro y k hk
      exact hv y k (by simpa using hk)
  · intro h
    rw [← Finsupp.sum_single c]
    refine sum_mem fun y _ => ?_
    show Finsupp.single y (c y) ∈ _
    rw [(c y).as_sum, ← Finsupp.singleAddHom_apply, map_sum]
    refine sum_mem fun k hk => ?_
    have hk' := mem_support_iff.1 hk
    rw [MonomialSpan.eq_one_of_ne_zero _ hk']
    exact AddSubgroup.subset_closure ⟨y, k, by simpa using h y k hk', rfl⟩

/-- The Alexander level consists of the chains whose monomials are at most at that level. -/
theorem mem_alexanderLevel_iff {A : G → Fin 1 → ℚ} {s : Fin 1 → ℚ}
    {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)} :
    c ∈ alexanderLevel id A s ↔ ∀ y k, coeff k (c y) ≠ 0 → A y 0 - (k 0 : ℚ) ≤ s 0 := by
  classical
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, m, hm, rfl⟩ := hv
      intro y k hk
      rw [Finsupp.single_apply] at hk
      split_ifs at hk with hy
      · rw [coeff_monomial] at hk
        split_ifs at hk with hmk
        · subst hy hmk
          simpa [Finset.filter_true_of_mem fun (i : Fin 1) _ => Subsingleton.elim i 0] using hm 0
        · exact absurd rfl hk
      · simp at hk
    | zero => simp
    | add v w _ _ hv hw =>
      intro y k hk
      rw [Finsupp.add_apply, coeff_add] at hk
      by_contra hne
      rw [of_not_not fun h => hne (hv y k h), of_not_not fun h => hne (hw y k h), add_zero] at hk
      exact hk rfl
    | smul p v _ hv =>
      intro y k hk
      rw [Finsupp.smul_apply, smul_eq_mul, coeff_mul] at hk
      obtain ⟨⟨k₁, k₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      rw [Finset.mem_antidiagonal] at hmem
      have h2 := hv y k₂ (right_ne_zero_of_mul hne)
      have : (k₂ 0 : ℚ) ≤ (k 0 : ℚ) := by
        rw [← hmem]; simp
      linarith
  · intro h
    rw [← Finsupp.sum_single c]
    refine sum_mem fun y _ => ?_
    show Finsupp.single y (c y) ∈ _
    rw [(c y).as_sum, ← Finsupp.singleAddHom_apply, map_sum]
    refine sum_mem fun k hk => ?_
    have hk' := mem_support_iff.1 hk
    rw [MonomialSpan.eq_one_of_ne_zero _ hk']
    refine Submodule.subset_span ⟨y, k, fun j => ?_, rfl⟩
    rw [Subsingleton.elim j 0,
      Finset.filter_true_of_mem fun (i : Fin 1) _ => Subsingleton.elim _ _]
    simpa using h y k hk'

end KnotFloer.IsUpsilon

end
