/-
The fixed points of the torus on the Hilbert schemes of points of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FixedIdeals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum

/-!
# The fixed points of the torus

An ideal of `ℂ[x, y]` that the torus keeps contains the monomials of its elements.  If its quotient
has finite dimension, the monomials outside it are those of the boxes of a Young diagram.

## Main results

* `FurtherNotions.HilbertAction.nonempty_quotient_equiv`: the functions on a fixed point.
* `FurtherNotions.HilbertAction.exists_eq_fixedIdeal_iff`: the fixed points are the ideals of diagrams.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open MvPolynomial

/-- The action of the torus on the functions on the plane. -/
def rescale (a b : ℂˣ) : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  aeval ![(a : ℂ) • X 0, (b : ℂ) • X 1]

theorem rescale_monomial (a b : ℂˣ) (m : Fin 2 →₀ ℕ) (c : ℂ) :
    rescale a b (monomial m c) = monomial m ((a : ℂ) ^ m 0 * (b : ℂ) ^ m 1 * c) := by
  rw [rescale, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_pow, smul_mul_smul_comm, algebraMap_eq]
  rw [mul_smul_comm, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, C_mul_monomial,
    smul_monomial, smul_eq_mul, mul_one]
  refine congrArg (fun e => monomial e _) (Finsupp.ext fun n => ?_)
  fin_cases n <;> simp

theorem coeff_rescale (a b : ℂˣ) (f : MvPolynomial (Fin 2) ℂ) (m : Fin 2 →₀ ℕ) :
    coeff m (rescale a b f) = (a : ℂ) ^ m 0 * (b : ℂ) ^ m 1 * coeff m f := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [rescale_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add f g hf hg => rw [map_add, coeff_add, coeff_add, hf, hg, mul_add]

/-- An ideal that the torus keeps contains the monomials of its elements. -/
theorem monomial_mem_of_stable {I : Ideal (MvPolynomial (Fin 2) ℂ)}
    (hI : ∀ a b : ℂˣ, ∀ f ∈ I, rescale a b f ∈ I) {f : MvPolynomial (Fin 2) ℂ} (hf : f ∈ I)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support) : monomial m (1 : ℂ) ∈ I := by
  classical
  induction hn : f.support.card using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases h : ∃ k ∈ f.support, k ≠ m
    · obtain ⟨k, hk, hkm⟩ := h
      set r : (Fin 2 →₀ ℕ) → ℂ := fun d => 2 ^ d 0 * 3 ^ d 1 with hr
      have hinj : ∀ d, r d = r k → d = k := fun d e => by
        have e' : 2 ^ d 0 * 3 ^ d 1 = 2 ^ k 0 * 3 ^ k 1 := by
          simp only [hr] at e
          exact_mod_cast e
        have h2 := congrArg (Nat.factorization · 2) e'
        have h3 := congrArg (Nat.factorization · 3) e'
        simp [Nat.factorization_mul, Nat.prime_two.factorization, Nat.prime_three.factorization]
          at h2 h3
        ext n
        fin_cases n
        · exact h2
        · exact h3
      set g := rescale (Units.mk0 2 two_ne_zero) (Units.mk0 3 (by norm_num)) f - r k • f with hg
      have hgI : g ∈ I := sub_mem (hI _ _ _ hf) (Submodule.smul_of_tower_mem I _ hf)
      have hc : ∀ d, coeff d g = (r d - r k) * coeff d f := fun d => by
        rw [hg, coeff_sub, coeff_rescale, coeff_smul, smul_eq_mul, sub_mul]
        rfl
      have hs : g.support = f.support.erase k := by
        ext d
        rw [Finset.mem_erase, mem_support_iff, mem_support_iff, hc, mul_ne_zero_iff, sub_ne_zero]
        exact and_congr_left fun _ => not_congr ⟨hinj d, fun e => by rw [e]⟩
      refine ih _ ?_ hgI (hs ▸ Finset.mem_erase.2 ⟨hkm.symm, hm⟩) rfl
      rw [hs, ← hn]
      exact Finset.card_erase_lt_of_mem hk
    · push Not at h
      have h1 : f = coeff m f • monomial m 1 := by
        ext d
        rw [coeff_smul, coeff_monomial]
        split_ifs with e
        · rw [e, smul_eq_mul, mul_one]
        · rw [smul_zero]
          by_contra h0
          exact e (h d (mem_support_iff.2 h0)).symm
      have := Submodule.smul_of_tower_mem I (coeff m f)⁻¹ hf
      rw [h1, coeff_smul, coeff_monomial, if_pos rfl, smul_smul] at this
      simpa [mem_support_iff.1 hm] using this

/-- The functions on the fixed point of a diagram have the basis of the monomials of its boxes. -/
theorem nonempty_quotient_equiv (μ : YoungDiagram) :
    Nonempty ((MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ) ≃ₗ[ℂ] (μ.cells → ℂ)) := by
  classical
  have hlt : ∀ c : μ.cells, c.1.2 < μ.rowLen c.1.1 := fun c =>
    YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 c.2)
  refine ⟨LinearEquiv.ofBijective (LinearMap.pi fun c : μ.cells => boxCoeff μ (hlt c))
    ⟨(injective_iff_map_eq_zero _).2 fun f hf => ?_, fun g =>
      ⟨∑ c : μ.cells, g c • Ideal.Quotient.mk _ (X 0 ^ c.1.2 * X 1 ^ c.1.1), funext fun c => ?_⟩⟩⟩
  · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    refine Ideal.Quotient.eq_zero_iff_mem.2 (mem_fixedIdeal.2 fun m hm => not_lt.1 fun h => ?_)
    have h1 := congrFun hf ⟨(m 1, m 0), (YoungDiagram.mem_cells _).2
      (YoungDiagram.mem_iff_lt_rowLen.2 h)⟩
    have h2 : coeff (exponents (m 0) (m 1)) f = 0 := h1
    refine mem_support_iff.1 hm ((congrArg (coeff · f) (Finsupp.ext fun n => ?_)).trans h2)
    fin_cases n <;> simp
  · rw [LinearMap.pi_apply, map_sum, Finset.sum_eq_single c]
    · rw [map_smul, boxCoeff_monomial, smul_eq_mul, mul_one]
    · intro d _ hd
      rw [map_smul]
      have : coeff (exponents c.1.2 c.1.1)
          (X 0 ^ d.1.2 * X 1 ^ d.1.1 : MvPolynomial (Fin 2) ℂ) = 0 := by
        rw [X_pow_mul_X_pow, coeff_monomial, if_neg fun e => hd (Subtype.ext (Prod.ext ?_ ?_))]
        · simpa using DFunLike.congr_fun e 1
        · simpa using DFunLike.congr_fun e 0
      exact (congrArg (g d • ·) this).trans (smul_zero _)
    · simp

/-- **The fixed points of the torus** on the Hilbert schemes of points of the plane are the ideals
of the Young diagrams. -/
theorem exists_eq_fixedIdeal_iff {I : Ideal (MvPolynomial (Fin 2) ℂ)} :
    (∃ μ, I = fixedIdeal μ) ↔
      Module.Finite ℂ (MvPolynomial (Fin 2) ℂ ⧸ I) ∧ ∀ a b : ℂˣ, ∀ f ∈ I, rescale a b f ∈ I := by
  constructor
  · rintro ⟨μ, rfl⟩
    obtain ⟨e⟩ := nonempty_quotient_equiv μ
    refine ⟨Module.Finite.equiv e.symm, fun a b f hf => mem_fixedIdeal.2 fun m hm => ?_⟩
    rw [mem_support_iff, coeff_rescale] at hm
    exact mem_fixedIdeal.1 hf m (mem_support_iff.2 (right_ne_zero_of_mul hm))
  · rintro ⟨hfin, hI⟩
    set S : Set (ℕ × ℕ) := {c | (X 0 ^ c.2 * X 1 ^ c.1 : MvPolynomial (Fin 2) ℂ) ∉ I} with hS
    have hmem : ∀ {f}, f ∈ I → ∀ m ∈ f.support,
        (X 0 ^ m 0 * X 1 ^ m 1 : MvPolynomial (Fin 2) ℂ) ∈ I := fun hf m hm => by
      rw [X_pow_mul_X_pow, show exponents (m 0) (m 1) = m by ext n; fin_cases n <;> simp]
      exact monomial_mem_of_stable hI hf hm
    have hli : LinearIndependent ℂ fun c : S =>
        (Ideal.Quotient.mk I (X 0 ^ c.1.2 * X 1 ^ c.1.1) : MvPolynomial (Fin 2) ℂ ⧸ I) := by
      classical
      refine linearIndependent_iff'.2 fun s g hg c hc => by_contra fun h0 => c.2 ?_
      have hc' : ∀ d : S, exponents d.1.2 d.1.1 = exponents c.1.2 c.1.1 → d = c := fun d e =>
        Subtype.ext (Prod.ext (by simpa using DFunLike.congr_fun e 1)
          (by simpa using DFunLike.congr_fun e 0))
      have h1 : ∑ d ∈ s, g d • (X 0 ^ d.1.2 * X 1 ^ d.1.1 : MvPolynomial (Fin 2) ℂ) ∈ I := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← hg]
        rfl
      have h2 := hmem h1 (exponents c.1.2 c.1.1) (by
        rw [mem_support_iff, coeff_sum, Finset.sum_eq_single c]
        · rwa [X_pow_mul_X_pow, coeff_smul, coeff_monomial, if_pos rfl, smul_eq_mul, mul_one]
        · intro d _ hd
          rw [X_pow_mul_X_pow, coeff_smul, coeff_monomial, if_neg fun e => hd (hc' d e), smul_zero]
        · exact fun h => absurd hc h)
      simpa using h2
    have hf : S.Finite := Set.finite_coe_iff.1 hli.finite_of_isNoetherian
    have hl : IsLowerSet (hf.toFinset : Set (ℕ × ℕ)) := by
      rw [Set.Finite.coe_toFinset]
      refine fun c d hdc hc hd => hc ?_
      have h1 := I.mul_mem_left (X 0 ^ (c.2 - d.2) * X 1 ^ (c.1 - d.1)) hd
      rwa [mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.sub_add_cancel hdc.2,
        Nat.sub_add_cancel hdc.1] at h1
    refine ⟨⟨hf.toFinset, hl⟩, ?_⟩
    have hrow : ∀ i j, YoungDiagram.rowLen ⟨hf.toFinset, hl⟩ j ≤ i ↔
        (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℂ) ∈ I := fun i j => by
      rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells,
        Set.Finite.mem_toFinset]
      exact not_not
    ext f
    rw [mem_fixedIdeal]
    refine ⟨fun hf m hm => (hrow _ _).2 (hmem hf m hm), fun h => ?_⟩
    rw [f.as_sum]
    refine sum_mem fun m hm => ?_
    have h1 := Submodule.smul_of_tower_mem I (coeff m f) ((hrow _ _).1 (h m hm))
    rwa [X_pow_mul_X_pow, smul_monomial, smul_eq_mul, mul_one,
      show exponents (m 0) (m 1) = m by ext n; fin_cases n <;> simp] at h1

end FurtherNotions.HilbertAction

end
