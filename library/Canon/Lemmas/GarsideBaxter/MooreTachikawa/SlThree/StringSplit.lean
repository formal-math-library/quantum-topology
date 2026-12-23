/-
Nilpotent odd endomorphisms of a graded vector space split into strings.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# String bases

Let `X` be a nilpotent endomorphism of a finite-dimensional space that anticommutes with an
involution `σ`.  Then the space has a basis of strings: vectors `X ^ k u`, for eigenvectors `u`
of `σ` and `k` smaller than the length of the string of `u`.  A longest string has an invariant
complement, cut out by a functional that is one at the end of the string.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.IsStringBasis`: a basis of strings.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.exists_isStringBasis`: it exists.
-/

open Module

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- The eigenvectors `u i` of `σ`, with the lengths `L i`, give a basis of strings of `X`. -/
structure IsStringBasis (σ X : End ℂ U) {ι : Type} (L : ι → ℕ) (u : ι → U) : Prop where
  /-- The starts are eigenvectors. -/
  eigen : ∀ i, σ (u i) = u i ∨ σ (u i) = -u i
  /-- The strings end. -/
  pow_eq_zero : ∀ i, (X ^ L i) (u i) = 0
  /-- The strings are independent. -/
  linearIndependent : LinearIndependent ℂ fun p : Σ i, Fin (L i) ↦ (X ^ (p.2 : ℕ)) (u p.1)
  /-- The strings span. -/
  span_eq_top : Submodule.span ℂ (Set.range fun p : Σ i, Fin (L i) ↦ (X ^ (p.2 : ℕ)) (u p.1)) = ⊤

/-- A power of an endomorphism anticommuting with an involution anticommutes up to its sign. -/
theorem apply_pow_of_anticomm {σ X : End ℂ U} (h : ∀ v, σ (X v) = -X (σ v)) (k : ℕ) (v : U) :
    σ ((X ^ k) v) = (-1 : ℂ) ^ k • (X ^ k) (σ v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', End.mul_apply, h, ih, map_smul, End.mul_apply, pow_succ',
      mul_smul, neg_one_smul]

/-- A nilpotent endomorphism anticommuting with an involution has a basis of strings. -/
theorem exists_isStringBasis [FiniteDimensional ℂ U] {σ X : End ℂ U} (hσ : ∀ v, σ (σ v) = v)
    (h : ∀ v, σ (X v) = -X (σ v)) (hX : IsNilpotent X) :
    ∃ (n : ℕ) (L : Fin n → ℕ) (u : Fin n → U), IsStringBasis σ X L u := by
  induction hn : finrank ℂ U using Nat.strong_induction_on generalizing U with
  | _ d ih =>
  rcases subsingleton_or_nontrivial U with hU | hU
  · refine ⟨0, Fin.elim0, Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, ?_,
      Subsingleton.elim _ _⟩⟩
    exact linearIndependent_empty_type
  obtain ⟨m, hm, hmin⟩ : ∃ m, X ^ (m + 1) = 0 ∧ X ^ m ≠ 0 := by
    classical
    have h0 : Nat.find hX ≠ 0 := fun e ↦ by
      simpa [e] using Nat.find_spec hX
    refine ⟨Nat.find hX - 1, ?_, Nat.find_min hX (by omega)⟩
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)]
    exact Nat.find_spec hX
  -- a homogeneous vector whose string is longest
  obtain ⟨v, hv, hvσ⟩ : ∃ v, (X ^ m) v ≠ 0 ∧ (σ v = v ∨ σ v = -v) := by
    obtain ⟨v, hv⟩ : ∃ v, (X ^ m) v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hmin (LinearMap.ext hc)
    by_cases hp : (X ^ m) (v + σ v) = 0
    · refine ⟨v - σ v, fun hq ↦ hv ?_, Or.inr (by rw [map_sub, hσ, neg_sub])⟩
      have : (2 : ℂ) • (X ^ m) v = 0 := by
        rw [← map_smul, show (2 : ℂ) • v = (v + σ v) + (v - σ v) by module, map_add, hp, hq,
          add_zero]
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    · exact ⟨v + σ v, hp, Or.inl (by rw [map_add, hσ, add_comm])⟩
  obtain ⟨ε, hε, hεv⟩ : ∃ ε : ℂ, ε * ε = 1 ∧ σ v = ε • v := hvσ.elim
    (fun e ↦ ⟨1, one_mul 1, by rw [one_smul, e]⟩)
    (fun e ↦ ⟨-1, by ring, by rw [neg_one_smul, e]⟩)
  let w : ℕ → U := fun k ↦ (X ^ k) v
  have hw : ∀ k, σ (w k) = ((-1) ^ k * ε) • w k := fun k ↦ by
    rw [apply_pow_of_anticomm h, hεv, map_smul, smul_smul]
  have hwz : ∀ k, m < k → w k = 0 := fun k hk ↦ by
    show (X ^ k) v = 0
    rw [← Nat.sub_add_cancel (show m + 1 ≤ k from hk), pow_add, hm, mul_zero]
    rfl
  -- a functional that is one at the end and odd or even as the end
  obtain ⟨φ, hφ, hφσ⟩ : ∃ φ : Module.Dual ℂ U, φ (w m) = 1 ∧
      ∀ z, φ (σ z) = (-1) ^ m * ε * φ z := by
    obtain ⟨ψ₀, hψ₀⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Module.Dual ℂ U, ψ ((X ^ m) v) = 1 :=
      ⟨(ψ₀ ((X ^ m) v))⁻¹ • ψ₀, by simp [hψ₀]⟩
    refine ⟨(2⁻¹ : ℂ) • (ψ + ((-1) ^ m * ε) • ψ ∘ₗ σ), ?_, fun z ↦ ?_⟩
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, hw, map_smul,
        smul_eq_mul]
      rw [show ψ (w m) = 1 from hψ, mul_one,
        show (-1 : ℂ) ^ m * ε * ((-1) ^ m * ε) = ((-1) ^ m * (-1) ^ m) * (ε * ε) by ring, hε,
        ← pow_add, Even.neg_one_pow ⟨m, rfl⟩]
      norm_num
    · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, hσ, smul_eq_mul]
      have h1 : ((-1 : ℂ) ^ m * ε) * ((-1) ^ m * ε) = 1 := by
        rw [mul_mul_mul_comm, hε, mul_one, ← pow_add, Even.neg_one_pow ⟨m, rfl⟩]
      linear_combination (-(2⁻¹ : ℂ) * ψ (σ z)) * h1
  let Φ : U →ₗ[ℂ] Fin (m + 1) → ℂ :=
    LinearMap.pi fun k ↦ φ ∘ₗ X ^ (m - (k : ℕ))
  let ρ : (Fin (m + 1) → ℂ) →ₗ[ℂ] U := Fintype.linearCombination ℂ fun k ↦ w k
  have hΦw : ∀ a b : Fin (m + 1), Φ (w a) b = φ (w (m - b + a)) := fun a b ↦ by
    simp [Φ, w, pow_add]
  have hbij : Function.Bijective (Φ ∘ₗ ρ) := by
    have hinj : Function.Injective (Φ ∘ₗ ρ) := by
      refine (injective_iff_map_eq_zero _).2 fun c hc ↦ funext fun b ↦ ?_
      induction b using WellFoundedLT.induction
      rename_i b hb
      have := congrFun hc b
      simp only [LinearMap.comp_apply, ρ, Fintype.linearCombination_apply, map_sum, map_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hΦw, Pi.zero_apply] at this
      rwa [Finset.sum_eq_single b (fun a _ hab ↦ ?_) (fun e ↦ absurd (Finset.mem_univ b) e),
        show m - (b : ℕ) + b = m by omega, hφ, mul_one] at this
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · rw [hb a hlt, Pi.zero_apply, zero_mul]
      · rw [hwz _ (by omega), map_zero, mul_zero]
    exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  have hΦsurj : Function.Surjective Φ := Function.Surjective.of_comp (g := ρ) hbij.2
  -- the complement is stable
  have hKX : ∀ z ∈ LinearMap.ker Φ, X z ∈ LinearMap.ker Φ := fun z hz ↦ funext fun k ↦ by
    show φ ((X ^ (m - (k : ℕ))) (X z)) = 0
    rw [← End.mul_apply, ← pow_succ]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · simp [hm]
    · rw [Fin.val_succ, show m - (k + 1) + 1 = m - k by omega]
      exact congrFun (LinearMap.mem_ker.1 hz) k.castSucc
  have hKσ : ∀ z ∈ LinearMap.ker Φ, σ z ∈ LinearMap.ker Φ := fun z hz ↦ funext fun k ↦ by
    show φ ((X ^ (m - (k : ℕ))) (σ z)) = 0
    have e : φ ((X ^ (m - (k : ℕ))) z) = 0 := congrFun (LinearMap.mem_ker.1 hz) k
    have e' := hφσ ((X ^ (m - (k : ℕ))) z)
    rw [apply_pow_of_anticomm h, map_smul, e, mul_zero, smul_eq_mul] at e'
    exact (mul_eq_zero.1 e').resolve_left (pow_ne_zero _ (by norm_num))
  have hfin : finrank ℂ (LinearMap.ker Φ) + (m + 1) = finrank ℂ U := by
    rw [← LinearMap.finrank_range_add_finrank_ker Φ, LinearMap.range_eq_top.2 hΦsurj,
      finrank_top, Module.finrank_fin_fun, add_comm]
  obtain ⟨n, L, u, hu⟩ := ih _ (show finrank ℂ (LinearMap.ker Φ) < d by omega)
    (σ := σ.restrict hKσ) (X := X.restrict hKX) (fun z ↦ Subtype.ext (hσ z))
    (fun z ↦ Subtype.ext (h z)) (Module.End.isNilpotent.restrict hKX hX) rfl
  have hpow : ∀ (k : ℕ) (z : LinearMap.ker Φ),
      (((X.restrict hKX) ^ k) z : U) = (X ^ k) z := fun k z ↦ by
    rw [Module.End.pow_restrict]
    rfl
  let L' : Fin (n + 1) → ℕ := Fin.cons (m + 1) L
  let u' : Fin (n + 1) → U := Fin.cons v fun i ↦ (u i : U)
  have hspan : Submodule.span ℂ
      (Set.range fun p : Σ i, Fin (L' i) ↦ (X ^ (p.2 : ℕ)) (u' p.1)) = ⊤ := by
    refine eq_top_iff.2 fun z _ ↦ ?_
    obtain ⟨c, hc⟩ := hbij.2 (Φ z)
    rw [← add_sub_cancel (ρ c) z]
    refine add_mem ?_ ?_
    · simp only [ρ, Fintype.linearCombination_apply]
      exact sum_mem fun k _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨0, k⟩, rfl⟩)
    · have hz : z - ρ c ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hc, sub_self]
      have hle : (Submodule.span ℂ (Set.range fun p : Σ i, Fin (L i) ↦
          ((X.restrict hKX) ^ (p.2 : ℕ)) (u p.1))).map (LinearMap.ker Φ).subtype ≤
          Submodule.span ℂ (Set.range fun p : Σ i, Fin (L' i) ↦ (X ^ (p.2 : ℕ)) (u' p.1)) := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨⟨i, k⟩, rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨⟨i.succ, k⟩, (hpow k (u i)).symm⟩
      rw [hu.span_eq_top, Submodule.map_top, Submodule.range_subtype] at hle
      exact hle hz
  refine ⟨n + 1, L', u', fun i ↦ ?_, fun i ↦ ?_, ?_, hspan⟩
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact hvσ
    · exact (hu.eigen i).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · exact hwz (m + 1) m.lt_succ_self
    · exact (hpow _ (u i)).symm.trans (congrArg Subtype.val (hu.pow_eq_zero i))
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge ?_
    have hcard := linearIndependent_iff_card_eq_finrank_span.1 hu.linearIndependent
    rw [Set.finrank, hu.span_eq_top, finrank_top, Fintype.card_sigma] at hcard
    rw [Fintype.card_sigma, Fin.sum_univ_succ, ← hfin, ← hcard]
    simp [L', add_comm]

end GarsideBaxter.MooreTachikawa.SlThree
