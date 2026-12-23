import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.ProdZPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Field

/-!
# Leading terms along a curve that tends to zero

A function of a small positive parameter can behave like a monomial in it.  So does a determinant
whose entries are monomials or zero, when one permutation has strictly the least exponent; and
this is so when every other permutation is improved by exchanging the first column that it gets
wrong with the column that takes its row.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.Leads`: the leading exponent and coefficient.

## Main statements

* `GarsideBaxter.DonaldsonThomas.leads_det`: the determinant of monomial entries.
-/

open Filter Topology

namespace GarsideBaxter.DonaldsonThomas

/-- The function `f` behaves like `c * t ^ e` as the positive parameter `t` tends to zero. -/
def Leads (f : ℝ → ℝ) (e : ℤ) (c : ℝ) : Prop :=
  Tendsto (fun t => f t * t ^ (-e)) (𝓝[>] 0) (𝓝 c)

namespace Leads

variable {f g : ℝ → ℝ} {e d : ℤ} {a b : ℝ}

/-- A monomial. -/
theorem monomial (e : ℤ) (c : ℝ) : Leads (fun t => c * t ^ e) e c :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [mul_assoc, ← zpow_add₀ ht.ne', add_neg_cancel, zpow_zero, mul_one]

/-- Functions that agree near zero lead alike. -/
theorem congr' (h : Leads f e a) (hfg : f =ᶠ[𝓝[>] 0] g) : Leads g e a :=
  Filter.Tendsto.congr' (hfg.mono fun t ht => by rw [ht]) h

/-- The product. -/
theorem mul (hf : Leads f e a) (hg : Leads g d b) : Leads (fun t => f t * g t) (e + d) (a * b) :=
  (Filter.Tendsto.mul hf hg).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [neg_add, zpow_add₀ ht.ne']
    ring

/-- The quotient. -/
theorem div (hf : Leads f e a) (hg : Leads g d b) (hb : b ≠ 0) :
    Leads (fun t => f t / g t) (e - d) (a / b) :=
  (Filter.Tendsto.div hf hg hb).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Pi.div_apply, neg_sub, zpow_neg, zpow_neg, zpow_sub₀ ht.ne']
    field_simp

/-- The absolute value. -/
theorem abs (hf : Leads f e a) : Leads (fun t => |f t|) e |a| :=
  (Filter.Tendsto.abs hf).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [abs_mul, abs_of_pos (zpow_pos ht (-e))]

/-- A function with a non-zero leading coefficient is not zero near zero. -/
theorem eventually_ne_zero (hf : Leads f e a) (ha : a ≠ 0) : ∀ᶠ t in 𝓝[>] 0, f t ≠ 0 :=
  (Tendsto.eventually_ne hf ha).mono fun _ => left_ne_zero_of_mul

/-- A function with a positive leading coefficient is positive near zero. -/
theorem eventually_pos (hf : Leads f e a) (ha : 0 < a) : ∀ᶠ t in 𝓝[>] 0, 0 < f t := by
  filter_upwards [Tendsto.eventually (f := fun t => f t * t ^ (-e)) hf (lt_mem_nhds ha),
    self_mem_nhdsWithin] with t h (ht : 0 < t)
  exact pos_of_mul_pos_left h (zpow_pos ht _).le

end Leads

variable {ι : Type*} [Fintype ι]

/-- The weight after exchanging two columns. -/
theorem sum_swap_lt [DecidableEq ι] (e : ι → ι → ℤ) (σ : Equiv.Perm ι) {i j : ι} (hij : i ≠ j)
    (h : e (σ j) i + e (σ i) j < e (σ i) i + e (σ j) j) :
    ∑ k, e ((σ * Equiv.swap i j) k) k < ∑ k, e (σ k) k := by
  have hsplit : ∀ f : ι → ℤ, ∑ k, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    intro f
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ i),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), add_assoc]
  rw [hsplit, hsplit]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [Finset.sum_congr rfl fun k hk => by
    rw [Equiv.swap_apply_of_ne_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)]]
  omega

/-- **The determinant of monomial entries.**  The rows are ordered; a permutation other than `σ₀`
has a first row that `σ₀` puts in another column, and exchanging the two columns concerned is
allowed and lowers the exponent. -/
theorem leads_det [LinearOrder ι] (p : ι → ι → Prop) (e : ι → ι → ℤ) (c : ι → ι → ℝ)
    (σ₀ : Equiv.Perm ι)
    (h₀ : ∀ i, p (σ₀ i) i)
    (hswap : ∀ σ : Equiv.Perm ι, (∀ i, p (σ i) i) → ∀ i j, i ≠ j → σ j = σ₀ i →
      σ₀ i < σ i → σ₀ i < σ₀ j → (∀ k, σ₀ k < σ₀ i → σ k = σ₀ k) →
      p (σ i) j ∧ e (σ j) i + e (σ i) j < e (σ i) i + e (σ j) j)
    (M : ℝ → Matrix ι ι ℝ) (hM : ∀ t, 0 < t → ∀ r i, p r i → M t r i = c r i * t ^ e r i)
    (hM₀ : ∀ t, 0 < t → ∀ r i, ¬p r i → M t r i = 0) :
    Leads (fun t => (M t).det) (∑ i, e (σ₀ i) i)
      ((Equiv.Perm.sign σ₀ : ℤ) * ∏ i, c (σ₀ i) i) := by
  classical
  set A := Finset.univ.filter fun σ : Equiv.Perm ι => ∀ i, p (σ i) i with hA
  set E : Equiv.Perm ι → ℤ := fun σ => ∑ i, e (σ i) i with hE
  have hmem : ∀ {σ}, σ ∈ A ↔ ∀ i, p (σ i) i := by simp [hA]
  have himprove : ∀ σ ∈ A, σ ≠ σ₀ → ∃ τ ∈ A, E τ < E σ := by
    intro σ hσ hne
    obtain ⟨i₁, hi₁⟩ : ∃ i, σ i ≠ σ₀ i := by
      by_contra! h
      exact hne (Equiv.ext h)
    obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun k => σ k ≠ σ₀ k).exists_min_image σ₀
      ⟨i₁, by simpa using hi₁⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
    have hbelow : ∀ k, σ₀ k < σ₀ i → σ k = σ₀ k := fun k hk => by
      by_contra h
      exact not_lt.2 (hmin k h) hk
    set j := σ.symm (σ₀ i) with hj
    have hσj : σ j = σ₀ i := σ.apply_symm_apply _
    have hij : i ≠ j := fun h => hi (h ▸ hσj)
    have h1 : σ₀ i < σ i := by
      refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (Ne.symm hi)
      have := hbelow (σ₀.symm (σ i)) (by simpa using h)
      rw [Equiv.apply_symm_apply] at this
      exact hi (by conv_rhs => rw [← σ.injective this]; simp)
    have h2 : σ₀ i < σ₀ j :=
      lt_of_le_of_ne (hmin j fun h => hij (σ₀.injective (hσj.symm.trans h)))
        fun h => hij (σ₀.injective h)
    obtain ⟨hp, hlt⟩ := hswap σ (hmem.1 hσ) i j hij hσj h1 h2 hbelow
    refine ⟨σ * Equiv.swap i j, hmem.2 fun k => ?_, sum_swap_lt e σ hij hlt⟩
    rcases eq_or_ne k i with rfl | hki
    · simpa [hσj] using h₀ k
    rcases eq_or_ne k j with rfl | hkj
    · simpa using hp
    · simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using hmem.1 hσ k
  obtain ⟨σm, hσm, hmin⟩ := A.exists_min_image E ⟨σ₀, hmem.2 h₀⟩
  obtain rfl : σm = σ₀ := by
    by_contra h
    obtain ⟨τ, hτ, hlt⟩ := himprove σm hσm h
    exact not_lt.2 (hmin τ hτ) hlt
  have hstrict : ∀ σ ∈ A, σ ≠ σm → E σm < E σ := fun σ hσ hne => by
    obtain ⟨τ, hτ, hlt⟩ := himprove σ hσ hne
    exact (hmin τ hτ).trans_lt hlt
  have hterm : ∀ σ, Tendsto
      (fun t => ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, M t (σ i) i) * t ^ (-E σm)) (𝓝[>] 0)
      (𝓝 (if σ = σm then ((Equiv.Perm.sign σm : ℤ) : ℝ) * ∏ i, c (σm i) i else 0)) := by
    intro σ
    by_cases hσ : ∀ i, p (σ i) i
    · have hprod : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, c (σ i) i) * t ^ (E σ - E σm) =
            ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, M t (σ i) i) * t ^ (-E σm) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [Finset.prod_congr rfl fun i _ => hM t ht _ _ (hσ i), Finset.prod_mul_distrib,
          prod_zpow_eq ht.ne',
          sub_eq_add_neg, zpow_add₀ ht.ne']
        ring
      rcases eq_or_ne σ σm with rfl | hne
      · rw [if_pos rfl]
        refine Tendsto.congr' hprod ?_
        simp
      · rw [if_neg hne]
        refine Tendsto.congr' hprod ?_
        have hpos := hstrict σ (hmem.2 hσ) hne
        have hN : (0 : ℤ) < (E σ - E σm).toNat := by omega
        obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, N ≠ 0 ∧ E σ - E σm = N :=
          ⟨(E σ - E σm).toNat, by omega, by omega⟩
        rw [hN]
        simpa [zero_pow hN0] using
          (((continuous_pow N).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, c (σ i) i)
    · have hne : σ ≠ σm := fun h => hσ (h ▸ hmem.1 hσm)
      rw [if_neg hne]
      obtain ⟨i, hi⟩ := not_forall.1 hσ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [Finset.prod_eq_zero (f := fun i => M t (σ i) i) (Finset.mem_univ i) (hM₀ t ht _ _ hi),
        mul_zero, zero_mul]
  have h := tendsto_finsetSum Finset.univ fun σ _ => hterm σ
  rw [Finset.sum_ite_eq' Finset.univ σm, if_pos (Finset.mem_univ _)] at h
  refine h.congr fun t => ?_
  simp only [Matrix.det_apply', Finset.sum_mul]
  rfl

end GarsideBaxter.DonaldsonThomas
