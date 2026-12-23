/-
Analyticity of products over pairs, and integral translations into an asymptotic zone.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Existence
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Asymptotic zones of several variables

For a permutation `σ` the differences `s (σ p) - s (σ q)`, `p < q`, of the variables tend to
infinity to the right when one adds large multiples of a vector of natural numbers.  The product
over all pairs of functions of the differences has its coefficients in every algebra of functions
that contains those of the factors.  So it is analytic where its factors are.

## Main results

* `AbelianQKZ.tendsto_re_add_natCast`, `AbelianQKZ.tendsto_re_div_add_natCast`: translation by
  multiples of a vector of natural numbers.
* `AbelianQKZ.coeff_productSolution_mem`: the coefficients of the product over all pairs.
* `AbelianQKZ.analyticAt_productSolution`, `AbelianQKZ.isUnit_productSolution`: the product over all
  pairs is analytic and invertible where its factors are.
-/

open Filter Finset Function Module PiTensorProduct Topology TensorProduct
open scoped IsMulCommutative

noncomputable section

namespace FurtherNotions.AbelianQKZ

section Translation

variable {ι : Type*}

/-- The real part of a difference of two variables tends to infinity along the multiples of a vector
whose entries decrease. -/
theorem tendsto_re_add_natCast {m : ι → ℕ} {i j : ι} (h : m j < m i) (s : ι → ℂ) :
    Tendsto (fun N : ℕ => ((s + fun k => ((N * m k : ℕ) : ℂ)) i -
      (s + fun k => ((N * m k : ℕ) : ℂ)) j).re) atTop atTop := by
  have hm : (0 : ℝ) < m i - m j := sub_pos.2 (by exact_mod_cast h)
  refine (tendsto_atTop_add_const_left _ (s i - s j).re
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hm)).congr fun N => ?_
  simp
  ring

/-- The same for the real part of the quotient by a number with positive real part. -/
theorem tendsto_re_div_add_natCast {m : ι → ℕ} {i j : ι} (h : m j < m i) {ν : ℂ}
    (hν : 0 < (ν⁻¹).re) (s : ι → ℂ) :
    Tendsto (fun N : ℕ => (((s + fun k => ((N * m k : ℕ) : ℂ)) i -
      (s + fun k => ((N * m k : ℕ) : ℂ)) j) / ν).re) atTop atTop := by
  have hm : (0 : ℝ) < (m i - m j) * (ν⁻¹).re := mul_pos (sub_pos.2 (by exact_mod_cast h)) hν
  refine (tendsto_atTop_add_const_left _ ((s i - s j) / ν).re
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hm)).congr fun N => ?_
  have e : ((s + fun k => ((N * m k : ℕ) : ℂ)) i - (s + fun k => ((N * m k : ℕ) : ℂ)) j) / ν =
      (s i - s j) / ν + ((N * (m i - m j) : ℝ) : ℂ) * ν⁻¹ := by
    simp only [Pi.add_apply, div_eq_mul_inv]
    push_cast
    ring
  rw [e, Complex.add_re, Complex.re_ofReal_mul]
  ring

end Translation

section Operators

variable {G M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
  (𝓜 : Subalgebra ℂ (G → ℂ))

/-- Products of families of operators with coefficients in an algebra of functions have coefficients
in this algebra. -/
theorem coeff_mul_mem {T S : G → End ℂ M}
    (hT : ∀ (φ : Dual ℂ M) x, (fun s => φ (T s x)) ∈ 𝓜)
    (hS : ∀ (φ : Dual ℂ M) x, (fun s => φ (S s x)) ∈ 𝓜) (φ : Dual ℂ M) (x : M) :
    (fun s => φ ((T s * S s) x)) ∈ 𝓜 := by
  have hb := finBasis ℂ M
  have e : (fun s => φ ((T s * S s) x)) =
      ∑ k, (fun s => hb.coord k (S s x)) * fun s => φ (T s (hb k)) := by
    funext s
    conv_lhs => rw [End.mul_apply, ← hb.sum_repr (S s x)]
    simp only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply, Finset.sum_apply,
      Pi.mul_apply]
  rw [e]
  exact sum_mem fun k _ => mul_mem (hS (hb.coord k) x) (hT φ (hb k))

/-- The same for products of finitely many families of commuting operators. -/
theorem coeff_prod_mem {A κ : Type*} [CommMonoid A] (ρ : A →* End ℂ M) (t : Finset κ)
    {T : κ → G → A} (hT : ∀ p ∈ t, ∀ (φ : Dual ℂ M) x, (fun s => φ (ρ (T p s) x)) ∈ 𝓜)
    (φ : Dual ℂ M) (x : M) : (fun s => φ (ρ (∏ p ∈ t, T p s) x)) ∈ 𝓜 := by
  classical
  suffices h : ∀ t' ⊆ t, ∀ (φ : Dual ℂ M) x, (fun s => φ (ρ (∏ p ∈ t', T p s) x)) ∈ 𝓜 from
    h t subset_rfl φ x
  intro t' ht'
  induction t' using Finset.induction_on with
  | empty =>
    intro φ x
    simp only [prod_empty, map_one]
    exact 𝓜.algebraMap_mem (φ x)
  | insert p t' hp ih =>
    simp only [prod_insert hp, map_mul]
    exact coeff_mul_mem 𝓜 (hT p (ht' (mem_insert_self p t')))
      (ih ((subset_insert p t').trans ht'))

end Operators

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {V : ι → Type*} [∀ k, AddCommGroup (V k)]
  [∀ k, Module ℂ (V k)] [∀ k, FiniteDimensional ℂ (V k)] {S : ∀ k, Set (End ℂ (V k))}

/-- The product over all pairs has coefficients in an algebra of functions if its factors do. -/
theorem coeff_productSolution_mem [IsMulCommutative (slotAlgebra S)]
    (𝓜 : Subalgebra ℂ ((ι → ℂ) → ℂ))
    {f : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)} (hf : ∀ i j, i < j → ∀ z, f i j z ∈ pairAlgebra S i j)
    (h : ∀ i j, i < j → ∀ (φ : Dual ℂ (V i ⊗[ℂ] V j)) x,
      (fun s : ι → ℂ => φ (f i j (s i - s j) x)) ∈ 𝓜) (φ : Dual ℂ (⨂[ℂ] k, V k))
    (x : ⨂[ℂ] k, V k) :
    (fun s => φ ((productSolution S f s : End ℂ (⨂[ℂ] k, V k)) x)) ∈ 𝓜 := by
  refine coeff_prod_mem 𝓜 (slotAlgebra S).val.toMonoidHom (pairs ι) (fun p hp φ x => ?_) φ x
  have hp' : p.1 < p.2 := by simpa [pairs] using hp
  change (fun s : ι → ℂ =>
    φ ((pairElt S p.1 p.2 (f p.1 p.2 (s p.1 - s p.2)) : End ℂ (⨂[ℂ] k, V k)) x)) ∈ 𝓜
  simp only [coe_pairElt hp'.ne (hf _ _ hp' _)]
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, pairSlot_tprod]
    exact 𝓜.smul_mem (h p.1 p.2 hp' (φ ∘ₗ replacePair hp'.ne v) (v p.1 ⊗ₜ v p.2)) c
  | add x y hx hy =>
    simp only [map_add]
    exact add_mem hx hy

/-- **The product over all pairs is analytic** where its factors are. -/
theorem analyticAt_productSolution [IsMulCommutative (slotAlgebra S)]
    {f : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)} (hf : ∀ i j, i < j → ∀ z, f i j z ∈ pairAlgebra S i j)
    {s : ι → ℂ} (h : ∀ i j, i < j → ∀ (φ : Dual ℂ (V i ⊗[ℂ] V j)) x,
      AnalyticAt ℂ (fun z => φ (f i j z x)) (s i - s j)) (φ : Dual ℂ (⨂[ℂ] k, V k))
    (x : ⨂[ℂ] k, V k) :
    AnalyticAt ℂ (fun s => φ ((productSolution S f s : End ℂ (⨂[ℂ] k, V k)) x)) s :=
  coeff_productSolution_mem
    { carrier := {g | AnalyticAt ℂ g s}
      mul_mem' := AnalyticAt.mul
      add_mem' := AnalyticAt.add
      algebraMap_mem' := fun _ => analyticAt_const } hf
    (fun i j hij φ x => (h i j hij φ x).comp_of_eq (f := fun s : ι → ℂ => s i - s j)
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt s).fun_sub
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j).analyticAt s)) rfl) φ x

omit [∀ k, FiniteDimensional ℂ (V k)] in
/-- The product over all pairs is invertible where its factors are. -/
theorem isUnit_productSolution [IsMulCommutative (slotAlgebra S)]
    {f : ∀ i j, ℂ → End ℂ (V i ⊗[ℂ] V j)} (hf : ∀ i j, i < j → ∀ z, f i j z ∈ pairAlgebra S i j)
    {s : ι → ℂ} (h : ∀ i j, i < j → IsUnit (f i j (s i - s j))) :
    IsUnit (productSolution S f s : End ℂ (⨂[ℂ] k, V k)) := by
  classical
  suffices ∀ t ⊆ pairs ι, IsUnit ((∏ p ∈ t, pairElt S p.1 p.2 (f p.1 p.2 (s p.1 - s p.2)) :
      slotAlgebra S) : End ℂ (⨂[ℂ] k, V k)) from this _ subset_rfl
  intro t ht
  induction t using Finset.induction_on with
  | empty => simp
  | insert p t hp ih =>
    have hp' : p.1 < p.2 := by simpa [pairs] using ht (mem_insert_self p t)
    rw [prod_insert hp, Subalgebra.coe_mul, coe_pairElt hp'.ne (hf _ _ hp' _)]
    exact ((h _ _ hp').map (pairSlot hp'.ne)).mul (ih ((subset_insert p t).trans ht))

end FurtherNotions.AbelianQKZ
