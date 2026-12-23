/-
The derivative of a family of ghost vacua along a motion.
-/
import Canon.Lemmas.FurtherNotions.Ghost.Words
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The derivative of ghost vacua

A family `e` of linear forms on the Fock space of the ghosts which the functions of a moving pointed
curve kill has, for a motion with expansions `ℓ`, the derivative `-e T[ℓ] + θ e` at all vectors as
soon as it has it at the vector of the zero modes: the functions with given poles move in families,
and this law passes from the zero modes to all products.

## Main results

* `FurtherNotions.Ghost.hasDerivAt_of_zeroModes`: the law.
-/

noncomputable section

open Filter Topology
open FarTopology.ConformalBlocks.Connection (monomialAt residueSum differential)
open CFT.InsertionData (powerTuples monomialTuples polarMonomial)

namespace FurtherNotions.Ghost

variable {ι : Type*} [Fintype ι] {e : ℝ → Module.Dual ℂ (Fock ι)} {t : ℝ}
  {ℓ : ι → LaurentSeries ℂ} {θ : ℂ}

variable (e t ℓ θ) in
/-- The vectors at which a family of forms has the derivative `-e T[ℓ] + θ e`. -/
def lawSpace : Submodule ℂ (Fock ι) where
  carrier := {v | HasDerivAt (fun τ => e τ v) (e t (-energyMomentum ℓ v) + θ * e t v) t}
  zero_mem' := by
    simpa using hasDerivAt_const t (0 : ℂ)
  add_mem' {v w} hv hw := by
    refine ((hv.add hw).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun τ => map_add _ _ _)
    simp only [map_add, map_neg]
    ring
  smul_mem' a v hv := by
    refine ((hv.const_mul a).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun τ => map_smul _ _ _)
    simp only [map_smul, map_neg, smul_eq_mul]
    ring

theorem mem_lawSpace {v : Fock ι} : v ∈ lawSpace e t ℓ θ ↔
    HasDerivAt (fun τ => e τ v) (e t (-energyMomentum ℓ v) + θ * e t v) t := Iff.rfl

/-- The derivative at a combination with moving coefficients. -/
theorem hasDerivAt_sum_smul {κ : Type*} {s : Finset κ} {a : κ → ℝ → ℂ} {a' : κ → ℂ}
    {u : κ → Fock ι} (ha : ∀ j ∈ s, HasDerivAt (a j) (a' j) t)
    (hu : ∀ j ∈ s, u j ∈ lawSpace e t ℓ θ) :
    HasDerivAt (fun τ => e τ (∑ j ∈ s, a j τ • u j)) (e t (∑ j ∈ s, a' j • u j) +
      (e t (-energyMomentum ℓ (∑ j ∈ s, a j t • u j)) + θ * e t (∑ j ∈ s, a j t • u j))) t := by
  have h := HasDerivAt.fun_sum fun j hj => (ha j hj).mul (hu j hj)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun τ => ?_)
  · simp only [map_sum, map_smul, map_neg, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [map_sum, map_smul, smul_eq_mul]
    rfl

/-- On a given vector power series act by finitely many modes. -/
theorem exists_functionMode_eq_sum [DecidableEq ι] (v : Fock ι) : ∃ N : ℤ, ∀ r ∈ powerTuples ι,
    functionMode r v = ∑ x ∈ Finset.univ ×ˢ Finset.Icc 0 N,
      (r x.1).coeff x.2 • functionMode (monomialAt x.1 x.2) v := by
  choose N hN using fun i => exists_bMode_apply_eq_zero i v
  obtain ⟨M, hM⟩ := (Finset.univ.image N).exists_le
  refine ⟨M, fun r hr => ?_⟩
  rw [functionMode, LinearMap.sum_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LaurentSeries.seriesOperator_apply_eq_sum _ (hr i) fun n hn =>
    hN i n ((hM (N i) (by simp)).trans_lt hn)]
  simp only [functionMode_monomialAt]

variable {E : Submodule ℂ (ι → LaurentSeries ℂ)} {g h : ℕ} {p : Fin g → ι → LaurentSeries ℂ}
  {χ : Fin h → ι → LaurentSeries ℂ} {q : Fin h → ι}

/-- **The law passes from polar parts and power series to a monomial** when the functions with this
pole move in a family. -/
theorem functionMode_mem_lawSpace [DecidableEq ι] {v : Fock ι} {y : ι → LaurentSeries ℂ}
    {φ : ℝ → ι → LaurentSeries ℂ} {φ' : ι → LaurentSeries ℂ} {β : ℝ → Fin g → ℂ} {β' : Fin g → ℂ}
    (hφ : ∀ᶠ τ in 𝓝 t, ∀ v, e τ (functionMode (φ τ) v) = 0)
    (hφp : ∀ᶠ τ in 𝓝 t, φ τ - y - ∑ k, β τ k • p k ∈ powerTuples ι)
    (hβ : ∀ k, HasDerivAt (fun τ => β τ k) (β' k) t)
    (hφ' : ∀ i k, HasDerivAt (fun τ => (φ τ i).coeff k) ((φ' i).coeff k) t)
    (hℓ : ∀ v, e t (functionMode (φ' + ℓ * differential (φ t)) v) = 0)
    (hp : ∀ a, functionMode (p a) v ∈ lawSpace e t ℓ θ)
    (hr : ∀ r ∈ powerTuples ι, functionMode r v ∈ lawSpace e t ℓ θ) :
    functionMode y v ∈ lawSpace e t ℓ θ := by
  obtain ⟨N, hN⟩ := exists_functionMode_eq_sum v
  set R : ℝ → ι → LaurentSeries ℂ := fun τ => φ τ - y - ∑ k, β τ k • p k with hR
  set R' : ι → LaurentSeries ℂ := φ' - ∑ k, β' k • p k with hR'
  have hRd : ∀ i k, HasDerivAt (fun τ => (R τ i).coeff k) ((R' i).coeff k) t := fun i k => by
    simp only [hR, hR', Pi.sub_apply, HahnSeries.coeff_sub, Finset.sum_apply, HahnSeries.coeff_sum,
      Pi.smul_apply, HahnSeries.coeff_smul, smul_eq_mul]
    exact ((hφ' i k).sub_const _).sub (HasDerivAt.fun_sum fun a _ => (hβ a).mul_const _)
  have hR'0 : R' ∈ powerTuples ι := fun i k hk => by
    refine (hRd i k).unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hφp] with τ hτ
    exact hτ i k hk
  have hA := hasDerivAt_sum_smul (s := Finset.univ) (a := fun a τ => β τ a)
    (u := fun a => functionMode (p a) v) (fun a _ => hβ a) fun a _ => hp a
  have hB := hasDerivAt_sum_smul (s := Finset.univ ×ˢ Finset.Icc 0 N)
    (a := fun x τ => (R τ x.1).coeff x.2) (u := fun x => functionMode (monomialAt x.1 x.2) v)
    (fun x _ => hRd x.1 x.2) fun x hx => hr _ (monomialAt_mem_powerTuples
      (Finset.mem_Icc.1 (Finset.mem_product.1 hx).2).1)
  have hlin : ∀ γ : Fin g → ℂ, ∑ a, γ a • functionMode (p a) v =
      functionModes (∑ a, γ a • p a) v := fun γ => by
    rw [map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, functionModes_apply]
  have hsplit : ∀ τ, functionModes (φ τ) v =
      functionModes y v + functionModes (∑ a, β τ a • p a) v + functionModes (R τ) v := fun τ => by
    rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add]
    congr 2
    change φ τ = y + ∑ a, β τ a • p a + (φ τ - y - ∑ a, β τ a • p a)
    rw [sub_sub, add_sub_cancel]
  have hφ'0 : functionModes φ' v = functionModes (∑ a, β' a • p a) v + functionModes R' v := by
    rw [← LinearMap.add_apply, ← map_add, hR', add_sub_cancel]
  rw [hlin, hlin] at hA
  rw [← hN _ hR'0, ← hN _ hφp.self_of_nhds] at hB
  refine ((hA.add hB).neg.congr_deriv ?_).congr_of_eventuallyEq ?_
  · have h1 : e t (functionModes (φ t) v) = 0 := hφ.self_of_nhds v
    have h2 := hφ.self_of_nhds (energyMomentum ℓ v)
    have h3 := congrArg (e t) (energyMomentum_functionMode ℓ (φ t) v)
    have h4 := hℓ v
    rw [map_sub, h2, zero_sub, ← functionModes_apply, hsplit] at h3
    rw [hsplit] at h1
    rw [← functionModes_apply, map_add, LinearMap.add_apply, hφ'0] at h4
    simp only [map_add, map_neg, functionModes_apply] at h1 h3 h4 ⊢
    linear_combination h3 - h4 - θ * h1
  · filter_upwards [hφ, hφp] with τ h1 h2
    have h3 := h1 v
    rw [← functionModes_apply, hsplit, map_add, map_add] at h3
    change e τ (functionModes y v) = -(e τ (∑ a, β τ a • functionMode (p a) v) +
      e τ (∑ x ∈ Finset.univ ×ˢ Finset.Icc 0 N,
        (R τ x.1).coeff x.2 • functionMode (monomialAt x.1 x.2) v))
    rw [hlin, ← show functionModes (R τ) v = _ from hN _ h2]
    linear_combination h3

/-- **The law**: a family of forms which functions moving in families kill, which vanishes at the
vectors of another charge and obeys the law at the zero modes, obeys it everywhere. -/
theorem hasDerivAt_of_zeroModes [DecidableEq ι] {F : ℝ → Submodule ℂ (ι → LaurentSeries ℂ)}
    (he : ∀ᶠ τ in 𝓝 t, ∀ f ∈ F τ, ∀ v, e τ (functionMode f v) = 0)
    (hcharge : ∀ᶠ τ in 𝓝 t, ∀ v, chargePart ((h : ℤ) - g) v = 0 → e τ v = 0)
    (hχ : ∀ k, χ k ∈ powerTuples ι) (hχF : ∀ᶠ τ in 𝓝 t, ∀ k, χ k ∈ F τ)
    (hχq : ∀ k j, (χ k (q j)).coeff 0 = if k = j then 1 else 0)
    (hχd : ∀ k, differential (χ k) = 0)
    (hfam : ∀ l : ι × ℕ, ∃ (φ : ℝ → ι → LaurentSeries ℂ) (φ' : ι → LaurentSeries ℂ)
      (β : ℝ → Fin g → ℂ) (β' : Fin g → ℂ),
      (∀ᶠ τ in 𝓝 t, φ τ ∈ F τ ∧ φ τ - polarMonomial l - ∑ k, β τ k • p k ∈ powerTuples ι) ∧
        (∀ i k, HasDerivAt (fun τ => (φ τ i).coeff k) ((φ' i).coeff k) t) ∧
          (∀ k, HasDerivAt (fun τ => β τ k) (β' k) t) ∧ φ' + ℓ * differential (φ t) ∈ F t)
    (hzero : zeroModes p q ∈ lawSpace e t ℓ θ) (v : Fock ι) :
    HasDerivAt (fun τ => e τ v) (e t (-energyMomentum ℓ v) + θ * e t v) t := by
  suffices h : lawSpace e t ℓ θ = ⊤ from mem_lawSpace.1 (h.ge trivial)
  have htriv : ∀ v, (∀ᶠ τ in 𝓝 t, e τ v = 0) → e t (energyMomentum ℓ v) = 0 →
      v ∈ lawSpace e t ℓ θ := fun v h1 h2 => by
    rw [mem_lawSpace, map_neg, h2, h1.self_of_nhds, neg_zero, mul_zero, add_zero]
    exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq h1
  refine eq_top_of_reduction hχ hχq (fun k v => htriv _ ?_ ?_) (fun v hv => htriv _ ?_ ?_) hzero
    fun v hp hr y => ?_
  · filter_upwards [he, hχF] with τ h1 h2
    exact h1 _ (h2 k) v
  · rw [energyMomentum_functionMode, hχd, mul_zero, map_sub,
      he.self_of_nhds _ (hχF.self_of_nhds k), zero_sub, ← functionModes_apply, map_zero,
      LinearMap.zero_apply, map_zero, neg_zero]
  · filter_upwards [hcharge] with τ h1
    exact h1 v hv
  · exact hcharge.self_of_nhds _ (by rw [chargePart_energyMomentum, hv, map_zero])
  · obtain ⟨m, hm, r, hr', rfl⟩ := Submodule.mem_sup.1
      (CFT.InsertionData.monomialTuples_sup_powerTuples.ge (Submodule.mem_top (x := y)))
    rw [← functionModes_apply, map_add]
    refine add_mem ?_ (hr r hr')
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      obtain ⟨φ, φ', β, β', h1, h2, h3, h4⟩ := hfam l
      refine functionMode_mem_lawSpace (φ := φ) ?_ (h1.mono fun τ h => h.2) h3 h2
        (he.self_of_nhds _ h4) hp hr
      filter_upwards [he, h1] with τ h h'
      exact h _ h'.1
    | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact add_mem hx hy
    | smul a x _ hx => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ a hx

end FurtherNotions.Ghost
