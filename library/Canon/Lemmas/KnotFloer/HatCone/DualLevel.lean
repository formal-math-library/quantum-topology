/-
The least level of the transposed complex.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Order.Bounds.Basic

/-!
# The least level of a filtered complex and of its transpose

A differential `d` on the space with a finite basis is filtered by an integer grading of the
basis.  The least level with a cycle that is no boundary changes sign when the differential is
transposed and the grading negated, provided that any two such cycles differ by a boundary.  This
is the linear algebra under `τ (mirror K) = -τ K`.

## Main results

* `KnotFloer.HatCone.isLeast_transpose`
-/

noncomputable section

open Finsupp

namespace KnotFloer.HatCone

variable {G : Type*} [Fintype G] {d d' : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {A : G → ℤ}

/-- Composing the functional of a vector with a map is taking the functional of the transpose. -/
theorem linearCombination_transpose (h : ∀ x y, d' (single y 1) x = d (single x 1) y)
    (v : G →₀ ZMod 2) :
    linearCombination (ZMod 2) ⇑(d' v) = linearCombination (ZMod 2) ⇑v ∘ₗ d := by
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, lsingle_apply, linearCombination_single, one_smul]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw =>
    rw [map_add, Finsupp.add_apply, hu, hw, linearCombination_apply, linearCombination_apply,
      linearCombination_apply, ← sum_add]
    simp [mul_add]
  | single y a =>
    rw [← smul_single_one, map_smul, Finsupp.smul_apply, h, linearCombination_apply,
      Finsupp.sum_fintype _ _ fun i => by simp, Finset.sum_eq_single y
        (fun z _ hz => by simp [hz]) (by simp)]
    simp [mul_comm]

/-- **The least level of the transpose is the negative.** -/
theorem isLeast_transpose (h : ∀ x y, d' (single y 1) x = d (single x 1) y) (hsq : d ∘ₗ d = 0)
    (hone : ∀ v w, d v = 0 → d w = 0 → v ∉ LinearMap.range d → w ∉ LinearMap.range d →
      v - w ∈ LinearMap.range d)
    {τ : ℤ} (hτ : IsLeast {m : ℤ | ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | A x ≤ m},
      d c = 0 ∧ c ∉ LinearMap.range d} τ) :
    IsLeast {m : ℤ | ∃ c ∈ supported (ZMod 2) (ZMod 2) {x | -A x ≤ m},
      d' c = 0 ∧ c ∉ LinearMap.range d'} (-τ) := by
  obtain ⟨⟨c, hc, hdc, hcr⟩, hmin⟩ := hτ
  have hvec : ∀ f : (G →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2,
      linearCombination (ZMod 2) ⇑(equivFunOnFinite.symm fun x => f (single x 1)) = f :=
    fun f => lhom_ext' fun x => LinearMap.ext_ring (by simp)
  constructor
  · obtain ⟨f, hfc, hf⟩ : ∃ f : (G →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2, f c ≠ 0 ∧
        (supported (ZMod 2) (ZMod 2) {x | A x ≤ τ - 1} ⊔ LinearMap.range d).map f = ⊥ := by
      refine Submodule.exists_dual_map_eq_bot_of_notMem (fun hmem => ?_) inferInstance
      obtain ⟨l, hl, _, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 hmem
      have hdl : d l = 0 := by
        have e' := congrArg d e
        rwa [map_add, hdc, ← LinearMap.comp_apply, hsq, LinearMap.zero_apply, add_zero] at e'
      have hlr : l ∉ LinearMap.range d := fun hlr => hcr (e ▸ add_mem hlr ⟨u, rfl⟩)
      have := hmin ⟨l, hl, hdl, hlr⟩
      omega
    replace hf : ∀ w ∈ supported (ZMod 2) (ZMod 2) {x | A x ≤ τ - 1} ⊔ LinearMap.range d,
        f w = 0 := fun w hw => (Submodule.mem_bot _).1 (hf ▸ Submodule.mem_map_of_mem hw)
    refine ⟨equivFunOnFinite.symm fun x => f (single x 1), ?_, ?_, ?_⟩
    · refine (mem_supported' _ _).2 fun x hx => ?_
      simpa using hf _ (Submodule.mem_sup_left (single_mem_supported (ZMod 2) 1
        (show A x ≤ τ - 1 by simp only [Set.mem_ofPred_eq] at hx; omega)))
    · refine Finsupp.ext fun x => ?_
      have := LinearMap.congr_fun (linearCombination_transpose h
        (equivFunOnFinite.symm fun x => f (single x 1))) (single x 1)
      rw [hvec, LinearMap.comp_apply, linearCombination_single, one_smul] at this
      rw [this, Finsupp.zero_apply]
      exact hf _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
    · rintro ⟨u, hu⟩
      have := LinearMap.congr_fun (linearCombination_transpose h u) c
      rw [hu, hvec, LinearMap.comp_apply, hdc, map_zero] at this
      exact hfc this
  · rintro k ⟨v, hv, hdv, hvr⟩
    have hvd : linearCombination (ZMod 2) ⇑v ∘ₗ d = 0 := by
      rw [← linearCombination_transpose h, hdv]
      ext x
      simp
    have hvc : linearCombination (ZMod 2) ⇑v c ≠ 0 := by
      intro h0
      have hcyc : LinearMap.ker d ≤ LinearMap.ker (linearCombination (ZMod 2) ⇑v) := by
        intro w hw
        rw [LinearMap.mem_ker] at hw ⊢
        by_cases hwr : w ∈ LinearMap.range d
        · obtain ⟨b, rfl⟩ := hwr
          exact LinearMap.congr_fun hvd b
        · obtain ⟨b, hb⟩ := hone w c hw hdc hwr hcr
          have := LinearMap.congr_fun hvd b
          rw [LinearMap.comp_apply, hb, map_sub, h0, sub_zero] at this
          exact this
      obtain ⟨g, hg⟩ := LinearMap.exists_extend
        ((LinearMap.ker d).liftQ _ hcyc ∘ₗ d.quotKerEquivRange.symm.toLinearMap)
      refine hvr ⟨equivFunOnFinite.symm fun x => g (single x 1), Finsupp.ext fun x => ?_⟩
      have e := LinearMap.congr_fun (linearCombination_transpose h
        (equivFunOnFinite.symm fun x => g (single x 1))) (single x 1)
      rw [hvec, LinearMap.comp_apply, linearCombination_single, one_smul] at e
      have e' := LinearMap.congr_fun hg ⟨d (single x 1), LinearMap.mem_range_self _ _⟩
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.quotKerEquivRange_symm_apply_image] at e'
      rw [e]
      exact e'.trans (by simp [Submodule.liftQ_apply])
    by_contra hk
    refine hvc ?_
    rw [linearCombination_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    have h1 : A x ≤ τ := (mem_supported _ _).1 hc hx
    have h2 : v x = 0 := (mem_supported' _ _).1 hv x (by
      simp only [Set.mem_ofPred_eq]
      omega)
    simp [h2]

end KnotFloer.HatCone

end
