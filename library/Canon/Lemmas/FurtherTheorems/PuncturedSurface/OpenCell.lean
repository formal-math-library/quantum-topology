/-
The open cell of a reductive group and the coefficients of lowest weight.
-/
import Canon.Lemmas.FurtherTheorems.OpenCell.Points
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.GaussDecomposition
import Canon.FurtherTheorems.PuncturedSurface

/-!
# The open cell and the coefficients of lowest weight

A complex point of a connected reductive group lies in the open cell `B₊ B₋` exactly when the
coefficients of lowest weight do not vanish there.

## Main results

* `FurtherTheorems.PuncturedSurface.mem_openCell`: the points at which they do not vanish.
* `FurtherTheorems.PuncturedSurface.ne_zero_of_mem_openCell`: the points of the open cell.
-/

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

open TensorProduct QuantumGroup QuantumGroup.ReductiveDatum
  QuantumGroup.ReductiveDatum.envelopingAlgebra ChainFactorization ShortProofs.GoodLocus AffineGroup

namespace FurtherTheorems.PuncturedSurface

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}

/-- **The points at which the coefficients of lowest weight do not vanish lie in the open cell.** -/
theorem mem_openCell {P : PrimeSpectrum (ClassicalFunctions G)} {y : ClassicalFunctions G →ₐ[ℂ] ℂ}
    (hP : P.asIdeal = RingHom.ker y) (hy : ∀ x c, IsLowestCoefficient x c → y c ≠ 0) :
    P ∈ openCell G := by
  have := finiteType_classicalFunctions G
  obtain ⟨h, hh⟩ := exists_height G
  obtain ⟨b, hb⟩ := exists_gauss hh (p := Points.of y) hy
  have hdisj : ∀ m, Disjoint (above (translate G) (-h) (-m - 1)) (above (translate G) h m) :=
    fun m => (isCompl_above (iSup_weightSpace_translate G) h m).disjoint
  have hlowD : ∀ x, ∀ D ∈ weightSpace G ℂ (translate G) x,
      D ∈ above (translate G) (-h) (-h x - 1) := fun x D hD =>
    mem_above (by rw [AddMonoidHom.neg_apply]; omega) hD
  have hroot : ∀ i, G.root i ≠ 0 := fun i h0 => (hh i).ne' (by rw [h0, map_zero])
  rw [show P = OpenCell.toPrime (Points.of y) from PrimeSpectrum.ext hP]
  refine (OpenCell.toPrime_mem_range_comap_iff _ _ _).2 ⟨Points.of y * b, b⁻¹,
    Ideal.span_le.2 fun f hf => ?_, Ideal.span_le.2 fun f hf => ?_, by group⟩
  · refine apply_eq_zero_of_minors
      (fun μ => Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self μ))) hroot
      (fun i => Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self i)))
      (fun i z u hu => ι_e_mem_weightSpace _ i hu) (fun x D hD hD0 hD1 => ?_) hf
    obtain ⟨a, ha⟩ := exists_translate_eq_act (Points.of y * b) D
    have hlow : (ℂ ∙ D) ⊔ above (translate G) (-h) (-h x) ≤
        above (translate G) (-h) (-h x - 1) := by
      refine sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 (hlowD x D hD)) ?_
      exact above_le fun z hz u hu => mem_above (by omega) hu
    have h1 := hlow (apply_mem_of_highest hh hD hD0 a)
    rw [ha] at h1
    have h2 := (hb x D hD).2
    rw [← act_mul_apply] at h2
    have h3 := Submodule.disjoint_def.1 (hdisj (h x)) _ (sub_mem h1 (hlowD x D hD)) h2
    rw [← functional_act_one, sub_eq_zero.1 h3, hD1]
  · refine apply_eq_zero_of_minors (β := fun i => -G.root i)
      (fun μ => Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_range_self μ)))
      (fun i => neg_ne_zero.2 (hroot i))
      (fun i => Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_range_self i)))
      (fun i z u hu => by rw [← sub_eq_add_neg]; exact ι_f_mem_weightSpace _ i hu)
      (fun x D hD hD0 hD1 => ?_) hf
    obtain ⟨a, ha⟩ := exists_translate_eq_act b D
    have h1 := apply_mem_of_lowest hh hD hD0 a
    rw [ha] at h1
    obtain ⟨w, hw, r, hr, hwr⟩ := Submodule.mem_sup.1 h1
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have hr' : r = act b D - s • D := by rw [← hwr, add_sub_cancel_left]
    have hr0 : r = 0 := Submodule.disjoint_def.1 (hdisj (h x)) r (by
      rw [hr']
      exact sub_mem (hb x D hD).1 (Submodule.smul_mem _ s (hlowD x D hD))) hr
    rw [hr0, eq_comm, sub_eq_zero] at hr'
    have h2 := act_inv_act b D
    rw [hr', map_smul] at h2
    have h3 := congrArg (functional G · 1) h2
    simp only [map_smul, LinearMap.smul_apply, functional_act_one, hD1, smul_eq_mul,
      mul_eq_zero] at h3
    refine h3.elim (fun hs => ?_) id
    rw [hs, zero_smul] at h2
    rw [← h2, map_zero]

/-- A coefficient of lowest weight is a character of the upper half on the left. -/
theorem IsLowestCoefficient.functional_mul_of_mem {x : Λ} {c : ClassicalFunctions G}
    (hc : IsLowestCoefficient x c) {a : G.envelopingAlgebra ℂ}
    (ha : a ∈ Algebra.adjoin ℂ (Set.range (fun μ => ι G ℂ (lieAlgebra.h G ℂ μ)) ∪
      Set.range fun i => ι G ℂ (lieAlgebra.e G ℂ i))) (b : G.envelopingAlgebra ℂ) :
    functional G c (a * b) = functional G c a * functional G c b := by
  obtain ⟨hc1, -, -, hcl⟩ := isLowestCoefficient_iff.1 hc
  suffices h : ∃ s : ℂ, ∀ b, functional G c (a * b) = s * functional G c b by
    obtain ⟨s, hs⟩ := h
    have h1 := hs 1
    rw [mul_one, hc1, mul_one] at h1
    rw [hs, h1]
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨μ, rfl⟩ | ⟨i, rfl⟩ := ha
    · refine ⟨μ x, fun b => ?_⟩
      have h := congrArg (functional G · b) (hcl μ)
      simpa only [functional_regularCoeff, evalAt_apply, functional_translate, map_smul,
        LinearMap.smul_apply, smul_eq_mul] using h
    · refine ⟨0, fun b => ?_⟩
      obtain ⟨V, hV, v, φ, hv, h1, hφ, hbot, rfl⟩ := hc
      change φ (V.ρ (ι G ℂ (lieAlgebra.e G ℂ i) * b) v) = _
      rw [zero_mul, map_mul, Module.End.mul_apply]
      refine (iSup_le fun y u hu => ?_ : (⨆ y, weightSpace G ℂ V.ρ y) ≤
        LinearMap.ker (φ ∘ₗ V.ρ (ι G ℂ (lieAlgebra.e G ℂ i))))
          (V.iSup_weightSpace.symm ▸ Submodule.mem_top : V.ρ b v ∈ ⨆ y, weightSpace G ℂ V.ρ y)
      have hν := hbot (Finsupp.single i 1) (Finsupp.single_nonneg.2 zero_le_one)
        (Finsupp.single_ne_zero.2 one_ne_zero)
      rw [Finsupp.linearCombination_single, one_smul] at hν
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      by_cases hy : y + G.root i = x
      · rw [← eq_sub_of_add_eq hy] at hν
        rw [hν, Submodule.mem_bot] at hu
        rw [hu, map_zero, map_zero]
      · exact hφ _ hy _ (ι_e_mem_weightSpace V.ρ i hu)
  | algebraMap r => exact ⟨r, fun b => by rw [← Algebra.smul_def, map_smul, smul_eq_mul]⟩
  | add a b _ _ ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨s + t, fun d => by rw [add_mul, map_add, hs, ht, add_mul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨s * t, fun d => by rw [mul_assoc, hs, ht, mul_assoc]⟩

/-- A coefficient of lowest weight spans a line that is stable under the lower half. -/
theorem IsLowestCoefficient.translate_mem_span {x : Λ} {c : ClassicalFunctions G}
    (hc : IsLowestCoefficient x c) {a : G.envelopingAlgebra ℂ}
    (ha : a ∈ Algebra.adjoin ℂ (Set.range (fun μ => ι G ℂ (lieAlgebra.h G ℂ μ)) ∪
      Set.range fun i => ι G ℂ (lieAlgebra.f G ℂ i))) : translate G a c ∈ ℂ ∙ c := by
  obtain ⟨-, hcx, hcf, -⟩ := isLowestCoefficient_iff.1 hc
  rw [Submodule.mem_span_singleton]
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨μ, rfl⟩ | ⟨i, rfl⟩ := ha
    · exact ⟨μ x, (mem_weightSpace.1 hcx μ).symm⟩
    · exact ⟨0, by rw [zero_smul, hcf]⟩
  | algebraMap r => exact ⟨r, by rw [AlgHom.commutes, Module.algebraMap_end_apply]⟩
  | add a b _ _ ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨s + t, by rw [add_smul, map_add, LinearMap.add_apply, hs, ht]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨s, hs⟩ := ha
    obtain ⟨t, ht⟩ := hb
    exact ⟨t * s, by rw [map_mul, Module.End.mul_apply, ← ht, map_smul, ← hs, smul_smul]⟩

/-- **The coefficients of lowest weight do not vanish on the open cell.** -/
theorem ne_zero_of_mem_openCell {P : PrimeSpectrum (ClassicalFunctions G)}
    {y : ClassicalFunctions G →ₐ[ℂ] ℂ} (hP : P.asIdeal = RingHom.ker y) (h : P ∈ openCell G) {x : Λ}
    {c : ClassicalFunctions G} (hc : IsLowestCoefficient x c) : y c ≠ 0 := by
  have := finiteType_classicalFunctions G
  obtain ⟨hc1, -, -, -⟩ := isLowestCoefficient_iff.1 hc
  have hc0 : c ≠ 0 := fun h => by
    rw [h, map_zero, LinearMap.zero_apply] at hc1
    exact zero_ne_one hc1
  rw [show P = OpenCell.toPrime (Points.of y) from PrimeSpectrum.ext hP] at h
  obtain ⟨b, b', hb, hb', hbb⟩ := (OpenCell.toPrime_mem_range_comap_iff _ _ _).1 h
  -- `b'` preserves the line of `c`
  have h1 : act b' c ∈ ℂ ∙ c := by
    by_contra hnot
    obtain ⟨θ, hθ, hθc⟩ := Submodule.exists_le_ker_of_notMem hnot
    refine hθ ((apply_regularCoeff b'.hom.toLinearMap θ c).symm.trans
      (hb' (Ideal.subset_span fun a ha => ?_)))
    exact (functional_regularCoeff θ c a).trans (hθc (hc.translate_mem_span ha))
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h1
  have hs0 : s ≠ 0 := fun h => hc0 (by
    rw [← act_inv_act b' c, ← hs, h, zero_smul, map_zero])
  -- `b` does not vanish at `c`
  have h2 : b.hom c ≠ 0 := fun h0 => by
    obtain ⟨a, ha⟩ := exists_translate_eq_act b⁻¹ c
    have h3 : b.hom (translate G a c - functional G c a • c) = 0 :=
      hb (Ideal.subset_span fun d hd => by
        change functional G (translate G a c - functional G c a • c) d = 0
        rw [map_sub, LinearMap.sub_apply, functional_translate, hc.functional_mul_of_mem hd,
          map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm, sub_self])
    rw [map_sub, map_smul, h0, smul_zero, sub_zero, ha, ← hom_mul_apply, mul_inv_cancel,
      ← functional_act_one, act_one, hc1] at h3
    exact one_ne_zero h3
  have h3 : y c = s * b.hom c := by
    rw [show y c = (Points.of y).hom c from rfl, hbb, hom_mul_apply, ← hs, map_smul, smul_eq_mul]
  rw [h3]
  exact mul_ne_zero hs0 h2

end FurtherTheorems.PuncturedSurface

end
