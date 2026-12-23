import Canon.Lemmas.GroupTheory.FreeGroup.BasisClasses
import Canon.Lemmas.Knot.GenusOneFibred.PunctureTwists

/-!
# Recognising inner automorphisms of the free group on two generators

An endomorphism of the free group on two generators that moves every element to a conjugate is
inner, and so is an automorphism that is trivial on the abelianisation (Nielsen).

## Main results

* `FreeGroup.exists_eq_conj_of_forall_isConj`
* `FreeGroup.exists_eq_conj_of_abelianMap_eq`
-/

namespace FreeGroup

open Knot.GenusOneFibred Matrix

/-- An endomorphism that moves every element to a conjugate is inner. -/
theorem exists_eq_conj_of_forall_isConj (φ : FreeGroup (Fin 2) →* FreeGroup (Fin 2))
    (h : ∀ g, IsConj g (φ g)) : ∃ c, ∀ g, φ g = c * g * c⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 (h (of 0))
  obtain ⟨d, hd⟩ := isConj_iff.1 (h (of 1))
  have hle : cyclicLength (of 0 * (c⁻¹ * d) * of 1 * (c⁻¹ * d)⁻¹) ≤ 2 := by
    have e : φ (of 0 * of 1) = c * (of 0 * (c⁻¹ * d) * of 1 * (c⁻¹ * d)⁻¹) * c⁻¹ := by
      rw [_root_.map_mul, ← hc, ← hd]
      group
    rw [← cyclicLength_conj c, ← e, ← cyclicLength_eq_of_isConj (h (of 0 * of 1)),
      cyclicLength_of_mul_of]
  obtain ⟨p, q, hpq⟩ := exists_zpow_mul_zpow_of_cyclicLength_le (by decide) _ hle
  refine ⟨c * of 0 ^ p, DFunLike.congr_fun (FreeGroup.ext_hom φ
    (MulAut.conj (c * of 0 ^ p)).toMonoidHom fun i => ?_)⟩
  have ed : d = c * (of 0 ^ p * of 1 ^ q) := by rw [← hpq]; group
  fin_cases i
  · show φ (of 0) = c * of 0 ^ p * of 0 * (c * of 0 ^ p)⁻¹
    rw [← hc]
    group
  · show φ (of 1) = c * of 0 ^ p * of 1 * (c * of 0 ^ p)⁻¹
    rw [← hd, ed]
    group

/-- **Nielsen**: an automorphism that acts trivially on the abelianisation is inner. -/
theorem exists_eq_conj_of_abelianMap_eq (φ : MulAut (FreeGroup (Fin 2)))
    (h : ∀ g, abelianMap (φ g) = abelianMap g) : ∃ c, ∀ g, φ g = c * g * c⁻¹ := by
  obtain ⟨g, w, e, rfl⟩ := exists_eq_conj_mul_twistAction φ
  have hx : ∀ x, (abelianMap x).toAdd =
      (twistMatrix w : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        (abelianMap ((cond e exchange 1 : MulAut (FreeGroup (Fin 2))) x)).toAdd := fun x => by
    have hc : ∀ z, abelianMap (MulAut.conj g z) = abelianMap z := fun z => by simp
    have := h x
    rw [MulAut.mul_apply, MulAut.mul_apply, hc] at this
    rw [← toAdd_abelianMap_twistAction, this]
  have hdet := Matrix.SpecialLinearGroup.det_coe (twistMatrix w)
  rw [Matrix.det_fin_two] at hdet
  have e0 := hx (of 0)
  have e1 := hx (of 1)
  cases e
  · have hM : twistMatrix w = 1 := by
      have a0 := congrFun e0 0
      have a1 := congrFun e0 1
      have b0 := congrFun e1 0
      have b1 := congrFun e1 1
      simp [abelianMap, Matrix.mulVec, dotProduct] at a0 a1 b0 b1
      refine Subtype.ext ?_
      rw [Matrix.eta_fin_two (twistMatrix w : Matrix (Fin 2) (Fin 2) ℤ), ← a0, ← a1, ← b0, ← b1]
      simp [Matrix.one_fin_two]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (twistAction_mem_zpowers_of_ker hM)
    refine ⟨g * boundaryWord ^ k, fun x => ?_⟩
    rw [cond_false, mul_one, ← hk, ← _root_.map_zpow, ← _root_.map_mul, MulAut.conj_apply]
  · exfalso
    have hex : exchange (of 0) = of 1 ∧ exchange (of 1) = of 0 := by decide
    have a0 := congrFun e0 0
    have a1 := congrFun e0 1
    have b0 := congrFun e1 0
    have b1 := congrFun e1 1
    simp [hex.1, hex.2, abelianMap, Matrix.mulVec, dotProduct] at a0 a1 b0 b1
    rw [← a0, ← b1] at hdet
    simp [← a1, ← b0] at hdet

end FreeGroup
