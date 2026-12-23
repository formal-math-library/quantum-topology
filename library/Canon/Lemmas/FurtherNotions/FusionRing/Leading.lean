/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.FusionRing.Truncation

/-!
# The leading terms of the fusion rules

The fusion rules of two weights `a` and `x` have only weights below `a + x`, and `a + x` is one of
them if it is a weight of the level.

* `FurtherNotions.FusionRing.exists_eq_sub_toWeight`: the weights of the fusion rules.
* `FurtherNotions.FusionRing.finrank_fusionForms_add_ne_zero`: the leading term.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra LieAlgebra.AffineDatum Module QuantumGroup LevelVacua
open FarTopology.ConformalBlocks

namespace FurtherNotions.FusionRing

/-- The sum of the weights of two characters is the weight of a summand of the product. -/
theorem exists_eq_add {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) {n : ℕ}
    {z : Fin n → I → ℤ} {a x : I → ℤ} (ha : C.IsDominant a) (hx : C.IsDominant x)
    (hz : ∀ j, C.IsDominant (z j))
    (hchar : C.weylCharacter a * C.weylCharacter x = ∑ j, C.weylCharacter (z j)) :
    ∃ j, z j = a + x := by
  classical
  have h0 {b c : I → ℤ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : C.toWeight b + C.toWeight c = 0) :
      b = 0 := by
    rw [← C.toWeight_add, ← C.toWeight_zero] at h
    have h1 := hC.toWeight_injective h
    exact le_antisymm (fun i => by
      have h2 := congrFun h1 i
      have h3 := hc i
      simp only [Pi.add_apply, Pi.zero_apply] at h2 h3 ⊢
      omega) hb
  have h1 : (C.weylCharacter a * C.weylCharacter x).coeff (a + x) = 1 := by
    rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd fun μ ν hμ hν h => ?_,
      hC.coeff_weylCharacter_self ha, hC.coeff_weylCharacter_self hx, mul_one]
    obtain ⟨b, hb, rfl⟩ :=
      hC.exists_of_coeff_weylCharacter_ne_zero ha (Finsupp.mem_support_iff.1 hμ)
    obtain ⟨c, hc, rfl⟩ :=
      hC.exists_of_coeff_weylCharacter_ne_zero hx (Finsupp.mem_support_iff.1 hν)
    have h1 : C.toWeight b + C.toWeight c = 0 := by
      rw [← sub_eq_zero.2 h.symm]
      abel
    rw [h0 hb hc h1, h0 hc hb ((add_comm _ _).trans h1), C.toWeight_zero, sub_zero, sub_zero]
    exact ⟨rfl, rfl⟩
  rw [hchar, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h1
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
  obtain ⟨b, hb, h2⟩ := hC.exists_of_coeff_weylCharacter_ne_zero (hz j) hj
  obtain ⟨c, hc, h3⟩ := exists_eq_add_sub_toWeight hC ha hx hz hchar j
  refine ⟨j, ?_⟩
  rw [h3, h0 hc hb ?_, C.toWeight_zero, sub_zero]
  rw [h3] at h2
  rw [← sub_eq_zero.2 h2]
  abel

variable {D : LevelData} {C : CartanDatum D.index} (hC : C.IsSimple)
  (hA : ∀ i j, D.datum.gen.A i j = C.cartan j i)

include hC hA

/-- **The weights of the fusion rules** of `a` and `x` are below `a + x`. -/
theorem exists_eq_sub_toWeight {a x w : D.Label}
    (h : finrank ℂ (fusionForms (topAction (D.rep a)) x w) ≠ 0) :
    ∃ b : D.index → ℤ, 0 ≤ b ∧
      (fun i => (w.1 i : ℤ)) = (fun i => (a.1 i : ℤ) + x.1 i) - C.toWeight b := by
  have := LevelData.finite_topSpace a
  obtain ⟨ζ, hζ, hζ0⟩ := (Submodule.ne_bot_iff _).1 fun h1 => h (Submodule.finrank_eq_zero.2 h1)
  have hw := LevelData.topVector_mem_weightVectors a
  have htop := Basis.iSup_weightVectors_eq_top (topSpace_eq_bot_or_top a) (topVector_ne_zero a) hw
  have h1 : D.datum.gen.weightVectors (topAction (D.rep a)) (fun i => (w.1 i : ℤ) - x.1 i) ≠ ⊥ := by
    refine fun h1 => hζ0 (LinearMap.ker_eq_top.1 (top_le_iff.1 (htop ▸ iSup_le fun μ u hu => ?_)))
    by_cases hμ : μ = fun i => (w.1 i : ℤ) - x.1 i
    · rw [hμ, h1] at hu
      rw [(Submodule.mem_bot ℂ).1 hu]
      exact zero_mem _
    · exact apply_eq_zero_of_mem_weightVectors (mem_fusionForms_iff.1 hζ).1 hμ hu
  have h2 := D.datum.gen.finrank_weightVectors hA (topSpace_eq_bot_or_top a) (topVector_ne_zero a)
    (fun i => Int.natCast_nonneg (a.1 i)) (LevelData.topAction_e_topVector a) hw
    fun i => (w.1 i : ℤ) - x.1 i
  obtain ⟨b, hb, h3⟩ := hC.1.exists_of_coeff_weylCharacter_ne_zero
    (fun i => Int.natCast_nonneg (a.1 i))
    (h2 ▸ Int.natCast_ne_zero.2 fun h4 => h1 (Submodule.finrank_eq_zero.1 h4))
  refine ⟨b, hb, funext fun i => ?_⟩
  have h4 := congrFun h3 i
  simp only [Pi.sub_apply] at h4 ⊢
  omega

/-- **The leading term of the fusion rules.** -/
theorem finrank_fusionForms_add_ne_zero (hcm : D.datum.comark = C.comark) {a x z : D.Label}
    (hz : z.1 = a.1 + x.1) : finrank ℂ (fusionForms (topAction (D.rep a)) x z) ≠ 0 := by
  have := LevelData.finite_topSpace a
  have := LevelData.finite_topSpace x
  obtain ⟨n, u, hu, hchar, hcard⟩ := exists_weights_tensor hC.1 hA (topSpace_eq_bot_or_top a)
    (topVector_ne_zero a) (LevelData.topAction_e_topVector a)
    (LevelData.topVector_mem_weightVectors a) (topSpace_eq_bot_or_top x) (topVector_ne_zero x)
    (LevelData.topAction_e_topVector x) (LevelData.topVector_mem_weightVectors x)
  obtain ⟨j, hj⟩ := exists_eq_add hC.1 (fun i => Int.natCast_nonneg (a.1 i))
    (fun i => Int.natCast_nonneg (x.1 i)) hu hchar
  have h1 : ∑ i, D.datum.comark i * a.1 i + ∑ i, D.datum.comark i * x.1 i ≤ D.level := by
    rw [← Finset.sum_add_distrib]
    simpa only [hz, Pi.add_apply, mul_add] using z.2
  have hx : x.coord none = D.level - ∑ i, D.datum.comark i * x.1 i := rfl
  have h2 := (hcard z.1).trans (finrank_tensorForms_le_of_lt hC hA hcm (topSpace_eq_bot_or_top a)
    (topVector_ne_zero a) (LevelData.topAction_e_topVector a)
    (LevelData.topVector_mem_weightVectors a) (x := x) (y := z) (by omega) (by omega))
  have : Nonempty {j // u j = fun i => (z.1 i : ℤ)} := ⟨j, hj.trans (funext fun i => by simp [hz])⟩
  exact (Nat.card_pos.trans_le h2).ne'

end FurtherNotions.FusionRing
