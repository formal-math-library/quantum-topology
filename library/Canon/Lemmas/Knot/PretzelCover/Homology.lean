/-
The first homology of the double cover of a pretzel knot.
-/
import Canon.Lemmas.CassonGordon.SliceCover.HomologyLoop
import Canon.Lemmas.Knot.PretzelCover.Loops
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

/-!
# The first homology of the glued space

The classes `c i` of the circles round the centres and `z` of the fibre satisfy `p i c i + z = 0`
and `c 0 + c 1 + c 2 = 0`, so `c 0` and `c 1` generate with the relations of a 2 by 2 matrix of
determinant `p 0 p 1 + p 1 p 2 + p 2 p 0`: when that is not zero the first homology is finite of
that order.

## Main results

* `Knot.PretzelCover.exists_homology_generators`.
-/

open CategoryTheory AlgebraicTopology FundamentalGroup CassonGordon Matrix

noncomputable section

namespace Knot.PretzelCover

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ}

/-- The first integral homology of the glued space. -/
abbrev firstHomology (σ : ℝ) (p : Fin 3 → ℤ) :=
  ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of (space σ p))

include hσ hσ1 in
/-- **The first homology of the glued space.**  See the module docstring. -/
theorem exists_homology_generators (x₀ : space σ p)
    (hD : p 0 * p 1 + p 1 * p 2 + p 2 * p 0 ≠ 0) :
    Finite (firstHomology σ p) ∧
    Nat.card (firstHomology σ p) = (p 0 * p 1 + p 1 * p 2 + p 2 * p 0).natAbs ∧
      ∃ (c : Fin 3 → (firstHomology σ p)) (z : (firstHomology σ p)),
        (∀ i g, RepresentsLoop g (centreLoop hσ hσ1 p i) →
          intLoopClass x₀ (Additive.ofMul g) = c i) ∧
        (∀ g, RepresentsLoop g (fibreLoop hσ hσ1 p) → intLoopClass x₀ (Additive.ofMul g) = z) ∧
        (∀ i, p i • c i + z = 0) ∧ c 0 + c 1 + c 2 = 0 ∧
        ∀ x : (firstHomology σ p), ∃ u v : ℤ, u • c 0 + v • c 1 = x := by
  have := pathConnectedSpace_space hσ hσ1 (p := p)
  choose g hg using fun i => exists_representsLoop x₀ (centreLoop hσ hσ1 p i)
  obtain ⟨k, hk⟩ := exists_representsLoop x₀ (fibreLoop hσ hσ1 p)
  let χ₀ : FundamentalGroup (space σ p) x₀ →* Multiplicative (firstHomology σ p) :=
    AddMonoidHom.toMultiplicativeRight (intLoopClass x₀)
  have hrel : ∀ i, p i • intLoopClass x₀ (Additive.ofMul (g i)) +
      intLoopClass x₀ (Additive.ofMul k) = 0 := fun i =>
    congrArg Multiplicative.toAdd (zpow_mul_eq_one hσ hσ1 χ₀ i (hg i) hk)
  have hsum : intLoopClass x₀ (Additive.ofMul (g 0)) + intLoopClass x₀ (Additive.ofMul (g 1)) +
      intLoopClass x₀ (Additive.ofMul (g 2)) = 0 :=
    congrArg Multiplicative.toAdd (mul_mul_eq_one hσ hσ1 χ₀ hg)
  set c : Fin 3 → (firstHomology σ p) := fun i => intLoopClass x₀ (Additive.ofMul (g i)) with hc
  set z : (firstHomology σ p) := intLoopClass x₀ (Additive.ofMul k)
  have hcls : ∀ i g', RepresentsLoop g' (centreLoop hσ hσ1 p i) →
      intLoopClass x₀ (Additive.ofMul g') = c i := fun i g' hg' =>
    congrArg Multiplicative.toAdd (RepresentsLoop.map_eq χ₀ hg' (hg i))
  have hzls : ∀ g', RepresentsLoop g' (fibreLoop hσ hσ1 p) →
      intLoopClass x₀ (Additive.ofMul g') = z := fun g' hg' =>
    congrArg Multiplicative.toAdd (RepresentsLoop.map_eq χ₀ hg' hk)
  let f : (Fin 2 → ℤ) →+ (firstHomology σ p) :=
    AddMonoidHom.mk' (fun v => v 0 • c 0 + v 1 • c 1) fun v w => by
      simp only [Pi.add_apply, add_zsmul]
      abel
  have hf : ∀ v, f v = v 0 • c 0 + v 1 • c 1 := fun v => rfl
  have hz : z = -(p 0 • c 0) := eq_neg_of_add_eq_zero_right (hrel 0)
  have hc2 : c 2 = -(c 0 + c 1) := eq_neg_of_add_eq_zero_right hsum
  have hc0 : f ![1, 0] = c 0 := by simp [hf]
  have hc1 : f ![0, 1] = c 1 := by simp [hf]
  -- generation
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨γ, rfl⟩ := intLoopClass_surjective x₀ x
    let R : AddSubgroup (firstHomology σ p) := f.range
    have h0 : c 0 ∈ R := ⟨_, hc0⟩
    have h1 : c 1 ∈ R := ⟨_, hc1⟩
    have hmem : ∀ i, c i ∈ R := by
      intro i
      fin_cases i
      · exact h0
      · exact h1
      · exact hc2 ▸ neg_mem (add_mem h0 h1)
    let θ : FundamentalGroup (space σ p) x₀ →* Multiplicative ((firstHomology σ p) ⧸ R) :=
      AddMonoidHom.toMultiplicativeRight ((QuotientAddGroup.mk' R).comp (intLoopClass x₀))
    have hθ : θ = 1 := monoidHom_ext hσ hσ1
      (fun i g' hg' => congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff _).2
        ((hcls i g' hg').symm ▸ hmem i)))
      fun g' hg' => congrArg Multiplicative.ofAdd ((QuotientAddGroup.eq_zero_iff _).2
        ((hzls g' hg').symm ▸ hz ▸ neg_mem (zsmul_mem h0 _)))
    exact AddMonoidHom.mem_range.1 ((QuotientAddGroup.eq_zero_iff _).1
      (congrArg Multiplicative.toAdd (DFunLike.congr_fun hθ γ.toMul)))
  -- the relations are all relations
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![-p 0, -p 0 - p 2; p 1, -p 2]
  let M : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) := Matrix.toLin' A
  have hdet : LinearMap.det M = p 0 * p 1 + p 1 * p 2 + p 2 * p 0 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two_of]
    ring
  have hker : (LinearMap.range M).toAddSubgroup = f.ker := by
    refine le_antisymm ?_ fun v hv => ?_
    · rintro _ ⟨w, rfl⟩
      have h1 : p 1 • c 1 = p 0 • c 0 :=
        add_right_cancel ((hrel 1).trans (hrel 0).symm)
      have h2 : -(p 2 • c 0) - p 2 • c 1 = p 0 • c 0 := by
        rw [sub_eq_add_neg, ← neg_add, ← zsmul_add, ← zsmul_neg, ← hc2]
        exact add_right_cancel ((hrel 2).trans (hrel 0).symm)
      have h3 : f (M w) =
          w 0 • (p 1 • c 1 - p 0 • c 0) + w 1 • (-(p 2 • c 0) - p 2 • c 1 - p 0 • c 0) := by
        simp only [M, A, Matrix.toLin'_apply, hf, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          mul_comm _ (w 0), mul_comm _ (w 1), add_zsmul, sub_zsmul, mul_zsmul,
          neg_zsmul, zsmul_add, zsmul_sub, zsmul_neg]
        abel
      rw [AddMonoidHom.mem_ker, h3, h1, h2, sub_self, zsmul_zero, zsmul_zero, add_zero]
    · let ξ := (QuotientAddGroup.mk' (LinearMap.range M).toAddSubgroup)
      let e : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![-1, -1]]
      obtain ⟨χ, hχc, -⟩ := exists_monoidHom hσ hσ1 x₀
        (fun i => Multiplicative.ofAdd (ξ (e i))) (Multiplicative.ofAdd (ξ ![-p 0, 0]))
        (congrArg Multiplicative.ofAdd (show ξ (e 0) + ξ (e 1) + ξ (e 2) = 0 by
          rw [← map_add, ← map_add, show e 0 + e 1 + e 2 = 0 by decide +revert, map_zero]))
        fun i => congrArg Multiplicative.ofAdd (show p i • ξ (e i) + ξ ![-p 0, 0] = 0 by
          rw [← map_zsmul, ← map_add]
          refine (QuotientAddGroup.eq_zero_iff _).2 ?_
          fin_cases i
          · exact ⟨0, by ext j; fin_cases j <;> simp [e]⟩
          · exact ⟨![1, 0], by ext j; fin_cases j <;> simp [e, M, A]⟩
          · exact ⟨![0, 1], by ext j; fin_cases j <;> simp [e, M, A, sub_eq_add_neg, add_comm]⟩)
      have h := monoidHom_apply_eq_of_loopClass_eq χ (γ := g 0 ^ v 0 * g 1 ^ v 1) (γ' := 1) (by
        rw [ofMul_mul, map_add, ofMul_zpow, ofMul_zpow, map_zsmul, map_zsmul, ofMul_one, map_zero]
        exact hv)
      rw [map_mul, map_zpow, map_zpow, hχc 0 _ (hg 0), hχc 1 _ (hg 1), map_one] at h
      have h' : ξ v = 0 := by
        have := congrArg Multiplicative.toAdd h
        simp only [toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_one, ← map_zsmul, ← map_add] at this
        convert this
        ext j
        fin_cases j <;> simp [e]
      exact (QuotientAddGroup.eq_zero_iff v).1 h'
  have hdet0 : A.det ≠ 0 := by rwa [← LinearMap.det_toLin', hdet]
  have hinj : Function.Injective M := (injective_iff_map_eq_zero M).2 fun a ha =>
    Matrix.eq_zero_of_mulVec_eq_zero hdet0 ha
  have hcard : Nat.card (firstHomology σ p) = (p 0 * p 1 + p 1 * p 2 + p 2 * p 0).natAbs := by
    rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hsurj).toEquiv, ← hker,
      ← hdet]
    exact (Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective M hinj)).symm
  refine ⟨Nat.finite_of_card_ne_zero (by rwa [hcard, Int.natAbs_ne_zero]), hcard, c, z, hcls,
    hzls, hrel, hsum, fun x => ?_⟩
  obtain ⟨v, hv⟩ := hsurj x
  exact ⟨v 0, v 1, (hf v).symm.trans hv⟩

end Knot.PretzelCover
