/-
The modular objects of the semion and of the toric code, and the ribbon object of super vector
spaces.
-/
import Canon.Lemmas.FurtherTheory.ModularObject.Pointed
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.Lemmas.TensorCat.VecG.ToricModularData

/-!
# Three ribbon objects with a non-trivial twist

* `FurtherTheory.ModularObject.exists_semion`: vector spaces graded by `ℤ/2` with the braiding `i`
  are a modular object, which is not anomaly-free.
* `FurtherTheory.ModularObject.exists_toricCode`: the toric code is an anomaly-free modular object.
* `FurtherTheory.ModularObject.exists_superVect`: super vector spaces are a ribbon object for which
  the Modularity relation fails.
-/

open CategoryTheory groupCohomology FinSemisimpleLinCat
open TensorCat (ToricCode.cocycle ToricCode.sign)
open TensorCat.VecG (semion fermion genTwo)

namespace FurtherTheory

namespace ModularObject

/-- A sum over the group with two elements. -/
theorem sum_two (f : Multiplicative (ZMod 2) → ℂ) : ∑ x, f x = f 1 + f genTwo := by
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) = {1, genTwo} := by decide
  rw [huniv, Finset.sum_pair TensorCat.VecG.one_ne_genTwo]

/-- The semion is a modular object with a non-trivial twist.  Neither the bubble without twists
nor the bubble with the twist on both factors is `μ†` followed by `μ`, and its anomaly is not the
identity. -/
theorem exists_semion (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ D : Bicategory.ModularObjectData V.toSymMonBicat, D.IsModular ∧ D.twist.hom ≠ 𝟙 _ ∧
      D.bubble (𝟙 _) (𝟙 _) ≠ D.muDagger ≫ D.mu ∧
      D.bubble D.twist.hom D.twist.hom ≠ D.muDagger ≫ D.mu ∧ D.anomaly ≠ 𝟙 _ := by
  have hν : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by simp
  obtain ⟨D, scalar, -, -, hone, htw, hb, hu, hmod, hano, -⟩ :=
    exists_pointed_isModular_iff semion hν V
  have h1 : ((semion.1.2 1 1 : ℂˣ) : ℂ) = 1 := by
    rw [TensorCat.VecG.semion_braid, if_neg (by decide), Units.val_one]
  have hi : ((semion.1.2 genTwo genTwo : ℂˣ) : ℂ) = Complex.I := by
    rw [TensorCat.VecG.semion_braid, if_pos ⟨rfl, rfl⟩]
    rfl
  have hD : D.IsModular := by
    refine hmod.2 ⟨fun g hg => ?_, ?_⟩
    · rcases TensorCat.VecG.eq_one_or_eq_genTwo g with rfl | rfl
      · rfl
      · have h2 := congrArg Units.val (hg genTwo)
        rw [Units.val_mul, hi, Complex.I_mul_I, Units.val_one] at h2
        norm_num at h2
    · rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      simp
  refine ⟨D, hD, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h2 := congrFun (congrArg scalar h) genTwo
    rw [(htw _).1, hi, hone, Pi.one_apply] at h2
    simpa using congrArg Complex.im h2
  · have h2 := congrFun (congrArg scalar h) genTwo
    rw [hb, hu, if_neg (by decide), sum_two] at h2
    simp [hone] at h2
  · have h2 := congrFun (congrArg scalar h) genTwo
    rw [hb, hu, if_neg (by decide), sum_two, inv_one, one_mul, inv_mul_cancel, (htw _).1,
      (htw _).1, h1, hi, one_mul, mul_one] at h2
    simp [hν] at h2
  · have h2 := (hano.1 ⟨hD, h⟩).2
    rw [sum_two, h1, hi] at h2
    simpa using congrArg Complex.im h2

/-- The toric code is an anomaly-free modular object with a non-trivial twist, and the bubble
without twists is not `μ†` followed by `μ`. -/
theorem exists_toricCode (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ D : Bicategory.ModularObjectData V.toSymMonBicat, D.IsAnomalyFree ∧ D.twist.hom ≠ 𝟙 _ ∧
      D.bubble (𝟙 _) (𝟙 _) ≠ D.muDagger ≫ D.mu := by
  obtain ⟨D, scalar, -, -, hone, htw, hb, hu, hmod, hano, -⟩ :=
    exists_pointed_isModular_iff ToricCode.cocycle (ν := 2) two_ne_zero V
  have hsum : ∑ x, ((ToricCode.cocycle.1.2 x x : ℂˣ) : ℂ) = 2 := by
    have h : ∑ x : ZMod 2 × ZMod 2, ((ToricCode.sign x x : ℤˣ) : ℤ) = 2 := by decide
    rw [← Int.cast_ofNat, ← h, Int.cast_sum]
    exact Fintype.sum_equiv Multiplicative.toAdd _ _ fun x => rfl
  have hD : D.IsModular := by
    refine hmod.2 ⟨TensorCat.VecG.toricCode_cocycle_nondegenerate, ?_⟩
    have h : Fintype.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 := by decide
    rw [h]
    norm_num
  refine ⟨D, hano.2 ⟨hD, hsum⟩, fun h => ?_, fun h => ?_⟩
  · have h2 := congrFun (congrArg scalar h) (Multiplicative.ofAdd (1, 1))
    rw [(htw _).1, hone, TensorCat.VecG.toricCode_cocycle_apply] at h2
    have h3 : ToricCode.sign (1, 1) (1, 1) = -1 := by decide
    erw [h3] at h2
    norm_num at h2
  · have h2 := congrFun (congrArg scalar h) (Multiplicative.ofAdd (1, 1))
    rw [hb, hu, if_neg (by decide)] at h2
    simp [hone] at h2

/-- Super vector spaces are a ribbon object with a non-trivial twist which does not satisfy the
Modularity relation. -/
theorem exists_superVect (V : DeligneSymMonBicat.{0, 0, 1} ℂ) :
    ∃ D : Bicategory.ModularObjectData V.toSymMonBicat, D.IsRibbon ∧ D.twist.hom ≠ 𝟙 _ ∧
      D.bubble D.twist.hom D.twist.inv ≠ D.muDagger ≫ D.mu := by
  obtain ⟨D, scalar, hD, -, hone, htw, hb, hu, -⟩ :=
    exists_pointed_isModular_iff fermion one_ne_zero V
  have h1 : ((fermion.1.2 1 1 : ℂˣ) : ℂ) = 1 := by
    rw [TensorCat.VecG.fermion_braid, if_neg (by decide), Units.val_one]
  have hg : ((fermion.1.2 genTwo genTwo : ℂˣ) : ℂ) = -1 := by
    rw [TensorCat.VecG.fermion_braid, if_pos ⟨rfl, rfl⟩, Units.val_neg, Units.val_one]
  refine ⟨D, hD, fun h => ?_, fun h => ?_⟩
  · have h2 := congrFun (congrArg scalar h) genTwo
    rw [(htw _).1, hg, hone, Pi.one_apply] at h2
    norm_num at h2
  · have h2 := congrFun (congrArg scalar h) genTwo
    rw [hb, hu, if_neg (by decide), sum_two] at h2
    simp only [inv_one, one_mul, inv_mul_cancel, htw, h1, hg] at h2
    norm_num at h2

end ModularObject

end FurtherTheory
