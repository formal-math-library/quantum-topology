/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ExpWitness
import Canon.Lemmas.KTheory.FHT.TorusPart
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The chart of the torus at the identity

The torus directions are the vectors of the Lie algebra that the torus fixes.  Squeezed into a
small ball they give, by the coordinates of the torus, an open embedding of `ℝ^ι` in the torus.

## Main definitions

* `LieStrata.IsCompactFrame.torusLie`: the torus directions in the Lie algebra.
* `LieStrata.IsCompactFrame.torusRadial`: the squeeze of the coordinates.
* `LieStrata.IsCompactFrame.torusChart`: the chart.

## Main results

* `LieStrata.IsCompactFrame.exists_torusLie_eq_of_fixed`: the vectors fixed by the torus.
* `LieStrata.IsCompactFrame.isOpenEmbedding_torusChart`: the chart is an open embedding.
-/

open Topology KTheory KTheory.ConjugationTwisting NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata.IsCompactFrame

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

include hF

/-- **The torus directions**, in the Lie algebra. -/
def torusLie : (ι → ℝ) →ₗ[ℝ] lieSubmodule G where
  toFun x := ⟨torusDir b φ x, mem_lieSubmodule.2 (hF.torusDir_mem x)⟩
  map_add' x y := Subtype.ext <| by
    show torusDir b φ (x + y) = torusDir b φ x + torusDir b φ y
    simp [torusDir]
  map_smul' c x := Subtype.ext <| by
    show torusDir b φ (c • x) = c • torusDir b φ x
    rw [torusDir, torusDir, map_smul (cartanVec b), ← LinearMap.map_smul_of_tower φ, smul_comm]

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The matrix of a torus direction. -/
theorem coe_torusLie (x : ι → ℝ) : (hF.torusLie x : Matrix n n ℂ) = torusDir b φ x := rfl

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The exponential of a torus direction is the torus element. -/
theorem expGroup_torusLie (x : ι → ℝ) : expGroup (hF.torusLie x) = hF.torusElement x :=
  toMatrix_injective <| by
    rw [toMatrix_expGroup, hF.toMatrix_torusElement, coe_torusLie, torusPoint]

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus directions are faithful. -/
theorem injective_torusLie : Function.Injective hF.torusLie := fun _ _ h =>
  cartanVec_injective (b := b) <| smul_right_injective L Complex.two_pi_I_ne_zero <|
    hF.isCompactForm.injective (congrArg Subtype.val h)

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- **A vector of the Lie algebra that the torus fixes is a torus direction.** -/
theorem exists_torusLie_eq_of_fixed (A : AdjointSpace G)
    (hA : ∀ y, hF.torusElement y • A = A) : ∃ z, liePoint A = hF.torusLie z := by
  set X : Matrix n n ℂ := A.out.out
  have hX : X ∈ Gauge.lieAlgebra (matrixSubmonoid G) := mem_lieSubmodule.1 (liePoint A).2
  obtain ⟨x, hxθ, hx⟩ := (hF.mem_lieAlgebra X).1 hX
  obtain ⟨u, hu⟩ := hF.exists_regular_torusDir
  have hcomm : ∀ y, torusPoint b φ y * X = X * torusPoint b φ y := fun y => by
    have h : toMatrix G (hF.torusElement y) * X * star (toMatrix G (hF.torusElement y)) = X :=
      congrArg (fun B : AdjointSpace G => B.out.out) (hA y)
    rw [hF.toMatrix_torusElement] at h
    have hs : star (torusPoint b φ y) * torusPoint b φ y = 1 := by
      rw [← hF.toMatrix_torusElement]
      exact Matrix.mem_unitaryGroup_iff'.1 (hF.torusElement y : Matrix.unitaryGroup n ℂ).2
    conv_rhs => rw [← h, mul_assoc, hs, mul_one]
  have hD : Commute (torusDir b φ u) X := by
    have h1 : ∀ t : ℝ, exp (t • torusDir b φ u) = torusPoint b φ (t • u) := fun t => by
      rw [torusPoint, ← coe_torusLie hF (t • u), map_smul, Submodule.coe_smul, coe_torusLie]
    have hd := hasDerivAt_exp_smul_const' (torusDir b φ u) (0 : ℝ)
    rw [zero_smul, exp_zero, mul_one] at hd
    refine (hd.mul_const X).unique ?_
    refine (hd.const_mul X).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [h1]
    exact hcomm _
  obtain ⟨z, hz⟩ := hF.exists_torusDir_eq (hu x (hx ▸ hD)) hxθ
  exact ⟨z, Subtype.ext (hx.symm.trans hz)⟩

/-- **The squeeze of the coordinates** by the norm of their directions. -/
def torusRadial (ε : ℝ) (y : ι → ℝ) : ι → ℝ :=
  (ε / (1 + ‖hF.torusLie y‖)) • y

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The squeeze of the coordinates is the squeeze of the directions. -/
theorem torusLie_torusRadial (ε : ℝ) (y : ι → ℝ) :
    hF.torusLie (hF.torusRadial ε y) = squeeze ε (hF.torusLie y) :=
  map_smul hF.torusLie _ y

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The squeeze of the coordinates is radial. -/
theorem isRadial_torusRadial {ε : ℝ} (hε : 0 < ε) : IsRadial (hF.torusRadial ε) := fun _ =>
  ⟨_, div_pos hε (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)), rfl⟩

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The squeeze of the coordinates is continuous. -/
theorem continuous_torusRadial (ε : ℝ) : Continuous (hF.torusRadial ε) :=
  (continuous_const.div (continuous_const.add
    (continuous_norm.comp hF.torusLie.continuous_of_finiteDimensional)) fun _ =>
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)).ne').smul continuous_id

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The squeeze of the coordinates is an open embedding. -/
theorem isOpenEmbedding_torusRadial {ε : ℝ} (hε : 0 < ε) :
    IsOpenEmbedding (hF.torusRadial ε) := by
  have hi : Function.Injective (hF.torusRadial ε) := fun x y h =>
    hF.injective_torusLie (injective_squeeze hε (by
      rw [← hF.torusLie_torusRadial, ← hF.torusLie_torusRadial, h]))
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap (hF.continuous_torusRadial ε) hi
    (Brouwer.isOpenMap_of_continuous_of_injective (E := ι → ℝ) (F := ι → ℝ) rfl
      (ι := id) continuous_id Function.injective_id (HasModel.of_homeomorph (Homeomorph.refl _))
      (HasModel.of_homeomorph (Homeomorph.refl _)) (hF.continuous_torusRadial ε) hi)

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
/-- **The chart of the torus at the identity.** -/
def torusChart (ε : ℝ) :
    EquivariantMap hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ)) hF.torusPart :=
  ⟨⟨fun y => hF.torusMap (hF.torusRadial ε y.out),
      hF.continuous_torusMap.comp (hF.continuous_torusRadial ε)⟩,
    fun k y => (hF.torusPart_smul k (hF.torusMap (hF.torusRadial ε y.out))).symm⟩

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The values of the chart. -/
theorem coe_torusChart (ε : ℝ) (y : WithTrivialAction hF.torusGroup (ι → ℝ)) :
    ((hF.torusChart ε).1 y).1 =
      Conjugation.mk (expGroup (squeeze ε (hF.torusLie y.out))) := by
  rw [← hF.torusLie_torusRadial, hF.expGroup_torusLie]
  rfl

omit [DecidableEq ι] in
/-- **The chart is an open embedding**, where the exponential is injective. -/
theorem isOpenEmbedding_torusChart {ε : ℝ} (hε : 0 < ε)
    (hinj : Set.InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 ε)) :
    IsOpenEmbedding (hF.torusChart ε).1 := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hF.torusChart ε).1.continuous
    (fun x y h => ?_)
    (hF.isOpenQuotientMap_torusMap.isOpenMap.comp (hF.isOpenEmbedding_torusRadial hε).isOpenMap)
  have h' : Conjugation.mk (expGroup (squeeze ε (hF.torusLie x.out))) =
      Conjugation.mk (expGroup (squeeze ε (hF.torusLie y.out))) := by
    rw [← hF.coe_torusChart, ← hF.coe_torusChart, h]
  exact hF.injective_torusLie (injective_squeeze hε
    (hinj (mem_ball_zero_iff.2 (norm_squeeze_lt hε _)) (mem_ball_zero_iff.2 (norm_squeeze_lt hε _))
      (congrArg Conjugation.out h')))

end LieStrata.IsCompactFrame

end
