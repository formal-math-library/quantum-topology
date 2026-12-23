/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SymbolTransfer
import Canon.Lemmas.KTheory.FHT.TorusChart
import Canon.Lemmas.KTheory.Spinors.ThomTorus

/-!
# Linear coordinates of the torus

Linear coordinates of a maximal torus give coordinates of the fixed space `𝔱 × ℝ^d` in `𝔤 × ℝ^d`,
in which the symbol of the spinors is proper, and turn the squeeze of the chart of the torus into
a map that scales every vector by a positive number.

## Main definitions

* `LieStrata.IsCompactFrame.torusCoord`: the coordinates.
* `LieStrata.IsCompactFrame.coordSqueeze`: the squeeze in them.
* `LieStrata.IsCompactFrame.coordChart`: the chart of the torus at the identity in them.
* `LieStrata.IsCompactFrame.torusVector`: the points of the fixed space.

## Main results

* `LieStrata.IsCompactFrame.isProperSymbol_torusVector`: the symbol on the fixed space.
-/

open Topology Set Function
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata.IsCompactFrame

open KTheory KTheory.CompactOperatorBundle KTheory.ConjugationTwisting

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

section Coordinates

variable (A : (ι → ℝ) ≃L[ℝ] (ι → ℝ))

include hF

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
/-- The coordinates of the torus after a linear change. -/
def torusCoord :
    EquivariantMap hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ)) hF.torusPart :=
  ⟨⟨fun y => hF.torusMap (A y.out), hF.continuous_torusMap.comp A.continuous⟩,
    fun k y => (hF.torusPart_smul k (hF.torusMap (A y.out))).symm⟩

/-- The squeeze of the directions, in changed coordinates. -/
def coordSqueeze (ε : ℝ) (y : WithTrivialAction hF.torusGroup (ι → ℝ)) :
    WithTrivialAction hF.torusGroup (ι → ℝ) :=
  WithTrivialAction.mk ((ε / (1 + ‖hF.torusLie (A y.out)‖)) • y.out)

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- In the coordinates of the torus it is the squeeze. -/
theorem map_coordSqueeze (ε : ℝ) (y : WithTrivialAction hF.torusGroup (ι → ℝ)) :
    A (hF.coordSqueeze A ε y).out = hF.torusRadial ε (A y.out) :=
  map_smul A _ y.out

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- It keeps the signs of the coordinates. -/
theorem sign_coordSqueeze {ε : ℝ} (hε : 0 < ε) (y : WithTrivialAction hF.torusGroup (ι → ℝ))
    (i : ι) : SignType.sign ((hF.coordSqueeze A ε y).out i) = SignType.sign (y.out i) := by
  show SignType.sign ((ε / (1 + ‖hF.torusLie (A y.out)‖)) * y.out i) = _
  rw [sign_mul, sign_pos (div_pos hε (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _))), one_mul]

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- It is an open embedding. -/
theorem isOpenEmbedding_coordSqueeze {ε : ℝ} (hε : 0 < ε) :
    IsOpenEmbedding (hF.coordSqueeze A ε) := by
  have h : IsOpenEmbedding fun y : ι → ℝ => A.symm (hF.torusRadial ε (A y)) :=
    A.symm.toHomeomorph.isOpenEmbedding.comp
      ((hF.isOpenEmbedding_torusRadial hε).comp A.toHomeomorph.isOpenEmbedding)
  rw [show hF.coordSqueeze A ε = fun y => A.symm (hF.torusRadial ε (A y)) from funext fun y => ?_]
  · exact h
  exact A.injective ((hF.map_coordSqueeze A ε y).trans (A.apply_symm_apply _).symm)

-- the search for the action on an invariant part passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000 in
/-- The chart of the torus at the identity in changed coordinates. -/
def coordChart {ε : ℝ} (hε : 0 < ε) :
    EquivariantMap hF.torusGroup (WithTrivialAction hF.torusGroup (ι → ℝ)) hF.torusPart :=
  ⟨(hF.torusCoord A).1.comp ⟨hF.coordSqueeze A ε,
      (hF.isOpenEmbedding_coordSqueeze A hε).continuous⟩,
    fun k y => (hF.torusCoord A).2 k (hF.coordSqueeze A ε y)⟩

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The values of the chart. -/
theorem coe_coordChart {ε : ℝ} (hε : 0 < ε) (y : WithTrivialAction hF.torusGroup (ι → ℝ)) :
    ((hF.coordChart A hε).1 y).1 =
      Conjugation.mk (expGroup (squeeze ε (hF.torusLie (A y.out)))) := by
  show Conjugation.mk (hF.torusElement (A (hF.coordSqueeze A ε y).out)) = _
  rw [hF.map_coordSqueeze, ← hF.expGroup_torusLie, hF.torusLie_torusRadial]

omit [DecidableEq ι] in
/-- The chart is an open embedding, where the exponential is injective. -/
theorem isOpenEmbedding_coordChart {ε : ℝ} (hε : 0 < ε)
    (hinj : Set.InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 ε)) :
    IsOpenEmbedding (hF.coordChart A hε).1 := by
  rw [show ⇑(hF.coordChart A hε).1 =
      fun y => (hF.torusChart ε).1 (WithTrivialAction.mk (A y.out)) from
    funext fun y => congrArg hF.torusMap (hF.map_coordSqueeze A ε y)]
  exact (hF.isOpenEmbedding_torusChart hε hinj).comp A.toHomeomorph.isOpenEmbedding

variable (d : ℕ)

/-- The point of `𝔤 × ℝ^d` of changed coordinates. -/
def torusVector (x : WithTrivialAction hF.torusGroup ((ι → ℝ) × EuclideanSpace ℝ (Fin d))) :
    ThomSpace G d :=
  Spinors.thomTorusVector d hF (A x.out.1, x.out.2)

omit [CompactSpace G] [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The torus fixes these points. -/
theorem smul_torusVector (k : hF.torusGroup)
    (x : WithTrivialAction hF.torusGroup ((ι → ℝ) × EuclideanSpace ℝ (Fin d))) :
    (k : G) • hF.torusVector A d x = hF.torusVector A d x := by
  obtain ⟨_, y, rfl⟩ := k
  refine Prod.ext (Subtype.ext ?_) rfl
  show toMatrix G (hF.torusElement y) * torusDir b φ (A x.out.1) *
      star (toMatrix G (hF.torusElement y)) = torusDir b φ (A x.out.1)
  rw [hF.toMatrix_torusElement, torusPoint, ((hF.commute_torusDir y (A x.out.1)).exp_left).eq,
    ← torusPoint, ← hF.toMatrix_torusElement, mul_assoc, toMatrix_mul_star, mul_one]

variable {d}

omit [CompactSpace G] in
/-- **The symbol of the spinors in changed coordinates.** -/
theorem isProperSymbol_torusVector (S : SpinorModule G (ThomSpace G d) thomForm) :
    IsProperSymbol (X := WithTrivialAction hF.torusGroup ((ι → ℝ) × EuclideanSpace ℝ (Fin d)))
      (S.evenRep.comp hF.torusGroup.subtype) (S.oddRep.comp hF.torusGroup.subtype)
      (fun x => S.halfClifford (hF.torusVector A d x))
      fun x => thomForm (hF.torusVector A d x) :=
  let W := WithTrivialAction hF.torusGroup ((ι → ℝ) × EuclideanSpace ℝ (Fin d))
  let e : W ≃ₜ W :=
    { toFun := fun x => WithTrivialAction.mk (A x.out.1, x.out.2)
      invFun := fun x => WithTrivialAction.mk (A.symm x.out.1, x.out.2)
      left_inv := fun x => Prod.ext (A.symm_apply_apply _) rfl
      right_inv := fun x => Prod.ext (A.apply_symm_apply _) rfl
      continuous_toFun := (A.continuous.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := (A.symm.continuous.comp continuous_fst).prodMk continuous_snd }
  (Spinors.isProperSymbol_torus hF S hF.torusGroup.subtype fun k => by
    obtain ⟨_, y, rfl⟩ := k
    exact ⟨y, hF.toMatrix_torusElement y⟩).comp_homeomorph e fun _ _ => rfl

omit [DecidableEq ι] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The points go to infinity with the coordinates. -/
theorem isProperMap_torusVector : IsProperMap (hF.torusVector A d) := by
  have h : IsClosedEmbedding fun y : ι → ℝ => adjointPoint (hF.torusLie y) :=
    (hF.torusLie.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 hF.injective_torusLie) :)
  exact ((h.comp A.toHomeomorph.isClosedEmbedding).prodMap
    (IsClosedEmbedding.id (X := EuclideanSpace ℝ (Fin d)))).isProperMap

end Coordinates

end LieStrata.IsCompactFrame

end
