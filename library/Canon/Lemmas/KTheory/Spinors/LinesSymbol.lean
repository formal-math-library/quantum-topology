/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.LinesInjective
import Canon.Lemmas.KTheory.Spinors.ThomSymbol

/-!
# The Thom class of a sum of lines is injective

When coordinates identify a representation with a sum of lines of characters and its form with
the sum of the squares, the Clifford multiplication of its spinors is a linear symbol on the sum
of lines, between half spinors of total dimension `2 ^ n`.  So the exterior product with the
Thom class is injective over every Banach algebra with unit.

## Main results

* `KTheory.SpinorModule.isLinearSymbol`: the linear symbol.
* `KTheory.SpinorModule.exteriorMul_thomClass_injective`: the injectivity.
-/

noncomputable section

open Matrix Topology
open scoped OnePoint

namespace KTheory

section Pull

variable {G X Y R : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
  [NormedRing R] [NormedAlgebra ℂ R] (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g))

/-- The pull back of classes along an equivariant homeomorphism is injective. -/
theorem map_onePointPullback_injective (e : X ≃ₜ Y) (he : ∀ (g : G) x, e (g • x) = g • e x) :
    Function.Injective (equivariantK0.map (onePointPullback e)
      (onePointPullback_onePointAction he σ hσ)) := by
  have he' : ∀ (g : G) y, e.symm (g • y) = g • e.symm y := fun g y =>
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  refine Function.LeftInverse.injective (g := equivariantK0.map (onePointPullback e.symm)
    (onePointPullback_onePointAction he' σ hσ)) fun x => ?_
  refine (k0_map_map_eq _ _ _ _ (AlgHom.id ℂ _) (fun _ _ => rfl) (fun F => ?_) x).trans
    (k0_map_id (fun _ _ => rfl) x)
  refine ContinuousMap.ext fun z => ?_
  induction z using OnePoint.rec <;> simp

end Pull

namespace SpinorModule

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℝ V]
  [TopologicalSpace V] [MulAction G V] {q : V → ℝ} (S : SpinorModule G V q) {n : ℕ}
  {χ : Fin n → (G →ₜ* Circle)} (e : V ≃L[ℝ] (Fin n → ℂ))

/-- The Clifford multiplication from the even to the odd spinors in coordinates. -/
def linesClifford : (Fin n → ℂ) →ₗ[ℝ] Matrix S.OddIndex S.EvenIndex ℂ where
  toFun z := S.halfClifford (e.symm z)
  map_add' z w := by simp only [halfClifford, map_add]; rfl
  map_smul' r z := by simp only [halfClifford, map_smul]; rfl

include e in
/-- A representation in coordinates on `n` lines has spinors of dimension `2 ^ n`. -/
theorem card_parts : Fintype.card S.EvenIndex + Fintype.card S.OddIndex = 2 ^ n := by
  have hm : S.m = n := by
    have h := S.finrank_eq
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype] at h
    simp [Complex.finrank_real_complex] at h
    omega
  rw [← Fintype.card_sum, Fintype.card_congr S.partEquiv, Fintype.card_fin, hm]

variable (he : ∀ (g : G) v i, e (g • v) i = (χ i g : ℂ) * e v i)
  (hq : ∀ v, q v = linesNorm (e v)) [T2Space V]

include he hq in
/-- In coordinates on a sum of lines Clifford multiplication is a linear symbol. -/
theorem isLinearSymbol : IsLinearSymbol χ S.evenRep S.oddRep (S.linesClifford e) where
  conjTranspose_mul z := by
    have h := S.isProperSymbol.conjTranspose_mul (e.symm z)
    rwa [hq, e.apply_symm_apply] at h
  mul_conjTranspose z := by
    have h := S.isProperSymbol.mul_conjTranspose (e.symm z)
    rwa [hq, e.apply_symm_apply] at h
  equivariant g z := by
    have h : e.symm (fun i => (χ i g : ℂ) * z i) = g • e.symm z := e.injective <| by
      rw [e.apply_symm_apply]
      funext i
      rw [he, e.apply_symm_apply]
    simp only [linesClifford, LinearMap.coe_mk, AddHom.coe_mk, h]
    exact S.isProperSymbol.equivariant g (e.symm z)
  continuous_source := S.continuous_evenRep
  continuous_target := S.continuous_oddRep

variable [ContinuousSMul G V] {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
  (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g))

include e he hq in
/-- The exterior product with the Thom class of a sum of lines is injective. -/
theorem exteriorMul_thomClass_injective [CompleteSpace R] :
    Function.Injective (exteriorMul V σ hσ
      (equivariantK0.map (scalarValues G V) scalarValues_action S.thomClass)) := by
  let f : V ≃ₜ LinesSpace χ :=
    e.toHomeomorph.trans (Homeomorph.piCongrRight fun i => WeightLine.toComplex (χ i)).symm
  have hf : ∀ v, linesCoord (f v) = e v := fun v => funext fun i =>
    (WeightLine.toComplex (χ i)).apply_symm_apply (e v i)
  have hfe : ∀ (g : G) v, f (g • v) = g • f v := fun g v => funext fun i =>
    (WeightLine.toComplex (χ i)).injective <| by
      rw [Pi.smul_apply, WeightLine.toComplex_smul]
      exact ((congrFun (hf (g • v)) i).trans (he g v i)).trans
        (congrArg _ (congrFun (hf v) i).symm)
  have hL := S.isLinearSymbol e he hq
  have hclass : equivariantK0.map (scalarValues G V) scalarValues_action S.thomClass =
      (hL.isProperSymbol.comp_homeomorph f hfe).symbolClass S.continuous_evenRep
        S.continuous_oddRep := by
    rw [S.map_thomClass]
    suffices ∀ c q', c = S.halfClifford → q' = q →
        ∀ h : IsProperSymbol S.evenRep S.oddRep c q',
          S.isProperSymbol.symbolClass S.continuous_evenRep S.continuous_oddRep =
            h.symbolClass S.continuous_evenRep S.continuous_oddRep from
      this _ _ (funext fun v => by simp [linesClifford, hf])
        (funext fun v => by rw [hf, hq]) _
    rintro c q' rfl rfl h
    rfl
  have key : ∀ y, equivariantK0.map (onePointPullback f)
      (onePointPullback_onePointAction hfe σ hσ) (exteriorMul (LinesSpace χ) σ hσ
        (hL.isProperSymbol.symbolClass S.continuous_evenRep S.continuous_oddRep) y) =
      exteriorMul V σ hσ
        (equivariantK0.map (scalarValues G V) scalarValues_action S.thomClass) y :=
    fun y => (map_onePointPullback_exteriorMul σ hσ f hfe _ y).trans
      (congrArg (fun b => exteriorMul V σ hσ b y)
        ((hL.isProperSymbol.map_symbolClass_comp f hfe _ _).trans hclass.symm))
  intro y₁ y₂ hy
  refine hL.exteriorMul_injective σ hσ (S.card_parts e)
    (map_onePointPullback_injective σ hσ f hfe ?_)
  rw [key, key, hy]

end SpinorModule

end KTheory

end
