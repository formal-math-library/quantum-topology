/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.Transgression.PrismCup

/-!
# The transgression on a fibre

The prism over a homotopy compares the ends of the homotopy.  So the transgression of a class of
`BG`, on the fibre `g ↦ [e, g]` of `EG ×_G G`, is the restriction to the orbit of `e` of a cochain
of `EG` whose coboundary is pulled back from a representative of the class.

## Main results

* `Supplements.prismCochain_singularCoboundary`: the prism identity.
* `Supplements.prismCochain_orbitPath_fibre`: the transgression on a fibre.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite TopGSpace

noncomputable section

namespace Supplements

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The prism identity** for cochains: `K δ + δ K = H₁^* - H₀^*`. -/
theorem prismCochain_singularCoboundary (H : C(unitInterval × X, Y)) (n : ℕ)
    (φ : singularCochain Y ℤ (n + 1)) :
    prismCochain H (n + 1) (singularCoboundary ℤ Y ℤ (n + 1) φ) =
      singularCochainMap ℤ ℤ (n + 1) (homotopySlice H 1) φ -
          singularCochainMap ℤ ℤ (n + 1) (homotopySlice H 0) φ -
        singularCoboundary ℤ X ℤ n (prismCochain H n φ) := by
  funext σ
  have h₁ := linearCombination_prismOperator H (n + 1)
    (singularCoboundary ℤ Y ℤ (n + 1) φ) (Finsupp.single σ 1)
  rw [linearCombination_singularCoboundary, singularChainBoundary_prismOperator_succ, map_sub,
    map_sub, linearCombination_prismOperator, ← linearCombination_singularCoboundary,
    singularChainPush_single, singularChainPush_single] at h₁
  simp only [Finsupp.linearCombination_single, one_smul] at h₁
  exact h₁.symm

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : TopGSpace G}

/-- The fibre `g ↦ [e, g]` of `EG ×_G G` over `[e]`. -/
def conjugationFibre (EG : TopGSpace G) (e : EG.obj.V) :
    C(G, (borelConstruction EG).obj (conjugation G)) where
  toFun g := Quot.mk _ (e, g)
  continuous_toFun := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

/-- The orbit of a point of a space with an action. -/
def orbitMap (EG : TopGSpace G) (e : EG.obj.V) : C(G, EG.obj.V) where
  toFun g := (EG.obj.ρ g).hom e
  continuous_toFun := EG.property.comp (continuous_id.prodMk continuous_const)

/-- **The transgression on a fibre**: when the coboundary of a cochain `β` of `EG` is pulled back
from a cocycle of `BG`, the family of loops pulls that cocycle back, on the fibre of a point, to the
restriction of `β` to the orbit of the point, up to constants and coboundaries. -/
theorem prismCochain_orbitPath_fibre (R : PathToTranslate EG) {n : ℕ}
    (Λ : singularCochain (Action.orbitSpace.obj EG.obj) ℤ (n + 2))
    (β : singularCochain EG.obj.V ℤ (n + 1))
    (h : singularCoboundary ℤ EG.obj.V ℤ (n + 1) β =
      singularCochainMap ℤ ℤ (n + 2) (Action.orbitProjection EG.obj).hom Λ) (e : EG.obj.V) :
    singularCochainMap ℤ ℤ (n + 1) (conjugationFibre EG e) (prismCochain R.orbitPath (n + 1) Λ) -
      (singularCochainMap ℤ ℤ (n + 1) (orbitMap EG e) β -
        singularCochainMap ℤ ℤ (n + 1) (ContinuousMap.const G e) β) ∈
      singularCoboundariesB ℤ G ℤ (n + 1) := by
  let P : C(unitInterval × G, EG.obj.V) := ⟨fun p => R.path (p.1, e, p.2),
    R.path.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))⟩
  have h₁ := prismCochain_singularCoboundary P n β
  rw [h] at h₁
  have h₂ : singularCochainMap ℤ ℤ (n + 1) (conjugationFibre EG e)
      (prismCochain R.orbitPath (n + 1) Λ) = prismCochain P (n + 1)
        (singularCochainMap ℤ ℤ (n + 2) (Action.orbitProjection EG.obj).hom Λ) := rfl
  have h₃ : homotopySlice P 1 = orbitMap EG e := ContinuousMap.ext fun g => R.path_one e g
  have h₄ : homotopySlice P 0 = ContinuousMap.const G e :=
    ContinuousMap.ext fun g => R.path_zero e g
  rw [h₂, h₁, h₃, h₄, sub_sub_cancel_left]
  exact Submodule.neg_mem _ ⟨_, rfl⟩

end Supplements
