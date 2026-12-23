/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.ThomPower

/-!
# The values at the points of the quotient of two generators

Let a class `c` on the product of a space with a representation be a class `r` on the space times a
Thom class.  If `c` is a free generator on the fibre over a point, then the value of `r` at the
point is a unit of the representation ring of the stabiliser.

## Main results

* `KTheory.exists_repAct_eq_repOne_of_isProduct`: the value at the point is a unit.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle

variable {K Y V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace Y] [Unique Y] [CompactSpace Y] [T2Space Y] [MulAction K Y] [ContinuousSMul K Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V]
  {q : V → ℝ}

/-- Over a point a factor of a free generator, whose other factor is the Thom class of spinors, is a
unit of the representation ring. -/
theorem exists_repAct_eq_repOne_of_isProduct (S : SpinorModule K V q) {r : ScalarK K Y}
    (hr : r ∈ (trivialTwisting K Y ℂ).twistedK) {c : ScalarK K (Y × V)} (hc : IsFreeGenerator c)
    (h : (trivialPairing K Y V).IsProduct r S.thomClass c) :
    ∃ ρ s : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)),
      repAct ρ (trivialTwisting K Y ℂ).unitClass = r ∧ repAct ρ s = repOne K := by
  have := S.isClosedEmbedding_clifford.isEmbedding.t2Space
  obtain ⟨ρ, hρ, -⟩ := (isFreeGenerator_unitClass (G := K) (Y := Y)).2 r hr
  let e : EquivariantMap K V (Y × V) :=
    ⟨⟨fun v => (default, v), by fun_prop⟩, fun _ _ => Prod.ext (Subsingleton.elim _ _) rfl⟩
  have he : IsHomeomorph e.1 := (Homeomorph.uniqueProd Y V).symm.isHomeomorph
  have h₁ := isProduct_unitClass_scalarPush S he fun _ => rfl
  have h₂ : c = repAct ρ (scalarPush e he.isOpenEmbedding S.thomClass) :=
    h.unique (hρ ▸ h₁.repAct ρ)
  obtain ⟨s, hs, -⟩ := hc.2 _ h₁.augmentation_product
  refine ⟨ρ, s, hρ, (hc.2 c hc.1).unique ?_ (repAct_repOne c)⟩
  rw [← repAct_repAct, hs, ← h₂]

end KTheory

end
