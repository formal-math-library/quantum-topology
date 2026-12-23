/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.CellValues
import Canon.Lemmas.FurtherProofs.PushForward.LineMap
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ThomUnit

/-!
# Scalar classes as classes of functions that vanish at infinity

The scalar sections over a space are the functions that vanish at infinity.

## Main results

* `KTheory.CompactOperatorBundle.map_scalarValues_eq`: the class on the one-point compactification.
* `KTheory.CompactOperatorBundle.map_sectionUnitMap_eq`: maps of the scalar sections as maps of the
  functions.
-/

noncomputable section

open Topology
open scoped ZeroAtInfty OnePoint

namespace KTheory.CompactOperatorBundle

variable {K Y Z H P : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y] [LocallyCompactSpace Y]
  [TopologicalSpace Z] [MulAction K Z] [ContinuousSMul K Z] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction K P]
  {τ : CompactOperatorBundle K Z H P}

omit [IsTopologicalGroup K] [CompactSpace K] [LocallyCompactSpace Y] in
/-- The function of a scalar section. -/
theorem lineFunctions_eq [T2Space Y] (s : (trivialTwisting K Y ℂ).Sections) (y : Y) :
    (trivialTwisting K Y ℂ).lineFunctions s y = scalarOf (s (unitFrame K y)) :=
  (trivialTwisting K Y ℂ).lineValue_proj s (unitFrame K y)

/-- The function of a scalar section depends equivariantly on it. -/
theorem isEquivariant_lineFunctions [T2Space Y] :
    (trivialTwisting K Y ℂ).sectionsAction.IsEquivariant
      ((AlgAction.trivialAction K ℂ).zeroAtInftySpace Y) (trivialTwisting K Y ℂ).lineFunctions :=
  fun k s => ZeroAtInftyContinuousMap.ext fun y => by
    refine (lineFunctions_eq _ y).trans (Eq.trans ?_ (lineFunctions_eq s (k⁻¹ • y)).symm)
    exact congrArg (fun p => scalarOf (s p)) (smul_trivialTwisting k⁻¹ (unitFrame K y))

/-- The class on the one-point compactification of a scalar class. -/
theorem map_scalarValues_eq [T2Space Y] (x : (trivialTwisting K Y ℂ).sectionsAction.k0) :
    equivariantK0.map (scalarValues K Y) scalarValues_action x.1 =
      AlgAction.scalarPointClass (AlgAction.k0Map _ isEquivariant_lineFunctions x) := by
  refine (k0_map_map_eq _ _ _ _ (scalarValues K Y) scalarValues_action (fun r => ?_) _).symm
  refine ContinuousMap.ext fun z => ?_
  induction z using OnePoint.rec with
  | infty =>
    exact (AlgAction.scalarPoint_infty _ _).trans
      (AlgAction.fst_unitMap (trivialTwisting K Y ℂ).lineFunctions r)
  | coe y =>
    refine (AlgAction.scalarPoint_coe _ _ y).trans ?_
    have h₁ := AlgAction.fst_unitMap (trivialTwisting K Y ℂ).lineFunctions r
    have h₂ := AlgAction.snd_unitMap (trivialTwisting K Y ℂ).lineFunctions r
    refine (congrArg₂ (· + ·) h₁ ((congrArg (fun f : C₀(Y, ℂ) => f y) h₂).trans
      (lineFunctions_eq _ y))).trans ?_
    exact ((trivialTwisting K Y ℂ).valueAt_apply (unitFrame K y) r).symm

/-- **A map of the scalar sections as a map of the functions** that vanish at infinity. -/
theorem map_sectionUnitMap_eq [T2Space Y]
    {ψ : (trivialTwisting K Y ℂ).sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra}
    (hψ : ∀ k r, sectionUnitMap ψ ((trivialTwisting K Y ℂ).action k r) =
      τ.action k (sectionUnitMap ψ r)) {Φ : C₀(Y, ℂ) →ₙₐ[ℂ] τ.Sections}
    (hΦ : ((AlgAction.trivialAction K ℂ).zeroAtInftySpace Y).IsEquivariant τ.sectionsAction Φ)
    (h : ∀ (a : (trivialTwisting K Y ℂ).Sections) p,
      (ψ a).1 p = Φ ((trivialTwisting K Y ℂ).lineFunctions a) p)
    (x : (trivialTwisting K Y ℂ).sectionsAction.k0) :
    equivariantK0.map (sectionUnitMap ψ) hψ x.1 =
      (AlgAction.k0Map Φ hΦ (AlgAction.k0Map _ isEquivariant_lineFunctions x)).1 := by
  refine (k0_map_map_eq _ _ _ _ (sectionUnitMap ψ) hψ (fun r => ?_) _).symm
  have hψ' : ∀ a : (trivialTwisting K Y ℂ).Sections,
      Φ ((trivialTwisting K Y ℂ).lineFunctions a) = ψ a := fun a =>
    Sections.ext fun p => (h a p).symm
  refine Unitization.ext ?_ ?_
  · refine (AlgAction.fst_unitMap Φ _).trans
      ((AlgAction.fst_unitMap (trivialTwisting K Y ℂ).lineFunctions r).trans ?_)
    simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
  · refine (AlgAction.snd_unitMap Φ _).trans ((congrArg Φ
      (AlgAction.snd_unitMap (trivialTwisting K Y ℂ).lineFunctions r)).trans ((hψ' r.snd).trans ?_))
    exact (by simp [sectionUnitMap, Unitization.algebraMap_eq_inl] :
      (sectionUnitMap ψ r).snd = ψ r.snd).symm

end KTheory.CompactOperatorBundle

end
