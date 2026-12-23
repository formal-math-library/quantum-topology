/-
Isotopy maps of a diagram and of its switched twin at a pair of crossings.
-/
import Canon.Lemmas.FloerLinks.TraceUnique
import Canon.Lemmas.FurtherProofs.LasagnaBraid.SweepParts
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Resolution

/-!
# Isotopies that carry a pair

The map of an isotopy of the plane keeps the degree at every crossing, so it is monotone at every
pair.  Of one isotopy the maps of a diagram and of the diagram switched at some crossings have
the same components: the resolutions are the same, the trace decides the foam map, and the sign
of the renumbering only reads the choices.

* `FurtherProofs.LasagnaBraid.isPairMonotone_of_isTracingMap`: such a map is monotone at pairs.
* `FurtherProofs.LasagnaBraid.component_switchAt_of_isTracingMap`: **switched, it is the same**.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {ψ : PlaneIsotopy}
  {σ : Fin D.numCrossings ≃ Fin D'.numCrossings}

/-- An isotopy keeps the signs of the crossings. -/
theorem crossingSign_eq_of_isTracingMap {F : GradedChainMap N D D' 0} (hF : IsTracingMap ψ σ F)
    (c : Fin D.numCrossings) : D'.crossingSign (σ c) = D.crossingSign c := by
  by_cases h : D.IsPositive c
  · rw [crossingSign, crossingSign, if_pos h, if_pos ((hF.2.2.1.2.1 c).2 h)]
  · rw [crossingSign, crossingSign, if_neg h, if_neg fun h' => h ((hF.2.2.1.2.1 c).1 h')]

/-- An isotopy map keeps the degree at every crossing. -/
theorem crossingDegree_eq_of_isTracingMap {F : GradedChainMap N D D' 0} (hF : IsTracingMap ψ σ F)
    (c : Fin D.numCrossings) {r : D.State} {s : D'.State} (h : F.component r s ≠ 0) :
    crossingDegree D' (σ c) s = crossingDegree D c r := by
  have hc : (r c : ℕ) = s (σ c) := by_contra fun hne => h ((hF.2.2.2 r s).1 ⟨c, hne⟩)
  simp only [crossingDegree, crossingSign_eq_of_isTracingMap hF c, hc]

/-- An isotopy map is monotone at every pair. -/
theorem isPairMonotone_of_isTracingMap {F : GradedChainMap N D D' 0} (hF : IsTracingMap ψ σ F)
    (x y : Fin D.numCrossings) : IsPairMonotone x y (σ x) (σ y) F where
  sign_moving := crossingSign_eq_of_isTracingMap hF x
  sign_waiting := crossingSign_eq_of_isTracingMap hF y
  monotone _ _ hlt := by_contra fun h => hlt.ne (crossingDegree_eq_of_isTracingMap hF x h)
  keep _ _ h := crossingDegree_eq_of_isTracingMap hF y h

/-- Traces of one isotopy between equal webs induce one map. -/
theorem foamMap_heq_of_isTraceFoam {Γ Γ' Δ Δ' : PlaneWeb} (e : Δ = Γ) (e' : Δ' = Γ')
    {W : FoamBetween Γ Γ'} {V : FoamBetween Δ Δ'} (hW : IsTraceFoam ψ W) (hV : IsTraceFoam ψ V) :
    HEq (StateSpace.foamMap N ℤ V) (StateSpace.foamMap N ℤ W) := by
  subst e e'
  exact heq_of_eq (Trace.foamMap_eq_of_isTraceFoam ψ hV hW)

/-- Multiples of equal maps between equal webs are equal. -/
theorem zsmul_heq {Γ Γ' Δ Δ' : PlaneWeb} (e : Δ = Γ) (e' : Δ' = Γ') (z : ℤ)
    {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    {χ : StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] StateSpace N ℤ Δ'} (h : HEq χ φ) :
    HEq (z • χ) (z • φ) := by
  subst e e'
  obtain rfl := eq_of_heq h
  rfl

/-- Zero maps between equal webs are equal. -/
theorem zero_heq {Γ Γ' Δ Δ' : PlaneWeb} (e : Δ = Γ) (e' : Δ' = Γ') :
    HEq (0 : StateSpace N ℤ Δ →ₗ[SymPoly N ℤ] StateSpace N ℤ Δ')
      (0 : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ') := by
  subst e e'
  rfl

/-- **Switched, the isotopy map is the same.** -/
theorem component_switchAt_of_isTracingMap {P : Finset (Fin D.numCrossings)}
    {P' : Finset (Fin D'.numCrossings)} {F : GradedChainMap N D D' 0}
    {F' : GradedChainMap N (switchAt D P) (switchAt D' P') 0} (hF : IsTracingMap ψ σ F)
    (hF' : IsTracingMap (D := switchAt D P) (D' := switchAt D' P') ψ σ F') (r : D.State)
    (s : D'.State) :
    HEq (F'.component (switchState D P r) (switchState D' P' s)) (F.component r s) := by
  have e := resolution_switchAt P r
  have e' := resolution_switchAt P' s
  by_cases hs : ∀ c, (r c : ℕ) = s (σ c)
  · obtain ⟨W, hW, hc⟩ := (hF.2.2.2 r s).2 hs
    obtain ⟨V, hV, hc'⟩ := (hF'.2.2.2 (switchState D P r) (switchState D' P' s)).2 hs
    rw [hc, hc', show renumberSign (D := switchAt D P) (D' := switchAt D' P') σ (switchState D P r)
      = renumberSign σ r from rfl]
    exact zsmul_heq e e' _ (foamMap_heq_of_isTraceFoam e e' hW hV)
  · rw [(hF.2.2.2 r s).1 (not_forall.1 hs),
      (hF'.2.2.2 (switchState D P r) (switchState D' P' s)).1 (not_forall.1 hs)]
    exact zero_heq e e'

end FurtherProofs.LasagnaBraid

end
