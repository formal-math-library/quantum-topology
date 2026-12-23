/-
The map of Heegaard moves of a diagram of a knot in the three-sphere is a flip equivalence.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.KnotComplexColumn
import Canon.Lemmas.FurtherNotions.KnotFloer.HeegaardFlip.Proofs.Moves
import Canon.Lemmas.FurtherNotions.KnotFloer.HeegaardFlip.Proofs.SecondReading
import Canon.Lemmas.FurtherNotions.KnotFloer.HeegaardFlip.Towers
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.SphereRationalHomology

/-!
# Heegaard moves and flip equivalences over the three-sphere

For a diagram of a knot in the three-sphere the map from `C{j ≥ 0}` to `C{i ≥ 0}` that Heegaard
moves induce is a flip equivalence up to homotopy, and every flip equivalence is homotopic to it.

## Main results

* `FurtherNotions.KnotFloer.HeegaardFlip.isHeegaardFlip_iff`: the maps that Heegaard moves induce are
  those homotopic to a given flip equivalence.
-/

open Finsupp FloerAnalysis HeegaardFloer KnotFloer KnotFloer.SurgeryFormula
  FloerTheory.ConjugationDegree FurtherProofs.FloerNaturality
open scoped Manifold ContDiff
open Metric (sphere)

noncomputable section

namespace FurtherNotions.KnotFloer.HeegaardFlip

/-- The identification of `C{j ≥ 0}` with a copy read at `z` is homogeneous for the grading
`M - 2 A` of the generators. -/
theorem isHomogeneous_copyModel_row_symm {G G₀ : Type*} {C : KnotComplex G} {e : G₀ ≃ G}
    {g : G₀ → ℤ} (h : ∀ x, g x = C.maslov (e x) - 2 * C.alexander (e x)) :
    IsHomogeneous (bComplex' C).grading (levelDegree g) 0
      (copyModel e (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).symm.toLinearMap := by
  intro q r hr
  obtain ⟨p, rfl⟩ :=
    (copyIndex e (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander)).surjective q
  rw [LinearEquiv.coe_coe, support_copyModel_symm, Equiv.symm_apply_apply] at hr
  obtain rfl := Finset.mem_singleton.1 (support_single_subset hr)
  refine Eq.trans ?_ (congrArg (· + (0 : ℤ)) (grading_copyIndex (C := C) e _ _ r).symm)
  simp only [levelDegree, h]
  ring

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {w p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s : (sphereAt w).SpinClass}
  {n : FloerVertex (sphereAt w) .plus s}
  {m : FloerVertex { sphereAt w with basepoint := p } .plus s}
  {z : n.diagram.Surface} {C : KnotComplex n.diagram.Generator}
  (hC : IsKnotComplex K n.diagram z n.path C)
include hC

/-- **Heegaard moves and flip equivalences over the three-sphere.**  The maps that Heegaard moves
induce from `C{j ≥ 0}` to `C{i ≥ 0}` are those homotopic to a given flip equivalence. -/
theorem isHeegaardFlip_iff (h : IsSecondReading m n) (hz : n.diagram.inclusion z = p)
    (e : FlipEquivalence C) (φ : m.Chains →ₗ[ZMod 2] n.Chains) :
    IsHeegaardFlip m n φ ↔ m.AreHomotopic n φ
      ((column C).symm.toLinearMap ∘ₗ e.1 ∘ₗ (row C h hz).toLinearMap) := by
  have ht : HasTorsionChernClass (Manifold.sphereOrientation 3) s :=
    hasTorsionChernClass_of_isRationalHomologySphere _
      (isRationalHomologySphere_of_homeomorph_sphere' (.refl _)) s
  have hcol := hasSphereColumn_of_isKnotComplex hC
  have hrow : HasSphereRow C := by
    obtain ⟨c, hc⟩ := hcol
    obtain ⟨he, f, hf, hef, hfe⟩ := e.2.1
    exact ⟨f c, hc.map ⟨LinearMap.congr_fun hf.1, LinearMap.congr_fun hf.2.1, hf.2.2⟩
      (towerMap_of_isGradedChainMap he) hef hfe⟩
  have hc := isEquivariantHomotopyInverse_of_equiv (isEquivariantChainMap_column hC)
  have hr := isEquivariantHomotopyInverse_of_equiv (isEquivariantChainMap_row h hz hC)
  obtain ⟨M, hM, hMe⟩ := exists_isRelativeGrading_second h hz hC
  have key : ∀ φ, IsHeegaardFlip m n φ → m.AreHomotopic n φ
      ((column C).symm.toLinearMap ∘ₗ e.1 ∘ₗ (row C h hz).toLinearMap) := fun φ hφ => by
    obtain ⟨g, hg⟩ := hφ.exists_isHomotopyInverse ht
    have h1 := hφ.isHomotopicToHomogeneous ht hM (isRelativeGrading_maslov hC)
    have hcd : IsHomogeneous (levelDegree fun y : n.diagram.spinGenerators s => C.maslov y)
        (bComplex C).grading 0 (column C).toLinearMap := fun q r hr =>
      (add_zero _).symm.trans (isHomogeneous_copyModel (e₀ := allGenerators n.diagram s)
        (t := 0) (fun _ => rfl) q r hr)
    obtain ⟨e', he', h2⟩ := exists_homotopic_isFlipEquivalence hcol hrow
      ((hr.symm.comp hg).comp hc) (.comp (.of_isHomogeneous hc.1 hcd)
        (h1.comp (.of_isHomogeneous hr.2.1 (isHomogeneous_copyModel_row_symm hMe))))
    have h4 := ((h2.trans (areHomotopicFlips hcol hrow he' e.2.1)).comp_left hc.2.1).comp_right hr.1
    rwa [show ((column C).symm.toLinearMap ∘ₗ (column C).toLinearMap ∘ₗ φ ∘ₗ
        (row C h hz).symm.toLinearMap) ∘ₗ (row C h hz).toLinearMap = φ from
          LinearMap.ext fun u => by simp] at h4
  refine ⟨key φ, fun hφ => ?_⟩
  obtain ⟨φ₀, h₀⟩ := exists_isHeegaardFlip h
  exact h₀.of_homotopic (hφ.trans (key φ₀ h₀).symm)

end FurtherNotions.KnotFloer.HeegaardFlip

end
