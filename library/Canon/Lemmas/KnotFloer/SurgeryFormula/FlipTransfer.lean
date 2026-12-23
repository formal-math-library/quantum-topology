/-
Sphere lines and flip equivalences along equivalences of knot complexes.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.KnotEquivalence
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereFlip

/-!
# Axes and flips of equivalent knot complexes

An equivalence of knot complexes carries the homology of the sphere on the two axes from one
complex to the other, and a flip equivalence, placed between the equivalences of `C{j ≥ 0}` and
`C{i ≥ 0}`, to a flip equivalence.

## Main results

* `SurgeryFormula.KnotEquivalence.hasSphereColumn`, `hasSphereRow`.
* `SurgeryFormula.KnotEquivalence.mapFlip`: the flip of the other complex.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp

namespace KnotEquivalence

variable {G G' : Type*} {C : KnotComplex G} {C' : KnotComplex G'} (E : KnotEquivalence C C')

include E in
/-- The axis `i = 0` keeps the homology of the sphere. -/
theorem hasSphereColumn (h : HasSphereColumn C) : HasSphereColumn C' := by
  obtain ⟨c, hc⟩ := h
  have h₁ := E.isRegionMap isUpperSet_bRegion
  have h₂ := E.symm.isRegionMap isUpperSet_bRegion
  have h₃ := E.isRegionHomotopy isUpperSet_bRegion
  have h₄ := E.symm.isRegionHomotopy isUpperSet_bRegion
  exact ⟨_, hc.map (T' := columnTower C') ⟨h₁.map_d, h₁.map_U, h₁.hom⟩
    ⟨h₂.map_d, h₂.map_U, h₂.hom⟩
    ⟨_, LinearMap.ext h₃.map_U, h₃.hom, LinearMap.ext h₃.eq⟩
    ⟨_, LinearMap.ext h₄.map_U, h₄.hom, LinearMap.ext h₄.eq⟩⟩

include E in
/-- The axis `j = 0` keeps the homology of the sphere. -/
theorem hasSphereRow (h : HasSphereRow C) : HasSphereRow C' := by
  obtain ⟨c, hc⟩ := h
  have h₁ := E.isRegionMap isUpperSet_bRegion'
  have h₂ := E.symm.isRegionMap isUpperSet_bRegion'
  have h₃ := E.isRegionHomotopy isUpperSet_bRegion'
  have h₄ := E.symm.isRegionHomotopy isUpperSet_bRegion'
  exact ⟨_, hc.map (T' := rowTower C') ⟨h₁.map_d, h₁.map_U, h₁.hom⟩
    ⟨h₂.map_d, h₂.map_U, h₂.hom⟩
    ⟨_, LinearMap.ext h₃.map_U, h₃.hom, LinearMap.ext h₃.eq⟩
    ⟨_, LinearMap.ext h₄.map_U, h₄.hom, LinearMap.ext h₄.eq⟩⟩

/-- The map of `B⁺` of an equivalence. -/
abbrev onB : (bComplex C).Chain →ₗ[ZMod 2] (bComplex C').Chain :=
  onRegion C C' bRegion E.toMap

/-- The map of `C{j ≥ 0}` of an equivalence. -/
abbrev onB' : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex' C').Chain :=
  onRegion C C' bRegion' E.toMap

/-- A flip placed between the equivalences of the two axes. -/
def flipMap (e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain) :
    (bComplex' C').Chain →ₗ[ZMod 2] (bComplex C').Chain :=
  E.onB ∘ₗ e ∘ₗ E.symm.onB'

/-- A chain homotopy equivalence from `C{j ≥ 0}` to `C{i ≥ 0}` gives one for the other complex. -/
theorem isHomotopyEquiv_flipMap {e : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (h : IsHomotopyEquiv (bComplex' C) (bComplex C) e) :
    IsHomotopyEquiv (bComplex' C') (bComplex C') (E.flipMap e) := by
  obtain ⟨he, f, hf, hef, hfe⟩ := h
  rw [isGradedChainMap_iff] at he hf
  rw [isHomotopic_iff] at hef hfe
  obtain ⟨H₁, hef⟩ := hef
  obtain ⟨H₂, hfe⟩ := hfe
  have hB : IsRegionMap (bComplex C) (bComplex C') 0 E.onB := E.isRegionMap isUpperSet_bRegion
  have hB' : IsRegionMap (bComplex' C) (bComplex' C') 0 E.onB' :=
    E.isRegionMap isUpperSet_bRegion'
  have hBi : IsRegionMap (bComplex C') (bComplex C) 0 E.symm.onB :=
    E.symm.isRegionMap isUpperSet_bRegion
  have hB'i : IsRegionMap (bComplex' C') (bComplex' C) 0 E.symm.onB' :=
    E.symm.isRegionMap isUpperSet_bRegion'
  have hflip : IsRegionMap (bComplex' C') (bComplex C') 0 (E.flipMap e) :=
    hB.comp (he.comp hB'i (add_zero 0)) (add_zero 0)
  have hback : IsRegionMap (bComplex C') (bComplex' C') 0 (E.onB' ∘ₗ f ∘ₗ E.symm.onB) :=
    hB'.comp (hf.comp hBi (add_zero 0)) (add_zero 0)
  refine ⟨isGradedChainMap_iff.2 hflip, _, isGradedChainMap_iff.2 hback,
    isHomotopic_iff.2 ?_, isHomotopic_iff.2 ?_⟩
  · exact ⟨_, ((((E.isRegionHomotopy isUpperSet_bRegion').comp_left he (add_zero 0)).comp_right
      (hf.comp hBi (add_zero 0)) (add_zero 0)).comp_left hB (add_zero 0)).trans
        (((hef.comp_right hBi (add_zero 0)).comp_left hB (add_zero 0)).trans
          (E.symm.isRegionHomotopy isUpperSet_bRegion))⟩
  · exact ⟨_, ((((E.isRegionHomotopy isUpperSet_bRegion).comp_left hf (add_zero 0)).comp_right
      (he.comp hB'i (add_zero 0)) (add_zero 0)).comp_left hB' (add_zero 0)).trans
        (((hfe.comp_right hB'i (add_zero 0)).comp_left hB' (add_zero 0)).trans
          (E.symm.isRegionHomotopy isUpperSet_bRegion'))⟩

/-- The flip of the other complex. -/
def mapFlip (e : FlipEquivalence C) : FlipEquivalence C' :=
  ⟨E.flipMap e.1, ⟨E.isHomotopyEquiv_flipMap e.2.1⟩⟩

end KnotEquivalence

end KnotFloer.SurgeryFormula

end
