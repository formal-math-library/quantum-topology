/-
Stability of a map from a nodal curve to the projective line, on the surface of its points.
-/
import Canon.Lemmas.FurtherTheory.ProjectiveLine.RiemannSphere
import Canon.Lemmas.GromovWitten.PointSurface.SurfaceComponents
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.StabilityCriterion

/-!
# Stability on the surface of the complex points

A map from a nodal curve to the projective line has finitely many automorphisms if and only if on
each component of the surface of the complex points on which it is constant the number
`2 g - 2 + n` is positive, where `g` is the genus and `n` the number of branches of nodes.

## Main results

* `GromovWitten.IsPointSurface.finite_automorphisms_iff`
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open AlgebraicSet TopologicalSpace
open StatementNotions (lineSphere)
open StatementNotions.SchemePoints

noncomputable section

namespace GromovWitten.IsPointSurface

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
  (h : IsPointSurface N q) {φ : X ⟶ projectiveLine ℂ} {f : N.carrier → OnePoint ℂ}
  (hf : ∀ x, toHom (lineSphere (f x)) = toHom (q x) ≫ φ.left)

include hX h hf

/-- A map is constant on a component of the curve if and only if it is constant on the component of
the surface over it. -/
theorem subsingleton_image_iff {E : Scheme.{0}} {i : E ⟶ X.left} [IsIntegral E]
    [IsClosedImmersion i] {x : N.carrier}
    (hx : ∀ y ∈ connectedComponent x, basePoint (q y) ∈ range i) :
    (φ.left '' range i).Subsingleton ↔ ∀ y ∈ connectedComponent x, f y = f x := by
  have hb (y) : basePoint (lineSphere (f y)) = φ.left (basePoint (q y)) := by
    rw [basePoint, hf]
    rfl
  refine ⟨fun hφ y hy => lineSphere.injective (injective_basePoint ?_), fun hc => ?_⟩
  · rw [hb, hb]
    exact hφ ⟨_, hx y hy, rfl⟩ ⟨_, hx x mem_connectedComponent, rfl⟩
  · have h1 := h.range_subset hX hx (D := φ.left ⁻¹' {basePoint (lineSphere (f x))})
      ((isClosed_singleton_basePoint (lineSphere (f x))).preimage φ.left.continuous)
      fun y hy => by rw [mem_preimage, ← hb, hc y hy, mem_singleton_iff]
    exact subsingleton_singleton.anti (image_subset_iff.2 h1)

/-- **Stability on the surface of the complex points**: a map to the projective line has finitely
many automorphisms if and only if each component on which it is constant has a positive number
`2 g - 2 + n`, where `g` is its genus and `n` the number of branches of nodes on it. -/
theorem finite_automorphisms_iff :
    Finite {e : X.left ≅ X.left // e.hom ≫ φ.left = φ.left} ↔
      ∀ x, (∀ y ∈ connectedComponent x, f y = f x) →
        2 < 2 * Surface.genus (connectedComponent x) +
          (N.branchSet ∩ connectedComponent x).ncard := by
  have hφ : φ.left ≫ (projectiveLine ℂ).hom = X.hom := Over.w φ
  have : IsProper (φ.left ≫ (projectiveLine ℂ).hom) := hφ ▸ inferInstance
  rw [FurtherNotions.StableMap.finite_automorphisms_iff φ.left (hφ ▸ hX),
    hasSpecialPoints_iff φ.left (hφ ▸ hX)]
  have key {E : Scheme.{0}} {i : E ⟶ X.left} [IsIntegral E] [IsClosedImmersion i]
      (hi : range i ∈ irreducibleComponents X.left) {x : N.carrier}
      (hx : ∀ y ∈ connectedComponent x, basePoint (q y) ∈ range i) :
      letI := functionFieldAlgebra (i ≫ φ.left ≫ (projectiveLine ℂ).hom)
      2 * CurveField.genus ℂ E.functionField + (specialPoints i).ncard +
          2 * (nodes (i ≫ φ.left ≫ (projectiveLine ℂ).hom)).ncard =
        2 * Surface.genus (connectedComponent x) + (N.branchSet ∩ connectedComponent x).ncard := by
    rw [hφ]
    obtain ⟨-, -, -, h1⟩ := h.exists_bijective_place hX (K := surfaceComponent x) hx hi
    rw [h1, h.ncard_branchSet_inter hX hi hx, add_assoc]
    rfl
  refine ⟨fun H x hc => ?_, fun H E _ i _ hi hc => ?_⟩
  · obtain ⟨Z, hZ, hx⟩ := h.exists_irreducibleComponent hX x
    obtain ⟨η, hη⟩ := QuasiSober.sober hZ.1 (isClosed_of_mem_irreducibleComponents Z hZ)
    obtain ⟨E, i, hi, hE, hr⟩ := Scheme.exists_isClosedImmersion_range_eq_closure η
    obtain rfl : range i = Z := hr.trans hη
    exact (H E i hZ ((subsingleton_image_iff hX h hf hx).2 hc)).trans_eq (key hZ hx)
  · obtain ⟨x, hx⟩ := h.exists_connectedComponent hX hi
    exact (H x ((subsingleton_image_iff hX h hf hx).1 hc)).trans_eq (key hi hx).symm

end GromovWitten.IsPointSurface
