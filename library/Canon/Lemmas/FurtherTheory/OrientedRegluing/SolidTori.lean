import Canon.Lemmas.FurtherTheory.MappingClassRegluing.Lens
import Canon.Lemmas.FiniteTypeFoundations.Regluing.TwoSided

/-!
# Regluing the two solid tori of the 3-sphere

The torus `|z| = |w|` cuts the 3-sphere of pairs of complex numbers into the solid tori
`|z| ≤ |w|` and `|w| ≤ |z|`.  In the angles of the torus let `ψ` be the map `(z, w) ↦ (zᵏ w, z⁻¹)`.
For `k = 1` it glues the solid tori to the sphere again and for `k = 4` to the lens space
`L(4, 1)`; the inverse of the first map gives no simply connected space.

## Main results

* `FurtherTheory.SolidTori.torusMap`: the maps, with `coord_torusMap` in complex coordinates;
* `FurtherTheory.SolidTori.isOrientedRegluing_sphere`: the sphere;
* `FurtherTheory.SolidTori.isOrientedRegluing_lens`: the lens space `L(4, 1)`;
* `FurtherTheory.SolidTori.not_simplyConnectedSpace`: the inverse map.
-/

open Set Topology Metric
open Manifold3
open WRT.Clifford (coord₁ coord₂ bicollar)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.SolidTori

/-- The solid torus `|z| ≤ |w|`. -/
abbrev fst : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (WRT.Clifford.lower : Set _)ᶜ

/-- The solid torus `|w| ≤ |z|`. -/
abbrev snd : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := (WRT.Clifford.upper : Set _)ᶜ

/-- The product of two circles is the common boundary of the solid tori. -/
def torusHomeomorph : Circle × Circle ≃ₜ ↥(fst ∩ snd) :=
  ((IsOpenEmbedding.of_continuous_injective_isOpenMap WRT.Clifford.contMDiff_bicollar.continuous
    WRT.Clifford.injective_bicollar
    WRT.Clifford.isLocalDiffeomorph_bicollar.isLocalHomeomorph.isOpenMap).isEmbedding.comp
      (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph.trans <| Homeomorph.setCongr <| by
    rw [← compl_union, ← WRT.Clifford.image_bicollar_zero]
    ext y
    simp

theorem coe_torusHomeomorph (p : Circle × Circle) :
    (torusHomeomorph p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = bicollar (p, 0) :=
  rfl

/-- A point of the torus has coordinates of modulus `√(1/2)`. -/
theorem coord_torusHomeomorph (z w : Circle) :
    coord₁ (torusHomeomorph (z, w)).1.1 = (√(1 / 2) : ℝ) * (z : ℂ) ∧
      coord₂ (torusHomeomorph (z, w)).1.1 = (√(1 / 2) : ℝ) * (w : ℂ) := by
  have h : WRT.Clifford.weight 0 = 1 / 2 := by simp [WRT.Clifford.weight]
  rw [coe_torusHomeomorph, WRT.Clifford.coord₁_bicollar, WRT.Clifford.coord₂_bicollar]
  simp only [h]
  norm_num

/-- The map `(z, w) ↦ (zᵏ w, z⁻¹)` of the torus. -/
def torusMap (k : ℕ) : ↥(fst ∩ snd) ≃ₜ ↥(fst ∩ snd) :=
  torusHomeomorph.symm.trans <| Homeomorph.trans
    { toFun := fun p => (p.1 ^ k * p.2, p.1⁻¹)
      invFun := fun p => (p.2⁻¹, p.1 * p.2 ^ k)
      left_inv := fun p => by ext <;> simp
      right_inv := fun p => by ext <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } torusHomeomorph

theorem torusMap_torusHomeomorph (k : ℕ) (z w : Circle) :
    torusMap k (torusHomeomorph (z, w)) = torusHomeomorph (z ^ k * w, z⁻¹) := by
  simp [torusMap]

theorem torusMap_symm_torusHomeomorph (k : ℕ) (z w : Circle) :
    (torusMap k).symm (torusHomeomorph (z, w)) = torusHomeomorph (w⁻¹, z * w ^ k) := by
  rw [Homeomorph.symm_apply_eq, torusMap_torusHomeomorph]
  simp

/-- The map in complex coordinates. -/
theorem coord_torusMap (k : ℕ) (x : ↥(fst ∩ snd)) :
    coord₁ (torusMap k x).1.1 = (√2 * coord₁ x.1.1) ^ k * coord₂ x.1.1 ∧
      coord₂ (torusMap k x).1.1 = conj (coord₁ x.1.1) := by
  obtain ⟨⟨z, w⟩, rfl⟩ := torusHomeomorph.surjective x
  have h : (√2 : ℂ) * (√(1 / 2) : ℝ) = 1 := by
    norm_cast
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [torusMap_torusHomeomorph, (coord_torusHomeomorph _ _).1, (coord_torusHomeomorph _ _).2,
    (coord_torusHomeomorph _ _).1, (coord_torusHomeomorph _ _).2, ← mul_assoc (√2 : ℂ), h, one_mul]
  constructor
  · push_cast
    ring
  · rw [Circle.coe_inv_eq_conj, map_mul, Complex.conj_ofReal]

/-- The solid tori form a two-sided splitting. -/
theorem isTwoSidedSplitting : IsTwoSidedSplitting fst snd :=
  FiniteTypeFoundations.Regluing.isTwoSidedSplitting WRT.Clifford.isHeegaardSplitting.symm

/-- A map of the torus given by angles. -/
theorem torusMap_apply (k : ℕ) (y : ↥(fst ∩ snd)) (z w : Circle)
    (h : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = bicollar ((z, w), 0)) :
    (torusMap k y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = bicollar ((z ^ k * w, z⁻¹), 0) := by
  obtain rfl : y = torusHomeomorph (z, w) := Subtype.ext h
  rw [torusMap_torusHomeomorph, coe_torusHomeomorph]

/-- The map `(z, w) ↦ (z w, z⁻¹)` glues the solid tori to the sphere, with its orientation. -/
theorem isOrientedRegluing_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsOrientedRegluing o fst snd (torusMap 1) o :=
  CliffordRegluing.isOrientedRegluing_sphere o isTwoSidedSplitting (torusMap 1)
    fun y z w h => by simpa using torusMap_apply 1 y z w h

/-- The map `(z, w) ↦ (z⁴ w, z⁻¹)` glues the solid tori to the lens space `L(4, 1)`. -/
theorem isOrientedRegluing_lens :
    IsOrientedRegluing (Manifold.sphereOrientation 3) fst snd (torusMap 4)
      (SphereQuotient.orientation Quaternion.quarterSubgroup) :=
  CliffordLens.isOrientedRegluing_lens isTwoSidedSplitting (torusMap 4) (torusMap_apply 4)

/-- The inverse of the map `(z, w) ↦ (z w, z⁻¹)` does not glue the solid tori to a simply connected
space. -/
theorem not_simplyConnectedSpace {N : Type*} [TopologicalSpace N] [LocallyPathConnectedSpace N]
    (h : IsRegluing fst snd (torusMap 1).symm N) : ¬ SimplyConnectedSpace N :=
  CliffordRegluing.not_simplyConnectedSpace ⟨fun z => z⁻¹, continuous_inv⟩
    (fun y z w hy => ⟨w⁻¹, z * w, by
      obtain rfl : y = torusHomeomorph (z, w) := Subtype.ext hy
      rw [torusMap_symm_torusHomeomorph, coe_torusHomeomorph, pow_one], inv_inv w⟩) h

end FurtherTheory.SolidTori
