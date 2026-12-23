/-
Isometries of hyperbolic 3-space as linear maps of the space of Hermitian matrices.
-/
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.HoroballLightCone
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CuspSiteCells

/-!
# Isometries as linear maps of Hermitian matrices

An isometry of hyperbolic 3-space, whether it preserves the orientation or not, is the restriction
of a linear map of the space of Hermitian matrices that preserves the polar form. This map carries
the vector of a horoball to that of its image, and the point at infinity of the vector moves as the
isometry moves the sphere at infinity.

## Main definitions

* `Hyperbolic.SiteCells.coneMap f`: the linear map of the isometry `f`.

## Main results

* `Hyperbolic.SiteCells.coneMap_ofPoint`, `polar_coneMap`: its defining properties.
* `Hyperbolic.SiteCells.coneMap_horoballVector`: the images of the vectors of horoballs.
* `Hyperbolic.SiteCells.sphereMap_moebiusAtInfinity`: the images of their centres.
-/

noncomputable section

open Complex ComplexConjugate Matrix Set
open SpineCalculus.EpsteinPenner
open scoped MatrixGroups OnePoint

namespace Hyperbolic.SiteCells

/-- The vector of a horoball depends only on the horoball. -/
theorem horoballVector_eq_of_horoball_eq {G G' : SL(2, ℂ)} (h : horoball G = horoball G') :
    horoballVector G = horoballVector G' := by
  rw [← ofMatrix_toMatrix (horoballVector G), toMatrix_horoballVector,
    lightConePoint_eq_of_horoball_eq h, ← toMatrix_horoballVector, ofMatrix_toMatrix]

/-- The linear map `L` extends the isometry `f`, also to the horoballs and their centres. -/
structure IsConeMap (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (L : Space →ₗ[ℝ] Space) : Prop where
  ofPoint : ∀ p, L (ofPoint p) = SiteCells.ofPoint (f p)
  polar : ∀ x y, SiteCells.polar (L x) (L y) = SiteCells.polar x y
  horoball : ∀ G, ∃ G', f '' Hyperbolic.horoball G = Hyperbolic.horoball G' ∧
    L (horoballVector G) = horoballVector G' ∧
      sphereMap f (moebiusAtInfinity G ∞) = moebiusAtInfinity G' ∞

/-- The composite of two isometries is extended by the composite of the linear maps. -/
theorem IsConeMap.mul {f f' : UpperHalfSpace ≃ᵢ UpperHalfSpace} {L L' : Space →ₗ[ℝ] Space}
    (h : IsConeMap f L) (h' : IsConeMap f' L') : IsConeMap (f * f') (L ∘ₗ L') where
  ofPoint p := by rw [LinearMap.comp_apply, h'.ofPoint, h.ofPoint, IsometryEquiv.mul_apply]
  polar x y := by rw [LinearMap.comp_apply, LinearMap.comp_apply, h.polar, h'.polar]
  horoball G := by
    obtain ⟨G', h1, h2, h3⟩ := h'.horoball G
    obtain ⟨G'', h1', h2', h3'⟩ := h.horoball G'
    exact ⟨G'', by rw [IsometryEquiv.coe_mul, image_comp, h1, h1'],
      by rw [LinearMap.comp_apply, h2, h2'], by rw [sphereMap_mul, h3, h3']⟩

/-- A Möbius transformation is extended by the congruence. -/
theorem isConeMap_moebius (A : SL(2, ℂ)) : IsConeMap (moebius A) (congruence A) where
  ofPoint p := congruence_ofPoint A p
  polar := polar_congruence A
  horoball G := ⟨A * G, moebius_image_horoball A G,
    by rw [horoballVector, horoballVector, map_mul, Module.End.mul_apply],
    by rw [sphereMap_moebius, moebiusAtInfinity_mul]⟩

/-- The reflection in a vertical plane is extended by the conjugation of the entries. -/
theorem isConeMap_reflection : IsConeMap reflection
    (LinearMap.prodMap .id (LinearMap.prodMap .id Complex.conjAe.toLinearMap)) where
  ofPoint p := by
    simp [SiteCells.ofPoint, reflection_apply_z, reflection_apply_t, normSq_conj]
  polar x y := by simp [polar_apply]
  horoball G := by
    set G' := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) G
    have e : reflection * moebius G = moebius G' * reflection := by
      rw [← reflection_mul_moebius_mul_reflection, mul_assoc, reflection_mul_reflection, mul_one]
    have hG : ∀ i j, G' i j = conj (G i j) := fun i j => rfl
    refine ⟨G', Set.ext fun q => ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨reflection p, hp, (DFunLike.congr_fun e p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨G • reflection p, ⟨reflection p, hp, rfl⟩, (DFunLike.congr_fun e (reflection p)).trans
        (congrArg (moebius G') (DFunLike.congr_fun reflection_mul_reflection p))⟩
    · simp [horoballVector_eq, hG, normSq_conj]
    · have h := congrArg (fun f => sphereMap f ∞) e
      simp only [sphereMap_mul, sphereMap_moebius,
        sphereMap_eq_of_tendsto (tendsto_reflection_idealNhds ∞), OnePoint.map_infty] at h
      exact h

/-- Every isometry is extended by a linear map. -/
theorem exists_isConeMap (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) : ∃ L, IsConeMap f L := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection f
  · exact ⟨_, isConeMap_moebius A⟩
  · exact ⟨_, (isConeMap_moebius A).mul isConeMap_reflection⟩

/-- The linear map of the space of Hermitian matrices that extends an isometry. -/
def coneMap (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) : Space →ₗ[ℝ] Space :=
  (exists_isConeMap f).choose

variable (f f' : UpperHalfSpace ≃ᵢ UpperHalfSpace)

theorem isConeMap_coneMap : IsConeMap f (coneMap f) := (exists_isConeMap f).choose_spec

/-- The linear map extends the isometry. -/
theorem coneMap_ofPoint (p : UpperHalfSpace) : coneMap f (ofPoint p) = ofPoint (f p) :=
  (isConeMap_coneMap f).ofPoint p

/-- The linear map preserves the polar form. -/
theorem polar_coneMap (x y : Space) : polar (coneMap f x) (coneMap f y) = polar x y :=
  (isConeMap_coneMap f).polar x y

theorem coneMap_one : coneMap 1 = .id :=
  ext_ofPoint fun p => coneMap_ofPoint 1 p

theorem coneMap_mul : coneMap (f * f') = coneMap f ∘ₗ coneMap f' :=
  ext_ofPoint fun p => by
    rw [LinearMap.comp_apply, coneMap_ofPoint, coneMap_ofPoint, coneMap_ofPoint,
      IsometryEquiv.mul_apply]

theorem coneMap_inv_apply (x : Space) : coneMap f⁻¹ (coneMap f x) = x := by
  rw [← LinearMap.comp_apply, ← coneMap_mul, inv_mul_cancel, coneMap_one, LinearMap.id_apply]

theorem coneMap_apply_inv (x : Space) : coneMap f (coneMap f⁻¹ x) = x := by
  rw [← LinearMap.comp_apply, ← coneMap_mul, mul_inv_cancel, coneMap_one, LinearMap.id_apply]

variable {f} {G G' : SL(2, ℂ)}

/-- The vector of a horoball is carried to that of its image. -/
theorem coneMap_horoballVector (h : f '' horoball G = horoball G') :
    coneMap f (horoballVector G) = horoballVector G' := by
  obtain ⟨G'', h1, h2, -⟩ := (isConeMap_coneMap f).horoball G
  rw [h2, horoballVector_eq_of_horoball_eq (h1.symm.trans h)]

/-- The centre of a horoball is carried to that of its image. -/
theorem sphereMap_moebiusAtInfinity (h : f '' horoball G = horoball G') :
    sphereMap f (moebiusAtInfinity G ∞) = moebiusAtInfinity G' ∞ := by
  obtain ⟨G'', h1, -, h3⟩ := (isConeMap_coneMap f).horoball G
  rw [h3, moebiusAtInfinity_infty_eq_of_horoball_eq (h1.symm.trans h)]

end Hyperbolic.SiteCells
