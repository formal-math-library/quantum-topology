/-
The groups of isometries of hyperbolic 3-space over the Gaussian integers: the notions of the proofs
and the official ones.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianIsometry
import Canon.Published2.Bianchi

/-!
# Groups of isometries over the Gaussian integers

## Main results

* `Published2.Links.GaussianGroups.levelTenGroup_eq`: the isometries that the proofs take from the
  congruence subgroup of level `10` of `SL(2, ℤ[i])` are the official Kleinian group of that
  subgroup.
* `Published2.Links.GaussianGroups.isGaussianIsometry_iff`: the Gaussian isometries of the proofs
  are the elements of the official extended Picard group.

Both hold under the identity of the coordinates of the two upper half-spaces.
-/

noncomputable section

open Canon Canon.UpperHalfSpace3 Canon.UpperHalfSpace3.Gaussian
open Published2.Bianchi

namespace Published2.Links.GaussianGroups

/-- The isometry that a matrix over the Gaussian integers gives. -/
theorem isometryGroupEquiv_moebius_map (g : Matrix.SpecialLinearGroup (Fin 2) GaussianInt) :
    Hyperbolic.isometryGroupEquiv
      (Hyperbolic.moebius (Matrix.SpecialLinearGroup.map GaussianInt.toComplex g)) =
        gaussianIsometry g :=
  Hyperbolic.isometryGroupEquiv_moebius _

/-- **The group of level ten.**  The isometries given by the congruence subgroup of level `10` of
the proofs are the official Kleinian group of the principal congruence subgroup of level `10`. -/
theorem levelTenGroup_eq :
    levelTenGroup = Hyperbolic.otherGroup (isometryGroup GaussianInt.toComplex
      (principalCongruenceSubgroup (Fin 2) (Ideal.span {(10 : GaussianInt)}))) := by
  rw [levelTenGroup, isometryGroup, Hyperbolic.otherGroup, Subgroup.map_map]
  exact congrArg (Subgroup.map · levelTen) (MonoidHom.ext fun g =>
    (isometryGroupEquiv_moebius_map g).symm)

/-- The reflections agree. -/
theorem isometryGroupEquiv_reflection :
    Hyperbolic.isometryGroupEquiv Hyperbolic.reflection = conjugation :=
  rfl

/-- The Gaussian isometries of the proofs form a group. -/
def gaussianGroup : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) where
  carrier := {δ | IsGaussianIsometry δ}
  one_mem' := ⟨1, Or.inl (map_one _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨g, rfl | rfl⟩ ⟨h, rfl | rfl⟩
    · exact ⟨g * h, Or.inl (map_mul _ _ _).symm⟩
    · exact ⟨g * h, Or.inr (by rw [map_mul, mul_assoc])⟩
    · refine ⟨g * conjMatrix h, Or.inr ?_⟩
      rw [mul_assoc, gaussianIsometry_conjugation_mul, map_mul, mul_assoc]
    · refine ⟨g * conjMatrix h, Or.inl ?_⟩
      rw [mul_assoc, ← mul_assoc conjugation, gaussianIsometry_conjugation_mul, mul_assoc,
        conjugation_mul_conjugation, mul_one, map_mul]
  inv_mem' := by
    rintro _ ⟨g, rfl | rfl⟩
    · exact ⟨g⁻¹, Or.inl (map_inv _ _).symm⟩
    · refine ⟨conjMatrix g⁻¹, Or.inr ?_⟩
      rw [mul_inv_rev, ← map_inv, inv_eq_of_mul_eq_one_right conjugation_mul_conjugation,
        gaussianIsometry_conjugation_mul]

/-- **The Gaussian isometries.**  An isometry is a Gaussian isometry of the proofs exactly if it
lies in the official extended Picard group. -/
theorem isGaussianIsometry_iff (δ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    IsGaussianIsometry δ ↔
      δ ∈ Hyperbolic.otherGroup (extendedIsometryGroup GaussianInt.toComplex) := by
  have hg (g) : gaussianIsometry g ∈
      Hyperbolic.otherGroup (extendedIsometryGroup GaussianInt.toComplex) :=
    ⟨_, Subgroup.mem_sup_left ⟨g, trivial, rfl⟩, isometryGroupEquiv_moebius_map g⟩
  have hc : conjugation ∈ Hyperbolic.otherGroup (extendedIsometryGroup GaussianInt.toComplex) :=
    ⟨_, Subgroup.mem_sup_right (Subgroup.mem_zpowers _), isometryGroupEquiv_reflection⟩
  have hle : Hyperbolic.otherGroup (extendedIsometryGroup GaussianInt.toComplex) ≤
      gaussianGroup := by
    refine Subgroup.map_le_iff_le_comap.2 (sup_le ?_ ?_)
    · rintro _ ⟨g, -, rfl⟩
      exact ⟨g, Or.inl (isometryGroupEquiv_moebius_map g)⟩
    · refine Subgroup.zpowers_le.2 ⟨1, Or.inr ?_⟩
      rw [map_one, one_mul]
      exact isometryGroupEquiv_reflection
  refine ⟨?_, fun h => hle h⟩
  rintro ⟨g, rfl | rfl⟩
  exacts [hg g, mul_mem (hg g) hc]

end Published2.Links.GaussianGroups

end
