import Canon.Lemmas.FurtherNotions.EllipticCurve.Chart
import Mathlib.AlgebraicGeometry.Limits

/-!
# Projective Weierstrass curves as schemes

A projective Weierstrass curve over a commutative ring is covered by its charts `Y ≠ 0` and `Z ≠ 0`.
We glue their spectra along the overlap.

## Main definitions

* `FurtherNotions.WeierstrassScheme.OverlapRing`: the functions on the overlap of two charts.
* `FurtherNotions.WeierstrassScheme.transition`: the change of coordinates between two charts.
* `FurtherNotions.WeierstrassScheme.scheme`: the projective Weierstrass curve.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

section Pushout

variable {U X Y : Scheme.{u}} (f : U ⟶ X) (g : U ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

instance isOpenImmersion_inl : IsOpenImmersion (pushout.inl f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left))

instance isOpenImmersion_inr : IsOpenImmersion (pushout.inr f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.right))

theorem inl_or_inr (z : ↥(pushout f g)) :
    (∃ x, pushout.inl f g x = z) ∨ ∃ y, pushout.inr f g y = z := by
  obtain ⟨i, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) z
  match i with
  | none =>
    exact Or.inl ⟨f x, congrArg (fun h : U ⟶ pushout f g => h x)
      (colimit.w (span f g) WalkingSpan.Hom.fst)⟩
  | some .left => exact Or.inl ⟨x, rfl⟩
  | some .right => exact Or.inr ⟨x, rfl⟩

theorem inl_eq_inr_iff {x : X} {y : Y} :
    pushout.inl f g x = pushout.inr f g y ↔ ∃ z, f z = x ∧ g z = y := by
  refine (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g) (i := WalkingSpan.left)
    (j := WalkingSpan.right)).trans ?_
  constructor
  · rintro ⟨k, a, b, z, ha, hb⟩
    match k with
    | none =>
      obtain rfl : a = WalkingSpan.Hom.fst := Subsingleton.elim _ _
      obtain rfl : b = WalkingSpan.Hom.snd := Subsingleton.elim _ _
      exact ⟨z, ha, hb⟩
    | some .left => cases b
    | some .right => cases a
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨WalkingSpan.zero, WalkingSpan.Hom.fst, WalkingSpan.Hom.snd, z, rfl, rfl⟩

end Pushout

variable {R : Type u} [CommRing R] (W : Projective R)

section Overlap

variable {B : Type*} [CommRing B] [Algebra R B]

variable {W} in
theorem equation_smul_algebra {P : Fin 3 → B} (hP : (W⁄B).Equation P) (b : B) :
    (W⁄B).Equation (b • P) := by
  rw [equation_algebra_iff] at hP ⊢
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination b ^ 3 * hP

/-- The ring of functions on the part of the chart `Xᵢ ≠ 0` where `Xⱼ ≠ 0`. -/
abbrev OverlapRing (i j : Fin 3) : Type u := Localization.Away (chartCoord W i j)

/-- The homogeneous coordinates on the overlap of two charts. -/
def overlapCoord (i j k : Fin 3) : OverlapRing W i j := algebraMap _ _ (chartCoord W i k)

theorem isUnit_overlapCoord (i j : Fin 3) : IsUnit (overlapCoord W i j j) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem equation_overlapCoord (i j : Fin 3) :
    (W⁄(OverlapRing W i j)).Equation (overlapCoord W i j) :=
  (equation_chartCoord W i).baseChange (IsScalarTower.toAlgHom R (ChartRing W i) _)

variable {W} in
theorem overlap_algHom_ext {i j : Fin 3} {f g : OverlapRing W i j →ₐ[R] B}
    (h : ∀ k, f (overlapCoord W i j k) = g (overlapCoord W i j k)) : f = g := by
  have : f.comp (IsScalarTower.toAlgHom R (ChartRing W i) _) =
      g.comp (IsScalarTower.toAlgHom R (ChartRing W i) _) := chart_algHom_ext h
  apply AlgHom.coe_ringHom_injective
  exact IsLocalization.ringHom_ext (Submonoid.powers (chartCoord W i j))
    (congrArg AlgHom.toRingHom this)

variable {W} in
/-- A solution `P` of the equation with `Pᵢ = 1` and `Pⱼ` a unit gives a homomorphism out of the
ring of functions on an overlap. -/
def overlapLift {i j : Fin 3} (P : Fin 3 → B) (hP : (W⁄B).Equation P) (hi : P i = 1)
    (hj : IsUnit (P j)) : OverlapRing W i j →ₐ[R] B :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (chartCoord W i j)) (f := chartLift P hP hi)
    (by
      rintro ⟨_, n, rfl⟩
      rw [map_pow, chartLift_chartCoord]
      exact hj.pow n)

variable {W} in
@[simp]
theorem overlapLift_overlapCoord {i j : Fin 3} (P : Fin 3 → B) (hP : (W⁄B).Equation P)
    (hi : P i = 1) (hj : IsUnit (P j)) (k : Fin 3) :
    overlapLift P hP hi hj (overlapCoord W i j k) = P k := by
  rw [overlapLift, overlapCoord]
  exact (IsLocalization.lift_eq _ _).trans (chartLift_chartCoord P hP hi k)

/-- The coordinates on the overlap of two charts, rescaled so that the other coordinate is one. -/
def overlapCoord' (i j : Fin 3) : Fin 3 → OverlapRing W i j :=
  (↑(isUnit_overlapCoord W i j).unit⁻¹ : OverlapRing W i j) • overlapCoord W i j

theorem overlapCoord_self (i j : Fin 3) : overlapCoord W i j i = 1 := by
  rw [overlapCoord, chartCoord_self, map_one]

theorem overlapCoord'_mul (i j k : Fin 3) :
    overlapCoord W i j j * overlapCoord' W i j k = overlapCoord W i j k := by
  rw [overlapCoord', Pi.smul_apply, smul_eq_mul, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem overlapCoord'_mul_self (i j : Fin 3) :
    overlapCoord W i j j * overlapCoord' W i j i = 1 := by
  rw [overlapCoord'_mul, overlapCoord_self]

/-- The change of coordinates between two charts. -/
def transition (i j : Fin 3) : OverlapRing W j i →ₐ[R] OverlapRing W i j :=
  overlapLift (overlapCoord' W i j) (equation_smul_algebra (equation_overlapCoord W i j) _)
    (IsUnit.val_inv_mul _) (.of_mul_eq_one_right _ (overlapCoord'_mul_self W i j))

theorem transition_overlapCoord (i j k : Fin 3) :
    transition W i j (overlapCoord W j i k) = overlapCoord' W i j k :=
  overlapLift_overlapCoord ..

theorem transition_comp_transition (i j : Fin 3) :
    (transition W i j).comp (transition W j i) = AlgHom.id R _ := by
  refine overlap_algHom_ext fun k => ?_
  have h := congrArg (transition W i j) (overlapCoord'_mul W j i k)
  rw [map_mul, transition_overlapCoord, transition_overlapCoord] at h
  rw [AlgHom.comp_apply, transition_overlapCoord, AlgHom.id_apply, ← overlapCoord'_mul W i j k, ← h,
    ← mul_assoc, overlapCoord'_mul_self, one_mul]

/-- The rings of functions on the overlap of two charts agree. -/
def transitionEquiv (i j : Fin 3) : OverlapRing W j i ≃ₐ[R] OverlapRing W i j :=
  AlgEquiv.ofAlgHom (transition W i j) (transition W j i) (transition_comp_transition W i j)
    (transition_comp_transition W j i)

end Overlap

/-- The overlap of the charts `Y ≠ 0` and `Z ≠ 0`, in the second one. -/
def overlapInl : Spec (.of (OverlapRing W 2 1)) ⟶ Spec (.of (ChartRing W 2)) :=
  Spec.map (CommRingCat.ofHom (algebraMap _ _))

/-- The overlap of the charts `Y ≠ 0` and `Z ≠ 0`, in the first one. -/
def overlapInr : Spec (.of (OverlapRing W 2 1)) ⟶ Spec (.of (ChartRing W 1)) :=
  Spec.map (CommRingCat.ofHom (transition W 2 1).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap _ _))

instance : IsOpenImmersion (overlapInl W) :=
  inferInstanceAs (IsOpenImmersion (Spec.map _))

instance : IsOpenImmersion (overlapInr W) := by
  have : IsIso (CommRingCat.ofHom (transition W 2 1).toRingHom) :=
    (transitionEquiv W 2 1).toRingEquiv.toCommRingCatIso.isIso_hom
  unfold overlapInr
  infer_instance

/-- The projective Weierstrass curve, as a scheme. -/
def scheme : Scheme.{u} := pushout (overlapInl W) (overlapInr W)

end FurtherNotions.WeierstrassScheme
