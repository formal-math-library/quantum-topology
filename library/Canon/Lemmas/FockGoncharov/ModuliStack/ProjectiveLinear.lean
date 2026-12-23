/-
The group scheme PGL_m over the rational numbers, through its points.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Ring.Action.ConjAct
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# The group scheme `PGL_m`

The points of `PGL_m` over a ring `R` are the automorphisms of the algebra of `m × m` matrices over
`R`.  Those that keep the upper triangular matrices form a Borel subgroup.

## Main definitions

* `FockGoncharov.projectiveLinear m`: the group scheme `PGL_m` over `ℚ`.
* `FockGoncharov.MatrixAut.borel m R`: the points over `R` of its Borel subgroup.
* `FockGoncharov.MatrixAut.conj`: conjugation by an invertible matrix.
-/

open CategoryTheory Matrix
open scoped MatrixGroups

noncomputable section
namespace FockGoncharov
universe u v w

variable {m : ℕ} {R : Type u} {S : Type v} {T : Type w} [CommRing R] [CommRing S] [CommRing T]

/-- The automorphisms of the algebra of `m × m` matrices over `R`: the points over `R` of the
group scheme `PGL_m`. -/
abbrev MatrixAut (m : ℕ) (R : Type u) [CommRing R] : Type u :=
  Matrix (Fin m) (Fin m) R ≃ₐ[R] Matrix (Fin m) (Fin m) R

namespace MatrixAut

/-- The base change of an endomorphism of the algebra of matrices along `f : R → S`. -/
def mapHom (f : R →+* S) (e : Matrix (Fin m) (Fin m) R →ₐ[R] Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m) (Fin m) S →ₐ[S] Matrix (Fin m) (Fin m) S :=
  AlgHom.ofLinearMap
    (Matrix.liftLinear S fun i j => LinearMap.toSpanSingleton S _ ((e (single i j 1)).map f))
    (by
      rw [Matrix.liftLinear_apply]
      simp only [LinearMap.toSpanSingleton_apply, one_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← map_one f.mapMatrix, ← map_one e, ← sum_single_one, map_sum, map_sum]
      rfl)
    (fun a b => by
      have h : ∀ i j k l, (e (single i j 1)).map f * (e (single k l 1)).map f =
          if j = k then (e (single i l 1)).map f else 0 := fun i j k l => by
        rw [← Matrix.map_mul, ← map_mul]
        split_ifs with hjk
        · subst hjk; rw [single_mul_single_same, one_mul]
        · rw [single_mul_single_of_ne _ _ _ _ hjk, map_zero, Matrix.map_zero _ (map_zero f)]
      simp only [Matrix.liftLinear_apply, LinearMap.toSpanSingleton_apply,
        Finset.mul_sum, Finset.sum_mul, smul_mul_smul_comm, h, mul_apply, Finset.sum_smul,
        smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [Finset.sum_comm, eq_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact Finset.sum_comm)

theorem mapHom_map (f : R →+* S) (e : Matrix (Fin m) (Fin m) R →ₐ[R] Matrix (Fin m) (Fin m) R)
    (a : Matrix (Fin m) (Fin m) R) : mapHom f e (a.map f) = (e a).map f := by
  change Matrix.liftLinear S _ (a.map f) = f.mapMatrix (e a)
  have ha : a = ∑ i, ∑ j, a i j • single i j 1 := by
    conv_lhs => rw [matrix_eq_sum_single a]
    simp only [smul_single, smul_eq_mul, mul_one]
  conv_rhs => rw [ha]
  simp only [Matrix.liftLinear_apply, map_sum, map_smul, LinearMap.toSpanSingleton_apply, map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ext k l
  simp [RingHom.mapMatrix_apply]

/-- A homomorphism is determined by its values on the matrices that come from `R`. -/
theorem algHom_ext_map (f : R →+* S) {φ ψ : Matrix (Fin m) (Fin m) S →ₐ[S] Matrix (Fin m) (Fin m) S}
    (h : ∀ a : Matrix (Fin m) (Fin m) R, φ (a.map f) = ψ (a.map f)) : φ = ψ := by
  refine AlgHom.toLinearMap_injective (ext_linearMap S fun i j => LinearMap.ext_ring ?_)
  have := h (single i j 1)
  rwa [map_single _ _ _ f, map_one] at this

/-- The base change of an automorphism of the algebra of matrices along `f : R → S`. -/
def map (f : R →+* S) : MatrixAut m R →* MatrixAut m S where
  toFun e := AlgEquiv.ofAlgHom (mapHom f e.toAlgHom) (mapHom f e.symm.toAlgHom)
    (algHom_ext_map f fun a => by
      rw [AlgHom.comp_apply, mapHom_map, mapHom_map]
      simp)
    (algHom_ext_map f fun a => by
      rw [AlgHom.comp_apply, mapHom_map, mapHom_map]
      simp)
  map_one' := AlgEquiv.coe_toAlgHom_injective (algHom_ext_map f fun a => mapHom_map f _ a)
  map_mul' e e' := AlgEquiv.coe_toAlgHom_injective (algHom_ext_map f fun a =>
    (mapHom_map f _ a).trans ((congrArg (mapHom f e.toAlgHom) (mapHom_map f e'.toAlgHom a)).trans
      (mapHom_map f e.toAlgHom _)).symm)

theorem map_apply_map (f : R →+* S) (e : MatrixAut m R) (a : Matrix (Fin m) (Fin m) R) :
    map f e (a.map f) = (e a).map f :=
  mapHom_map f e.toAlgHom a

theorem ext_map (f : R →+* S) {e e' : MatrixAut m S}
    (h : ∀ a : Matrix (Fin m) (Fin m) R, e (a.map f) = e' (a.map f)) : e = e' :=
  AlgEquiv.coe_toAlgHom_injective (algHom_ext_map f h)

/-- The automorphisms that preserve the algebra of upper triangular matrices: the points over `R`
of a Borel subgroup of `PGL_m`. -/
def borel (m : ℕ) (R : Type u) [CommRing R] : Subgroup (MatrixAut m R) where
  carrier := {e | ∀ a, (e a).BlockTriangular id ↔ a.BlockTriangular id}
  one_mem' _ := Iff.rfl
  mul_mem' h h' a := (h _).trans (h' a)
  inv_mem' {e} h a := by
    rw [← h, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

theorem map_mem_borel (f : R →+* S) {e : MatrixAut m R} (he : e ∈ borel m R) :
    map f e ∈ borel m S := by
  have key : ∀ e ∈ borel m R, ∀ a : Matrix (Fin m) (Fin m) S, a.BlockTriangular id →
      (map f e a).BlockTriangular id := fun e he a ha => by
    have h1 : map f e a = ∑ i, ∑ j, a i j • (e (single i j 1)).map f :=
      Matrix.liftLinear_apply S _ a
    intro p q hpq
    rw [h1]
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rcases le_or_gt i j with hij | hij
    · have h2 : (single i j (1 : R)).BlockTriangular id := fun k l hkl => by
        rw [single_apply, if_neg]
        rintro ⟨rfl, rfl⟩
        exact absurd hij (not_le.2 hkl)
      rw [(he _).2 h2 hpq, map_zero, mul_zero]
    · rw [ha hij, zero_mul]
  refine fun a => ⟨fun h => ?_, key e he a⟩
  have := key e⁻¹ ((borel m R).inv_mem he) _ h
  rwa [map_inv, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at this

end MatrixAut

/-- The **group scheme `PGL_m`** over `ℚ`, through its points: over `R` they are the automorphisms
of the algebra of `m × m` matrices. -/
def projectiveLinear (m : ℕ) : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (MatrixAut m R)
  map f := GrpCat.ofHom (MatrixAut.map f.hom.toRingHom)
  map_id R := GrpCat.ext fun e => MatrixAut.ext_map (RingHom.id R) fun a =>
    MatrixAut.map_apply_map (RingHom.id R) e a
  map_comp f g := GrpCat.ext fun e =>
    MatrixAut.ext_map (g.hom.toRingHom.comp f.hom.toRingHom) fun a => by
      have h := MatrixAut.map_apply_map g.hom.toRingHom (MatrixAut.map f.hom.toRingHom e)
        (a.map f.hom.toRingHom)
      rw [MatrixAut.map_apply_map f.hom.toRingHom e a] at h
      exact (MatrixAut.map_apply_map _ e a).trans h.symm

/-- Conjugation by an invertible matrix, as an automorphism of the algebra of matrices. -/
def MatrixAut.conj : GL (Fin m) R →* MatrixAut m R where
  toFun g := MulSemiringAction.toAlgEquiv R (Matrix (Fin m) (Fin m) R) (ConjAct.toConjAct g)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_smul]

end FockGoncharov
