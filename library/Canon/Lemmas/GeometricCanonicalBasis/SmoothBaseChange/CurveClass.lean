/-
Restrictions of torsion classes of degree one to the points of a finite cover of the affine line.
-/
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.NormClass
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.Restriction
import Canon.Lemmas.StatementNotions.EtaleCohomology.LineInvariance

/-!
# Torsion classes on a cover of the line

Let `R` be a finite cover of the affine line over an algebraically closed field `k`. The norm of a
torsion class of degree one on `D ⊗ R` is a class on the affine line over `D`, so it is constant.
Hence the class has the same restriction to all points of `R` at which norms of roots of unity are
their values.

## Main results

* `exists_norm_class_tensorProduct`: the norm of a class on `D ⊗ R`.
* `exists_isTorsionBoundary_sub_map`: the common restriction to the points.
-/

universe u v

open Polynomial TensorProduct StatementNotions.EtaleCohomology
open Algebra.TensorProduct (lift includeLeft includeRight)

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Push-forward of a class of degree one on `D ⊗ R` along a finite free algebra `R` over `T`. -/
theorem exists_norm_class_tensorProduct {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k)
    {N : ℕ} (hN0 : N ≠ 0) (hN : IsUnit (N : k)) (T : Type u) {R D : Type u} [CommRing T]
    [Algebra k T] [CommRing R] [Algebra k R] [Algebra T R] [IsScalarTower k T R] [Module.Finite T R]
    [Module.Free T R] [CommRing D] [Algebra k D] {x : J.obj 1 (D ⊗[k] R)} (hNx : N • x = 0)
    (hx : J.d 1 _ x = 0) : ∃ x' : J.obj 1 (T ⊗[k] D), N • x' = 0 ∧ J.d 1 _ x' = 0 ∧
      ∀ z : R →ₐ[k] k, (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra T E]
          [IsScalarTower k T E], (∀ t, algebraMap T E t = algebraMap k E (z (algebraMap T R t))) →
          ∀ g : E ⊗[T] R →ₐ[E] E, (∀ r, g (1 ⊗ₜ r) = algebraMap k E (z r)) →
          ∀ ζ, ζ ^ N = 1 → Algebra.norm E ζ = g ζ) →
        J.IsTorsionBoundary N 1 (J.map 1 (lift ((Algebra.ofId k D).comp (z.comp
          (IsScalarTower.toAlgHom k T R))) (AlgHom.id k D) fun _ _ => .all _ _) x' -
          J.map 1 (lift (AlgHom.id k D) ((Algebra.ofId k D).comp z) fun _ _ => .all _ _) x) := by
  let u : D ⊗[k] R →ₐ[k] (T ⊗[k] D) ⊗[T] R := lift
    ((includeLeft : T ⊗[k] D →ₐ[k] (T ⊗[k] D) ⊗[T] R).comp includeRight)
    ((includeRight : R →ₐ[T] (T ⊗[k] D) ⊗[T] R).restrictScalars k) fun _ _ => .all _ _
  obtain ⟨x', hNx', hx', H⟩ := exists_norm_class (J.restrictScalars T) hN0 (A := T ⊗[k] D)
    (by simpa using hN.map (algebraMap k (T ⊗[k] D)))
    (x := (J.valueEquiv T _ 1).symm (J.map 1 u x))
    (by rw [← map_nsmul, ← map_nsmul, hNx, map_zero, map_zero])
    ((J.valueEquiv T _ 2).injective (by simp [J.d_map, hx]))
  refine ⟨J.valueEquiv T _ 1 x', by rw [← map_nsmul, hNx', map_zero],
    by rw [← J.valueEquiv_d, hx', map_zero], fun z hz => ?_⟩
  let i : T →ₐ[k] k := z.comp (IsScalarTower.toAlgHom k T R)
  let : Algebra T D := ((algebraMap k D).comp i.toRingHom).toAlgebra
  have hD (t : T) : algebraMap T D t = algebraMap k D (i t) := rfl
  have : IsScalarTower k T D := .of_algebraMap_eq fun c => by rw [hD, i.commutes]; rfl
  let f : T ⊗[k] D →ₐ[T] D := lift (Algebra.ofId T D) (AlgHom.id k D) fun _ _ => .all _ _
  let zD : R →ₐ[T] D := { (algebraMap k D).comp (z : R →+* k) with commutes' _ := rfl }
  have hzD (r : R) : zD r = algebraMap k D (z r) := rfl
  have h := (H D f zD fun E _ _ _ _ ζ hζ => by
    let : Algebra k E := ((algebraMap T E).comp (algebraMap k T)).toAlgebra
    have : IsScalarTower k T E := .of_algebraMap_eq' rfl
    have hE (c : k) : algebraMap k E c = algebraMap D E (algebraMap k D c) :=
      (IsScalarTower.algebraMap_apply T D E (algebraMap k T c)).trans (by rw [hD, i.commutes]; rfl)
    refine hz E (fun t => ?_) _ (fun r => ?_) ζ hζ
    · rw [IsScalarTower.algebraMap_apply T D E, hD, hE]
      rfl
    · rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, hE]
      rfl)
  have h := J.isTorsionBoundary_valueEquiv h
  rw [map_sub, J.valueEquiv_map, J.valueEquiv_map, AddEquiv.apply_symm_apply, ← J.map_comp] at h
  have hu : ((lift f zD fun _ _ => .all _ _).restrictScalars k).comp u = lift (AlgHom.id k D)
      ((Algebra.ofId k D).comp z) fun _ _ => .all _ _ :=
    Algebra.TensorProduct.ext' fun d r => by simp [u, f, hzD]
  have hf : f.restrictScalars k = lift ((Algebra.ofId k D).comp i) (AlgHom.id k D)
      fun _ _ => .all _ _ := Algebra.TensorProduct.ext' fun t d => by simp [f, hD]
  rwa [hu, hf] at h

/-- A class of degree one on a finite cover `R` of the affine line has the same restriction to all
points of `R` at which the values of roots of unity are their norms. -/
theorem exists_isTorsionBoundary_sub_map {k : Type u} [Field k] [IsAlgClosed k]
    (J : UnitsResolution.{u, v} k) {N : ℕ} (hN : (N : k) ≠ 0) {R D : Type u} [CommRing R]
    [Algebra k R] [Algebra k[X] R] [IsScalarTower k k[X] R] [Module.Finite k[X] R]
    [Module.Free k[X] R] [CommRing D] [Algebra k D] {x : J.obj 1 (D ⊗[k] R)} (hNx : N • x = 0)
    (hx : J.d 1 _ x = 0) : ∃ w : J.obj 1 D, ∀ z : R →ₐ[k] k,
      (∀ (E : Type u) [CommRing E] [Algebra k E] [Algebra k[X] E] [IsScalarTower k k[X] E],
        (∀ t, algebraMap k[X] E t = algebraMap k E (z (algebraMap k[X] R t))) →
        ∀ g : E ⊗[k[X]] R →ₐ[E] E, (∀ r, g (1 ⊗ₜ r) = algebraMap k E (z r)) →
        ∀ ζ, ζ ^ N = 1 → Algebra.norm E ζ = g ζ) → J.IsTorsionBoundary N 1 (w -
          J.map 1 (lift (AlgHom.id k D) ((Algebra.ofId k D).comp z) fun _ _ => .all _ _) x) := by
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  obtain ⟨x', hNx', hx', H⟩ :=
    exists_norm_class_tensorProduct J hN0 (.mk0 _ hN) k[X] (R := R) hNx hx
  let c : k[X] ⊗[k] D ≃ₐ[k] D ⊗[k] k[X] := Algebra.TensorProduct.comm k k[X] D
  obtain ⟨w, -, -, hw⟩ := (J.isTorsionEquiv_includeLeft_polynomial hN D).surjective 1
    (J.map 1 c.toAlgHom x') (by rw [← map_nsmul, hNx', map_zero]) (by rw [J.d_map, hx', map_zero])
  refine ⟨w, fun z hz => ?_⟩
  let p : k[X] →ₐ[k] D := (Algebra.ofId k D).comp (z.comp (IsScalarTower.toAlgHom k k[X] R))
  have h := hw.map (lift (AlgHom.id k D) p fun _ _ => .all _ _)
  have e₁ : (lift (AlgHom.id k D) p fun _ _ => .all _ _).comp c.toAlgHom =
      lift p (AlgHom.id k D) fun _ _ => .all _ _ :=
    Algebra.TensorProduct.ext' fun _ _ => by simp [c, mul_comm]
  have e₂ : (lift (AlgHom.id k D) p fun _ _ => .all _ _).comp includeLeft = AlgHom.id k D :=
    AlgHom.ext fun _ => by simp
  rw [map_sub, ← J.map_comp, ← J.map_comp, e₁, e₂, J.map_id] at h
  exact sub_sub_sub_cancel_left _ _ (J.map 1 (lift p (AlgHom.id k D) fun _ _ => .all _ _) x') ▸
    (H z hz).sub h

end ComparisonTheorems.GeometricCanonicalBasis
