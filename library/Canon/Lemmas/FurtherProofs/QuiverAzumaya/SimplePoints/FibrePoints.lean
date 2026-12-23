/-
Points of the fibres of the moment map of a quiver.
-/
import Canon.Lemmas.ChainFactorization.QuiverMomentMap
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.LogDerivative
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.SimplePoints.Subrepresentation
import Canon.Lemmas.ShortProofs.QuiverFinite.OverFrobenius

/-!
# Points of the fibres of the moment map

At a point over scalars `g` the product of the `g v ^ dim U v` is one for every subrepresentation
`U`.
-/

noncomputable section

universe u v

open Matrix

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver QuantumGroup.QuiverFrobenius ShortProofs.QuiverStability
  ShortProofs.QuiverFinite

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₁] [LinearOrder Q.I₁]
  {d : Q.I₀ → ℕ}

/-- The points of a fibre of the moment map. -/
theorem forall_mem_fibreIdeal_iff {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ} {g : Q.I₀ → ℂ} :
    (∀ y ∈ FramedCoordinateRing.fibreIdeal ℂ Q d g, x y = 0) ↔
      ∀ v, (FramedCoordinateRing.momentMap ℂ Q d v).map x =
        g v • (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) := by
  have h : ∀ v i j, x ((FramedCoordinateRing.momentMap ℂ Q d v -
      g v • (1 : Matrix (Fin (d v)) (Fin (d v)) (FramedCoordinateRing ℂ Q d))) i j) =
      (FramedCoordinateRing.momentMap ℂ Q d v).map x i j -
        (g v • (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ)) i j := fun v i j => by
    rw [Matrix.sub_apply, map_sub, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, map_smul,
      Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  constructor
  · intro hx v
    ext i j
    rw [← sub_eq_zero, ← h]
    exact hx _ (Ideal.subset_span ⟨v, i, j, rfl⟩)
  · intro hx y hy
    have : FramedCoordinateRing.fibreIdeal ℂ Q d g ≤ RingHom.ker x.toRingHom :=
      Ideal.span_le.2 fun _ ⟨v, i, j, hz⟩ => by
        rw [hz]
        exact (h v i j).trans (by rw [hx, sub_self])
    exact this hy

/-- The moment map in the coordinates of a point. -/
theorem momentProduct_coordinates (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) (v : Q.I₀) :
    momentProduct (1 : ℂ) (arrowMatrix (coordinates x))
      (fun e => (sourceFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map x)
      (fun e => (targetFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map x) v =
        (FramedCoordinateRing.momentMap ℂ Q d v).map x :=
  (map_momentProduct x (1 : ℂ) _ _ _ v).symm

omit [LinearOrder Q.I₁] in
/-- The inverses of the factors in the coordinates of a point. -/
theorem factors_mul_eq_one (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) (e : Q.I₁) :
    sourceFactor (1 : ℂ) (arrowMatrix (coordinates x)) e *
        (sourceFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map x = 1 ∧
      targetFactor (1 : ℂ) (arrowMatrix (coordinates x)) e *
        (targetFactor (1 : ℂ) (FramedCoordinateRing.gen ℂ Q d) e)⁻¹.map x = 1 := by
  have h₁ := map_mul_map_inv x (isUnit_framedFactors (Q := Q) (d := d) e).1
  have h₂ := map_mul_map_inv x (isUnit_framedFactors (Q := Q) (d := d) e).2
  rw [map_sourceFactor] at h₁
  rw [map_targetFactor] at h₂
  exact ⟨h₁, h₂⟩

/-- The product of the determinants of the moment map at a point. -/
theorem prod_det_momentMap [Fintype Q.I₀] (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ) :
    ∏ v, ((FramedCoordinateRing.momentMap ℂ Q d v).map x).det = 1 := by
  rw [← prod_det_momentProduct (1 : ℂ) (arrowMatrix (coordinates x)) _ _
    (fun e => (factors_mul_eq_one x e).1) fun e => (factors_mul_eq_one x e).2]
  exact Finset.prod_congr rfl fun v _ => congrArg Matrix.det (momentProduct_coordinates x v).symm

end FurtherProofs.QuiverAzumaya

end
