import Canon.Lemmas.CassonGordon.Bordism.TorsionTarget
import Canon.Topology.Instances.LensSpace
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The target of the maps which carry a character of finite order

The proofs map manifolds with a character of order `m` to the quotient of the non-zero vectors of
`ℂ³` by the `m`-th roots of unity.  By polar coordinates it is the product of the lens space
`L(m; 1, 1, 1)` with a half-line.

## Main results

* `Published3.Links.TorsionTarget.exists_homeomorph`: polar coordinates of the quotient.
-/

open Function Metric Set Topology
open Knot.CassonGordon (TorsionSphere torsionProj)

noncomputable section

namespace Published3.Links.TorsionTarget

variable (m : ℕ) [NeZero m]

/-- The order `m` as a positive number. -/
abbrev order : ℕ+ := ⟨m, NeZero.pos m⟩

/-- The powers of the rotation of the sphere are the multiplications by the roots of unity. -/
theorem zpow_rotation_apply (k : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) (i : Fin 3) :
    ((GeneralizedLensSpace.rotation (order m) (fun _ : Fin 3 => 1) ^ k) x).1 i =
      (ZMod.toCircle (k : ZMod m) : ℂ) * x.1 i := by
  let ρ := GeneralizedLensSpace.rotation (order m) (fun _ : Fin 3 => 1)
  have h1 (y : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
      (ρ y).1 i = (ZMod.toCircle (1 : ZMod m) : ℂ) * y.1 i := by
    have h := ZMod.toCircle_intCast (N := m) 1
    rw [Int.cast_one] at h
    rw [h]
    refine congrArg (· * _) (congrArg Complex.exp ?_)
    simp
    ring
  have h2 (y : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
      (ρ⁻¹ y).1 i = (ZMod.toCircle (-1 : ZMod m) : ℂ) * y.1 i := by
    have h := h1 (ρ⁻¹ y)
    rw [show ρ (ρ⁻¹ y) = y from ρ.apply_symm_apply y] at h
    rw [h, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one]
    refine (ih (ρ x)).trans ?_
    rw [h1, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    push_cast
    rfl
  | pred k ih =>
    rw [zpow_sub_one]
    refine (ih (ρ⁻¹ x)).trans ?_
    rw [h2, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    push_cast
    rfl

/-- Polar coordinates of the non-zero vectors of `ℂ³`. -/
def polar : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 × Ioi (0 : ℝ) ≃ₜ TorsionSphere m :=
  (homeomorphUnitSphereProd (EuclideanSpace ℂ (Fin 3))).symm.trans
    ((PiLp.homeomorph 2 fun _ : Fin 3 => ℂ).subtype fun x =>
      not_congr (WithLp.ofLp_eq_zero 2 (x := x)).symm)

omit [NeZero m] in
/-- The vector with the given polar coordinates. -/
theorem polar_apply (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) (r : Ioi (0 : ℝ)) (i : Fin 3) :
    (polar m (x, r)).1 i = (r : ℝ) * x.1 i :=
  rfl

/-- The projection of the sphere onto the lens space is open. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap (GeneralizedLensSpace.mk (order m) (fun _ : Fin 3 => 1)) := by
  have : ContinuousConstSMul (Subgroup.zpowers (GeneralizedLensSpace.rotation (order m)
      fun _ : Fin 3 => 1)) (sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) := ⟨fun g => g.1.continuous⟩
  exact MulAction.isOpenQuotientMap_quotientMk

/-- The roots of unity act on the vectors by the rotations of the sphere. -/
theorem smul_polar (k : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) (r : Ioi (0 : ℝ)) :
    Multiplicative.ofAdd (k : ZMod m) • polar m (x, r) =
      polar m ((GeneralizedLensSpace.rotation (order m) (fun _ : Fin 3 => 1) ^ k) x, r) := by
  refine Subtype.ext (funext fun i => ?_)
  rw [polar_apply, zpow_rotation_apply, mul_left_comm]
  rfl

/-- Two vectors have the same class exactly when their directions have the same class in the lens
space and their lengths are equal. -/
theorem torsionProj_polar_eq_iff (x y : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
    (r s : Ioi (0 : ℝ)) :
    torsionProj m (polar m (x, r)) = torsionProj m (polar m (y, s)) ↔
      GeneralizedLensSpace.mk (order m) (fun _ : Fin 3 => 1) x =
        GeneralizedLensSpace.mk (order m) (fun _ => 1) y ∧
        r = s := by
  have h1 : torsionProj m (polar m (x, r)) = torsionProj m (polar m (y, s)) ↔
      ∃ g : Multiplicative (ZMod m), g • polar m (y, s) = polar m (x, r) := Quotient.eq''
  have h2 : GeneralizedLensSpace.mk (order m) (fun _ : Fin 3 => 1) x =
        GeneralizedLensSpace.mk (order m) (fun _ => 1) y ↔
      ∃ g : Subgroup.zpowers (GeneralizedLensSpace.rotation (order m) fun _ : Fin 3 => 1),
        g • y = x := Quotient.eq''
  rw [h1, h2]
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective g.toAdd
    rw [← ofAdd_toAdd g, ← hk, smul_polar, (polar m).injective.eq_iff, Prod.mk.injEq] at hg
    exact ⟨⟨⟨_, k, rfl⟩, hg.1⟩, hg.2.symm⟩
  · rintro ⟨⟨⟨_, k, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, smul_polar m k y r⟩

/-- **Polar coordinates.**  The quotient of the non-zero vectors of `ℂ³` by the `m`-th roots of
unity is the product of the lens space `L(m; 1, 1, 1)` with a half-line: the class of `r x`, for a
unit vector `x`, has the coordinates `x` and `r`. -/
theorem exists_homeomorph :
    ∃ Φ : GeneralizedLensSpace (order m) (fun _ : Fin 3 => 1) × Ioi (0 : ℝ) ≃ₜ
        Knot.CassonGordon.TorsionTarget m,
      ∀ (x : sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) (r : Ioi (0 : ℝ)) (z : TorsionSphere m),
        (∀ i, z.1 i = (r : ℝ) * x.1 i) →
          Φ (GeneralizedLensSpace.mk _ _ x, r) = torsionProj m z := by
  let f : C(sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 × Ioi (0 : ℝ),
      GeneralizedLensSpace (order m) (fun _ : Fin 3 => 1) × Ioi (0 : ℝ)) :=
    ⟨Prod.map (GeneralizedLensSpace.mk _ _) id,
      (isOpenQuotientMap_mk m).continuous.prodMap continuous_id⟩
  let g : C(sphere (0 : EuclideanSpace ℂ (Fin 3)) 1 × Ioi (0 : ℝ),
      Knot.CassonGordon.TorsionTarget m) := (torsionProj m).comp (polar m)
  have hf : IsQuotientMap f := ((isOpenQuotientMap_mk m).prodMap .id).isQuotientMap
  have hg : IsQuotientMap g :=
    (Knot.CassonGordon.isQuotientCoveringMap_torsionProj m).toIsQuotientMap.comp
      (polar m).isQuotientMap
  have hfg (x y) : f x = f y ↔ g x = g y :=
    Prod.ext_iff.trans (torsionProj_polar_eq_iff m x.1 y.1 x.2 y.2).symm
  have hgf : FactorsThrough g f := fun _ _ => (hfg _ _).1
  have hfg' : FactorsThrough f g := fun _ _ => (hfg _ _).2
  have h1 (x) : hf.lift g hgf (f x) = g x := DFunLike.congr_fun (hf.lift_comp g hgf) x
  have h2 (x) : hg.lift f hfg' (g x) = f x := DFunLike.congr_fun (hg.lift_comp f hfg') x
  refine ⟨⟨⟨hf.lift g hgf, hg.lift f hfg', fun y => ?_, fun y => ?_⟩, ContinuousMap.continuous _,
    ContinuousMap.continuous _⟩, fun x r z hz => ?_⟩
  · obtain ⟨x, rfl⟩ := hf.surjective y
    rw [h1, h2]
  · obtain ⟨x, rfl⟩ := hg.surjective y
    rw [h2, h1]
  · exact (h1 (x, r)).trans (congrArg (torsionProj m) (Subtype.ext (funext fun i => (hz i).symm)))

end Published3.Links.TorsionTarget
