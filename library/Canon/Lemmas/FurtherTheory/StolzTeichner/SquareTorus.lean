import Canon.Lemmas.FurtherTheory.StolzTeichner.TorusMaps
import Canon.Lemmas.FurtherTheory.StolzTeichner.TurnedFamily

/-!
# The rotation of the square torus

An element `v` of `Spin(2)` with `v² = i` rotates the plane by a right angle, which preserves the
square lattice.  The rotation of the square torus multiplies the spinor `θ` by the inverse of `v`.

## Main definitions

* `FurtherTheory.SuperTorus.square q V`: the tori of the square lattice over a superdomain.
* `FurtherTheory.SuperTorus.squareTurn`: their rotation by a right angle.

## Main results

* `FurtherTheory.SuperTorus.squareTurn_theta`: the weight of the spinor `θ`.
-/

open TopologicalSpace Set
open scoped ContDiff

noncomputable section

namespace FurtherTheory.SuperTorus

open CSManifold

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

theorem im_I_pos (_ : V) : 0 < Complex.I.im := by simp

variable (q V) in
/-- The tori of the square lattice, with periodic spin structure. -/
abbrev square : EuclideanFamily (superDomain p q V) :=
  family (τ := fun _ => Complex.I) contDiffOn_const im_I_pos 1

variable (q V) in
/-- An element of the square lattice. -/
abbrev squarePoint (k : ℤ × ℤ) : PlanePoint (superDomain p q V) ⊤ :=
  latticePoint (τ := fun _ => Complex.I) contDiffOn_const k

variable (q V) in
/-- The covering of the square tori by the plane. -/
abbrev squareCovering := covering (q := q) (V := V) (τ := fun _ => Complex.I) contDiffOn_const
  im_I_pos 1

theorem turn_squarePoint {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I) (k : ℤ × ℤ) :
    (squarePoint q V k).turn v = squarePoint q V (-k.2, k.1) := by
  let f := algebraMap ℂ (ExteriorAlgebra ℂ (Fin q → ℂ))
  have h : Complex.I * (k.1 + k.2 * Complex.I) = (-k.2 : ℤ) + k.1 * Complex.I := by
    rw [mul_add, mul_left_comm, Complex.I_mul_I]
    push_cast
    ring
  refine PlanePoint.ext (Subtype.ext (funext fun x => ?_)) (Subtype.ext (funext fun x => ?_))
    (smul_zero _)
  · change (v : ℂ) ^ 2 • f (k.1 + k.2 * Complex.I) = f ((-k.2 : ℤ) + k.1 * Complex.I)
    rw [Algebra.smul_def, ← map_mul, hv, h]
  · change ((v⁻¹ : Circle) : ℂ) ^ 2 • f (starRingEnd ℂ (k.1 + k.2 * Complex.I)) =
      f (starRingEnd ℂ ((-k.2 : ℤ) + k.1 * Complex.I))
    rw [Algebra.smul_def, ← map_mul, ← conj_circle_sq, hv, ← map_mul, h]

/-- The action of the square lattice. -/
abbrev squareAct (k : ℤ × ℤ) : Hom (wholePlane q V) (wholePlane q V) :=
  act (τ := fun _ => Complex.I) contDiffOn_const 1 k

theorem turnMap_comp_squareAct {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I) (k : ℤ × ℤ) :
    (turnMap q V v).comp (squareAct k) = (squareAct (-k.2, k.1)).comp (turnMap q V v) := by
  refine hom_ext_whole ?_ ?_
  · have h₁ := wholeProj_comp_turnMap q V v
    have h₂ := fun k => wholeProj_comp_planeMap (.id _) (squarePoint q V k) (sign 1 k)
    exact (congrArg (Hom.comp · _) h₁).trans ((h₂ k).trans (h₁.symm.trans
      (congrArg (Hom.comp · _) (h₂ _)).symm))
  · have h₁ := standardPoint_comp_turnMap q V v
    have h₂ : ∀ k, (standardPoint q (wholeOpens V)).comp (squareAct k) =
        ((squarePoint q V k).comp (wholeProj q V)).move 1 (standardPoint q _) := fun k =>
      (standardPoint_comp_planeMap (.id _) (squarePoint q V k) (sign 1 k)).trans (by rw [sign_one])
    rw [← PlanePoint.comp_comp, h₁, ← PlanePoint.comp_comp, PlanePoint.turn_comp, h₂, h₂,
      PlanePoint.turn_move, ← PlanePoint.turn_comp, turn_squarePoint hv, PlanePoint.move_comp,
      PlanePoint.comp_comp, wholeProj_comp_turnMap, h₁]

theorem toQuotient_comp_turnMap {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I)
    (k : Multiplicative (ℤ × ℤ)) :
    ((squareCovering q V).toQuotient.comp (turnMap q V v)).comp ((squareCovering q V).act k) =
      (squareCovering q V).toQuotient.comp (turnMap q V v) := by
  refine (congrArg (squareCovering q V).toQuotient.comp
    (turnMap_comp_squareAct hv k.toAdd)).trans ?_
  exact congrArg (fun g : Hom _ (square q V).total => g.comp (turnMap q V v))
    ((squareCovering q V).toQuotient_comp_act (.ofAdd (-k.toAdd.2, k.toAdd.1)))

/-- The rotation of the square torus, which sends `z` to `iz`. -/
def squareTurn {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I) :
    EuclideanFamily.Isometry (.id _) (square q V) (square q V) :=
  (isIsometric contDiffOn_const im_I_pos 1).isometry (isIsometric contDiffOn_const im_I_pos 1)
    (turnMap q V v) (toQuotient_comp_turnMap hv)
    fun k => ⟨(wholeIsometry (.id _) (squarePoint q V k.toAdd) (sign 1 k.toAdd)).comp
      (turnIsometry q V v), rfl⟩

theorem splitPlane_turnMap (v : Circle) (x : joinOpens (wholeOpens V)) :
    splitPlane p (turnMap q V v x).1 =
      ((splitPlane p x.1).1, (v : ℂ) ^ 2 * (splitPlane p x.1).2) :=
  splitPlane_toWhole ((hasValue_zCoord x).smul (U := ⊤) trivial _)

/-- On the points the rotation exchanges the two angles and changes the sign of one. -/
theorem squareTurn_apply {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I) (y : Points V) :
    (squareTurn (q := q) hv).map y = ((y.1, (-y.2.2, y.2.1)) : Points V) := by
  obtain ⟨x, rfl⟩ := (squareCovering q V).surjective_proj y
  refine (congrArg (fun g : Hom (wholePlane q V) (square q V).total => g x)
    ((squareCovering q V).desc_comp ((squareCovering q V).toQuotient.comp (turnMap q V v))
      (toQuotient_comp_turnMap hv))).trans ?_
  have h := splitPlane_turnMap (q := q) v x
  rw [hv] at h
  have e : coords (τ := fun _ => Complex.I) contDiffOn_const im_I_pos (turnMap q V v x) =
      ((coords (τ := fun _ => Complex.I) contDiffOn_const im_I_pos x).1,
        (-(coords (τ := fun _ => Complex.I) contDiffOn_const im_I_pos x).2.2,
          (coords (τ := fun _ => Complex.I) contDiffOn_const im_I_pos x).2.1)) := by
    have h₁ := congrArg Prod.fst h
    refine Prod.ext (Subtype.ext h₁) ?_
    refine (congrArg (fun y : EuclideanSpace ℝ (Fin p) × ℂ => realCoords Complex.I y.2) h).trans ?_
    change realCoords Complex.I _ = (-(realCoords Complex.I _).2, (realCoords Complex.I _).1)
    simp [realCoords]
  exact congrArg (fun y : V × (ℝ × ℝ) => ((y.1, ((y.2.1 : AddCircle (1 : ℝ)),
    (y.2.2 : AddCircle (1 : ℝ)))) : Points V)) e

theorem bijOn_squareTurn {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I) (s : V) :
    BijOn (squareTurn (q := q) hv).map ((square q V).proj ⁻¹' {s}) ((square q V).proj ⁻¹' {s}) := by
  have hp := proj_apply (q := q) (V := V) (τ := fun _ => Complex.I) contDiffOn_const im_I_pos 1
  refine ⟨fun y hy => ?_, fun y _ y' _ h => ?_, fun (y : Points V) hy => ?_⟩
  · exact (hp _).trans ((congrArg Prod.fst (squareTurn_apply hv y)).trans ((hp y).symm.trans hy))
  · have e := (squareTurn_apply hv y).symm.trans (h.trans (squareTurn_apply hv y'))
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg (fun y : Points V => y.2.2) e
    exact Prod.ext e₁ (Prod.ext e₂ (neg_injective (congrArg (fun y : Points V => y.2.1) e)))
  · refine ⟨((y.1, (y.2.2, -y.2.1)) : Points V), (hp _).trans ((hp y).symm.trans hy),
      (squareTurn_apply hv _).trans ?_⟩
    exact Prod.ext rfl (Prod.ext (neg_neg _) rfl)

/-- The rotation of the square torus by `v` multiplies `θ` by the inverse of `v`. -/
theorem squareTurn_theta {v : Circle} (hv : (v : ℂ) ^ 2 = Complex.I) :
    (squareTurn (q := q) (V := V) hv).map.onGlobal (theta _ _) =
      ((v⁻¹ : Circle) : ℂ) • theta _ _ := by
  refine (squareCovering q V).injective_onGlobal ?_
  have h₁ := (Hom.onGlobal_comp (squareTurn (q := q) (V := V) hv).map
    (squareCovering q V).toQuotient (theta _ _)).symm
  have h₂ := congrArg (fun g : Hom (wholePlane q V) (square q V).total => g.onGlobal (theta _ _))
    ((squareCovering q V).desc_comp ((squareCovering q V).toQuotient.comp (turnMap q V v))
      (toQuotient_comp_turnMap hv))
  have h₃ := Hom.onGlobal_comp (squareCovering q V).toQuotient (turnMap q V v) (theta _ _)
  have e := toQuotient_theta (q := q) (V := V) (hτ := contDiffOn_const) (h0 := im_I_pos)
  have h₄ := congrArg (turnMap q V v).onGlobal e
  have h₅ := congrArg PlanePoint.θ (standardPoint_comp_turnMap q V v)
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (h₅.trans ((congrArg _ e.symm).trans
    (map_smul _ _ _).symm)))))

end FurtherTheory.SuperTorus

end
