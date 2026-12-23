/-
The classes of the loops of interior curves in coordinates given by rays.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.PlaneCurves
import Canon.Lemmas.GoldmanTuraev.Geometry.RayCrossings
import Canon.Lemmas.Goldman.Loops.FreeClass

/-!
# Loops of curves in ray coordinates

When the surface lies in the plane without the feet, the group at the base point below the rays
maps to that of the surface and loops keep their free classes.  So the free classes of a curve, of
the product of two curves at a crossing and of an arc at a self-crossing are read from the pieces
of the curves.

## Main definitions and results

* `GoldmanTuraev.KeepsClasses`: a map of groups that keeps the free classes of loops.
* `GoldmanTuraev.rayCurve`: an interior curve as a curve among the rays.
* `GoldmanTuraev.KeepsClasses.class_hol_period`, `GoldmanTuraev.KeepsClasses.class_hol_product`,
  `GoldmanTuraev.KeepsClasses.class_hol_arc`: the three classes.
-/

open scoped Manifold ContDiff Real
open Set

noncomputable section

namespace GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n} {R : Rays n}

/-- A homomorphism from the group of the plane without the feet to the group of the surface that
keeps the free classes of the loops of the surface. -/
def KeepsClasses (φ : R.Pi →* P.Pi) : Prop :=
  ∀ (p : P.carrier) (c : Path p p) (q : R.space) (c' : Path q q),
    (∀ t, (c' t).1 = (c t).1) →
      P.classOf (φ (R.holOf (.mk c'))) = Goldman.freeClassOf (.mk c)

/-- An interior curve, immersed and nowhere vertical on the rays, as a curve among the rays. -/
def rayCurve (hR : P.carrier ⊆ R.space) (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯)
    (hne : ∀ u, planeVel α u ≠ 0)
    (hreg : ∀ u, planeCurve α u ∉ R.slit → planeVel α u 0 ≠ 0) : RayCurve R where
  pos := planeCurve α
  vel := planeVel α
  hasDerivAt := hasDerivAt_planeCurve α
  continuous_vel := continuous_planeVel α
  periodic := periodic_planeCurve α
  mem_space u := hR (P.inclusion (α (Circle.exp u))).2
  vel_ne_zero := hne
  vel_fst_ne_zero := hreg

namespace KeepsClasses

variable {φ : R.Pi →* P.Pi} (hφ : KeepsClasses φ)

include hφ

/-- A loop of the interior given by a path among the rays. -/
theorem class_holOf {p : P.openPart} (L : Path p p) {q q' : R.space} (hq : q' = q)
    (c : Path q q') (h : ∀ t, (c t).1 = (L t).1) :
    P.classOf (φ (R.holOf (.mk c))) = interiorClass (Goldman.circleMapOfLoop L) := by
  subst hq
  rw [hφ _ (L.map P.inclusion.continuous) _ c fun t => h t]
  refine (Goldman.mk_eq_freeClassOf _ _ fun t => ?_).symm
  exact congrArg P.inclusion (Goldman.circleMapOfLoop_exp L t)

variable (hR : P.carrier ⊆ R.space) (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯)
  (hne : ∀ u, planeVel α u ≠ 0) (hreg : ∀ u, planeCurve α u ∉ R.slit → planeVel α u 0 ≠ 0)
  (hne' : ∀ u, planeVel β u ≠ 0) (hreg' : ∀ u, planeCurve β u ∉ R.slit → planeVel β u 0 ≠ 0)

/-- The class of a curve is read from any period. -/
theorem class_hol_period (s : ℝ) :
    P.classOf (φ (R.hol (rayCurve hR α hne hreg).path s (s + 2 * π))) =
      interiorClass ⟨α, α.contMDiff.continuous⟩ := by
  set X := rayCurve hR α hne hreg
  have hend : X.path (s + 2 * π) = X.path s := Subtype.ext (X.periodic s)
  rw [Rays.hol, Rays.piece, hφ.class_holOf (Goldman.loopFrom α (Circle.exp s)) hend _ fun t => ?_]
  · exact Quotient.sound ((ContinuousMap.Homotopic.refl P.inclusion).comp
      (Quotient.exact (Goldman.freeClassOf_loopFrom α (Circle.exp s))))
  · simp only [Path.map_coe, Function.comp_apply]
    simp [X, rayCurve, RayCurve.path, planeCurve, Goldman.loopFrom, Path.segment_apply,
      AffineMap.lineMap_apply_module, ← Circle.exp_add]
    congr 2
    ring

/-- The class of the product of two curves at a crossing. -/
theorem class_hol_product {s t : ℝ} (h : α (Circle.exp s) = β (Circle.exp t)) :
    P.classOf (φ (R.hol (rayCurve hR α hne hreg).path s (s + 2 * π) *
        R.hol (rayCurve hR β hne' hreg').path t (t + 2 * π))) =
      interiorClass (Goldman.productLoop α β (Circle.exp s) (Circle.exp t) h) := by
  set X := rayCurve hR α hne hreg
  set Y := rayCurve hR β hne' hreg'
  have hX : X.path (s + 2 * π) = X.path s := Subtype.ext (X.periodic s)
  have hY : Y.path (t + 2 * π) = Y.path t := Subtype.ext (Y.periodic t)
  have hst : X.path s = Y.path t := Subtype.ext (show X.pos s = Y.pos t from congrArg Subtype.val h)
  rw [Rays.hol, Rays.hol, ← R.holOf_cast (R.piece X.path s (s + 2 * π)) rfl hX.symm,
    ← R.holOf_cast (R.piece Y.path t (t + 2 * π)) hst (hst.trans hY.symm), ← R.holOf_trans,
    Rays.piece, Rays.piece, ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_cast,
    ← Path.Homotopic.Quotient.mk_trans]
  refine hφ.class_holOf _ rfl _ fun u => ?_
  simp only [Path.trans_apply]
  split_ifs with hu
  all_goals
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply]
    simp [X, Y, rayCurve, RayCurve.path, planeCurve, Goldman.loopFrom, Path.segment_apply,
      AffineMap.lineMap_apply_module, ← Circle.exp_add]
    congr 2
    ring

/-- The class of an arc between the two parameters of a self-crossing. -/
theorem class_hol_arc {s t : ℝ} (h : α (Circle.exp s) = α (Circle.exp t))
    (hst : t - s ∈ Ico 0 (2 * π)) :
    P.classOf (φ (R.hol (rayCurve hR α hne hreg).path s t)) =
      interiorClass (Goldman.circleMapOfLoop (arcLoop α (Circle.exp s) (Circle.exp t) h)) := by
  set X := rayCurve hR α hne hreg
  have he : X.path t = X.path s := Subtype.ext (congrArg Subtype.val h).symm
  have hang : arcAngle (Circle.exp s) (Circle.exp t) = t - s := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (t - s)))
    rw [arcAngle, ← Circle.exp_neg, ← Circle.exp_add, ← sub_eq_add_neg, hm,
      show (m : ℝ) * (2 * π) = m • (2 * π) by simp, toIcoMod_add_zsmul, toIcoMod_eq_self]
    rwa [zero_add]
  rw [Rays.hol, Rays.piece, hφ.class_holOf _ he _ fun u => ?_]
  simp only [Path.map_coe, Function.comp_apply]
  simp [X, rayCurve, RayCurve.path, planeCurve, arcLoop, hang, Path.segment_apply,
    AffineMap.lineMap_apply_module, ← Circle.exp_add]
  congr 2
  ring

end KeepsClasses

end GoldmanTuraev

end
