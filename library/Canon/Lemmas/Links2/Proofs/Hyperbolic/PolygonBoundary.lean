/-
The action of a polygon group on the projective line, and the official one on the circle at
infinity.
-/
import Canon.Lemmas.Links2.Proofs.Coxeter.MirrorSystem
import Canon.Lemmas.Links2.Proofs.Hyperbolic.Polygon
import Canon.Lemmas.Montesinos.Polygon.Action
import Canon.Published2.Hyperbolic.BoundaryAction

/-!
# Polygon groups on the boundary of the hyperbolic plane

The proofs on Montesinos knots let the Coxeter group of a polygon act on the real projective line.
Officially it acts on the circle at infinity, that is on the lines of the light cone of Minkowski
space.  The points of the projective line are the lines of the light cone: a line of the plane is
sent to the matrices of trace zero of which it is the kernel and the image.  This bijection carries
one action to the other.

## Main definitions and results

* `Published2.Links.HyperbolicPolygon.lineEquiv`: the points of the projective line are the points
  at infinity.
* `Published2.Links.HyperbolicPolygon.lineEquiv_boundaryAction`: the actions agree.
-/

noncomputable section

open PolygonPlane Published2.KleinModel
open FibredBoundary (Line)
open scoped LinearAlgebra.Projectivization

namespace Published2.Links.HyperbolicPolygon

/-- The null vector of a vector `v` of the plane.  As a matrix of trace zero, its kernel and its
image are the line of `v`. -/
def nullVector (v : ℝ × ℝ) : Fin 3 → ℝ :=
  ![-(v.1 * v.2), (v.1 ^ 2 - v.2 ^ 2) / 2, (v.1 ^ 2 + v.2 ^ 2) / 2]

private theorem nullVector_smul (c : ℝ) (v : ℝ × ℝ) :
    nullVector (c • v) = c ^ 2 • nullVector v := by
  ext i
  fin_cases i <;> simp [nullVector] <;> ring

/-- The null vectors lie on the light cone. -/
theorem form_nullVector (v : ℝ × ℝ) : form (nullVector v) (nullVector v) = 0 := by
  simp [form_apply, nullVector]
  ring

/-- The reflection in a line sends the null vector of `v` to that of the image of `v`. -/
theorem reflect_nullVector {u : Fin 3 → ℝ} (hu : form u u = 1) (v : ℝ × ℝ) :
    MirrorChamber.reflect form u (nullVector v) = nullVector (mirror hu v) := by
  rw [form_apply] at hu
  rw [MirrorChamber.reflect_apply, mirror_apply, planeMap_apply]
  ext i
  fin_cases i <;> simp [nullVector, toMat, form_apply]
  · linear_combination v.1 * v.2 * hu
  · linear_combination -(v.1 ^ 2 - v.2 ^ 2) / 2 * hu
  · linear_combination -(v.1 ^ 2 + v.2 ^ 2) / 2 * hu

private theorem nullVector_apply_two_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < nullVector v 2 := by
  show 0 < (v.1 ^ 2 + v.2 ^ 2) / 2
  by_contra h
  exact hv (Prod.ext (by simp; nlinarith [sq_nonneg v.1, sq_nonneg v.2])
    (by simp; nlinarith [sq_nonneg v.1, sq_nonneg v.2]))

/-- Proportional vectors have the same central projection. -/
private theorem centralProjection_smul {c : ℝ} (hc : c ≠ 0) (x : Fin 3 → ℝ) :
    centralProjection (toMinkowski (c • x)) = centralProjection (toMinkowski x) := by
  rw [map_smul, centralProjection, centralProjection, smul_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- The point at infinity of a vector of the plane. -/
def nullPoint (v : {v : ℝ × ℝ // v ≠ 0}) : idealSphere 2 :=
  ⟨centralProjection (toMinkowski (nullVector v.1)), by
    simp [centralProjection, form_toMinkowski, form_nullVector],
    inv_mul_cancel₀ (nullVector_apply_two_pos v.2).ne'⟩

private theorem coe_nullPoint (v : {v : ℝ × ℝ // v ≠ 0}) :
    (nullPoint v).1 = centralProjection (toMinkowski (nullVector v.1)) :=
  rfl

private theorem area_eq_zero_of_nullPoint_eq {v w : {v : ℝ × ℝ // v ≠ 0}}
    (h : nullPoint v = nullPoint w) : CrossRatioCocycle.area v.1 w.1 = 0 := by
  have hv := nullVector_apply_two_pos v.2
  have hw := nullVector_apply_two_pos w.2
  have h1 : (nullVector v.1 2)⁻¹ * nullVector v.1 0 = (nullVector w.1 2)⁻¹ * nullVector w.1 0 :=
    congrFun (congrArg Subtype.val h) 1
  have h2 : (nullVector v.1 2)⁻¹ * nullVector v.1 1 = (nullVector w.1 2)⁻¹ * nullVector w.1 1 :=
    congrFun (congrArg Subtype.val h) 2
  field_simp at h1 h2
  simp [nullVector] at h1 h2 hw
  have h3 : (w.1.1 ^ 2 + w.1.2 ^ 2) * CrossRatioCocycle.area v.1 w.1 ^ 2 = 0 := by
    simp only [CrossRatioCocycle.area]
    linear_combination 2 * (w.1.2 ^ 2 - w.1.1 ^ 2) * h2 - 4 * (w.1.1 * w.1.2) * h1
  exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h3).resolve_left hw.ne')

private theorem exists_nullPoint_eq (x : idealSphere 2) : ∃ v, nullPoint v = x := by
  obtain ⟨h1, h0⟩ := x.2
  have h2 : x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    rw [MinkowskiSpace.form_self_succ, h0, Fin.sum_univ_two] at h1
    change 1 ^ 2 - (x.1 1 ^ 2 + x.1 2 ^ 2) = 0 at h1
    linear_combination -h1
  rcases eq_or_ne (1 + x.1 2) 0 with h | h
  · refine ⟨⟨(0, 1), by simp⟩, Subtype.ext ?_⟩
    have h3 : x.1 1 = 0 := by nlinarith
    rw [coe_nullPoint, centralProjection, toMinkowski_apply]
    ext i
    fin_cases i
    · simp [nullVector, h0]
    · simp [nullVector, h3]
    · simp [nullVector]; linarith
  · refine ⟨⟨(1 + x.1 2, -x.1 1), by simp [h]⟩, Subtype.ext ?_⟩
    have h3 : (1 + x.1 2) ^ 2 + x.1 1 ^ 2 = 2 * (1 + x.1 2) := by linear_combination h2
    rw [coe_nullPoint, centralProjection, toMinkowski_apply]
    ext i
    fin_cases i
    · simp [nullVector, h0, h3, h]
    · simp [nullVector, h3]; field_simp
    · simp [nullVector, h3]; field_simp; linear_combination -h2

/-- The **points of the projective line are the points at infinity**: the line of a vector `v` of
the plane is sent to the line of the null vector of `v`. -/
def lineEquiv : Line ≃ idealSphere 2 :=
  Equiv.ofBijective
    (Projectivization.lift nullPoint fun v w t h => Subtype.ext (by
      have ht : t ≠ 0 := fun e => v.2 (by rw [h, e, zero_smul])
      rw [coe_nullPoint, coe_nullPoint, h, nullVector_smul,
        centralProjection_smul (pow_ne_zero 2 ht)]))
    ⟨fun x y => by
      induction x using Projectivization.ind with | h v hv =>
      induction y using Projectivization.ind with | h w hw =>
      exact fun h => FibredBoundary.mk_eq_of_area_eq_zero hv hw (area_eq_zero_of_nullPoint_eq h),
    fun x =>
      let ⟨v, hv⟩ := exists_nullPoint_eq x
      ⟨Projectivization.mk ℝ v.1 v.2, hv⟩⟩

/-- The point at infinity of a line, written out. -/
theorem lineEquiv_mk {v : ℝ × ℝ} (hv : v ≠ 0) :
    (lineEquiv (Projectivization.mk ℝ v hv)).1 = centralProjection (toMinkowski (nullVector v)) :=
  rfl

variable {B : Type*} {M : CoxeterMatrix B} {n : B → Fin 3 → ℝ}

/-- The mirrors of a polygon in the coordinates of Minkowski space. -/
theorem isMirrorSystem (hn : MirrorChamber.IsMirrorSystem form M n) :
    Coxeter.IsMirrorSystem (-MinkowskiSpace.form 3) M fun i => toMinkowski (n i) := by
  have h (x y : Fin 3 → ℝ) :
      (-MinkowskiSpace.form 3) (toMinkowski x) (toMinkowski y) = form x y := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, form_toMinkowski, neg_neg]
  have h' := MirrorSystem.isMirrorSystem_iff.1 hn
  refine ⟨⟨fun x y => ?_⟩, fun i j hij => (h _ _).trans (h'.apply_of_finite i j hij),
    fun i j hij => (h _ _).trans_le (h'.apply_of_infinite i j hij)⟩
  obtain ⟨x, rfl⟩ := toMinkowski.surjective x
  obtain ⟨y, rfl⟩ := toMinkowski.surjective y
  rw [RingHom.id_apply, h, h, form_comm]

/-- The reflection representations agree. -/
theorem toMinkowski_rep (hn : MirrorChamber.IsMirrorSystem form M n) (w : M.Group) (x : Fin 3 → ℝ) :
    toMinkowski (hn.rep w x) =
      (isMirrorSystem hn).reflectionRepresentation M.toCoxeterSystem w (toMinkowski x) := by
  induction w using M.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ← ih,
      (isMirrorSystem hn).reflectionRepresentation_simple, M.toCoxeterSystem_simple, hn.rep_simple,
      MirrorChamber.reflect_apply, map_sub, map_smul, LinearMap.neg_apply, LinearMap.neg_apply,
      form_toMinkowski, neg_neg]

/-- **The actions on the boundary agree.**  For every mirror system of the hyperbolic plane with a
chamber, the bijection from the projective line to the circle at infinity carries the action of the
Coxeter group in the proofs to the official one. -/
theorem lineEquiv_boundaryAction (hn : MirrorChamber.IsMirrorSystem form M n)
    (hne : (MirrorChamber.chamber form n).Nonempty) (w : M.Group) (x : Line) :
    lineEquiv (boundaryAction hn hne w x) =
      Hyperbolic.boundaryAction (isMirrorSystem hn) M.toCoxeterSystem w (lineEquiv x) := by
  have key (i : B) (y : Line) : lineEquiv (boundaryAction hn hne (M.simple i) y) =
      Hyperbolic.boundaryAction (isMirrorSystem hn) M.toCoxeterSystem (M.simple i)
        (lineEquiv y) := by
    induction y using Projectivization.ind with | h v hv =>
    have hc : (toMinkowski (nullVector v) 0)⁻¹ ≠ 0 :=
      inv_ne_zero (nullVector_apply_two_pos hv).ne'
    rw [boundaryAction_simple, Projectivization.smul_mk]
    refine Subtype.ext ?_
    show centralProjection (toMinkowski (nullVector (mirror (hn.unit i) v))) =
      centralProjection ((isMirrorSystem hn).reflectionRepresentation M.toCoxeterSystem (M.simple i)
        ((toMinkowski (nullVector v) 0)⁻¹ • toMinkowski (nullVector v)))
    rw [← map_smul, ← toMinkowski_rep hn, map_smul, centralProjection_smul hc, hn.rep_simple,
      reflect_nullVector (hn.unit i)]
  induction w using M.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left w i ih =>
    rw [M.toCoxeterSystem_simple, map_mul, map_mul, Equiv.Perm.mul_apply, key, ih]
    rfl

end Published2.Links.HyperbolicPolygon
