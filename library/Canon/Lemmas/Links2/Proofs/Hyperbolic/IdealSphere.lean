/-
The sphere at infinity of the proofs, as null forms, and the official one in Minkowski space.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.VisualSphere.OnePoint
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphere
import Canon.Published2.Hyperbolic.PoissonKernel
import Canon.Published2.KleinModel
import Canon.Published2.LorentzModel.Representation

/-!
# The sphere at infinity, the Lorentz representation and the Poisson kernel

The proofs give the points of hyperbolic 3-space and of its sphere at infinity by the coordinates
`(a, d, Re b, Im b)` of Hermitian forms with entries `a, b, d`.  Officially they are vectors of
Minkowski space.  A linear change of coordinates carries one description to the other: it sends the
sphere at infinity of the proofs to the official one, the action of the isometries to the official
Lorentz representation, and the Poisson kernel is the official one with the base point `(0, 1)`.

## Main definitions and results

* `Published2.Links.IdealSphere.toMinkowski`: the change of coordinates.
* `Published2.Links.IdealSphere.toMinkowski_formAction`: the actions of the isometries agree.
* `Published2.Links.IdealSphere.sphereHomeomorph`: the spheres at infinity agree.
* `Published2.Links.IdealSphere.poisson_eq`: the Poisson kernels agree.
-/

noncomputable section

open Canon.UpperHalfSpace3 (formAction formInner formTrace lorentzPoint poisson)
open Hyperbolic (isometryGroupEquiv)
open Hyperbolic.UpperHalfSpace (toOther)
open Published2.LorentzModel Published2.KleinModel
open scoped OnePoint

namespace Published2.Links.IdealSphere

/-- The coordinates `(a, d, Re b, Im b)` of a Hermitian form as a vector of Minkowski space, the
time coordinate being half the trace. -/
def toMinkowski : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ![(x 0 + x 1) / 2, x 2, x 3, (x 0 - x 1) / 2]
      invFun := fun u => ![u 0 + u 3, u 0 - u 3, u 1, u 2]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp <;> ring
      right_inv := fun u => by
        ext i
        fin_cases i <;> simp
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }

/-- The change of coordinates, written out. -/
theorem toMinkowski_apply (x : Fin 4 → ℝ) :
    toMinkowski x = ![(x 0 + x 1) / 2, x 2, x 3, (x 0 - x 1) / 2] :=
  rfl

/-- The product of forms is the form of Minkowski space. -/
theorem form_toMinkowski (x y : Fin 4 → ℝ) :
    MinkowskiSpace.form 4 (toMinkowski x) (toMinkowski y) = formInner x y := by
  rw [form_eq, Hyperbolic.UpperHalfSpace.lorentz_apply, toMinkowski_apply, toMinkowski_apply,
    formInner]
  simp
  ring

/-- The form of a point is its vector in the hyperboloid model. -/
theorem toMinkowski_lorentzPoint (p : Hyperbolic.UpperHalfSpace) :
    toMinkowski (lorentzPoint (toOther p)) = hyperboloidPoint p := by
  have := p.t_pos.ne'
  rw [toMinkowski_apply, Canon.UpperHalfSpace3.lorentzPoint_eq, hyperboloidPoint]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- **The actions of the isometries agree**: in the coordinates of Minkowski space the linear action
on forms in the proofs is the official Lorentz representation, for every isometry. -/
theorem toMinkowski_formAction (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (x : Fin 4 → ℝ) : toMinkowski (formAction (isometryGroupEquiv g) x) =
      (lorentzRepresentation g).1 (toMinkowski x) := by
  suffices h : toMinkowski.toLinearMap ∘ₗ (formAction (isometryGroupEquiv g)).toLinearMap =
      (lorentzRepresentation g).1.toLinearMap ∘ₗ toMinkowski.toLinearMap from
    LinearMap.congr_fun h x
  refine Canon.UpperHalfSpace3.formMap_ext fun q => ?_
  obtain ⟨p, rfl⟩ := toOther.surjective q
  show toMinkowski (formAction (isometryGroupEquiv g) (lorentzPoint (toOther p))) =
    (lorentzRepresentation g).1 (toMinkowski (lorentzPoint (toOther p)))
  rw [Canon.UpperHalfSpace3.formAction_lorentzPoint, Hyperbolic.isometryGroupEquiv_apply,
    toMinkowski_lorentzPoint, toMinkowski_lorentzPoint]
  exact ((existsUnique_lorentz g).choose_spec.1 p).symm

/-- **The spheres at infinity agree**: in the coordinates of Minkowski space the null forms of trace
two are the official sphere at infinity of the projective model. -/
def sphereHomeomorph : Canon.UpperHalfSpace3.IdealSphere ≃ₜ idealSphere 3 :=
  toMinkowski.toHomeomorph.subtype fun x => by
    show formInner x x = 0 ∧ x 0 + x 1 = 2 ↔
      MinkowskiSpace.form 4 (toMinkowski x) (toMinkowski x) = 0 ∧ (x 0 + x 1) / 2 = 1
    rw [form_toMinkowski]
    refine and_congr_right' ⟨fun h => ?_, fun h => ?_⟩ <;> linarith

/-- The homeomorphism of the spheres, in coordinates. -/
theorem coe_sphereHomeomorph (θ : Canon.UpperHalfSpace3.IdealSphere) :
    (sphereHomeomorph θ).1 = toMinkowski θ.1 :=
  rfl

/-- The homeomorphism of the spheres respects the isometries: officially an isometry acts by its
Lorentz transformation, followed by the projection from the origin. -/
theorem sphereHomeomorph_smul (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (θ : Canon.UpperHalfSpace3.IdealSphere) :
    (sphereHomeomorph (isometryGroupEquiv g • θ)).1 =
      centralProjection ((lorentzRepresentation g).1 (sphereHomeomorph θ).1) := by
  rw [coe_sphereHomeomorph, coe_sphereHomeomorph, ← toMinkowski_formAction,
    Canon.UpperHalfSpace3.IdealSphere.coe_smul, map_smul, centralProjection]
  congr 1
  exact (inv_div _ _).symm

/-- The unit sphere of `ℝ³` as the official sphere at infinity of the projective model. -/
def nullHomeomorph : Hyperbolic.IdealSphere ≃ₜ idealSphere 3 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun ξ => ⟨Hyperbolic.sphereNullVector ξ, by
      rw [form_eq, Hyperbolic.lorentz_sphereNullVector_self, neg_zero], rfl⟩)
    ⟨fun ξ η h => Hyperbolic.sphereNullVector_injective (congrArg Subtype.val h), fun u => by
      obtain ⟨hu, h0⟩ := u.2
      rw [form_eq, neg_eq_zero] at hu
      refine ⟨Hyperbolic.ofNullVector u.1 hu (h0 ▸ one_pos), Subtype.ext ?_⟩
      exact (Hyperbolic.sphereNullVector_ofNullVector hu _).trans (by rw [h0, inv_one, one_smul])⟩)
    (Hyperbolic.continuous_sphereNullVector.subtype_mk _)

/-- The points at infinity `ℂ ∪ {∞}` of the official upper half-space as null forms of trace two:
the homeomorphism of `Hyperbolic.toIdealSphere`, through which Möbius transformations act. -/
def idealPoint : OnePoint ℂ ≃ₜ Canon.UpperHalfSpace3.IdealSphere :=
  Hyperbolic.toIdealSphere.trans (nullHomeomorph.trans sphereHomeomorph.symm)

/-- The vector of Minkowski space of a point at infinity. -/
theorem toMinkowski_idealPoint (ξ : OnePoint ℂ) :
    toMinkowski (idealPoint ξ).1 = Hyperbolic.sphereNullVector (Hyperbolic.toIdealSphere ξ) :=
  congrArg Subtype.val
    (sphereHomeomorph.apply_symm_apply (nullHomeomorph (Hyperbolic.toIdealSphere ξ)))

/-- **The Poisson kernels agree**: the Poisson kernel of the proofs is the official normalised
Poisson kernel with the base point `(0, 1)`, at every point of hyperbolic 3-space and every point at
infinity. -/
theorem poisson_eq (p : Hyperbolic.UpperHalfSpace) (ξ : OnePoint ℂ) :
    poisson (toOther p) (idealPoint ξ) = Published2.Hyperbolic.normalizedPoissonKernel
      (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) p ξ := by
  have ht := p.t_pos.ne'
  rw [poisson, ← form_toMinkowski, toMinkowski_lorentzPoint, toMinkowski_idealPoint, form_eq,
    Hyperbolic.UpperHalfSpace.lorentz_apply, hyperboloidPoint]
  induction ξ using OnePoint.rec with
  | infty =>
    have h : -((Complex.normSq p.z + p.t ^ 2 - 1) / (2 * p.t)) +
        (Complex.normSq p.z + p.t ^ 2 + 1) / (2 * p.t) = p.t⁻¹ := by
      field_simp
      ring
    rw [Hyperbolic.sphereNullVector_toIdealSphere_infty]
    show _ = (p.t / 1) ^ 2
    simp [h]
  | coe w =>
    have hw : 1 + Complex.normSq w ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg w)).ne'
    have hz : Complex.normSq (p.z - w) =
        Complex.normSq p.z + Complex.normSq w - 2 * (p.z.re * w.re + p.z.im * w.im) := by
      simp [Complex.normSq_apply]
      ring
    show _ = (p.t / (Complex.normSq (p.z - w) + p.t ^ 2)) ^ 2 /
      (1 / (Complex.normSq (0 - w) + 1 ^ 2)) ^ 2
    rw [← div_pow, ← inv_pow]
    congr 1
    simp [Hyperbolic.sphereNullVector, Hyperbolic.coe_toIdealSphere,
      Hyperbolic.extendedBallPoint_coe]
    rw [inv_eq_iff_eq_inv, mul_inv, inv_div, hz, add_comm (Complex.normSq w) 1]
    field_simp
    ring

end Published2.Links.IdealSphere

end
