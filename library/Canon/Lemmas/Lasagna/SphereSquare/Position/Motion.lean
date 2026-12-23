/-
The rotations of the product of two spheres used for general position.
-/
import Canon.Lemmas.Lasagna.SphereSquare.NormalForm
import Canon.Lemmas.Lasagna.SphereSquare.Position.Cayley
import Canon.Lemmas.Lasagna.SphereSquare.Position.Isotopy

/-!
# Motions of `S² × S²`

The motion with parameter `(u, v)` is `(p, q) ↦ (A u p, A u (A v q))`, `A` being Cayley's
rotation.  Its condition for meeting `{north} × S²` involves `u` only and the one for meeting
the antidiagonal `v` only.  Shrinking the parameter to zero is an isotopy to the identity.

## Main definitions

* `Lasagna.SphereSquare.turnPoint`: the rotation of a point of the sphere.
* `Lasagna.SphereSquare.motion`: the motion of the product, a diffeomorphism.

## Main results

* `Lasagna.SphereSquare.isFixingIsotopy_motion`: the isotopy.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Lasagna.SphereSquare

/-- Three-space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The rotation of a point of the sphere. -/
def turnPoint (v : E3) (p : S2) : S2 :=
  ⟨cayley v p, by rw [mem_sphere_zero_iff_norm, norm_cayley, norm_eq_of_mem_sphere]⟩

/-- The rotation is smooth in the parameter and the point. -/
theorem contMDiff_turnPoint :
    ContMDiff (𝓘(ℝ, E3).prod (𝓡 2)) (𝓡 2) ∞ fun q : E3 × S2 => turnPoint q.1 q.2 :=
  ContMDiff.codRestrict_sphere
    (contDiff_cayley.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd))) _

/-- Each rotation of the sphere is smooth. -/
theorem contMDiff_turnPoint_right (v : E3) : ContMDiff (𝓡 2) (𝓡 2) ∞ (turnPoint v) :=
  ContMDiff.codRestrict_sphere ((cayley v).contMDiff.comp contMDiff_coe_sphere) _

/-- The opposite parameter undoes the rotation. -/
theorem turnPoint_neg_turnPoint (v : E3) (p : S2) : turnPoint (-v) (turnPoint v p) = p :=
  Subtype.ext (cayley_neg_cayley v p)

/-- The rotation undoes the one with the opposite parameter. -/
theorem turnPoint_turnPoint_neg (v : E3) (p : S2) : turnPoint v (turnPoint (-v) p) = p := by
  simpa using turnPoint_neg_turnPoint (-v) p

/-- The parameter zero moves no point. -/
theorem turnPoint_zero (p : S2) : turnPoint 0 p = p := Subtype.ext (cayley_zero p)

/-- The motion of `S² × S²` with parameter `(u, v)`. -/
def motion (w : E3 × E3) : (S2 × S2) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ (S2 × S2) where
  toFun p := (turnPoint w.1 p.1, turnPoint w.1 (turnPoint w.2 p.2))
  invFun p := (turnPoint (-w.1) p.1, turnPoint (-w.2) (turnPoint (-w.1) p.2))
  left_inv p := by simp [turnPoint_neg_turnPoint]
  right_inv p := by simp [turnPoint_turnPoint_neg]
  contMDiff_toFun :=
    ((contMDiff_turnPoint_right w.1).comp contMDiff_fst).prodMk
      ((contMDiff_turnPoint_right w.1).comp ((contMDiff_turnPoint_right w.2).comp contMDiff_snd))
  contMDiff_invFun :=
    ((contMDiff_turnPoint_right (-w.1)).comp contMDiff_fst).prodMk
      ((contMDiff_turnPoint_right (-w.2)).comp
        ((contMDiff_turnPoint_right (-w.1)).comp contMDiff_snd))

/-- The value of a motion. -/
theorem motion_apply (w : E3 × E3) (p : S2 × S2) :
    motion w p = (turnPoint w.1 p.1, turnPoint w.1 (turnPoint w.2 p.2)) :=
  rfl

/-- The motion is smooth in the parameter and the point. -/
theorem contMDiff_motion :
    ContMDiff (𝓘(ℝ, E3 × E3).prod ((𝓡 2).prod (𝓡 2))) ((𝓡 2).prod (𝓡 2)) ∞
      fun x : (E3 × E3) × (S2 × S2) => motion x.1 x.2 := by
  simp only [motion_apply]
  have h1 : ContMDiff (𝓘(ℝ, E3 × E3).prod ((𝓡 2).prod (𝓡 2))) 𝓘(ℝ, E3) ∞
      fun x : (E3 × E3) × (S2 × S2) => x.1.1 := contDiff_fst.contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, E3 × E3).prod ((𝓡 2).prod (𝓡 2))) 𝓘(ℝ, E3) ∞
      fun x : (E3 × E3) × (S2 × S2) => x.1.2 := contDiff_snd.contMDiff.comp contMDiff_fst
  have h3 : ContMDiff (𝓘(ℝ, E3 × E3).prod ((𝓡 2).prod (𝓡 2))) (𝓘(ℝ, E3).prod (𝓡 2)) ∞
      fun x : (E3 × E3) × (S2 × S2) => (x.1.1, x.2.1) :=
    h1.prodMk (contMDiff_fst.comp contMDiff_snd)
  have h4 : ContMDiff (𝓘(ℝ, E3 × E3).prod ((𝓡 2).prod (𝓡 2))) (𝓡 2) ∞
      fun x : (E3 × E3) × (S2 × S2) => turnPoint x.1.2 x.2.2 :=
    contMDiff_turnPoint.comp (f := fun x : (E3 × E3) × (S2 × S2) => (x.1.2, x.2.2))
      (h2.prodMk (contMDiff_snd.comp contMDiff_snd))
  have h5 : ContMDiff (𝓘(ℝ, E3 × E3).prod ((𝓡 2).prod (𝓡 2))) (𝓡 2) ∞
      fun x : (E3 × E3) × (S2 × S2) => turnPoint x.1.1 x.2.1 :=
    contMDiff_turnPoint.comp (f := fun x : (E3 × E3) × (S2 × S2) => (x.1.1, x.2.1)) h3
  have h6 : ContMDiff (𝓘(ℝ, E3 × E3).prod ((𝓡 2).prod (𝓡 2))) (𝓡 2) ∞
      fun x : (E3 × E3) × (S2 × S2) => turnPoint x.1.1 (turnPoint x.1.2 x.2.2) :=
    contMDiff_turnPoint.comp
      (f := fun x : (E3 × E3) × (S2 × S2) => (x.1.1, turnPoint x.1.2 x.2.2)) (h1.prodMk h4)
  exact h5.prodMk h6

/-- The parameter zero moves no point. -/
theorem motion_zero (p : S2 × S2) : motion 0 p = p :=
  Prod.ext (turnPoint_zero _) ((turnPoint_zero _).trans (turnPoint_zero _))

/-- **The motions are ends of isotopies.** -/
theorem isFixingIsotopy_motion (w : E3 × E3) : IsFixingIsotopy fun t : ℝ => motion (t • w) :=
  ⟨contMDiff_motion.comp
      (f := fun x : ℝ × (S2 × S2) => (x.1 • w, x.2))
      (((contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd),
    fun p => by rw [zero_smul]; exact motion_zero p,
    fun _ x hx => ((ModelWithCorners.Boundaryless.boundary_eq_empty
      (I := (𝓡 2).prod (𝓡 2)) (M := S2 × S2)).subset hx).elim⟩

end Lasagna.SphereSquare

end
