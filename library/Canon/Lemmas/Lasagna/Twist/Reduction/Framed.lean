/-
Framed links of the sphere given by links of space with fields of vectors.
-/
import Canon.Knot.Sphere
import Canon.Lasagna.FramedLink
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.UnitBall.Straight
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framed links from space

A link of space with a field of vectors that is nowhere tangent to it goes by the inverse
stereographic projection to an oriented framed link of the sphere.

## Main definitions

* `Lasagna.spaceVec p u`: the vector `u` at the point `p` of space as a vector of the sphere.
* `Lasagna.IsFramingField L V`: the fields.
* `Lasagna.IsFramedBy K L V`: the framed link of the sphere is that of `L` and `V`.

## Main results

* `Lasagna.exists_isFramedBy`: every field gives a framed link.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The vector `u` at the point `p` of space as a tangent vector of the sphere. -/
def spaceVec (p u : EuclideanSpace ℝ (Fin 3)) :
    TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv
    (⟨p, u⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))

theorem spaceVec_proj (p u : E3) : (spaceVec p u).proj = Knot.stereoInv p := rfl

theorem spaceVec_injective {p p' u u' : E3} (h : spaceVec p u = spaceVec p' u') :
    p = p' ∧ u = u' := by
  obtain rfl : p = p' := Knot.stereoInv_injective (congrArg Bundle.TotalSpace.proj h)
  exact ⟨rfl, Knot.mfderiv_stereoInv_injective p
    (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2)⟩

/-- The vector of `ℝ⁴` of a vector of space. -/
theorem sphereVec_spaceVec (p u : E3) :
    sphereVec (spaceVec p u) =
      fderiv ℝ (fun x : E3 => (Knot.stereoInv x : E4)) p u := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := mfderiv_comp p ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)
      (Knot.stereoInv p)) (Knot.contMDiff_stereoInv.mdifferentiable (by simp) p)
  rw [mfderiv_eq_fderiv] at h
  exact (DFunLike.congr_fun h u).symm

variable {n : ℕ}

/-- A smooth periodic field along a link of space which is nowhere tangent to it. -/
structure IsFramingField
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (V : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The field is smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (V i)
  /-- The field is periodic. -/
  periodic : ∀ i, Function.Periodic (V i) (2 * Real.pi)
  /-- The field is nowhere tangent. -/
  smul_deriv_ne : ∀ i t (m : ℝ), m • deriv (L i) t ≠ V i t

/-- The framed link of the sphere is the image of the link of space with its field. -/
structure IsFramedBy (K : SphereLink)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (V : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The directions. -/
  tangents_eq : K.tangents =
    {v | ∃ i t, ∃ l : ℝ, 0 < l ∧ v = spaceVec (L i t) (l • deriv (L i) t)}
  /-- The framing. -/
  framing_eq : K.framing = {v | ∃ i t, v = spaceVec (L i t) (V i t)}

theorem contDiff_link (L : Knot.Link 𝓘(ℝ, E3) E3 n) (i : Fin n) : ContDiff ℝ ∞ (L i) :=
  contMDiff_iff_contDiff.1 (L.contMDiff i)

/-- **The framed link of a field.** -/
theorem exists_isFramedBy (L : Knot.Link 𝓘(ℝ, E3) E3 n) {V : Fin n → ℝ → E3}
    (hV : IsFramingField L V) : ∃ K : SphereLink, IsFramedBy K L V := by
  have hvel : ∀ i t (a : ℝ),
      (⟨L.toSphere i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L.toSphere i) t (1 : ℝ)⟩ :
        TangentBundle (𝓡 3) (sphere (0 : E4) 1)) = spaceVec (L i t) (a • deriv (L i) t) := by
    intro i t a
    have h := mfderiv_comp t (Knot.contMDiff_stereoInv.mdifferentiable (by simp) (L i t))
      ((L.contMDiff i).mdifferentiable (by simp) t)
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change a • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.stereoInv ∘ L i) t (1 : ℝ) =
      mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i t) (a • deriv (L i) t)
    rw [h, mfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
    exact (map_smul (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i t)) a _).symm
  refine ⟨{
    tangents := {v | ∃ i t, ∃ l : ℝ, 0 < l ∧ v = spaceVec (L i t) (l • deriv (L i) t)}
    framing := {v | ∃ i t, v = spaceVec (L i t) (V i t)}
    exists_parametrization' := ⟨n, L.toSphere, fun i t => spaceVec (L i t) (V i t),
      fun i => ?_, fun i t => ?_, fun _ _ => rfl, fun i t c h => ?_, ?_, rfl⟩ }, rfl, rfl⟩
  · refine (Knot.contMDiff_stereoInv.contMDiff_tangentMap (m := ∞) (by simp)).comp ?_
    intro t
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨(L.contMDiff i) t, ((hV.contDiff i).contMDiff t).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp)⟩
  · show spaceVec (L i (t + 2 * Real.pi)) (V i (t + 2 * Real.pi)) = spaceVec (L i t) (V i t)
    rw [L.periodic i t, hV.periodic i t]
  · rw [hvel] at h
    exact hV.smul_deriv_ne i t c (spaceVec_injective h).2.symm
  · simp only [hvel]

/-- The points of the framed link. -/
theorem IsFramedBy.carrier_eq {K : SphereLink} {L : Knot.Link 𝓘(ℝ, E3) E3 n}
    {V : Fin n → ℝ → E3} (h : IsFramedBy K L V) :
    K.carrier = {p | ∃ i t, p = Knot.stereoInv (L i t)} := by
  ext p
  simp only [OrientedFramedLink.carrier, h.tangents_eq]
  constructor
  · rintro ⟨_, ⟨i, t, l, -, rfl⟩, rfl⟩
    exact ⟨i, t, rfl⟩
  · rintro ⟨i, t, rfl⟩
    exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩

end Lasagna

end
