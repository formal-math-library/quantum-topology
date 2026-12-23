/-
Conjugated deformations after changes of normalisation.
-/
import Canon.Lemmas.Kleinian.Teichmueller.ReversingTransport

/-!
# Conjugated deformations and changes of normalisation

Complex conjugation of Möbius transformations is a homomorphism.  So if a deformation is a
transport of the conjugate of another, then after changes of normalisation on both sides it still
is one, by the composed transformation.

## Main definitions

* `Kleinian.Teichmueller.conjMoebius`: complex conjugation of transformations.

## Main results

* `Kleinian.Teichmueller.Transported.conjugated_of_transported`: changes of normalisation.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Gluing
open Kleinian.Uniformisation (conjSphere conjSphere_conjSphere)

namespace Kleinian.Teichmueller

/-- Complex conjugation of a transformation. -/
def conjMoebius : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ →*
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  QuotientGroup.map _ _ (Matrix.SpecialLinearGroup.map (starRingEnd ℂ)) fun A hA => by
    rw [Subgroup.mem_comap, Subgroup.mem_center_iff]
    intro B
    have h := Subgroup.mem_center_iff.1 hA (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) B)
    have h' := congrArg (Matrix.SpecialLinearGroup.map (starRingEnd ℂ)) h
    have e : Matrix.SpecialLinearGroup.map (starRingEnd ℂ)
        (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) B) = B :=
      Subtype.ext (Matrix.ext fun i j => Complex.conj_conj (B i j))
    rwa [map_mul, map_mul, e] at h'

/-- The conjugated transformation is the transformation seen after conjugation. -/
theorem sphereMoebius_conjMoebius (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (u : OnePoint ℂ) :
    sphereMoebius (conjMoebius a) (conjSphere u) = conjSphere (sphereMoebius a u) := by
  induction a using QuotientGroup.induction_on with | _ A => ?_
  rw [show conjMoebius (A : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
    ((Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) from rfl, sphereMoebius_mk, sphereMoebius_mk,
    conjSphere_moebiusAtInfinity_map]

variable {A B A' B' : Frame} {m n n' b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
  {x : Deformation A} {y : Deformation B}

/-- **Changes of normalisation on both sides.**  If `y` is the transport of the conjugate of `x`
by `m`, `b` is in the group of `y` and `xn`, `yn` are transports of `x`, `y` by `n`, `n'`, then
`yn` is the transport of the conjugate of `xn` by the composed transformation. -/
theorem Transported.conjugated_of_transported {xn : Deformation A'} {yn : Deformation B'}
    (hxy : Transported m x.conjugated y) (hxn : Transported n x xn) (hyn : Transported n' y yn)
    (hb : b ∈ B.group) :
    Transported (n' * b * m * conjMoebius n⁻¹) xn.conjugated yn := by
  obtain ⟨c, hc⟩ := hxy
  obtain ⟨c₁, hc₁⟩ := hxn
  obtain ⟨c₂, hc₂⟩ := hyn
  obtain ⟨e, he⟩ := y.exists_conjugates b hb
  refine ⟨c₂ * e * c * conjMoebius c₁⁻¹, fun u => ?_⟩
  obtain ⟨w, rfl⟩ := conjSphere.surjective u
  obtain ⟨v, rfl⟩ := (sphereMoebius n).surjective w
  have hs : ∀ (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) v,
      sphereMoebius (conjMoebius a⁻¹) (conjSphere (sphereMoebius a v)) = conjSphere v :=
    fun a v => by
    rw [sphereMoebius_conjMoebius, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  simp only [map_mul sphereMoebius, Equiv.Perm.mul_apply, hs, Deformation.conjugated_apply,
    conjSphere_conjSphere, hc₁, hc₂]
  rw [he, hc, Deformation.conjugated_apply, conjSphere_conjSphere]

end Kleinian.Teichmueller
