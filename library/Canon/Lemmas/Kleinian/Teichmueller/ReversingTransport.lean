/-
Complex conjugation acting on spaces of deformations.
-/
import Canon.Lemmas.Kleinian.Gluing.ReversingQuasiconformal

/-!
# Complex conjugation of deformations

If `x` is a deformation of a frame then `conj ∘ x ∘ conj` is one of the conjugated frame, and the
operation respects equivalence.  So conjugation gives a map between the spaces of a frame and of
its conjugate.

## Main definitions

* `Kleinian.Teichmueller.Frame.conjugated`: the conjugated frame.
* `Kleinian.Teichmueller.Deformation.conjugated`: the conjugated deformation.
* `Kleinian.Teichmueller.Space.conjugation`: the map of classes.

## Main results

* `Kleinian.Teichmueller.exists_mk_sphereMoebius_conj`: conjugated transformations.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Gluing
  Kleinian.Uniformisation

namespace Kleinian.Teichmueller

/-- A Möbius transformation conjugated by complex conjugation is one. -/
theorem exists_mk_sphereMoebius_conj (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ∃ b, ∀ u, sphereMoebius b (conjSphere u) = conjSphere (sphereMoebius a u) := by
  induction a using QuotientGroup.induction_on with | _ g => ?_
  exact ⟨Matrix.SpecialLinearGroup.map (starRingEnd ℂ) g, fun u => by
    rw [sphereMoebius_mk, sphereMoebius_mk, conjSphere_moebiusAtInfinity_map]⟩

/-- The group of a frame conjugated by complex conjugation. -/
def Frame.conjugatedGroup (A : Frame) :
    Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) where
  carrier := {b | ∃ a ∈ A.group, ∀ u,
    sphereMoebius b (conjSphere u) = conjSphere (sphereMoebius a u)}
  one_mem' := ⟨1, A.group.one_mem, fun u => by simp⟩
  mul_mem' := fun {b b'} ⟨a, ha, h⟩ ⟨a', ha', h'⟩ => ⟨a * a', mul_mem ha ha', fun u => by
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h', h]⟩
  inv_mem' := fun {b} ⟨a, ha, h⟩ => ⟨a⁻¹, inv_mem ha, fun u => by
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, h, ← Equiv.Perm.mul_apply, ← map_mul,
      mul_inv_cancel, map_one, Equiv.Perm.one_apply]⟩

/-- Membership in the conjugated group. -/
theorem Frame.mem_conjugatedGroup {A : Frame}
    {b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} :
    b ∈ A.conjugatedGroup ↔
      ∃ a ∈ A.group, ∀ u, sphereMoebius b (conjSphere u) = conjSphere (sphereMoebius a u) :=
  Iff.rfl

/-- The group conjugated by complex conjugation, with the conjugated set. -/
def Frame.conjugated (A : Frame) : Frame where
  group := A.conjugatedGroup
  boundary := conjSphere ⁻¹' A.boundary
  zero_mem := by simpa [conjSphere_eq_map] using A.zero_mem
  one_mem := by simpa [conjSphere_eq_map] using A.one_mem
  infty_mem := by simpa [conjSphere_eq_map] using A.infty_mem
  mapsTo := fun b hb u hu => by
    obtain ⟨a, ha, h⟩ := Frame.mem_conjugatedGroup.1 hb
    have := h (conjSphere u)
    rw [conjSphere_conjSphere] at this
    rw [mem_preimage, this, conjSphere_conjSphere]
    exact A.mapsTo a ha _ hu

variable {A B : Frame} {x y : Deformation A} {d : ℝ}

/-- The deformation `conj ∘ x ∘ conj`. -/
def Deformation.conjugated (x : Deformation A) : Deformation A.conjugated where
  map := conjLIE.toHomeomorph.trans (x.map.trans conjLIE.toHomeomorph)
  exists_bound := x.exists_bound.imp fun _ h => ⟨h.1, isNormalisedQC_conj_conj h.2⟩
  exists_conjugates b hb := by
    obtain ⟨a, ha, hab⟩ := Frame.mem_conjugatedGroup.1 hb
    obtain ⟨c, hc⟩ := x.exists_conjugates a ha
    obtain ⟨c', hc'⟩ := exists_mk_sphereMoebius_conj c
    refine ⟨c', fun u => ?_⟩
    have e : ∀ v, (conjLIE.toHomeomorph.trans
        (x.map.trans conjLIE.toHomeomorph)).onePointCongr v =
          conjSphere (x.map.onePointCongr (conjSphere v)) := fun v => by
      induction v using OnePoint.rec <;> rfl
    have hu := hab (conjSphere u)
    rw [conjSphere_conjSphere] at hu
    rw [e, e, hu, conjSphere_conjSphere, hc, hc']

/-- The conjugated deformation on the sphere. -/
theorem Deformation.conjugated_apply (x : Deformation A) (u : OnePoint ℂ) :
    x.conjugated.map.onePointCongr u = conjSphere (x.map.onePointCongr (conjSphere u)) := by
  induction u using OnePoint.rec <;> rfl

/-- Conjugation respects equivalence. -/
theorem Deformation.conjugated_congr (h : x ≈ y) : x.conjugated ≈ y.conjugated := fun u hu => by
  have hu' : conjSphere u ∈ A.boundary := hu
  rw [Deformation.conjugated_apply, Deformation.conjugated_apply, h hu']

namespace Space

/-- The conjugated class. -/
def conjugation (v : Space A) : Space A.conjugated :=
  Quotient.map Deformation.conjugated (fun _ _ => Deformation.conjugated_congr) v

variable {m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

end Space

end Kleinian.Teichmueller
