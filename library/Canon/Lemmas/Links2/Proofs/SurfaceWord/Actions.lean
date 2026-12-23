/-
The actions of the mapping classes of a bordered surface, in the proofs and officially.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.InnerGroup
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticOrbits
import Canon.Lemmas.Links2.Proofs.SurfaceWord.Stabilizer
import Canon.Lemmas.Links2.SurfaceWord.SymplecticRep
import Canon.Published2.SurfaceWord.BoundaryPushing

/-!
# Pushing the boundary, and the action on homology

The mapping classes of the proofs that are conjugations modulo the surface word are those that push
the boundary circle around the capped surface, and the action of the proofs on the classes of loops
is the symplectic representation.

## Main results

* `Published2.Links.SurfaceWord.map_innerGroup`: the boundary-pushing subgroup.
* `Published2.Links.SurfaceWord.homologyHom_eq`: the action on homology.
-/

open Surface.Johnson (wordStabilizer)
open FiniteTypeFoundations.JohnsonKernel (innerGroup homologyHom wordClosure)
open scoped Matrix

namespace Published2.Links.SurfaceWord

open Published2.SurfaceWord

variable {g : ℕ}

/-- A mapping class pushes the boundary around the capped surface exactly when it is a conjugation
modulo the surface word. -/
theorem mem_boundaryPushing_iff {α : wordStabilizer g} :
    stabilizerEquiv g α ∈ boundaryPushing g ↔ α ∈ innerGroup g := by
  have key (w z : FreeGroup (Fin g ⊕ Fin g)) :
      MulAut.conj (QuotientGroup.mk w : SurfaceGroup g) (QuotientGroup.mk z) =
        toClosed g (stabilizerEquiv g α) (QuotientGroup.mk z) ↔
      (w * z * w⁻¹)⁻¹ * α.1 z ∈ wordClosure g :=
    QuotientGroup.eq (s := wordClosure g) (a := w * z * w⁻¹) (b := α.1 z)
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨w, fun z => (key w z).1 (DFunLike.congr_fun hx _)⟩
  · rintro ⟨w, hw⟩
    refine ⟨QuotientGroup.mk w, MulEquiv.ext fun y => ?_⟩
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective y
    exact (key w z).2 (hw z)

/-- **The boundary-pushing subgroup** is the group of the mapping classes that are conjugations
modulo the surface word, for every genus. -/
theorem map_innerGroup :
    (innerGroup g).map (stabilizerEquiv g).toMonoidHom = boundaryPushing g := by
  ext φ
  obtain ⟨α, rfl⟩ := (stabilizerEquiv g).surjective φ
  rw [mem_boundaryPushing_iff]
  exact Subgroup.mem_map_equiv.trans (by rw [MulEquiv.symm_apply_apply])

/-- The classes of loops agree. -/
private theorem homologyClass_mk (w : FreeGroup (Fin g ⊕ Fin g)) :
    (SurfaceGroup.homologyClass ℤ g (PresentedGroup.mk _ w)).toAdd =
      FiniteTypeFoundations.MoritaCore.cl w := by
  have h : (SurfaceGroup.homologyClass ℤ g).comp (PresentedGroup.mk _) =
      FreeGroup.lift fun a => Multiplicative.ofAdd (Pi.single a 1) :=
    FreeGroup.ext_hom _ _ fun a => by
      rw [FreeGroup.lift_apply_of]
      exact SurfaceGroup.homologyClass_of ℤ a
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h w)

/-- **The action on homology** of the proofs is the symplectic representation, for every genus. -/
theorem homologyHom_eq (α : wordStabilizer g) (v : Fin g ⊕ Fin g → ℤ) :
    homologyHom g α v = (symplecticRep g (stabilizerEquiv g α)).1 *ᵥ v := by
  rw [FiniteTypeFoundations.JohnsonKernel.homologyHom_apply]
  refine congrArg (· *ᵥ v) (Matrix.ext_of_mulVec_single fun a => ?_)
  have h := symplecticRep_mulVec (stabilizerEquiv g α) (FreeGroup.of a)
  rw [homologyClass_mk, homologyClass_mk, coe_stabilizerEquiv,
    FiniteTypeFoundations.MoritaCore.cl_apply, FiniteTypeFoundations.MoritaCore.cl_of] at h
  exact h.symm

end Published2.Links.SurfaceWord
