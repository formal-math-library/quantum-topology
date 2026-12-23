import Canon.Lemmas.Checks.CharacterVariety.UniversalRings
import Canon.Lemmas.Links3.Proofs.CharacterVariety.RepresentationRing
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.RelatorIdeal
import Canon.Published2.RepresentationRing.Presentation

/-!
# The representation scheme of a group with one relator

For a group with one relator `r` some proofs in the library describe the representations in `SL₂` by
an ideal `Canon.CharacterVariety.Relator.relatorIdeal k r` of polynomials in the entries of the
matrices of the generators. The official ideal is defined for `SL_n` and any set of relators.

## Main results

* `Published3.Links.OneRelatorRing.relatorIdeal_eq_representationIdeal`: the ideals are equal.
* `Published3.Links.OneRelatorRing.representationRingEquiv_repRingEquiv`: the isomorphisms of the
  representation ring with the quotient by this ideal agree.
-/

open MvPolynomial
open scoped MatrixGroups

namespace Published3.Links.OneRelatorRing

open Canon.CharacterVariety.Relator Published3.CharacterVariety

section Ideal

variable (k : Type*) [Field k] {σ : Type*} (r : FreeGroup σ)

/-- **The ideal of the representations** of a group with one relator is the official one. -/
theorem relatorIdeal_eq_representationIdeal : relatorIdeal k r = representationIdeal k 2 {r} := by
  refine le_antisymm ?_ fun p hp => ?_
  · have h := relatorIdeal_le_ker (k := k) (lift_classMatrix (k := k) (n := 2) {r} rfl)
    refine h.trans (le_of_eq ?_)
    exact (congrArg RingHom.ker (evalAt_classMatrix (k := k) (n := 2) {r})).trans Ideal.mk_ker
  · let φ : EntryRing k σ →ₐ[k] EntryRing k σ ⧸ relatorIdeal k r := Ideal.Quotient.mkₐ k _
    have hφ : relatorIdeal k r ≤ RingHom.ker φ := le_of_eq Ideal.mk_ker.symm
    have h := evalAt_eq_zero (pointTuple φ ((detIdeal_le_relatorIdeal r).trans hφ))
      (by rintro _ rfl; exact lift_pointTuple_eq_one φ hφ) hp
    rw [show evalAt (pointTuple φ ((detIdeal_le_relatorIdeal r).trans hφ)) = φ from
      evalTuple_pointTuple φ _] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h

end Ideal

variable {σ : Type*} (r : FreeGroup σ)

/-- The representations of the group over the two quotients agree. -/
theorem map_quotientRepresentation (γ : PresentedGroup {r}) :
    Matrix.SpecialLinearGroup.map
      (Ideal.quotientEquivAlgOfEq ℂ (relatorIdeal_eq_representationIdeal ℂ r)).toAlgHom.toRingHom
      (quotientRepresentation r γ) = classRep (k := ℂ) (n := 2) {r} γ := by
  refine DFunLike.congr_fun (f := (Matrix.SpecialLinearGroup.map _).comp (quotientRepresentation r))
    (PresentedGroup.ext fun s => Subtype.ext ?_) γ
  rw [MonoidHom.comp_apply, quotientRepresentation, PresentedGroup.toGroup.of, classRep_of]
  rfl

/-- The official isomorphism for matrices of size two carries the universal matrices to the
representation by the classes of the generic matrices. -/
theorem map_presentationEquiv (γ : PresentedGroup {r}) (i j : Fin 2) :
    Published2.RepresentationRing.presentationEquiv ℂ 2 {r} (Checks.UniversalRings.repRingEquiv ℂ _
      (CharacterVariety.RepRing.univMatrix ℂ _ γ i j)) = (classRep (k := ℂ) {r} γ).1 i j :=
  aeval_X _ _

/-- **The representation ring** of a group with one relator: its isomorphism with the quotient by
the ideal of the representations is the official one. -/
theorem representationRingEquiv_repRingEquiv (x : CharacterVariety.RepRing ℂ (PresentedGroup {r})) :
    Ideal.quotientEquivAlgOfEq ℂ (relatorIdeal_eq_representationIdeal ℂ r)
      (Canon.CharacterVariety.Relator.representationRingEquiv r
        (CharacterVariety.repRingEquiv _ x)) =
      Published2.RepresentationRing.presentationEquiv ℂ 2 {r}
        (Checks.UniversalRings.repRingEquiv ℂ _ x) := by
  refine (congrArg _ (RepresentationRing.evalRepresentation_repRingEquiv _ x)).trans ?_
  refine DFunLike.congr_fun (f := (Ideal.quotientEquivAlgOfEq ℂ
    (relatorIdeal_eq_representationIdeal ℂ r)).toAlgHom.comp
      (CharacterVariety.RepRing.liftHom (quotientRepresentation r)))
    (g := ((Checks.UniversalRings.repRingEquiv ℂ _).trans
      (Published2.RepresentationRing.presentationEquiv ℂ 2 {r})).toAlgHom)
    (CharacterVariety.RepRing.algHom_ext_univMatrix _ _ fun γ => ?_) x
  have h := CharacterVariety.RepRing.map_liftHom_univMatrix (k := ℂ) (quotientRepresentation r) γ
  ext i j
  refine (congrArg _ (congrFun (congrFun h i) j)).trans ((Eq.trans ?_
    (map_presentationEquiv r γ i j).symm))
  exact congrFun (congrFun (congrArg Subtype.val (map_quotientRepresentation r γ)) i) j

end Published3.Links.OneRelatorRing
