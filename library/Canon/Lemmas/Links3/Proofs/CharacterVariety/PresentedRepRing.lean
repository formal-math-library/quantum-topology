/-
Trace identities and presented representation rings: the proofs' versions and the official ones.
-/
import Canon.Lemmas.CharacterVariety.FormalCovariants
import Canon.Lemmas.CharacterVariety.GroupSkeinPresented
import Canon.Lemmas.CharacterVariety.SurfaceGroup.PresentedRepRing
import Canon.Lemmas.Checks.CharacterVariety.UniversalRings
import Canon.Published2.RepresentationRing.Presentation
import Canon.Published3.CharacterVariety.TraceIdentity

/-!
# Trace identities and presented representation rings

The trace-like functions, the relations of pairs of elements in the skein algebra of a group, the
equations of the `SL₂` representations of a presented group and the isomorphism of their quotient
with the universal representation ring are the official ones.

## Main results

* `Published3.Links.RepresentationEquations.isTraceLike_iff`, `pairRelation_eq`
* `Published3.Links.RepresentationEquations.span_presentedRelations`, `presentedEquiv_eq`
-/

open MvPolynomial CharacterVariety

namespace Published3.Links.RepresentationEquations

/-- **Trace functions.**  A function on a group is trace-like exactly when it is an official `SL₂`
trace function. -/
theorem isTraceLike_iff {G T : Type*} [Group G] [CommRing T] {t : G → T} :
    FormalCovariants.IsTraceLike t ↔ IsTraceFunction t :=
  ⟨fun h => ⟨h.map_one, h.mul⟩, fun h => ⟨h.map_one, h.map_mul_map⟩⟩

/-- **Relations of the skein algebra of a group.**  The relation of a pair of elements is the
official one. -/
theorem pairRelation_eq {G : Type*} [Group G] (R : Type*) [CommRing R] (g h : G) :
    GroupSkeinAlgebra.pairRelation R (g, h) = GroupSkein.pairRelation R g h :=
  rfl

variable (R : Type*) [CommRing R] {σ : Type*} [DecidableEq σ] (rels : Set (FreeGroup σ))

/-- **Equations of representations.**  The equations of the `SL₂` representations of a presented
group generate the official ideal of the representation scheme. -/
theorem span_presentedRelations : Ideal.span (presentedRelations R rels) =
    Published3.CharacterVariety.representationIdeal R 2 rels := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun p hp => ?_
  · rintro _ (⟨s, rfl⟩ | ⟨r, hr, i, j, rfl⟩)
    · exact Ideal.subset_span (Or.inl ⟨s, rfl⟩)
    · exact Ideal.subset_span (Or.inr ⟨r.toWord, by rwa [FreeGroup.mk_toWord], i, j, rfl⟩)
  · have h := Published3.CharacterVariety.evalAt_eq_zero (RepRing.generatorClass R rels)
      (fun _ => RepRing.lift_generatorClass_eq_one R rels) hp
    rw [show Published3.CharacterVariety.evalAt (RepRing.generatorClass R rels) =
      Ideal.Quotient.mkₐ R _ from MvPolynomial.algHom_ext fun x => aeval_X _ x] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h

omit [DecidableEq σ] in
/-- The official isomorphism for matrices of size two carries the entries of the universal matrix of
a generator to the classes of the indeterminates. -/
theorem presentationEquiv_univMatrix (s : σ) (i j : Fin 2) :
    Published2.RepresentationRing.presentationEquiv R 2 rels (Checks.UniversalRings.repRingEquiv R _
      (RepRing.univMatrix R _ (PresentedGroup.of s) i j)) = Ideal.Quotient.mk _ (X (s, i, j)) :=
  (aeval_X _ _).trans (Published3.CharacterVariety.classRep_of_apply rels s i j)

/-- **The presented representation ring.**  The isomorphism of the universal representation ring
with the quotient by the equations is the official one. -/
theorem presentedEquiv_eq : RepRing.presentedEquiv R rels =
    ((Checks.UniversalRings.repRingEquiv R (PresentedGroup rels)).trans
      (Published2.RepresentationRing.presentationEquiv R 2 rels)).trans
        (Ideal.quotientEquivAlgOfEq R (span_presentedRelations R rels).symm) := by
  refine AlgEquiv.symm_bijective.injective (AlgEquiv.coe_toAlgHom_injective ?_)
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => ?_)
  have h := presentationEquiv_univMatrix R rels x.1 x.2.1 x.2.2
  generalize Checks.UniversalRings.repRingEquiv R (PresentedGroup rels) = e₁ at h ⊢
  generalize Published2.RepresentationRing.presentationEquiv R 2 rels = e₂ at h ⊢
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  have h1 : (RepRing.presentedEquiv R rels).symm (Ideal.Quotient.mk _ (X x)) =
      RepRing.univMatrix R _ (PresentedGroup.of x.1) x.2.1 x.2.2 := aeval_X _ x
  have h2 : (Ideal.quotientEquivAlgOfEq R (span_presentedRelations R rels).symm).symm
      (Ideal.Quotient.mk _ (X x)) = Ideal.Quotient.mk _ (X x) := rfl
  refine h1.trans (((AlgEquiv.symm_trans_apply _ _ _).trans ?_).symm)
  rw [h2, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply]
  exact h.symm

end Published3.Links.RepresentationEquations
