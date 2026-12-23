import Canon.Lemmas.Links2.Proofs.CharacterVariety.UniversalRepresentation
import Canon.Lemmas.Port.CharacterVariety.SurfaceRelator.RelatorIdeal
import Canon.Published2.RepresentationRing.Presentation

/-!
# The representation ring of a one-relator group in coordinates

The proofs describe the universal `SL₂` representation ring of a group with one relator by the
entries of one matrix for every generator.  The ideals of the equations, the generic tuple of
matrices and the isomorphism with the representation ring are the official ones of a presented
group, for matrices of size two and a single relator.

## Main results

* `detIdeal_eq`, `map_genericTuple`: the equations `det = 1` and the generic matrices are those of
  the presentation without relators.
* `relatorIdeal_eq`: the ideals of the representations.
* `representationRingEquiv_trans`: the isomorphisms with the universal representation ring.
-/

open Port.CharacterVariety Published3.CharacterVariety
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.CharacterVariety

variable {k : Type*} [Field k] {σ : Type*}

/-- **The equations `det = 1`** generate the official ideal of the presentation without relators. -/
theorem detIdeal_eq : Relator.detIdeal k σ = representationIdeal k 2 (∅ : Set (FreeGroup σ)) := by
  refine congrArg Ideal.span (Set.ext fun p => ?_)
  simp [generatorMatrix, Relator.entryMatrix, eq_comm]

/-- **The generic tuples are equal**, when the two quotients are identified. -/
theorem map_genericTuple (i : σ) : Matrix.SpecialLinearGroup.map
    (Ideal.quotientEquivAlgOfEq k (detIdeal_eq (k := k) (σ := σ))).toAlgHom.toRingHom
      (Relator.genericTuple k i) = classMatrix ∅ i :=
  rfl

/-- **The ideals of the representations of a one-relator group are equal.**  The proofs add chosen
representatives of the entries of the relator matrix to the equations `det = 1`. -/
theorem relatorIdeal_eq (r : FreeGroup σ) :
    Relator.relatorIdeal k r = representationIdeal k 2 {r} := by
  refine le_antisymm ?_ fun p hp => ?_
  · have h := Relator.relatorIdeal_le_ker (k := k) (lift_classMatrix (k := k) (n := 2) {r} rfl)
    refine h.trans (le_of_eq ?_)
    exact (congrArg RingHom.ker (evalAt_classMatrix (k := k) (n := 2) {r})).trans Ideal.mk_ker
  · let φ : Relator.EntryRing k σ →ₐ[k] Relator.EntryRing k σ ⧸ Relator.relatorIdeal k r :=
      Ideal.Quotient.mkₐ k _
    have hφ : Relator.relatorIdeal k r ≤ RingHom.ker φ := le_of_eq Ideal.mk_ker.symm
    have h := evalAt_eq_zero (Relator.pointTuple φ ((Relator.detIdeal_le_relatorIdeal r).trans hφ))
      (by rintro _ rfl; exact Relator.lift_pointTuple_eq_one φ hφ) hp
    rw [show evalAt (Relator.pointTuple φ ((Relator.detIdeal_le_relatorIdeal r).trans hφ)) = φ from
      Relator.evalTuple_pointTuple φ _] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h

/-- **The isomorphisms with the universal representation ring agree**, for every one-relator group,
when the universal representation rings and the ideals of the representations are identified. -/
theorem representationRingEquiv_trans (r : FreeGroup σ)
    (e : representationRing (PresentedGroup {r}) ≃ₐ[ℂ] Skein.SLRepRing ℂ 2 (PresentedGroup {r}))
    (he : ∀ g, Matrix.SpecialLinearGroup.map (e : _ →+* Skein.SLRepRing ℂ 2 (PresentedGroup {r}))
      (universalRepresentation _ g) = Skein.universalRep ℂ 2 _ g) :
    (Relator.representationRingEquiv r).trans (Ideal.quotientEquivAlgOfEq ℂ (relatorIdeal_eq r)) =
      e.trans (RepresentationRing.presentationEquiv ℂ 2 {r}) := by
  refine AlgEquiv.coe_toAlgHom_injective (Ideal.Quotient.algHom_ext _
    (MvPolynomial.algHom_ext fun ⟨g, a, b⟩ => ?_))
  let q : (Relator.EntryRing ℂ σ ⧸ Relator.relatorIdeal ℂ r) ≃ₐ[ℂ]
      MvPolynomial (σ × Fin 2 × Fin 2) ℂ ⧸ representationIdeal ℂ 2 {r} :=
    Ideal.quotientEquivAlgOfEq ℂ (relatorIdeal_eq r)
  have h : (Matrix.SpecialLinearGroup.map q.toRingEquiv.toRingHom).comp
      (Relator.quotientRepresentation r) = classRep (k := ℂ) {r} :=
    PresentedGroup.ext fun i => by
      ext a b
      rw [classRep_of_apply, MonoidHom.comp_apply, Relator.quotientRepresentation,
        PresentedGroup.toGroup.of]
      rfl
  have h1 := congrFun (congrFun (congrArg Subtype.val (DFunLike.congr_fun h g)) a) b
  have h2 : q (Relator.representationRingEquiv r (universalMatrix _ g a b)) =
      (classRep (k := ℂ) {r} g).1 a b :=
    (congrArg q (evalRepresentation_universalMatrix _ g a b)).trans h1
  have h3 : RepresentationRing.presentationEquiv ℂ 2 {r} ((Skein.universalRep ℂ 2 _ g).1 a b) =
      (classRep (k := ℂ) {r} g).1 a b :=
    MvPolynomial.aeval_X _ _
  exact h2.trans (h3.symm.trans
    (congrArg _ (congrFun (congrFun (congrArg Subtype.val (he g)) a) b).symm))

end Published2.Links.CharacterVariety
