import Canon.Lemmas.Alexander.MultiFox
import Canon.Published3.Alexander.FoxJacobian

/-!
# Fox matrices read in the group ring of a commutative group

`Alexander.multiMatrix r χ` is the matrix of the Fox derivatives of the relators `r i`, read in the
group ring of a commutative group `A` along a homomorphism `χ` from the free group to `A`. It is the
official Fox Jacobian matrix. When `χ` is trivial on the relators it factors through the
abelianisation of the presented group, and the matrix is the image of the official Alexander matrix
under the ring homomorphism induced by the factor. For the quotient map onto the abelianisation
itself the two matrices correspond under the isomorphism between the multiplicative and the additive
group ring.

## Main results

* `Published3.Links.FoxMatrix.multiMatrix_eq_foxJacobian`
* `Published3.Links.FoxMatrix.multiMatrix_comp`
* `Published3.Links.FoxMatrix.exists_multiMatrix_eq`
* `Published3.Links.FoxMatrix.multiMatrix_quotient`
-/

namespace Published3.Links.FoxMatrix

open Alexander

variable {α ι : Type*} {A : Type*} [AddCommGroup A] (r : ι → FreeGroup α)

/-- A homomorphism from the free group to a commutative group that is trivial on the relators
factors in exactly one way through the abelianisation of the presented group. -/
theorem existsUnique_comp_abelianization (χ : FreeGroup α →* Multiplicative A)
    (hχ : ∀ i, χ (r i) = 1) :
    ∃! ψ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative A,
      ψ.comp (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) = χ := by
  have hl : FreeGroup.lift (fun a => χ (FreeGroup.of a)) = χ := by
    ext a
    simp
  have h : ∀ x ∈ Set.range r, FreeGroup.lift (fun a => χ (FreeGroup.of a)) x = 1 := by
    rintro _ ⟨i, rfl⟩
    rw [hl, hχ]
  refine ⟨Abelianization.lift (PresentedGroup.toGroup h), ?_, fun ψ hψ => ?_⟩
  · ext a
    exact (Abelianization.lift_apply_of _ _).trans (PresentedGroup.toGroup.of h)
  · refine Abelianization.hom_ext _ _ (PresentedGroup.ext fun a => ?_)
    refine (DFunLike.congr_fun hψ (FreeGroup.of a)).trans ?_
    exact ((Abelianization.lift_apply_of _ _).trans (PresentedGroup.toGroup.of h)).symm

variable [DecidableEq α]

/-- The matrix is the official Fox Jacobian matrix, for every homomorphism. -/
theorem multiMatrix_eq_foxJacobian (χ : FreeGroup α →* Multiplicative A) :
    multiMatrix r χ = Published3.foxJacobian ((AddMonoidAlgebra.of ℤ A).comp χ) r :=
  rfl

/-- Along a homomorphism that factors through the abelianisation of the presented group, the matrix
is the image of the Alexander matrix under the ring homomorphism that the factor induces. -/
theorem multiMatrix_comp
    (ψ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative A) :
    multiMatrix r (ψ.comp (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) =
      (Alexander.matrix r).map (multiHom ψ) := by
  have h : multiHom (ψ.comp (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) =
      (multiHom ψ).comp (MonoidAlgebra.mapDomainRingHom ℤ
        (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) := by
    refine MonoidAlgebra.ringHom_ext (fun n => by simp [multiHom]) fun w => ?_
    simp [multiHom]
  funext i j
  exact DFunLike.congr_fun h (FreeGroup.foxDerivativeB j (MonoidAlgebra.of ℤ (FreeGroup α) (r i)))

/-- Along a homomorphism that is trivial on the relators, the matrix is the image of the Alexander
matrix under the ring homomorphism induced by the factor of the homomorphism through the
abelianisation of the presented group. -/
theorem exists_multiMatrix_eq (χ : FreeGroup α →* Multiplicative A) (hχ : ∀ i, χ (r i) = 1) :
    ∃ ψ : Abelianization (PresentedGroup (Set.range r)) →* Multiplicative A,
      ψ.comp (Abelianization.of.comp (PresentedGroup.mk (Set.range r))) = χ ∧
        multiMatrix r χ = (Alexander.matrix r).map (multiHom ψ) := by
  obtain ⟨ψ, rfl, -⟩ := existsUnique_comp_abelianization r χ hχ
  exact ⟨ψ, rfl, multiMatrix_comp r ψ⟩

/-- Read along the quotient map onto the abelianisation of the presented group, written additively,
the matrix corresponds to the Alexander matrix under the isomorphism of the group rings. -/
theorem multiMatrix_quotient :
    multiMatrix r ((MulEquiv.multiplicativeAdditive
        (Abelianization (PresentedGroup (Set.range r)))).symm.toMonoidHom.comp
          (Abelianization.of.comp (PresentedGroup.mk (Set.range r)))) =
      (Alexander.matrix r).map
        (MonoidAlgebra.toAdditive ℤ (Abelianization (PresentedGroup (Set.range r)))) := by
  have h : multiHom (MulEquiv.multiplicativeAdditive
      (Abelianization (PresentedGroup (Set.range r)))).symm.toMonoidHom =
      (MonoidAlgebra.toAdditive ℤ (Abelianization (PresentedGroup (Set.range r)))).toRingHom := by
    refine MonoidAlgebra.ringHom_ext (fun n => by simp [multiHom]) fun w => ?_
    simp [multiHom]
  refine (multiMatrix_comp r _).trans ?_
  rw [h]
  rfl

end Published3.Links.FoxMatrix
