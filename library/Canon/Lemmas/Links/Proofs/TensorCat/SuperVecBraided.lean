import Canon.Lemmas.Links.Proofs.TensorCategory.FibreFunctorParity
import Canon.Published.TensorCategory.SuperVecToSVecBraided

/-!
# Graded vector spaces and super vector spaces: monoidal and braided structures

The two functors `TensorCat.VecG.toSVec` and `Published.TensorCategory.gradedToSVec` from the
complex vector spaces graded by `ℤ/2` to the representations of `ℤ/2` are equal. Here their monoidal
structures and their braided structures are compared.

## Main results

* `Published.Links.SuperVecBraided.toSVecCoreMonoidal_agrees`: the monoidal structures agree.
* `Published.Links.SuperVecBraided.toSVecBraided_agrees`: the braided structures agree.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

open Functor.LaxMonoidal (ε μ)

namespace Published.Links.SuperVecBraided

open TensorCategory

/-- **The monoidal structures agree.** For the trivial 3-cocycle, the isomorphism between the
functors `TensorCat.VecG.toSVec` and `Published.TensorCategory.gradedToSVec` that is the identity on
the underlying vector spaces is monoidal, for the structures `TensorCat.VecG.toSVecCoreMonoidal` and
`Published.TensorCategory.gradedToSVecMonoidal`. -/
theorem toSVecCoreMonoidal_agrees {ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ} (h : ω = 1) :
    letI := (VecG.toSVecCoreMonoidal (FibreFunctorParity.eq_one_iff.1 h)).toMonoidal
    letI := gradedToSVecMonoidal h
    NatTrans.IsMonoidal (GradedToSVec.iso ω).hom := by
  let _ := (VecG.toSVecCoreMonoidal (FibreFunctorParity.eq_one_iff.1 h)).toMonoidal
  let _ := gradedToSVecMonoidal h
  let _ := forgetGradingMonoidal h
  have hε : (ε (VecG.toSVec ω)).hom = ε (forgetGrading ℂ ω) := rfl
  have hε' : (ε (gradedToSVec ω)).hom = ε (forgetGrading ℂ ω) := rfl
  have hμ (X Y : VecG ℂ ω) : (μ (VecG.toSVec ω) X Y).hom = μ (forgetGrading ℂ ω) X Y := rfl
  have hμ' (X Y : VecG ℂ ω) : (μ (gradedToSVec ω) X Y).hom = μ (forgetGrading ℂ ω) X Y := rfl
  refine ⟨Action.Hom.ext ?_, fun X Y => Action.Hom.ext ?_⟩
  · rw [SVec.comp_hom, hε, hε', GradedToSVec.iso_hom_app_hom]
    exact Category.comp_id (ε (forgetGrading ℂ ω))
  · rw [SVec.comp_hom, SVec.comp_hom, MonoidalCategory.tensorHom_def, SVec.comp_hom,
      SVec.whiskerRight_hom, SVec.whiskerLeft_hom, hμ, hμ']
    simp only [GradedToSVec.iso_hom_app_hom]
    change _ = (𝟙 ((forgetGrading ℂ ω).obj X) ▷ (forgetGrading ℂ ω).obj Y ≫
      (forgetGrading ℂ ω).obj X ◁ 𝟙 ((forgetGrading ℂ ω).obj Y)) ≫ μ (forgetGrading ℂ ω) X Y
    rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact Category.comp_id (μ (forgetGrading ℂ ω) X Y)

/-- An abelian 3-cocycle on `ℤ/2` with trivial associator whose braiding is given by the Koszul
signs is the one that presents the super vector spaces. -/
theorem eq_sVecCocycle (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
    (hω : ∀ a b c, ζ.1.1 a b c = 1) (hc : ∀ a b, (ζ.1.2 a b : ℂ) = VecG.koszulSign a b) :
    ζ = VecG.sVecCocycle ℂ := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · funext a b c
    exact hω a b c
  · funext a b
    exact Units.ext ((hc a b).trans (VecG.sVecCocycle_braid_eq_koszulSign a b).symm)

/-- **The braided structures agree.** The braided structure `TensorCat.VecG.toSVecBraided` on the
functor `TensorCat.VecG.toSVec` is for an abelian 3-cocycle `ζ` with trivial associator and the
Koszul signs as braiding. There is one such cocycle, that of the super vector spaces, and for it the
isomorphism with the functor `Published.TensorCategory.superVecToSVec` that is the identity on the
underlying vector spaces is monoidal, for the monoidal structures that underlie
`TensorCat.VecG.toSVecBraided` and `Published.TensorCategory.superVecToSVec`. -/
theorem toSVecBraided_agrees (ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
    (hω : ∀ a b c, ζ.1.1 a b c = 1) (hc : ∀ a b, (ζ.1.2 a b : ℂ) = VecG.koszulSign a b) :
    ∃ h : VecG.sVecCocycle ℂ = ζ,
      letI := (VecG.toSVecBraided ζ hω hc).toMonoidal
      letI : (gradedToSVec (mulAbelianCocycles₃.toCocycle ζ)).Monoidal :=
        h ▸ superVecToSVec.2.1.toMonoidal
      NatTrans.IsMonoidal (GradedToSVec.iso (mulAbelianCocycles₃.toCocycle ζ)).hom := by
  obtain rfl := eq_sVecCocycle ζ hω hc
  exact ⟨rfl, toSVecCoreMonoidal_agrees rfl⟩

end Published.Links.SuperVecBraided
