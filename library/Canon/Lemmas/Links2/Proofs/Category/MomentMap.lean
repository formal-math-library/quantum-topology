import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MomentMap
import Canon.Lemmas.Links2.Proofs.Category.CoendAlgebra
import Canon.Lemmas.Links2.Proofs.Category.ModuleSides

/-!
# The moment map of an object of a braided module category

The proofs define the quantum moment map of an object `N` of a braided module category for left
actions, with any algebra of internal endomorphisms of `N`. The official moment map lives on right
module categories, with the chosen algebra of internal endomorphisms. Left and right braided module
categories correspond one to one (`Published2.Links.Category.bijective_leftActionOfRight`,
`Published2.Links.Category.bijective_loopsOfRight`), and along this correspondence the two notions
agree.

## Main statements

* `Published2.Links.Category.isEndomorphismMomentMap_iff`
-/

universe v u u'

open CategoryTheory MonoidalCategory
open FactorizationHomology.Bridge

noncomputable section

namespace Published2.Links.Category

section Left

open MonoidalLeftAction

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] [Canon.BraidedModuleCategory A M]
  {N : M}

/-- An algebra map is the moment map of `N` as soon as it becomes one along an isomorphism of
algebras. -/
theorem isEndomorphismMomentMap_of_comp_iso {F : Canon.CoendAlgebra A} {C C' : Mon A} (φ : C ≅ C')
    {f : F.toMon ⟶ C} (h : Canon.IsEndomorphismMomentMap N C' F (f ≫ φ.hom)) :
    Canon.IsEndomorphismMomentMap N C F f := by
  obtain ⟨e, ⟨hη, hμ⟩, hf⟩ := h
  let ψ : C.X ≅ C'.X := (Mon.forget A).mapIso φ
  have hev : Canon.internalEval (e.ofIsoObj ψ) = φ.hom.hom ⊵ₗ N ≫ Canon.internalEval e := by
    rw [← Canon.homEquiv_eq_internalEval]
    exact congrArg e.homEquiv (Category.id_comp _)
  refine ⟨e.ofIsoObj ψ, ⟨?_, ?_⟩, fun V _ => ?_⟩
  · rw [hev, ← comp_actionHomLeft_assoc, IsMonHom.one_hom φ.hom.hom, hη]
  · rw [hev, ← comp_actionHomLeft_assoc, IsMonHom.mul_hom φ.hom.hom, comp_actionHomLeft_assoc, hμ]
    simp [tensorHom_def', action_exchange_assoc]
  · rw [hev, ← comp_actionHomLeft_assoc, Category.assoc]
    exact hf V

end Left

open MonoidalRightAction

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalRightAction A M] (E : TensorCat.BraidedModuleCategory A M)
  (N : M) [(actionLeft A N).IsLeftAdjoint]

/-- **The moment maps agree.** Let `N` be an object of a braided module category on which acting has
a right adjoint. An algebra map `f` from the coend algebra to an algebra `C` is the moment map of
`N` in the proofs exactly when some isomorphism of `C` with the braided opposite of the official
algebra of internal endomorphisms of `N` carries `f` to the official moment map of `N`. The braided
opposite appears as the left action multiplies internal endomorphisms in the other order. -/
theorem isEndomorphismMomentMap_iff (F : Canon.CoendAlgebra A) {C : Mon A} (f : F.toMon ⟶ C) :
    letI := leftActionOfRight A M
    letI := loopsOfRight E
    Canon.IsEndomorphismMomentMap N C F f ↔
      ∃ φ : C ≅ Mon.braidedOpposite (internalEnd N),
        IsMomentMap (toCoendAlgebra F) N E.aut (f.hom ≫ φ.hom.hom) := by
  let := leftActionOfRight A M
  let := loopsOfRight E
  constructor
  · intro h
    obtain ⟨ρ, h', hρ⟩ := Canon.InternalEnd.exists_momentMap (adjunctionOfRight (A := A) N) F
    obtain ⟨φ, rfl⟩ := h.exists_iso h'
    refine ⟨φ ≪≫ algIsoBraidedOpposite N, ?_⟩
    refine (isMomentMap_iff E N (toCoendAlgebra F)
      (f ≫ φ.hom ≫ (algIsoBraidedOpposite N).hom)).2 fun V _ => ?_
    exact (congrArg (fun g => N ⊴ᵣ (F.ι V ≫ f.hom ≫ g) ≫ internalHomEv N N)
      (hom_comp_algIsoBraidedOpposite N φ.hom)).trans (hρ V)
  · rintro ⟨φ, h⟩
    have h' := (isMomentMap_iff E N (toCoendAlgebra F) (f ≫ φ.hom)).1 h
    refine isEndomorphismMomentMap_of_comp_iso (φ ≪≫ (algIsoBraidedOpposite N).symm)
      ⟨Canon.InternalEnd.representableBy _, Canon.InternalEnd.isCompositionRep_representableBy _,
        fun V _ => ?_⟩
    rw [Canon.InternalEnd.internalEval_representableBy]
    refine Eq.trans ?_ ((h' V).trans ?_)
    · exact congrArg (fun g => N ⊴ᵣ (F.ι V ≫ f.hom ≫ g) ≫ internalHomEv N N)
        (Category.comp_id φ.hom.hom)
    · simp only [Canon.loopContraction, Canon.whiskeredLoop, Category.assoc]

end Published2.Links.Category
