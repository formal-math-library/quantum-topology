import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.HigherFusion.GappedBoundary.Proofs.UnitNumbers
import Canon.Lemmas.FurtherProofs.TVRT.Proofs.CircleMultifusion

/-!
# The numbers at the unit of `Fus`

The unit of `Fus` is the fusion category of vector spaces.  So the endomorphisms of the identity of
its identity are the complex numbers, and their composition is the multiplication.

## Main results

* `HigherFusion.FusEmbedding.exists_mulEquiv_isNumber`: the isomorphism of monoids with the complex
  numbers that gives the number of an endomorphism.
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace FusionFieldTheory TensorCat
open FurtherProofs.TVRT MonoidalCategory

noncomputable section

namespace HigherFusion

universe v v' u u'

/-- Objects that correspond under an equivalence have isomorphic endomorphisms. -/
private theorem exists_mulEquiv_of_linked {𝒜 : Type u} {ℬ : Type u'} [Category.{v} 𝒜]
    [Category.{v'} ℬ] {a : 𝒜} {b : ℬ} {R : (a ⟶ a) → (b ⟶ b) → Prop} (h : Linked a b R) :
    ∃ e : End a ≃* End b, ∀ f g, R f g → e f = g := by
  obtain ⟨T, i, _, h⟩ := h
  refine ⟨(T.asEquivalence.fullyFaithfulFunctor.mulEquivEnd _).trans i.conj, fun f g hfg => ?_⟩
  exact (congrArg (i.inv ≫ ·) (h f g hfg)).trans (i.inv_hom_id_assoc _)

/-- The endomorphisms of the identity of the identity of a unit of the 3-category of finite tensor
categories are the complex numbers. -/
private theorem exists_linked_unit {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {x : (A.obj (1 : ℕ)).Obj}
    (hx : IsEquivalentObj (A.obj (1 : ℕ)) x (P.obj (FinTensorCat.vect ℂ))) :
    ∃ R, Linked (hoCat.mk (((A.obj (1 : ℕ)).homSpace x x).idHom ((A.obj (1 : ℕ)).idHom x)))
      (FGModuleCat.of ℂ ℂ) R := by
  let S := FinBimodCat.regular (FinTensorCat.vect ℂ)
  have hc := P.complete
  obtain ⟨γ, h₀, h₁⟩ := Core.exists_pathUple_obj hc hx
  have hX := isCompleteNFoldSegal_homSpace (Core.isCompleteNFoldSegal_pathUple hc) γ γ
  have k (i : Fin 2) {x : (A.obj (1 : ℕ)).Obj} (h : objMap (pathUple.ev _ i) γ = x) :=
    Core.isEquivalence_map_homSpaceMapOfEq hX (isCompleteNFoldSegal_homSpace hc x x)
      (Core.isWeakEquivalence_homSpaceMapOfEq_ev hc i h h) (objMap_homSpaceMapOfEq_idHom _ h)
        (objMap_homSpaceMapOfEq_idHom _ h)
  have l₁ := linked_of_corresponds _ _ (k 0 h₀) (k 1 h₁)
  have hY := isCompleteNFoldSegal_oneHom P (FinTensorCat.vect ℂ) (FinTensorCat.vect ℂ)
  obtain ⟨δ, k₀, k₁⟩ := Core.exists_pathUple_obj hY (P.one_regular (FinTensorCat.vect ℂ))
  have l₂ := (linked_of_corresponds k₀ k₁ (isEquivalence_map_pathUple_ev hY 0 k₀)
    (isEquivalence_map_pathUple_ev hY 1 k₁)).symm
  have := isEquivalence_threeFunctor P S S
  have := isEquivalence_evalUnit_vect (k := ℂ) S
  obtain ⟨i⟩ := HoCatSanity.nonempty_hoCat_iso_of_isEquivalentObj (P.two_id S)
  exact ⟨_, (l₁.trans l₂).trans ((Linked.of_functor (threeFunctor P S S) i).symm.trans
    (Linked.of_functor (evalUnit S) (Iso.refl _)))⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **The endomorphisms of the identity of the identity of the unit of `Fus` are the complex
numbers**, with their multiplication: `E.IsNumber z ℓ` says that `ℓ` is the number `z` under this
isomorphism. -/
theorem FusEmbedding.exists_mulEquiv_isNumber (b : (E.model.obj (0 : ℕ)).Obj) :
    ∃ e : End (hoCat.mk (((E.model.obj (1 : ℕ)).homSpace _ _).idHom
        ((E.model.obj (1 : ℕ)).idHom (gammaBase E.model b (1 : ℕ))))) ≃* ℂ,
      ∀ ℓ z, E.IsNumber z ℓ ↔ e (hoCat.homMk ℓ) = z := by
  let v := gammaBase E.model b (1 : ℕ)
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  -- the monoid of endomorphisms is that of the complex numbers
  have hv : IsEquivalentObj (E.tc.obj (1 : ℕ)) (objMap τ v) (E.pres.obj (FinTensorCat.vect ℂ)) := by
    obtain ⟨-, e', he'⟩ := E.pres.obj_vect
    exact isEquivalentObj_trans_of_isCompleteNFoldSegal E.pres.complete
      (objMap_app_gammaBase (E.toFus ≫ fusGamma.ι E.pres) b (1 : ℕ) ▸
        isEquivalentObj_unit_image E.pres.monoidal _ e') he'
  obtain ⟨S, hS⟩ := exists_linked_unit E.pres hv
  have lτ := linked_of_map (homSpaceMap τ v v) (objMap_homSpaceMap_idHom τ v)
    (E.isEquivalence_twoHomMap_tc (x := v) (y := v) rfl rfl (objMap_homSpaceMapOfEq_idHom τ rfl)
      (objMap_homSpaceMapOfEq_idHom τ rfl))
  obtain ⟨e₁, -⟩ := exists_mulEquiv_of_linked (lτ.trans hS)
  -- numbers are multiples of the identity in a linear category
  obtain ⟨M, m, R, hm, hR⟩ := exists_linked_fus E b
  obtain ⟨e₂, h₂⟩ := exists_mulEquiv_of_linked hm
  have : IsLocallyFinite ℂ M.carrier := M.isFiniteAbelian.toIsLocallyFinite
  have : Module.Finite ℂ (End m) := IsLocallyFinite.finite_hom (k := ℂ) m m
  let β := RingEquiv.ofBijective _ bijective_algebraMap_line
  have : IsDomain (End m) := (e₂.trans (e₁.trans β.symm.toMulEquiv)).isDomain ℂ
  let α := RingEquiv.ofBijective (algebraMap ℂ (End m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e := e₂.symm.trans α.symm.toMulEquiv
  have key : ∀ ℓ z, E.IsNumber z ℓ → e (hoCat.homMk ℓ) = z := fun ℓ z h =>
    α.symm_apply_eq.2 (e₂.symm_apply_eq.2 (h₂ _ _ (hR z ℓ h)).symm)
  refine ⟨e, fun ℓ z => ⟨key ℓ z, fun hz => ?_⟩⟩
  -- some endomorphism is the number `z`
  let u := objMap (E.incl.app (1 : ℕ)) v
  obtain ⟨e₃, h₃⟩ := exists_mulEquiv_of_linked (linked_of_map
    (homSpaceMap (E.incl.app (1 : ℕ)) v v) (objMap_homSpaceMap_idHom (E.incl.app (1 : ℕ)) v)
    (isEquivalence_map_of_isDwyerKanEquivalence _ ((E.model_complete.2 (1 : ℕ)).1.homSpace _ _)
      ((E.part_complete.2 (1 : ℕ)).1.homSpace _ _) _ ((E.fullyFaithful v v).2 _ _)))
  obtain ⟨θ, hθ⟩ := FurtherProofs.TVRT.exists_isScalarMultiple E z
    (𝟙 (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u u).idHom ((E.part.obj (1 : ℕ)).idHom u))))
  obtain ⟨ℓ', hℓ'⟩ := exists_homMk_eq (isCompleteNFoldSegal_homSpace
    (isCompleteNFoldSegal_homSpace (E.model_complete.2 (1 : ℕ)) v v) _ _) (e₃.symm θ)
  have hn : E.IsNumber z ℓ' := by
    have h := h₃ _ _ ⟨ℓ', rfl, rfl⟩
    rw [hℓ', e₃.apply_symm_apply] at h
    exact (congrArg (E.IsScalar z) h).mp hθ
  have hl : hoCat.homMk ℓ = hoCat.homMk ℓ' := e.injective (hz.trans (key ℓ' z hn).symm)
  have h := (h₃ _ _ ⟨ℓ, rfl, rfl⟩).symm.trans ((congrArg e₃ hl).trans (h₃ _ _ ⟨ℓ', rfl, rfl⟩))
  exact (congrArg (E.IsScalar z) h).mpr hn

end HigherFusion
