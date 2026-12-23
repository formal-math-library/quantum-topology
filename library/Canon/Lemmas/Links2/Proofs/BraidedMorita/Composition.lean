/-
Composites of central algebras: the structure of the proofs and the official one.
-/
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositeBack
import Canon.BraidedDualizability.CentralAdjunction.Proofs.CompositionTransport
import Canon.BraidedDualizability.CentralAdjunction.Proofs.Pairing

/-!
# Composites of central algebras

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions.  A composite of two central algebras is their
relative tensor product over the middle braided category.  The proofs record it by a monoidal
functor on pairs with an isomorphism between the two images of the middle category,
`Canon.CentralAlgebraComposition`, the official structure `PrTensor.CentralAlg.Composite` by a
balanced functor with a monoidal structure.  The two are the same data.

## Main definitions and statements

* `Published2.Links.BraidedMorita.compositeEquiv`: the composites of official central algebras.
* `Published2.Links.BraidedMorita.compositionEquiv`: the composites of the central algebras of the
  proofs.
* `Published2.Links.BraidedMorita.compositionEquiv_functor`: the functor on pairs is kept.
-/

open CategoryTheory MonoidalCategory BraidedDualizability Canon.Bridge.PrTensorCells
open Functor.LaxMonoidal Functor.OplaxMonoidal
open PrTensor (BrTensCat CentralAlg)
open scoped CategoryTheory.Prod

universe u v₁ v₂ v₃ u₁ u₂ u₃

namespace Published2.Links.BraidedMorita

/-- Monoidal transformations of functors of pairs agree if they agree on the pairs with a unit. -/
theorem isMonoidal_ext_of_pairs {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {Y : Type u₂}
    [Category.{v₂} Y] [MonoidalCategory Y] {Z : Type u₃} [Category.{v₃} Z] [MonoidalCategory Z]
    {F G : X × Y ⥤ Z} [F.Monoidal] [G.Monoidal] {s t : F ⟶ G} (hs : NatTrans.IsMonoidal s)
    (ht : NatTrans.IsMonoidal t) (h₁ : ∀ x, s.app (x, 𝟙_ Y) = t.app (x, 𝟙_ Y))
    (h₂ : ∀ y, s.app (𝟙_ X, y) = t.app (𝟙_ X, y)) : s = t := by
  ext ⟨x, y⟩
  have h : s.app ((x, 𝟙_ Y) ⊗ (𝟙_ X, y)) = t.app ((x, 𝟙_ Y) ⊗ (𝟙_ X, y)) := by
    rw [← cancel_epi (μ F (x, 𝟙_ Y) (𝟙_ X, y)), hs.tensor, ht.tensor, h₁, h₂]
  let i : (x, 𝟙_ Y) ⊗ (𝟙_ X, y) ≅ (x, y) := Iso.prod (ρ_ x) (λ_ y)
  rw [← cancel_epi (F.map i.hom), s.naturality, t.naturality, h]

section Whisker

variable {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y] {Z : Type u₃}
  [Category.{v₃} Z] {F F' : X ⥤ Y} {i : F ≅ F'} {j : F' ≅ F} {G : Y ⥤ Z} {H : X ⥤ Z}

/-- Mutually inverse isomorphisms cancel under a functor, before an isomorphism. -/
theorem isoWhiskerRight_trans_trans (h : i ≪≫ j = Iso.refl F) (θ : F ⋙ G ≅ H) :
    Functor.isoWhiskerRight i G ≪≫ Functor.isoWhiskerRight j G ≪≫ θ = θ := by
  rw [← Iso.trans_assoc, ← Functor.isoWhiskerRight_trans, h]
  ext
  simp

/-- Mutually inverse isomorphisms cancel under a functor, after an isomorphism. -/
theorem trans_isoWhiskerRight_trans (h : i ≪≫ j = Iso.refl F) (θ : H ≅ F ⋙ G) :
    (θ ≪≫ Functor.isoWhiskerRight i G) ≪≫ Functor.isoWhiskerRight j G = θ := by
  rw [Iso.trans_assoc, ← Functor.isoWhiskerRight_trans, h]
  ext
  simp

end Whisker

section Transport

variable {k : Type u} [Field k] {A B E : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T : Canon.TensorCat.{u, u, u + 1} k}

section Forget

variable {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}
  (e : CentralStructureIso s t)

theorem rightForgetInv_symm : e.symm.rightForgetInv ≪≫ e.rightForgetInv = Iso.refl _ :=
  (Functor.isoWhiskerRight_trans _ _ _).symm.trans (by
    rw [CentralStructureIso.symm, Iso.symm_symm_eq, Iso.self_symm_id]; rfl)

theorem leftForget_symm : e.leftForget ≪≫ e.symm.leftForget = Iso.refl _ :=
  (Functor.isoWhiskerRight_trans _ _ _).symm.trans (by
    rw [CentralStructureIso.symm, Iso.self_symm_id]; rfl)

theorem rightForget_symm : e.rightForget ≪≫ e.symm.rightForget = Iso.refl _ :=
  (Functor.isoWhiskerRight_trans _ _ _).symm.trans (by
    rw [CentralStructureIso.symm, Iso.self_symm_id]; rfl)

end Forget

section Fst

variable {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}

/-- Moving the first factor of a composite forth and back changes nothing. -/
theorem compositionFst_symm (e : CentralStructureIso s t) {D : Canon.CentralAlgebra B E}
    {G : Canon.CentralAlgebra A E} (γ : Canon.CentralAlgebraComposition ⟨T, s⟩ D G) :
    e.symm.compositionFst (e.compositionFst γ) = γ := by
  obtain @⟨P, m, h₁, θ, h₂, h₃, l, h₄, h₅, r, h₆, h₇, h₈⟩ := γ
  unfold CentralStructureIso.compositionFst
  congr 1
  · exact isoWhiskerRight_trans_trans (rightForgetInv_symm e) θ
  · exact trans_isoWhiskerRight_trans (leftForget_symm e) l

/-- Composites along an isomorphism of the central structures of the first factor. -/
noncomputable def fstEquiv (e : CentralStructureIso s t) (D : Canon.CentralAlgebra B E)
    (G : Canon.CentralAlgebra A E) :
    Canon.CentralAlgebraComposition ⟨T, s⟩ D G ≃ Canon.CentralAlgebraComposition ⟨T, t⟩ D G where
  toFun := e.compositionFst
  invFun := e.symm.compositionFst
  left_inv := compositionFst_symm e
  right_inv := compositionFst_symm e.symm

end Fst

section Snd

variable {s t : Canon.CentralStructure k B.carrier E.carrier T.carrier}

/-- Moving the second factor of a composite forth and back changes nothing. -/
theorem compositionSnd_symm (e : CentralStructureIso s t) {C : Canon.CentralAlgebra A B}
    {G : Canon.CentralAlgebra A E} (γ : Canon.CentralAlgebraComposition C ⟨T, s⟩ G) :
    e.symm.compositionSnd (e.compositionSnd γ) = γ := by
  obtain @⟨P, m, h₁, θ, h₂, h₃, l, h₄, h₅, r, h₆, h₇, h₈⟩ := γ
  unfold CentralStructureIso.compositionSnd
  congr 1
  · exact trans_isoWhiskerRight_trans (leftForget_symm e) θ
  · exact trans_isoWhiskerRight_trans (rightForget_symm e) r

/-- Composites along an isomorphism of the central structures of the second factor. -/
noncomputable def sndEquiv (e : CentralStructureIso s t) (C : Canon.CentralAlgebra A B)
    (G : Canon.CentralAlgebra A E) :
    Canon.CentralAlgebraComposition C ⟨T, s⟩ G ≃ Canon.CentralAlgebraComposition C ⟨T, t⟩ G where
  toFun := e.compositionSnd
  invFun := e.symm.compositionSnd
  left_inv := compositionSnd_symm e
  right_inv := compositionSnd_symm e.symm

end Snd

section Target

variable {s t : Canon.CentralStructure k A.carrier E.carrier T.carrier}

/-- Moving a composite forth and back changes nothing. -/
theorem compositionTarget_symm (e : CentralStructureIso s t) {C : Canon.CentralAlgebra A B}
    {D : Canon.CentralAlgebra B E} (γ : Canon.CentralAlgebraComposition C D ⟨T, s⟩) :
    e.symm.compositionTarget (e.compositionTarget γ) = γ := by
  obtain @⟨P, m, h₁, θ, h₂, h₃, l, h₄, h₅, r, h₆, h₇, h₈⟩ := γ
  unfold CentralStructureIso.compositionTarget
  congr 1
  · exact (Iso.trans_assoc _ _ _).symm.trans
      ((congrArg (· ≪≫ l) (congrArg Iso.symm (leftForget_symm e))).trans (Iso.refl_trans l))
  · exact (Iso.trans_assoc _ _ _).symm.trans
      ((congrArg (· ≪≫ r) (rightForgetInv_symm e)).trans (Iso.refl_trans r))

/-- Composites along an isomorphism of their central structures. -/
noncomputable def compositeTargetEquiv (e : CentralStructureIso s t) (C : Canon.CentralAlgebra A B)
    (D : Canon.CentralAlgebra B E) :
    Canon.CentralAlgebraComposition C D ⟨T, s⟩ ≃ Canon.CentralAlgebraComposition C D ⟨T, t⟩ where
  toFun := e.compositionTarget
  invFun := e.symm.compositionTarget
  left_inv := compositionTarget_symm e
  right_inv := compositionTarget_symm e.symm

end Target

end Transport

attribute [local instance] endofunctorMonoidalCategory PrTensor.sectLMonoidal
  PrTensor.sectRMonoidal brBraided CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal projMonoidal

variable {k : Type u} [Field k] {A B E : BrTensCat k} {C : CentralAlg A B} {D : CentralAlg B E}
  {T : CentralAlg A E}

/-- Different official composites give different composites of the proofs. -/
theorem algComposition_injective :
    Function.Injective (algComposition : CentralAlg.Composite C D T → _) := by
  intro c c' H
  have hP : compositeProj c = compositeProj c' := congrArg (fun g => g.proj) H
  have hF : c.balanced.functor = c'.balanced.functor :=
    (Functor.curry_obj_uncurry_obj _).symm.trans
      ((congrArg Functor.curry.obj hP).trans (Functor.curry_obj_uncurry_obj _))
  clear hP
  have hβ := fun z b d => compositeMiddle_middleBalance c z b d
  have hβ' := fun z b d => compositeMiddle_middleBalance c' z b d
  have hm : ∀ z b d, HEq (Canon.middleBalance (compositeMiddle c) z b d).hom
      (Canon.middleBalance (compositeMiddle c') z b d).hom := fun z b d =>
    congr_arg_heq (fun g =>
      (Canon.middleBalance (middleOf (C := C) (D := D) (T := T) g) z b d).hom) H
  have hl : ∀ a, HEq ((compositeLeftIso c).hom.app a) ((compositeLeftIso c').hom.app a) :=
    fun a => congr_arg_heq (fun g => (leftIsoOf (C := C) (D := D) (T := T) g).hom.app a) H
  have hr : ∀ e, HEq ((compositeRightIso c).hom.app e) ((compositeRightIso c').hom.app e) :=
    fun e => congr_arg_heq (fun g => (rightIsoOf (C := C) (D := D) (T := T) g).hom.app e) H
  have hlc := compositeLeftIso_hom_app c
  have hlc' := compositeLeftIso_hom_app c'
  have hrc := compositeRightIso_hom_app c
  have hrc' := compositeRightIso_hom_app c'
  obtain @⟨⟨F, h₁, β, h₂, h₃, h₄⟩, h₅, m, h₆, h₇, ci, h₈, h₉⟩ := c
  obtain @⟨⟨F', h₁', β', h₂', h₃', h₄'⟩, h₅', m', h₆', h₇', ci', h₈', h₉'⟩ := c'
  change F = F' at hF
  subst hF
  obtain rfl : m = m' := eq_of_heq (Sigma.mk.inj (congrArg (fun g =>
    (⟨g.proj, g.monoidal⟩ : Σ P : C.carrier × D.carrier ⥤ T.carrier, P.Monoidal)) H)).2
  obtain rfl : β = β' := funext fun z => funext fun b => funext fun d => Iso.ext
    ((hβ z b d).symm.trans ((eq_of_heq (hm z b d)).trans (hβ' z b d)))
  obtain rfl : ci = ci' := by
    refine Iso.ext (isMonoidal_ext_of_pairs h₈ h₈' (fun a => ?_) fun e => ?_)
    · have h := (Iso.cancel_iso_hom_right _ _ ((Functor.uncurry.obj F).mapIso
        (Iso.prod (Iso.refl (C.left.obj a).1)
          (Functor.Monoidal.εIso (D.right ⋙ Center.forget D.carrier)).symm))).1
        ((hlc a).symm.trans ((eq_of_heq (hl a)).trans (hlc' a)))
      exact (Iso.inv_eq_inv (ci.app _) (ci'.app _)).1 h
    · have h := (Iso.cancel_iso_hom_right _ _ ((Functor.uncurry.obj F).mapIso
        (Iso.prod (Functor.Monoidal.εIso (C.left ⋙ Center.forget C.carrier)).symm
          (Iso.refl (D.right.obj e).1)))).1
        ((hrc e).symm.trans ((eq_of_heq (hr e)).trans (hrc' e)))
      exact (Iso.inv_eq_inv (ci.app _) (ci'.app _)).1 h
  rfl

/-- **Composites of official central algebras.**  For official central algebras `C`, `D` and `T`,
the official presentations of `T` as the composite of `C` and `D` are the presentations of the
proofs. -/
noncomputable def compositeEquiv :
    CentralAlg.Composite C D T ≃ Canon.CentralAlgebraComposition (alg C) (alg D) (alg T) where
  toFun := algComposition
  invFun := compositeBack
  left_inv _ := algComposition_injective (algComposition_compositeBack _)
  right_inv := algComposition_compositeBack

/-- **Composites of the central algebras of the proofs.**  For central algebras `Z`, `W` and `V` of
the proofs, the presentations of the proofs of `V` as the composite of `Z` and `W` are the official
ones. -/
noncomputable def compositionEquiv (Z : Canon.CentralAlgebra (br A) (br B))
    (W : Canon.CentralAlgebra (br B) (br E)) (V : Canon.CentralAlgebra (br A) (br E)) :
    Canon.CentralAlgebraComposition Z W V ≃
      CentralAlg.Composite (algBack Z) (algBack W) (algBack V) :=
  (fstEquiv (algBackIso Z) W V).symm.trans <|
    (sndEquiv (algBackIso W) (alg (algBack Z)) V).symm.trans <|
      (compositeTargetEquiv (algBackIso V) (alg (algBack Z)) (alg (algBack W))).symm.trans
        compositeEquiv.symm

/-- The official composite of a composite of the proofs has the same functor on pairs of objects. -/
theorem compositionEquiv_functor {Z : Canon.CentralAlgebra (br A) (br B)}
    {W : Canon.CentralAlgebra (br B) (br E)} {V : Canon.CentralAlgebra (br A) (br E)}
    (γ : Canon.CentralAlgebraComposition Z W V) :
    letI := (algBack Z).rightAction
    letI := (algBack W).leftAction
    (compositionEquiv Z W V γ).balanced.functor = Functor.curry.obj γ.proj :=
  rfl

end Published2.Links.BraidedMorita
