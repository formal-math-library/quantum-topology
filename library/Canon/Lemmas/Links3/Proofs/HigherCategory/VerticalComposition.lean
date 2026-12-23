/-
Vertical composition and identities of centred bimodules.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredComposite
import Canon.Lemmas.Links3.Proofs.HigherCategory.CenteredBimodule

/-!
# Vertical composition of centred bimodules

Centred bimodules between central algebras are composed by the balanced Deligne–Kelly product over
the middle algebra, and a central algebra is a centred bimodule over itself through its
half-braidings.  The proofs on the Morita theory of braided tensor categories have their own
versions of both.  They are the official ones along the correspondences of centred bimodules
`Published3.Links.centeredBimodEquiv` and `Published3.Links.centeredBimoduleEquiv`: the first is for
the official central algebras, the second for all central algebras of the proofs.

## Main definitions

* `Published3.Links.VerticalComposites.compositeEquiv` and
  `Published3.Links.VerticalComposites.verticalCompositionEquiv`: the presentations of a centred
  bimodule as the composite of two others correspond, with the same balanced functor.

## Main results

* `Published3.Links.VerticalComposites.regular_iso`: the half-braidings of a central algebra.
* `Published3.Links.VerticalComposites.centeredBimodEquiv_regular` and
  `Published3.Links.VerticalComposites.centeredBimoduleEquiv_regular`: the algebra as a centred
  bimodule over itself.
-/

universe w u

namespace Published3.Links.VerticalComposites

open CategoryTheory MonoidalCategory Canon.Bridge.PrTensorCells BraidedDualizability
  CenteredTransport
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

section Move

variable {k : Type w} [CommRing k] {A C D E M N P : Type*} [Category A] [MonoidalCategory A]
  [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [Category D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  [Category E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  [Category M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [Canon.BimoduleCategory k C D M]
  [Category N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N] [MonoidalRightAction E N]
  [Canon.BimoduleCategory k D E N]
  [Category P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P] [MonoidalRightAction E P]
  [Canon.BimoduleCategory k C E P]
  {F F' : A ⥤ Canon.DrinfeldCenter C} [F.Monoidal] [F'.Monoidal]
  {G G' : A ⥤ Canon.DrinfeldCenter D} [G.Monoidal] [G'.Monoidal]
  {H H' : A ⥤ Canon.DrinfeldCenter E} [H.Monoidal] [H'.Monoidal]

/-- A balanced functor carries centred structures if and only if it carries those moved along
isomorphisms of the central functors. -/
theorem carriesCentering_move_iff (T : Canon.BimoduleBalancedFunctor k C D E M N P)
    (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom] (ψ : G ≅ G') [NatTrans.IsMonoidal ψ.hom]
    (χ : H ≅ H') [NatTrans.IsMonoidal χ.hom] (η : Canon.CenteredStructure k F G M)
    (η' : Canon.CenteredStructure k G H N) (θ : Canon.CenteredStructure k F H P) :
    T.CarriesCentering (mapSource φ (mapTarget ψ η)) (mapSource ψ (mapTarget χ η'))
      (mapSource φ (mapTarget χ θ)) ↔ T.CarriesCentering η η' θ := by
  refine forall_congr' fun a => forall_congr' fun m => forall_congr' fun n => ?_
  have hψ : (ψ.hom.app a).f ≫ (ψ.inv.app a).f = 𝟙 _ := congrArg Center.Hom.f (ψ.hom_inv_id_app a)
  have : IsIso (φ.inv.app a).f :=
    inferInstanceAs (IsIso ((Canon.DrinfeldCenter.forget C).map (φ.inv.app a)))
  have : IsIso (χ.hom.app a).f :=
    inferInstanceAs (IsIso ((Canon.DrinfeldCenter.forget E).map (χ.hom.app a)))
  have hl := T.leftIso_naturality_left (φ.inv.app a).f m n
  have hr := T.rightIso_naturality_right m n (χ.hom.app a).f
  have hb := T.balance_naturality_middle m (ψ.hom.app a).f n
  simp only [mapSource_iso_hom, mapTarget_iso_hom, Category.assoc, Functor.map_comp,
    NatTrans.comp_app, hr, reassoc_of% hb]
  rw [← reassoc_of% hl, ← Functor.map_comp_assoc, ← MonoidalLeftAction.comp_actionHomLeft, hψ,
    MonoidalLeftAction.id_actionHomLeft, CategoryTheory.Functor.map_id, Category.id_comp,
    cancel_epi]
  simp only [← Category.assoc]
  rw [cancel_mono]

end Move

section Transport

variable {k : Type u} [Field k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T T' T'' : Canon.TensorCat.{u, u, u + 1} k}
  {s t : Canon.CentralStructure k A.carrier B.carrier T.carrier}
  {s' t' : Canon.CentralStructure k A.carrier B.carrier T'.carrier}
  {s'' t'' : Canon.CentralStructure k A.carrier B.carrier T''.carrier}
  (e : CentralStructureIso s t) (e' : CentralStructureIso s' t') (e'' : CentralStructureIso s'' t'')

/-- Vertical compositions move along isomorphisms of the central structures of the algebras. -/
noncomputable def moveVertical
    (M : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) ⟨T', s'⟩)
    (N : Canon.CenteredBimodule (⟨T', s'⟩ : Canon.CentralAlgebra A B) ⟨T'', s''⟩)
    (Q : Canon.CenteredBimodule (⟨T, s⟩ : Canon.CentralAlgebra A B) ⟨T'', s''⟩) :
    Canon.VerticalComposition M N Q ≃
      Canon.VerticalComposition (moveEquiv e e' M) (moveEquiv e' e'' N) (moveEquiv e e'' Q) :=
  have := e.leftIso_isMonoidal
  have := e'.leftIso_isMonoidal
  have := e''.leftIso_isMonoidal
  have := e.rightIso_isMonoidal
  have := e'.rightIso_isMonoidal
  have := e''.rightIso_isMonoidal
  { toFun := fun S =>
      { toBimoduleBalancedFunctor := S.toBimoduleBalancedFunctor
        universal := S.universal
        centeredLeft := (carriesCentering_move_iff _ e.leftIso e'.leftIso e''.leftIso _ _ _).2
          S.centeredLeft
        centeredRight := (carriesCentering_move_iff _ e.rightIso e'.rightIso e''.rightIso _ _ _).2
          S.centeredRight }
    invFun := fun S =>
      { toBimoduleBalancedFunctor := S.toBimoduleBalancedFunctor
        universal := S.universal
        centeredLeft := (carriesCentering_move_iff _ e.leftIso e'.leftIso e''.leftIso _ _ _).1
          S.centeredLeft
        centeredRight := (carriesCentering_move_iff _ e.rightIso e'.rightIso e''.rightIso _ _ _).1
          S.centeredRight }
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

end Transport

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  bimoduleCategory carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal
  rightFunctorMonoidal algLeftMonoidal algRightMonoidal

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k}

section Regular

variable {C : PrTensor.CentralAlg A B}

/-- The tensor product of a central algebra preserves finite colimits in the second factor. -/
theorem preservesFiniteColimits_tensorLeft (X : C.carrier) :
    Limits.PreservesFiniteColimits (tensorLeft X) :=
  preservesFiniteColimits_tensorLeft_tens C.toTensCat X

/-- The tensor product of a central algebra preserves finite colimits in the first factor. -/
theorem preservesFiniteColimits_tensorRight (X : C.carrier) :
    Limits.PreservesFiniteColimits (tensorRight X) :=
  preservesFiniteColimits_tensorRight_tens C.toTensCat X

attribute [local instance] preservesFiniteColimits_tensorLeft preservesFiniteColimits_tensorRight

/-- The monoidal structure of the central functor on pairs. -/
@[reducible]
noncomputable def functorMonoidal (C : PrTensor.CentralAlg A B) :
    Functor.Monoidal (D := Canon.DrinfeldCenter C.carrier) C.functor :=
  C.monoidal

attribute [local instance] functorMonoidal MonoidalCategory.selfLeftAction
  MonoidalCategory.selRightfAction Canon.BimoduleCategory.regular

/-- The centred structure of the central algebra `C` over itself is given by its half-braidings. -/
theorem regular_iso (p : A.carrier × B.bop.carrier) (m : C.carrier) :
    (Canon.CenteredStructure.regular k C.functor).iso p m =
      (PrTensor.CenteredBimod.regular C).centering p m :=
  rfl

end Regular

section Official

variable {C D E : PrTensor.CentralAlg A B}

/-- **Identities.** An official central algebra, as a centred bimodule over itself, corresponds to
the identity bimodule of the proofs. -/
theorem centeredBimodEquiv_regular :
    centeredBimodEquiv C C (PrTensor.CenteredBimod.regular C) = (alg C).identityBimodule :=
  rfl

variable {M : PrTensor.CenteredBimod C D} {N : PrTensor.CenteredBimod D E}
  {Q : PrTensor.CenteredBimod C E}
  (c : PrTensor.BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB)

/-- The formula for the centred structure at `m ⊠ n`, with the right lineator on either side. -/
theorem centering_comp_iff (p : A.carrier × B.bop.carrier) (m : M.carrier) (n : N.carrier) :
    (Q.centering p ((c.functor.functor.obj m).obj n)).hom ≫
        μᵣ (c.functor.functor.obj m) n (E.functor.obj p).1 =
      μₗ (c.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
        (c.functor.functor.map (M.centering p m).hom).app n ≫
          (c.functor.balancing m (D.functor.obj p).1 n).hom ≫
            (c.functor.functor.obj m).map (N.centering p n).hom ↔
    (Q.centering p ((c.functor.functor.obj m).obj n)).hom =
      μₗ (c.functor.functor.flip.obj n) (C.functor.obj p).1 m ≫
        (c.functor.functor.map (M.centering p m).hom).app n ≫
          (c.functor.balancing m (D.functor.obj p).1 n).hom ≫
            (c.functor.functor.obj m).map (N.centering p n).hom ≫
              δᵣ (c.functor.functor.obj m) n (E.functor.obj p).1 := by
  refine ((Functor.RightLinear.μᵣIso (c.functor.functor.obj m) n (E.functor.obj p).1).eq_comp_inv
    (g := (Q.centering p ((c.functor.functor.obj m).obj n)).hom)).symm.trans ?_
  simp only [Category.assoc]

/-- A presentation of a composite of bimodules is one of centred bimodules if and only if its
balanced functor carries the centred structures for both braided tensor categories. -/
theorem eq_ofBimodComposite_iff : Q = PrTensor.CenteredBimod.ofBimodComposite M N c ↔
    (bimodComposite c).CarriesCentering (centered M).centeredLeft (centered N).centeredLeft
        (centered Q).centeredLeft ∧
      (bimodComposite c).CarriesCentering (centered M).centeredRight (centered N).centeredRight
        (centered Q).centeredRight := by
  constructor
  · intro h
    have key := PrTensor.CenteredBimod.Composite.centering_eq ⟨c, h⟩
    exact ⟨fun a m n => (centering_comp_iff c (a, 𝟙_ B.bop.carrier) m n).2 (key _ m n),
      fun b m n => (centering_comp_iff c (𝟙_ A.carrier, b) m n).2 (key _ m n)⟩
  · rintro ⟨hl, hr⟩
    have key (p : A.carrier × B.bop.carrier)
        (h : ∀ m n, _ = _) : Q.centering p =
          (PrTensor.CenteredBimod.ofBimodComposite M N c).centering p :=
      (PrTensor.CenteredBimod.Composite.existsUnique_isCenteringExtension M N c p).choose_spec.2 _
        ⟨fun f => Q.actionHomRight_comp_centering p f,
          fun m n => (centering_comp_iff c p m n).1 (h m n)⟩
    exact centeredBimod_ext (P := Q.toBimodCatB) rfl rfl
      (fun a => heq_of_eq (key _ (hl a))) fun b => heq_of_eq (key _ (hr b))

variable (M N Q) in
/-- **Vertical composition** over official central algebras: a presentation of `Q` as the composite
of `M` and `N` is the same in both versions. -/
noncomputable def compositeEquiv : PrTensor.CenteredBimod.Composite M N Q ≃
    Canon.VerticalComposition (centeredBimodEquiv C D M) (centeredBimodEquiv D E N)
      (centeredBimodEquiv C E Q) where
  toFun c :=
    { toBimoduleBalancedFunctor := bimodComposite c.toComposite
      universal := isBalancedDeligneKellyProduct_bimodComposite c.toComposite
      centeredLeft := ((eq_ofBimodComposite_iff _).1 c.eq_ofBimodComposite).1
      centeredRight := ((eq_ofBimodComposite_iff _).1 c.eq_ofBimodComposite).2 }
  invFun T := ⟨bimodCompositeBack T.toBimoduleBalancedFunctor T.universal,
    (eq_ofBimodComposite_iff _).2 ⟨T.centeredLeft, T.centeredRight⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Official

section All

variable {Z W X : Canon.CentralAlgebra (br A) (br B)}

/-- **Identities.** A central algebra of the proofs, as a centred bimodule over itself, corresponds
to the identity bimodule. -/
theorem centeredBimoduleEquiv_regular :
    centeredBimoduleEquiv Z Z (PrTensor.CenteredBimod.regular (algBack Z)) = Z.identityBimodule :=
  Eq.trans (congrArg₂ (Canon.CenteredBimodule.mk _)
    (CenteredTransport.ext fun _ _ => (Category.assoc _ _ _).symm)
    (CenteredTransport.ext fun _ _ => (Category.assoc _ _ _).symm))
    (algBackIso Z).target_source_identityBimodule

/-- **Vertical composition** over any central algebras of the proofs: a presentation of `Y` as the
composite of `U` and `V` is the same in both versions. -/
noncomputable def verticalCompositionEquiv (U : PrTensor.CenteredBimod (algBack Z) (algBack W))
    (V : PrTensor.CenteredBimod (algBack W) (algBack X))
    (Y : PrTensor.CenteredBimod (algBack Z) (algBack X)) : PrTensor.CenteredBimod.Composite U V Y ≃
      Canon.VerticalComposition (centeredBimoduleEquiv Z W U) (centeredBimoduleEquiv W X V)
        (centeredBimoduleEquiv Z X Y) :=
  (compositeEquiv U V Y).trans (moveVertical (algBackIso Z) (algBackIso W) (algBackIso X) _ _ _)

end All

end Published3.Links.VerticalComposites
