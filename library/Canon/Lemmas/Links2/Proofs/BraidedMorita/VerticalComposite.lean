/-
Vertical composites of centred bimodule categories: the structure of the proofs and the official
one.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredComposite
import Canon.BraidedDualizability.Invertible.Proofs.Morita
import Canon.BraidedDualizability.RigidBrTens.Proofs.LeftAdjoint
import Canon.Lemmas.Links2.Proofs.BraidedMorita.Centered

/-!
# Vertical composites of centred bimodule categories

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions. A vertical composite of two centred bimodule
categories is their relative tensor product over the middle algebra, with the centred structure
built from the two. The proofs record it by a balanced functor that carries the centred structures,
for each of the two braided tensor categories, `Canon.VerticalComposition`; the official structure
`PrTensor.CenteredBimod.Composite` asks that the target is the relative tensor product with the one
centred structure that extends the formula on pairs. The two are the same data.

In particular the composite of the dual of `M` with `L` of the proofs,
`BraidedDualizability.dualComposition`, is an official composite, with value the module functors
from `M` to `L`; it sends `φ` and `l` to `m ↦ φ m ⊙ l`.

## Main definitions and statements

* `Published2.Links.BraidedMorita.verticalEquiv`: vertical composites.
* `Published2.Links.BraidedMorita.verticalEquiv_functor`: the functor on pairs is kept.
* `Published2.Links.BraidedMorita.verticalEquiv_dualComposition`: the composite of the dual.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open BraidedDualizability Canon.Bridge.PrTensorCells

universe u

namespace Published2.Links.BraidedMorita

section Structures

variable {k : Type u} [Field k] {A : Type*} [Category A] [MonoidalCategory A]
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type*} [Category D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {E : Type*} [Category E] [MonoidalCategory E] [Preadditive E] [Linear k E]
  {F F' : A ⥤ Canon.DrinfeldCenter C} [F.Monoidal] [F'.Monoidal]
  {G G' : A ⥤ Canon.DrinfeldCenter D} [G.Monoidal] [G'.Monoidal]
  {H H' : A ⥤ Canon.DrinfeldCenter E} [H.Monoidal] [H'.Monoidal]
  {M : Type*} [Category M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [Canon.BimoduleCategory k C D M]
  {N : Type*} [Category N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  [MonoidalRightAction E N] [Canon.BimoduleCategory k D E N]
  {P : Type*} [Category P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P]
  [MonoidalRightAction E P] [Canon.BimoduleCategory k C E P]
  {T : Canon.BimoduleBalancedFunctor k C D E M N P} {η : Canon.CenteredStructure k F G M}
  {η' : Canon.CenteredStructure k G H N} {θ : Canon.CenteredStructure k F H P}

/-- Replacing both central functors of a centred structure by isomorphic ones and going back changes
nothing. -/
theorem mapTarget_symm_mapSource_symm (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    [NatTrans.IsMonoidal φ.symm.hom] (ψ : G ≅ G') [NatTrans.IsMonoidal ψ.hom]
    [NatTrans.IsMonoidal ψ.symm.hom] (η : Canon.CenteredStructure k F G M) :
    CenteredTransport.mapTarget ψ.symm (CenteredTransport.mapSource φ.symm
      (CenteredTransport.mapTarget ψ (CenteredTransport.mapSource φ η))) = η := by
  refine Eq.trans (CenteredTransport.ext fun a m => ?_)
    ((AdjointOne.mapTarget_symm_mapTarget ψ _).trans (mapSource_symm_mapSource φ η))
  simp only [CenteredTransport.mapTarget_iso_hom, CenteredTransport.mapSource_iso_hom,
    Category.assoc]

/-- A balanced functor carries centred structures exactly when it does so after the three central
functors are replaced by isomorphic ones. -/
theorem carriesCentering_map_iff (φ : F ≅ F') [NatTrans.IsMonoidal φ.hom]
    [NatTrans.IsMonoidal φ.symm.hom] (ψ : G ≅ G') [NatTrans.IsMonoidal ψ.hom]
    [NatTrans.IsMonoidal ψ.symm.hom] (χ : H ≅ H') [NatTrans.IsMonoidal χ.hom]
    [NatTrans.IsMonoidal χ.symm.hom] :
    T.CarriesCentering (CenteredTransport.mapTarget ψ (CenteredTransport.mapSource φ η))
        (CenteredTransport.mapTarget χ (CenteredTransport.mapSource ψ η'))
        (CenteredTransport.mapTarget χ (CenteredTransport.mapSource φ θ)) ↔
      T.CarriesCentering η η' θ := by
  refine ⟨fun h => ?_, fun h => CenteredTransport.carriesCentering_mapTarget χ
    (CenteredTransport.carriesCentering_middle ψ
      (CenteredTransport.carriesCentering_mapSource φ h))⟩
  simpa only [mapTarget_symm_mapSource_symm] using
    CenteredTransport.carriesCentering_mapTarget χ.symm
      (CenteredTransport.carriesCentering_middle ψ.symm
        (CenteredTransport.carriesCentering_mapSource φ.symm h))

end Structures

section Transport

variable {k : Type u} [Field k] {A B : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {T₁ T₂ T₃ : Canon.TensorCat.{u, u, u + 1} k}
  {s₁ t₁ : Canon.CentralStructure k A.carrier B.carrier T₁.carrier}
  {s₂ t₂ : Canon.CentralStructure k A.carrier B.carrier T₂.carrier}
  {s₃ t₃ : Canon.CentralStructure k A.carrier B.carrier T₃.carrier}
  {M : Canon.CenteredBimodule (⟨T₁, s₁⟩ : Canon.CentralAlgebra A B) ⟨T₂, s₂⟩}
  {N : Canon.CenteredBimodule (⟨T₂, s₂⟩ : Canon.CentralAlgebra A B) ⟨T₃, s₃⟩}
  {P : Canon.CenteredBimodule (⟨T₁, s₁⟩ : Canon.CentralAlgebra A B) ⟨T₃, s₃⟩}

/-- A balanced functor carries the centred structures for the first braided category exactly when it
does so after the central structures of the algebras are replaced by isomorphic ones. -/
theorem carriesCentering_left_iff (e₁ : CentralStructureIso s₁ t₁) (e₂ : CentralStructureIso s₂ t₂)
    (e₃ : CentralStructureIso s₃ t₃)
    {T : Canon.BimoduleBalancedFunctor k T₁.carrier T₂.carrier T₃.carrier M.carrier N.carrier
      P.carrier} :
    T.CarriesCentering (e₂.target (e₁.source M)).centeredLeft
        (e₃.target (e₂.source N)).centeredLeft (e₃.target (e₁.source P)).centeredLeft ↔
      T.CarriesCentering M.centeredLeft N.centeredLeft P.centeredLeft :=
  have : NatTrans.IsMonoidal e₁.leftIso.symm.hom := e₁.symm.leftIso_isMonoidal
  have : NatTrans.IsMonoidal e₂.leftIso.symm.hom := e₂.symm.leftIso_isMonoidal
  have : NatTrans.IsMonoidal e₃.leftIso.symm.hom := e₃.symm.leftIso_isMonoidal
  carriesCentering_map_iff _ _ _

/-- A balanced functor carries the centred structures for the second braided category exactly when
it does so after the central structures of the algebras are replaced by isomorphic ones. -/
theorem carriesCentering_right_iff (e₁ : CentralStructureIso s₁ t₁) (e₂ : CentralStructureIso s₂ t₂)
    (e₃ : CentralStructureIso s₃ t₃)
    {T : Canon.BimoduleBalancedFunctor k T₁.carrier T₂.carrier T₃.carrier M.carrier N.carrier
      P.carrier} :
    T.CarriesCentering (e₂.target (e₁.source M)).centeredRight
        (e₃.target (e₂.source N)).centeredRight (e₃.target (e₁.source P)).centeredRight ↔
      T.CarriesCentering M.centeredRight N.centeredRight P.centeredRight :=
  have : NatTrans.IsMonoidal e₁.rightIso.symm.hom := e₁.symm.rightIso_isMonoidal
  have : NatTrans.IsMonoidal e₂.rightIso.symm.hom := e₂.symm.rightIso_isMonoidal
  have : NatTrans.IsMonoidal e₃.rightIso.symm.hom := e₃.symm.rightIso_isMonoidal
  carriesCentering_map_iff _ _ _

end Transport

section Official

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  bimoduleCategory carrier_monoidalPreadditive carrier_monoidalLinear leftFunctorMonoidal
  rightFunctorMonoidal algLeftMonoidal algRightMonoidal

/-- Let a balanced functor exhibit the bimodule category of `Q` as the relative tensor product of
those of `M` and `N`. Then `Q` is the official composite, with the centred structure built from `M`
and `N`, exactly when the functor carries the centred structures in the sense of the proofs. -/
theorem eq_ofBimodComposite_iff {k : Type u} [Field k] {A B : PrTensor.BrTensCat k}
    {C D E : PrTensor.CentralAlg A B} {M : PrTensor.CenteredBimod C D}
    {N : PrTensor.CenteredBimod D E} {Q : PrTensor.CenteredBimod C E}
    (T : Canon.BimoduleBalancedFunctor k (alg C).carrier (alg D).carrier (alg E).carrier
      (centered M).carrier (centered N).carrier (centered Q).carrier)
    (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    Q = PrTensor.CenteredBimod.ofBimodComposite M N (bimodCompositeBack T hT) ↔
      T.CarriesCentering (centered M).centeredLeft (centered N).centeredLeft
          (centered Q).centeredLeft ∧
        T.CarriesCentering (centered M).centeredRight (centered N).centeredRight
          (centered Q).centeredRight := by
  let c : PrTensor.BimodCatB.Composite M.toBimodCatB N.toBimodCatB Q.toBimodCatB :=
    bimodCompositeBack T hT
  constructor
  · intro hQ
    let d : PrTensor.CenteredBimod.Composite M N Q := ⟨c, hQ⟩
    refine ⟨fun (a : A.carrier) (m : M.carrier) (n : N.carrier) => ?_,
      fun (b : B.bop.carrier) (m : M.carrier) (n : N.carrier) => ?_⟩
    · refine (congrArg (· ≫ μᵣ (d.toComposite.functor.functor.obj m) n
        (E.functor.obj (a, 𝟙_ B.bop.carrier)).1)
          (d.centering_eq (a, 𝟙_ B.bop.carrier) m n)).trans ?_
      simp only [Category.assoc]
      erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
      rfl
    · refine (congrArg (· ≫ μᵣ (d.toComposite.functor.functor.obj m) n
        (E.functor.obj (𝟙_ A.carrier, b)).1) (d.centering_eq (𝟙_ A.carrier, b) m n)).trans ?_
      simp only [Category.assoc]
      erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
      rfl
  · rintro ⟨hl, hr⟩
    refine centeredBimod_ext (P := Q.toBimodCatB) rfl rfl (fun a => ?_) fun b => ?_
    · refine heq_of_eq ((PrTensor.CenteredBimod.Composite.existsUnique_isCenteringExtension
        M N c (a, 𝟙_ B.bop.carrier)).choose_spec.2 (Q.centering (a, 𝟙_ B.bop.carrier))
        ⟨fun f => Q.actionHomRight_comp_centering _ f, fun m n => ?_⟩)
      rw [← cancel_mono (μᵣ (c.functor.functor.obj m) n (E.functor.obj (a, 𝟙_ B.bop.carrier)).1)]
      simp only [Category.assoc]
      erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
      exact hl a m n
    · refine heq_of_eq ((PrTensor.CenteredBimod.Composite.existsUnique_isCenteringExtension
        M N c (𝟙_ A.carrier, b)).choose_spec.2 (Q.centering (𝟙_ A.carrier, b))
        ⟨fun f => Q.actionHomRight_comp_centering _ f, fun m n => ?_⟩)
      rw [← cancel_mono (μᵣ (c.functor.functor.obj m) n (E.functor.obj (𝟙_ A.carrier, b)).1)]
      simp only [Category.assoc]
      erw [Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id]
      exact hr b m n

end Official

variable {k : Type u} [Field k] {A B : PrTensor.BrTensCat k}
  {Z W V : Canon.CentralAlgebra (br A) (br B)} {M : Canon.CenteredBimodule Z W}
  {N : Canon.CenteredBimodule W V} {P : Canon.CenteredBimodule Z V}

/-- The centred structure for the first braided category of an official centred bimodule category is
that of the proofs, moved along the isomorphisms of central structures. -/
theorem centeredLeft_centeredEquiv (M : Canon.CenteredBimodule Z W) :
    (centered (centeredEquiv Z W M)).centeredLeft =
      ((algBackIso W).symm.target ((algBackIso Z).symm.source M)).centeredLeft :=
  eq_of_heq (congr_arg_heq (fun X => X.centeredLeft)
    (centered_centeredBack ((algBackIso W).symm.target ((algBackIso Z).symm.source M))))

/-- The centred structure for the second braided category of an official centred bimodule category
is that of the proofs, moved along the isomorphisms of central structures. -/
theorem centeredRight_centeredEquiv (M : Canon.CenteredBimodule Z W) :
    (centered (centeredEquiv Z W M)).centeredRight =
      ((algBackIso W).symm.target ((algBackIso Z).symm.source M)).centeredRight :=
  eq_of_heq (congr_arg_heq (fun X => X.centeredRight)
    (centered_centeredBack ((algBackIso W).symm.target ((algBackIso Z).symm.source M))))

/-- A balanced functor of the proofs that exhibits `P` as the relative tensor product of `M` and `N`
presents the official composite exactly when it carries the centred structures. -/
theorem centeredEquiv_eq_ofBimodComposite_iff
    (T : Canon.BimoduleBalancedFunctor k Z.carrier W.carrier V.carrier M.carrier N.carrier
      P.carrier) (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    centeredEquiv Z V P = PrTensor.CenteredBimod.ofBimodComposite (centeredEquiv Z W M)
        (centeredEquiv W V N) (bimodCompositeBack (L := (centeredEquiv Z W M).toBimodCatB)
          (R := (centeredEquiv W V N).toBimodCatB) (Q := (centeredEquiv Z V P).toBimodCatB) T hT) ↔
      T.CarriesCentering M.centeredLeft N.centeredLeft P.centeredLeft ∧
        T.CarriesCentering M.centeredRight N.centeredRight P.centeredRight := by
  refine (eq_ofBimodComposite_iff (M := centeredEquiv Z W M) (N := centeredEquiv W V N)
    (Q := centeredEquiv Z V P) T hT).trans (and_congr ?_ ?_)
  · rw [centeredLeft_centeredEquiv, centeredLeft_centeredEquiv, centeredLeft_centeredEquiv]
    exact carriesCentering_left_iff _ _ _
  · rw [centeredRight_centeredEquiv, centeredRight_centeredEquiv, centeredRight_centeredEquiv]
    exact carriesCentering_right_iff _ _ _

variable (M N P) in
/-- **Vertical composites of centred bimodule categories.** For centred bimodule categories `M`, `N`
and `P` of the proofs, the presentations of `P` as the composite of `M` and `N` of the proofs,
`Canon.VerticalComposition`, are the official ones, `PrTensor.CenteredBimod.Composite`, of the
corresponding official centred bimodule categories. -/
noncomputable def verticalEquiv : Canon.VerticalComposition M N P ≃
    PrTensor.CenteredBimod.Composite (centeredEquiv Z W M) (centeredEquiv W V N)
      (centeredEquiv Z V P) where
  toFun T := ⟨bimodCompositeBack (L := (centeredEquiv Z W M).toBimodCatB)
    (R := (centeredEquiv W V N).toBimodCatB) (Q := (centeredEquiv Z V P).toBimodCatB)
    T.toBimoduleBalancedFunctor T.universal,
    (centeredEquiv_eq_ofBimodComposite_iff _ _).2 ⟨T.centeredLeft, T.centeredRight⟩⟩
  invFun c :=
    { toBimoduleBalancedFunctor := bimodComposite c.toComposite
      universal := isBalancedDeligneKellyProduct_bimodComposite c.toComposite
      centeredLeft := ((centeredEquiv_eq_ofBimodComposite_iff _
        (isBalancedDeligneKellyProduct_bimodComposite c.toComposite)).1 c.eq_ofBimodComposite).1
      centeredRight := ((centeredEquiv_eq_ofBimodComposite_iff _
        (isBalancedDeligneKellyProduct_bimodComposite c.toComposite)).1 c.eq_ofBimodComposite).2 }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The functor of two variables of an official presentation of a vertical composite. -/
abbrev compositeFunctor {C D E : PrTensor.CentralAlg A B} {M : PrTensor.CenteredBimod C D}
    {N : PrTensor.CenteredBimod D E} {Q : PrTensor.CenteredBimod C E}
    (c : PrTensor.CenteredBimod.Composite M N Q) : M.carrier ⥤ N.carrier ⥤ Q.carrier :=
  c.toComposite.functor.functor

/-- The official composite of a composite of the proofs has the same functor of two variables. -/
theorem verticalEquiv_functor (T : Canon.VerticalComposition M N P) :
    compositeFunctor (verticalEquiv M N P T) = T.toFunctor :=
  rfl

section Dual

open Canon

attribute [local instance] shrinkHomsLeftAction shrinkHomsRightAction
  shrinkHomsRightActionStruct shrinkHomsLeftActionStruct

attribute [local instance] MonoidalCategory.selfLeftAction MonoidalCategory.selRightfAction
  BimoduleCategory.regular TensorCatBimodule.isBilinearAction
  PresentableLinearCategory.hasColimitsOfSize TensorCatBimodule.preservesColimits_left
  TensorCatBimodule.preservesColimits_right TensorCatBimodule.preservesColimits_right'
  TensorCat.isBilinearAction TensorCat.preservesColimits_actionLeft
  TensorCat.preservesColimits_actionRight TensorCat.preservesColimits_actionRight'

/-- **The composite of the dual.** The composite of the dual of `M` with `L` of the proofs,
`BraidedDualizability.dualComposition`, corresponds to an official composite with value the module
functors from `M` to `L`. Its functor of two variables sends a module functor `φ` from `M` to the
source algebra and an object `l` of `L` to the module functor `m ↦ φ m ⊙ l`. -/
theorem verticalEquiv_dualComposition (M : CenteredBimodule Z W) (L : CenteredBimodule Z V)
    [LocallySmall.{u} (CocontinuousModuleFunctor k Z.carrier M.carrier Z.carrier)]
    [LocallySmall.{u} (CocontinuousModuleFunctor k Z.carrier M.carrier L.carrier)]
    [IsLocallyPresentable.{u}
      (ShrinkHoms (CocontinuousModuleFunctor k Z.carrier M.carrier Z.carrier))]
    [IsLocallyPresentable.{u}
      (ShrinkHoms (CocontinuousModuleFunctor k Z.carrier M.carrier L.carrier))]
    (hU : (CocontinuousModuleFunctor.tensorBalanced (M := M.carrier) L.isCocontinuousLinear_left'
      L.isCocontinuousLinear_left).IsBalancedDeligneKellyProduct)
    (φ : CocontinuousModuleFunctor k Z.carrier M.carrier Z.carrier) (l : L.carrier)
    (m : M.carrier) :
    (ShrinkHoms.fromShrinkHoms (((compositeFunctor (verticalEquiv M.dual L (M.moduleFunctors L)
      (dualComposition M L hU))).obj (ShrinkHoms.toShrinkHoms φ)).obj l)).obj.functor.obj m =
        φ.obj.functor.obj m ⊙ₗ l :=
  rfl

end Dual

end Published2.Links.BraidedMorita
