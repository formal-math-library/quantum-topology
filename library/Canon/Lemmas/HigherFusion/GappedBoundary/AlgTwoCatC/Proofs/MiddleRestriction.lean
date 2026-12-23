/-
Composites over an equivalent category in the middle.
-/
import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Restriction
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CodedBalanced

/-!
# Composites over an equivalent category in the middle

A composite of bimodule categories over a tensor category, or of central algebras over a braided
tensor category, is one over every equivalent category, which acts through the equivalence.

* `BraidedDualizability.TensBridge.nonempty_composite_restrictMiddle`: bimodule categories.
* `BraidedDualizability.Objects.compositionRestrictMiddle`: central algebras.
-/

universe u

open CategoryTheory MonoidalCategory

namespace BraidedDualizability

namespace TensBridge

open PrTensor

variable {k : Type u} [Field k] {A B B' C : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C}
  {Q : BimodCatB A C}

/-- A composite of bimodule categories is one over every tensor category that maps to the one in the
middle by a monoidal equivalence. -/
theorem nonempty_composite_restrictMiddle (c : BimodCatB.Composite M N Q)
    (F : B'.carrier ⥤ B.carrier) [F.Monoidal] [F.IsEquivalence] (hF : IsCocontinuousLinear k F) :
    Nonempty (BimodCatB.Composite (restrictRight F hF M) (restrictLeft F hF N) Q) := by
  let G : TensorCat.BalancedFunctor k B'.carrier (restrictRight F hF M).carrier
      (restrictLeft F hF N).carrier Q.carrier :=
    TensorCat.BalancedFunctor.ofOther (Canon.BalancedFunctor.restrict F c.functor.toOther)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := c.bimoduleStructure.2
  exact ⟨{
    functor := G
    bimoduleStructure := ⟨(fun n => c.bimoduleStructure.1.1 n, fun m => c.bimoduleStructure.1.2 m),
      h₁, h₂, h₃, fun a m b n => h₄ a m (F.obj b) n, fun m b n x => h₅ m (F.obj b) n x⟩
    isRelativeDeligneKellyProduct := (isRelativeDeligneKellyProduct_iff G).2
      (TensModel.isBalancedDeligneKellyProduct_restrict F
        ((isRelativeDeligneKellyProduct_iff c.functor).1 c.isRelativeDeligneKellyProduct)) }⟩

end TensBridge

namespace Objects

variable {k : Type u} [Field k] {A B B₁ E : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {C : Canon.CentralAlgebra A B₁} {D : Canon.CentralAlgebra B₁ E} {T : Canon.CentralAlgebra A E}
  (γ : Canon.CentralAlgebraComposition C D T) (F : B.carrier ⥤ B₁.carrier)

/-- The two images of a category that maps to the one in the middle agree. -/
noncomputable def middleWhisker :
    (F ⋙ C.rightFunctor) ⋙ Canon.inclLeft C.carrier D.carrier ⋙ γ.proj ≅
      (F ⋙ D.leftFunctor) ⋙ Canon.inclRight C.carrier D.carrier ⋙ γ.proj :=
  Functor.isoWhiskerLeft F γ.middle

instance [F.Monoidal] : NatTrans.IsMonoidal (middleWhisker γ F).hom := by
  have := γ.middle_isMonoidal
  have e : (middleWhisker γ F).hom = (Functor.associator F C.rightFunctor _).hom ≫
      Functor.whiskerLeft F γ.middle.hom ≫ (Functor.associator F D.leftFunctor _).inv := by
    ext b
    exact ((Category.id_comp _).trans (Category.comp_id (γ.middle.hom.app (F.obj b)))).symm
  rw [e]
  infer_instance

/-- The isomorphism of the two images for the restricted central functors. -/
noncomputable def restrictMiddle :
    ((F ⋙ C.central.right) ⋙ Canon.DrinfeldCenter.forget C.carrier) ⋙
        Canon.inclLeft C.carrier D.carrier ⋙ γ.proj ≅
      ((F ⋙ D.central.left) ⋙ Canon.DrinfeldCenter.forget D.carrier) ⋙
        Canon.inclRight C.carrier D.carrier ⋙ γ.proj :=
  Functor.isoWhiskerRight (Functor.associator F C.central.right _) _ ≪≫ middleWhisker γ F ≪≫
    Functor.isoWhiskerRight (Functor.associator F D.central.left _).symm _

instance [F.Monoidal] : NatTrans.IsMonoidal (restrictMiddle γ F).hom := by
  dsimp [restrictMiddle]
  infer_instance

theorem restrictMiddle_hom_app (b : B.carrier) :
    (restrictMiddle γ F).hom.app b = γ.middle.hom.app (F.obj b) := by
  simp [restrictMiddle, middleWhisker]
  exact Category.comp_id _

/-- A composition with the category in the middle restricted along a braided equivalence. -/
noncomputable def compositionRestrictMiddle [F.Braided] [F.IsEquivalence]
    (hF : Canon.IsCocontinuousLinear k F) :
    Canon.CentralAlgebraComposition (restrictTarget C F hF) (restrictSource D F hF) T where
  proj := γ.proj
  monoidal := γ.monoidal
  cocontinuousBilinear := γ.cocontinuousBilinear
  middle := restrictMiddle γ F
  middle_isMonoidal := inferInstanceAs (NatTrans.IsMonoidal (restrictMiddle γ F).hom)
  middle_crossing b p := by
    rw [restrictMiddle_hom_app]
    exact γ.middle_crossing (F.obj b) p
  leftIso := γ.leftIso
  leftIso_isMonoidal := γ.leftIso_isMonoidal
  leftIso_crossing := γ.leftIso_crossing
  rightIso := γ.rightIso
  rightIso_isMonoidal := γ.rightIso_isMonoidal
  rightIso_crossing := γ.rightIso_crossing
  universal := by
    have := γ.middle_isMonoidal
    have : NatTrans.IsMonoidal (Functor.associator F D.central.left
        (Canon.DrinfeldCenter.forget D.carrier)).symm.hom := by
      dsimp
      infer_instance
    exact isBalancedDeligneKellyProduct_middle_move (middleWhisker γ F)
      (Functor.associator F C.central.right _) (Functor.associator F D.central.left _).symm
      (restrictMiddle γ F) rfl _ _
      (BrTensModel.isBalancedDeligneKellyProduct_restrictAlong F _ γ.universal)

end Objects

end BraidedDualizability
