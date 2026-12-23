/-
A tensor category is multifusion when its unit and multiplication have module adjoints.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ModuleAdjointCriterion
import Canon.Lemmas.HigherFusion.GappedBoundary.Rigidity
import Canon.Lemmas.HigherFusion.GappedBoundary.SemisimpleKelly
import Canon.Lemmas.TensorCat.RigidBilinear
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Multifusion categories from adjoints of the unit and the multiplication

This is the algebraic half of the converse in Freed and Teleman's characterisation of fusion
categories. Let `C` be a tensor category with `P = C ⊠ C`, acted on from both sides. If the
unit functor out of vector spaces has a left and a right exact right adjoint, and the
multiplication has a left adjoint of left modules and a right adjoint of bimodules, then `C` is
multifusion: it is semisimple finite abelian by
`HigherFusion.isFiniteAbelian_and_isSemisimple_of_module_adjoints`, pure tensors then generate
`C ⊠ C` up to retracts, and the right adjoint at the unit gives every object its duals.

* `HigherFusion.isMultifusion_of_bimodule_adjoints`
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits TensorCat MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v v' u u'

/-- A tensor category over an algebraically closed field is multifusion when the unit functor
out of vector spaces has a left adjoint and a right exact right adjoint and the multiplication
out of `C ⊠ C` has a left adjoint of left module categories and a right adjoint whose counit
commutes with the actions on both sides. -/
theorem isMultifusion_of_bimodule_adjoints {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [HasFiniteColimits C]
    (hC : IsRightExactBilinear k (curriedTensor C))
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P]
    [MonoidalRightAction C P]
    (hPl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C P))
    (hPr : IsRightExactBilinear k (MonoidalRightAction.curriedAction C P))
    {T : C ⥤ C ⥤ P} (hT : IsDeligneKellyProduct k T)
    [∀ c, (T.flip.obj c).LeftLinear C] [∀ c, (T.obj c).RightLinear C]
    {m : P ⥤ C} (hm : IsRightExactLinear k m) [m.LeftLinear C] [m.RightLinear C]
    (μ : T ⋙ (Functor.whiskeringRight C P C).obj m ≅ curriedTensor C)
    (hμl : ∀ a x y, m.map (δₗ (T.flip.obj y) a x) ≫ δₗ m a ((T.obj x).obj y) ≫
      a ◁ (μ.hom.app x).app y = (μ.hom.app (a ⊗ x)).app y ≫ (α_ a x y).hom)
    (hμr : ∀ x y a, m.map (δᵣ (T.obj x) y a) ≫ δᵣ m ((T.obj x).obj y) a ≫
      (μ.hom.app x).app y ▷ a = (μ.hom.app x).app (y ⊗ a) ≫ (α_ x y a).inv)
    {mL : C ⥤ P} [mL.LeftLinear C] (adjm : mL ⊣ m)
    {mR : C ⥤ P} [mR.LeftLinear C] [mR.RightLinear C] (adjmR : m ⊣ mR)
    (hεl : ∀ a x, m.map (μₗ mR a x) ≫ adjmR.counit.app (a ⊗ x) =
      δₗ m a (mR.obj x) ≫ a ◁ adjmR.counit.app x)
    (hεr : ∀ x a, m.map (μᵣ mR x a) ≫ adjmR.counit.app (x ⊗ a) =
      δᵣ m (mR.obj x) a ≫ adjmR.counit.app x ▷ a)
    {V : Type u'} [Category.{v'} V] [Preadditive V] [Linear k V]
    [IsLocallyFinite k V] [IsSemisimple V] {e : V} [Projective e]
    (hcov : ∀ X : V, ∃ (n : ℕ) (a : Fin n → (e ⟶ X)) (b : Fin n → (X ⟶ e)),
      ∑ t, b t ≫ a t = 𝟙 X)
    (hend : ∀ f : e ⟶ e, ∃ r : k, f = r • 𝟙 e)
    {U : V ⥤ C} [U.Additive] [U.Linear k] [PreservesFiniteColimits U] (iU : U.obj e ≅ 𝟙_ C)
    {uL : C ⥤ V} [uL.Additive] [uL.Linear k] (adjL : uL ⊣ U)
    {uR : C ⥤ V} [PreservesFiniteColimits uR] (adjR : U ⊣ uR) :
    IsMultifusion k C := by
  obtain ⟨hfin, hss⟩ := isFiniteAbelian_and_isSemisimple_of_module_adjoints (m := m) hC hPl hT
    (fun c => ⟨inferInstance⟩) hm μ adjm hcov hend iU adjL adjR
  have := hfin
  have := hss
  have := monoidalPreadditive_of_isRightExactBilinear k C hC
  have := hm.1
  have := hT.hasFiniteColimits
  have : HasFiniteBiproducts P := HasFiniteBiproducts.of_hasFiniteCoproducts
  have : HasFiniteBiproducts C := HasFiniteBiproducts.of_hasFiniteCoproducts
  have := isIdempotentComplete_of_hasCoequalizers C
  let t : ∀ p q, m.obj ((T.obj p).obj q) ≅ p ⊗ q := fun p q => (μ.app p).app q
  have ht : ∀ {x y p q : C} (f : x ⟶ p) (g : y ⟶ q),
      m.map ((T.map f).app y ≫ (T.obj p).map g) ≫ (t p q).hom = (t x y).hom ≫ (f ⊗ₘ g) := by
    intro x y p q f g
    have h1 : m.map ((T.map f).app y) ≫ (t p y).hom = (t x y).hom ≫ f ▷ y :=
      congrArg (fun z => NatTrans.app z y) (μ.hom.naturality f)
    have h2 : m.map ((T.obj p).map g) ≫ (t p q).hom = (t p y).hom ≫ p ◁ g :=
      (μ.hom.app p).naturality g
    rw [m.map_comp, Category.assoc, h2, reassoc_of% h1, ← MonoidalCategory.tensorHom_def]
  obtain ⟨n, p, q, ι, π, hD⟩ := exists_retract_pure_tensors hT (mR.obj (𝟙_ C))
  have hright : ∀ a : C, Nonempty (HasRightDual a) := by
    intro a
    have : ((MonoidalLeftAction.curriedAction C P).obj a).Additive := (hPl.1 a).1
    exact nonempty_hasRightDual_of_adjunction T t ht (fun u => exists_sum_pure_tensors hT u)
      adjmR ι π hD ((MonoidalLeftAction.curriedAction C P).obj a)
      (fun x y => μₗ (T.flip.obj y) a x)
      { app := fun z => δₗ m a z, naturality := fun z w f => δₗ_naturality_right m a f }
      (fun x y => by
        change m.map (μₗ (T.flip.obj y) a x) ≫ (μ.hom.app (a ⊗ x)).app y ≫ (α_ a x y).hom =
          δₗ m a ((T.obj x).obj y) ≫ a ◁ (μ.hom.app x).app y
        rw [← hμl]
        erw [← Functor.map_comp_assoc, Functor.LeftLinear.μₗ_comp_δₗ, m.map_id, Category.id_comp])
      (Functor.LeftLinear.μₗIso mR a (𝟙_ C)) (hεl a _)
  have hleft : ∀ a : C, Nonempty (HasLeftDual a) := by
    intro a
    have : ((MonoidalRightAction.curriedAction C P).obj a).Additive := (hPr.1 a).1
    exact nonempty_hasLeftDual_of_adjunction T t ht (fun u => exists_sum_pure_tensors hT u)
      adjmR ι π hD ((MonoidalRightAction.curriedAction C P).obj a)
      (fun x y => μᵣ (T.obj x) y a)
      { app := fun z => δᵣ m z a, naturality := fun z w f => δᵣ_naturality_left m f a }
      (fun x y => by
        change m.map (μᵣ (T.obj x) y a) ≫ (μ.hom.app x).app (y ⊗ a) ≫ (α_ x y a).inv =
          δᵣ m ((T.obj x).obj y) a ≫ (μ.hom.app x).app y ▷ a
        rw [← hμr]
        erw [← Functor.map_comp_assoc, Functor.RightLinear.μᵣ_comp_δᵣ, m.map_id, Category.id_comp])
      (Functor.RightLinear.μᵣIso mR (𝟙_ C) a) (hεr _ a)
  exact
    { toIsLocallyFinite := hfin.toIsLocallyFinite
      rigid := ⟨{ rightDual := fun a => (hright a).some, leftDual := fun a => (hleft a).some }⟩
      monoidalPreadditiveB := inferInstance
      monoidalLinear := monoidalLinear_of_isRightExactBilinear k C hC
      enoughProjectives := hfin.enoughProjectives
      finite_simples := hfin.finite_simples
      isSemisimpleObject := hss.isSemisimpleObject }

end HigherFusion
