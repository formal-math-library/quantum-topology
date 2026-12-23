/-
The tensor product over the annulus as a relative product over its discs.
-/
import Canon.Lemmas.CategoryTheory.Presentable.AdjointFunctor
import Canon.Lemmas.FurtherNotions.AnnulusCategory.BalancedFree
import Canon.Lemmas.FurtherNotions.AnnulusCategory.MomentMap
import Canon.Lemmas.FurtherNotions.AnnulusCategory.PunctureMap

/-!
# The tensor product over the discs of the annulus

Let `M` be a right module category over `A` with loops `Γ` round a puncture, and `(N, E)` a braided
module category.  The discs of the annulus, the free modules over the coend algebra, act on `M` from
the right and on `N` from the left.  A functor of two variables is balanced over these discs exactly
when it is balanced over `A` and its balancing takes `Γ` to the inverse of `E`.

## Main results

* `FurtherNotions.AnnulusCategory.isAnnulusTensorProduct_iff`: the tensor product over the annulus is
  the relative Deligne–Kelly product over the discs of the annulus.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction BraidedCategory
open PrTensor TensorCat TensorCat.DrinfeldCenter TensorCat.CentralMod
open FactorizationHomology.Bridge (leftActionOfRight)
open Supplements (IsAnnulusModule IsAnnulusTensorProduct)
open scoped CategoryTheory.Obj

noncomputable section

namespace FurtherNotions.AnnulusCategory

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  [BraidedCategory A] {F : CoendAlgebra A}
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  [∀ P : M, (actionLeft A P).IsLeftAdjoint]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
  {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  {Γ : ∀ (m : M) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a}

attribute [local instance] leftActionOfRight

omit [MonoidalRightAction A N] in
/-- The coend maps detect maps out of the values of a cocontinuous functor at the action of the
coend algebra. -/
theorem functor_hom_ext [IsLocallyPresentable.{u} A] {T : M ⥤ N ⥤ Q}
    (hT : IsCocontinuousBilinear k T) (m : M) (n : N) {Z : Q}
    {f g : (T.obj (m ⊙ᵣ F.X)).obj n ⟶ Z}
    (h : ∀ (V : A) [HasRightDual V],
      (T.map (m ⊴ᵣ F.ι V)).app n ≫ f = (T.map (m ⊴ᵣ F.ι V)).app n ≫ g) : f = g := by
  have := (hT.2 n).2.2
  have : PreservesColimitsOfSize.{u, u} (actionLeft A m) :=
    (Adjunction.ofIsLeftAdjoint (actionLeft A m)).leftAdjoint_preservesColimits
  let G := actionLeft A m ⋙ T.flip.obj n
  have : G.IsLeftAdjoint := G.isLeftAdjoint_of_isLocallyPresentable
  let adj := Adjunction.ofIsLeftAdjoint G
  exact (adj.homEquiv F.X Z).injective (F.hom_ext fun V _ =>
    (adj.homEquiv_naturality_left (F.ι V) f).symm.trans
      ((congrArg (adj.homEquiv _ Z) (h V)).trans (adj.homEquiv_naturality_left (F.ι V) g)))

variable [∀ X : A, (tensorLeft X).IsLeftAdjoint] [∀ P : N, (actionLeft A P).IsLeftAdjoint]
  {h : IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm}
  {E : BraidedModuleCategory A N} {B : BalancedFunctor k A M N Q}

/-- The balancing is natural for the loop of a disc exactly when it takes the loop `Γ` to the
inverse of the loop `E`. -/
theorem isNatural_loop_iff (V : A) [HasRightDual V] :
    IsNatural (punctureCentralAction F h) (momentAction F E) B (loop F V) ↔
      ∀ (m : M) (n : N), (B.functor.map (Γ m (Vᘁ : A)).hom).app n ≫
          (B.balancing m (Vᘁ : A) n).hom =
        (B.balancing m (Vᘁ : A) n).hom ≫ (B.functor.obj m).map (E.aut n (Vᘁ : A)).inv := by
  refine forall₂_congr fun m n => ?_
  have h₁ : (punctureCentralAction F h).map m (loop F V) = (Γ m (Vᘁ : A)).inv :=
    punctureAction_loop F h m V
  have h₂ : (momentAction F E).map (loop F V) n = (E.aut n (Vᘁ : A)).hom :=
    annulusAction_loop F E V n
  let a := (B.functor.mapIso (Γ m (Vᘁ : A))).app n
  let b := (B.balancing m (Vᘁ : A) n).hom
  let c := (B.functor.obj m).mapIso (E.aut n (Vᘁ : A)).symm
  have key : a.inv ≫ b = b ≫ c.inv ↔ a.hom ≫ b = b ≫ c.hom :=
    ⟨fun e => (CommSq.mk (f := a.symm.hom) (i := c.symm.hom) e).horiz_inv.w,
      fun e => (CommSq.mk e).horiz_inv.w⟩
  rw [h₁, h₂]
  exact key

/-- A balancing that takes the loops `Γ` to the inverses of the loops `E` carries the action of the
coend algebra on `M` to the one on `N`. -/
theorem exchanges_of_loops [IsLocallyPresentable.{u} A] (hB : IsCocontinuousBilinear k B.functor)
    (hl : ∀ (m : M) (a : A) (n : N),
      (B.functor.map (Γ m a).hom).app n ≫ (B.balancing m a n).hom =
        (B.balancing m a n).hom ≫ (B.functor.obj m).map (E.aut n a).inv) :
    Exchanges (punctureCentralAction F h) (momentAction F E) B := by
  refine isNatural_unitMap_iff.1 fun m n => functor_hom_ext hB m n fun V _ => ?_
  let i : (FreeMod.of ((Vᘁ : A) ⊗ V) : Annulus F) ⟶ FreeMod.of F.X := FreeMod.inc (F.ι V)
  have h₁ : IsNatural (punctureCentralAction F h) (momentAction F E) B i :=
    isNatural_inc (V := FreeMod.of ((Vᘁ : A) ⊗ V)) (W := FreeMod.of F.X) (F.ι V)
  have h₂ : IsNatural (punctureCentralAction F h) (momentAction F E) B
      (i ≫ unitMap (central F)) := by
    rw [inc_ι_comp_unitMap]
    exact (isNatural_inc _).comp
      ((((isNatural_loop_iff V).2 fun m n => hl m _ n).whiskerLeft _).comp (isNatural_inc _))
  have h₃ : (punctureCentralAction F h).map m i = m ⊴ᵣ F.ι V := RightCentralAction.map_inc _ m _
  have h₄ := h₁.comp_right h₂ m n
  rw [h₃] at h₄
  exact h₄

variable [IsLocallyFinitelyPresentable.{u} A]
  (hA : ∀ a : A, IsFinitelyPresentable.{u} a → ∃ b : A, Nonempty (ExactPairing b a))

include hA

attribute [local instance] Cardinal.fact_isRegular_aleph0 in
/-- If the compact objects have duals, a balancing carries the action of the coend algebra on `M` to
the one on `N` exactly when it takes the loops `Γ` to the inverses of the loops `E`. -/
theorem exchanges_iff (hB : IsCocontinuousBilinear k B.functor) :
    Exchanges (punctureCentralAction F h) (momentAction F E) B ↔
      ∀ (m : M) (a : A) (n : N), (B.functor.map (Γ m a).hom).app n ≫ (B.balancing m a n).hom =
        (B.balancing m a n).hom ≫ (B.functor.obj m).map (E.aut n a).inv := by
  have : IsLocallyPresentable.{u} A := ⟨⟨Cardinal.aleph0, inferInstance, inferInstance⟩⟩
  refine ⟨fun he m a n => ?_, exchanges_of_loops hB⟩
  obtain ⟨P, -, hP⟩ := HasCardinalFilteredGenerator.exists_generator A Cardinal.aleph0.{u}
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape a
  have := (hB.2 n).2.2
  have : PreservesColimitsOfSize.{u, u} (actionLeft A m) :=
    (Adjunction.ofIsLeftAdjoint (actionLeft A m)).leftAdjoint_preservesColimits
  refine (isColimitOfPreserves (actionLeft A m ⋙ B.functor.flip.obj n) p.isColimit).hom_ext
    fun j => ?_
  obtain ⟨b, ⟨hb⟩⟩ := hA _ (hP.le_isCardinalPresentable _ (p.prop_diag_obj j))
  let : HasRightDual b := ⟨p.diag.obj j⟩
  have hj := (isNatural_loop_iff b).1 (forall_isNatural_iff.2 he _ _ (loop F b)) m n
  let t : p.diag.obj j ⟶ a := p.ι.app j
  have h₁ : (B.functor.map (m ⊴ᵣ t)).app n ≫ (B.balancing m a n).hom =
      (B.balancing m (p.diag.obj j) n).hom ≫ (B.functor.obj m).map (n ⊴ᵣ t) := by
    have e := B.balancing_naturality (𝟙 m) t (𝟙 n)
    rw [id_actionHom, MonoidalLeftAction.actionHom_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.id_comp] at e
    exact e
  have h₂ : m ⊴ᵣ t ≫ (Γ m a).hom = (Γ m (p.diag.obj j)).hom ≫ m ⊴ᵣ t := by
    simpa using loop_naturality h (𝟙 m) t
  have h₃ : n ⊴ᵣ t ≫ (E.aut n a).inv = (E.aut n (p.diag.obj j)).inv ≫ n ⊴ᵣ t := by
    have e := E.aut_naturality (𝟙 n) t
    rw [id_actionHom] at e
    rw [Iso.comp_inv_eq, Category.assoc, e, Iso.inv_hom_id_assoc]
  change (B.functor.map (m ⊴ᵣ t)).app n ≫ (B.functor.map (Γ m a).hom).app n ≫ _ =
    (B.functor.map (m ⊴ᵣ t)).app n ≫ _ ≫ _
  rw [reassoc_of% h₁, ← Functor.map_comp, h₃, ← NatTrans.comp_app_assoc, ← Functor.map_comp, h₂,
    Functor.map_comp, Functor.map_comp, NatTrans.comp_app_assoc, h₁]
  exact (reassoc_of% hj) _

variable (F E) in
/-- **The tensor product over the annulus is a relative Deligne–Kelly product.**  Let the compact
objects of `A` have duals, and let `F` be the coend algebra of `A`.  The discs of the annulus act on
`M` from the right and on `N` from the left; the loop of a disc acts as the inverse of `Γ` and as
`E`.  A functor of two variables exhibits its target as the tensor product of `M` and `N` over the
annulus exactly when it exhibits it as their relative Deligne–Kelly product over the discs. -/
theorem isAnnulusTensorProduct_iff {T : M ⥤ N ⥤ Q} : IsAnnulusTensorProduct k Γ E T ↔
    ∃ h : IsAnnulusModule fun (a : A) (m : M) => (Γ m a).symm,
      letI := punctureAction F h
      letI := annulusAction F E
      ∃ B : BalancedFunctor k (Annulus F) M N Q,
        B.functor = T ∧ IsRelativeDeligneKellyProduct k B := by
  constructor
  · rintro ⟨h, hQ, B, hB, hT, hU⟩
    exact ⟨h, exists_isRelativeDeligneKellyProduct_iff.2 ⟨hQ, B, hB, hT, fun S _ _ _ _ =>
      ⟨(hU S).1, (hU S).2.1, fun G => ((hU S).2.2 G).trans (exchanges_iff hA G.property).symm⟩⟩⟩
  · rintro ⟨h, hU⟩
    obtain ⟨hQ, B, hB, hT, hU⟩ := exists_isRelativeDeligneKellyProduct_iff.1 hU
    exact ⟨h, hQ, B, hB, hT, fun S _ _ _ _ =>
      ⟨(hU S).1, (hU S).2.1, fun G => ((hU S).2.2 G).trans (exchanges_iff hA G.property)⟩⟩

end FurtherNotions.AnnulusCategory

end
