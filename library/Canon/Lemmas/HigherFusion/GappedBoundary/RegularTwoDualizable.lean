/-
A tensor category whose regular module is 2-dualizable is multifusion.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AdjunctionReading
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.BimoduleAdjunction
import Canon.Lemmas.HigherFusion.GappedBoundary.DeligneKellyPrecomp
import Canon.Lemmas.HigherFusion.GappedBoundary.MultifusionCriterion
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularMultiplication
import Canon.Lemmas.HigherFusion.GappedBoundary.TwoDualizableAdjoints
import Canon.Lemmas.HigherFusion.GappedBoundary.VectBalancedKelly
import Canon.Lemmas.TensorCat.VecFusion

/-!
# A 2-dualizable regular module makes a tensor category multifusion

The counit of an adjunction of the regular left module is the multiplication `C ⊠ C → C`, and
its unit the unit functor `Vect → C`. So when these have adjoints, `C` is multifusion by
`HigherFusion.isMultifusion_of_bimodule_adjoints`.

* `HigherFusion.isMultifusion_of_exists_rightAdjoint`
* `HigherFusion.isMultifusion_of_isTwoDualizable`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

noncomputable section

namespace HigherFusion

variable {k : Type w} [Field k]

attribute [local instance] fgModuleCat_isFusion

/-- A tensor category is multifusion when the regular left module has a right adjoint whose
unit and counit have adjoints on both sides. -/
theorem isMultifusion_of_exists_rightAdjoint [IsAlgClosed k] {Ψ : TensorCatC k}
    {M : BimodCatC k (TensorCatC.vect k) Ψ} (hM : M.IsLeftRegular)
    (h : ∃ (G : BimodCatC k Ψ (TensorCatC.vect k)) (a : BimodCatC.Adjunction M G),
      BimodCatC.HasBothAdjoints a.unit ∧ BimodCatC.HasBothAdjoints a.counit) :
    IsMultifusion k Ψ.carrier := by
  obtain ⟨e, _, he⟩ := hM
  obtain ⟨G, a, ⟨⟨uL, ⟨adjuL⟩⟩, ⟨uR, ⟨adjuR⟩⟩⟩, ⟨⟨mL, ⟨adjmL⟩⟩, ⟨mR, ⟨adjmR⟩⟩⟩⟩ := h
  let m₁ : M.carrier := e.inverse.obj (𝟙_ Ψ.carrier)
  let ν : e.functor.obj m₁ ≅ 𝟙_ Ψ.carrier := e.counitIso.app _
  obtain ⟨g₀, ⟨ι⟩, ⟨ν₀⟩, hψ⟩ := exists_regular_adjoint_generator e he a ν
  -- the two generators as equivalences out of the tensor category
  let E : Ψ.carrier ⥤ M.carrier :=
    (MonoidalLeftAction.curriedAction Ψ.carrier M.carrier).flip.obj m₁
  let ψ : Ψ.carrier ⥤ G.carrier :=
    (MonoidalRightAction.curriedAction Ψ.carrier G.carrier).flip.obj g₀
  have : ψ.IsEquivalence := hψ
  have hEe : E ⋙ e.functor ≅ 𝟭 Ψ.carrier := NatIso.ofComponents
    (fun x => (Functor.LeftLinear.μₗIso e.functor x m₁).symm ≪≫ whiskerLeftIso x ν ≪≫ ρ_ x)
    fun {x y} f => by
      change e.functor.map (f ⊵ₗ m₁) ≫ δₗ e.functor y m₁ ≫ y ◁ ν.hom ≫ (ρ_ y).hom =
        (δₗ e.functor x m₁ ≫ x ◁ ν.hom ≫ (ρ_ x).hom) ≫ f
      rw [δₗ_naturality_left_assoc]
      simp [← whisker_exchange_assoc]
  have : (E ⋙ e.functor).IsEquivalence := Functor.isEquivalence_of_iso hEe.symm
  have : E.IsEquivalence := Functor.isEquivalence_of_comp_right E e.functor
  obtain ⟨_, _, _⟩ := M.leftAction_bilinear.2 m₁
  obtain ⟨_, _, _⟩ := G.rightAction_bilinear.2 g₀
  have : E.asEquivalence.functor.Additive := inferInstanceAs E.Additive
  have : E.asEquivalence.functor.Linear k := inferInstanceAs (E.Linear k)
  have : ψ.asEquivalence.functor.Additive := inferInstanceAs ψ.Additive
  have : ψ.asEquivalence.functor.Linear k := inferInstanceAs (ψ.Linear k)
  -- the multiplication
  let B : M.carrier ⥤ G.carrier ⥤ a.FG.carrier := a.compFG.functor.functor
  let T : Ψ.carrier ⥤ Ψ.carrier ⥤ a.FG.carrier :=
    E ⋙ B ⋙ (Functor.whiskeringLeft Ψ.carrier G.carrier a.FG.carrier).obj ψ
  let _ : MonoidalRightAction (FGModuleCat.{w} k) M.carrier := M.rightAction
  let _ : MonoidalLeftAction (FGModuleCat.{w} k) G.carrier := G.leftAction
  have hT : IsDeligneKellyProduct k T :=
    isDeligneKellyProduct_precomp (isDeligneKellyProduct_of_vect M.rightAction_bilinear
      G.leftAction_bilinear a.compFG.isRelativeDeligneKellyProduct) E.asEquivalence
      ψ.asEquivalence
  let _ : ∀ g, (B.flip.obj g).LeftLinear Ψ.carrier := fun g => a.compFG.leftLinear g
  let _ : ∀ m, (B.obj m).RightLinear Ψ.carrier := fun m => a.compFG.rightLinear m
  let _ : E.LeftLinear Ψ.carrier :=
    BalancedFunctor.ofLeftAction.leftLinear k Ψ.carrier M.carrier M.leftAction_bilinear m₁
  let _ : ψ.RightLinear Ψ.carrier :=
    BalancedFunctor.ofRightAction.rightLinear k Ψ.carrier G.carrier G.rightAction_bilinear g₀
  let _ : ∀ y, (T.flip.obj y).LeftLinear Ψ.carrier := fun y =>
    leftLinearComp E (B.flip.obj (ψ.obj y))
  let _ : ∀ x, (T.obj x).RightLinear Ψ.carrier := fun x => rightLinearComp ψ (B.obj (E.obj x))
  let v : a.FG.carrier ⥤ Ψ.carrier := a.counit.toFunctor
  let _ : v.LeftLinear Ψ.carrier := a.counit.leftLinear
  let _ : v.RightLinear Ψ.carrier := a.counit.rightLinear
  let vL : Ψ.carrier ⥤ a.FG.carrier := mL.toFunctor
  let _ : vL.LeftLinear Ψ.carrier := mL.leftLinear
  let vR : Ψ.carrier ⥤ a.FG.carrier := mR.toFunctor
  let _ : vR.LeftLinear Ψ.carrier := mR.leftLinear
  let _ : vR.RightLinear Ψ.carrier := mR.rightLinear
  let adjL : vL ⊣ v := bimoduleFunctorAdjunction adjmL
  let adjR : v ⊣ vR := bimoduleFunctorAdjunction adjmR
  have hεl : ∀ c x, v.map (μₗ vR c x) ≫ adjR.counit.app (c ⊗ x) =
      δₗ v c (vR.obj x) ≫ c ◁ adjR.counit.app x := by
    intro c x
    have h : (v.map (δₗ vR c x) ≫ δₗ v c (vR.obj x)) ≫ c ◁ adjR.counit.app x =
        adjR.counit.app (c ⊗ x) :=
      (adjmR.counit.2.1 c x).trans (Category.comp_id _)
    rw [← h, Category.assoc, ← Functor.map_comp_assoc, Functor.LeftLinear.μₗ_comp_δₗ, v.map_id,
      Category.id_comp]
  have hεr : ∀ x c, v.map (μᵣ vR x c) ≫ adjR.counit.app (x ⊗ c) =
      δᵣ v (vR.obj x) c ≫ adjR.counit.app x ▷ c := by
    intro x c
    have h : (v.map (δᵣ vR x c) ≫ δᵣ v (vR.obj x) c) ≫ adjR.counit.app x ▷ c =
        adjR.counit.app (x ⊗ c) :=
      (adjmR.counit.2.2 x c).trans (Category.comp_id _)
    rw [← h, Category.assoc, ← Functor.map_comp_assoc, Functor.RightLinear.μᵣ_comp_δᵣ, v.map_id,
      Category.id_comp]
  -- the unit
  have := isEquivalence_composite_flip_obj e he a.compGF ν
  let J : G.carrier ⥤ a.GF.carrier := a.compGF.functor.functor.flip.obj m₁
  obtain ⟨_, _, _⟩ := a.compGF.functor.isRightExactBilinear.2 m₁
  let K : Ψ.carrier ⥤ a.GF.carrier := ψ ⋙ J
  have : K.asEquivalence.functor.Additive := inferInstanceAs K.Additive
  have : K.asEquivalence.functor.Linear k := inferInstanceAs (K.Linear k)
  have : K.inv.Additive := inferInstanceAs K.asEquivalence.inverse.Additive
  have : K.inv.Linear k := inferInstanceAs (K.asEquivalence.inverse.Linear k)
  let V := FGModuleCat.{w} k
  let u : V ⥤ a.GF.carrier := a.unit.toFunctor
  let gl : a.GF.carrier ⥤ V := uL.toFunctor
  let gr : a.GF.carrier ⥤ V := uR.toFunctor
  obtain ⟨_, _, _⟩ : IsRightExactLinear k u := a.unit.isRightExactLinear
  obtain ⟨_, _, _⟩ : IsRightExactLinear k gl := uL.isRightExactLinear
  obtain ⟨_, _, _⟩ : IsRightExactLinear k gr := uR.isRightExactLinear
  have : Projective (𝟙_ V) := fgModuleCat_projective _
  refine isMultifusion_of_bimodule_adjoints Ψ.tensor_bilinear a.FG.leftAction_bilinear
    a.FG.rightAction_bilinear hT a.counit.isRightExactLinear (m := v)
    (regularMultiplication B v ν₀ fun f g c => a.compFG.isBimoduleBalanced.2.1 f g c)
    ?_ ?_ adjL adjR hεl hεr (e := 𝟙_ V) ?_ ?_ (U := u ⋙ K.inv) (uL := K ⋙ gl) ?_
    (K.asEquivalence.toAdjunction.comp (bimoduleFunctorAdjunction adjuL)) (uR := K ⋙ gr)
    ((bimoduleFunctorAdjunction adjuR).comp K.asEquivalence.symm.toAdjunction)
  · intro c x y
    have := regularMultiplication_left B v ν₀
      (fun f g c => a.compFG.isBimoduleBalanced.2.1 f g c)
      (fun c m g d => a.compFG.isBimoduleBalanced.2.2.1 c m g d)
      (fun c p d => a.counit.middle c p d) c x y
    exact this
  · intro x y c
    exact regularMultiplication_right B v ν₀ x y c
  · intro X
    exact ⟨Module.finrank k X, fun j => (fgModuleCatBasisBicone X).ι j,
      fun j => (fgModuleCatBasisBicone X).π j, fgModuleCatBasisBicone_total X⟩
  · intro f
    obtain ⟨r, hr⟩ := (fgModuleCat_unit_end (k := k)).2 f
    exact ⟨r, hr.symm.trans (Algebra.algebraMap_eq_smul_one r)⟩
  · exact K.inv.mapIso (ι ≪≫ (J.mapIso (ρᵣ g₀)).symm) ≪≫
      (K.asEquivalence.unitIso.app (𝟙_ Ψ.carrier)).symm

/-- A tensor category whose regular left module is 2-dualizable is multifusion. -/
theorem isMultifusion_of_isTwoDualizable [IsAlgClosed k] {Ψ : TensorCatC k}
    {M : BimodCatC k (TensorCatC.vect k) Ψ} (hM : M.IsLeftRegular) (h : M.IsTwoDualizable) :
    IsMultifusion k Ψ.carrier :=
  isMultifusion_of_exists_rightAdjoint hM h.1

end HigherFusion
