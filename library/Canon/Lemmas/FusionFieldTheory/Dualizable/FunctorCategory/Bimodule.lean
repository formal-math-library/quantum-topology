/-
Averaging natural transformations of bimodule functors over separable tensor categories.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.Linear
import Canon.Lemmas.FusionFieldTheory.Dualizable.FunctorCategory.Natural
import Canon.Lemmas.FusionFieldTheory.Separable.CentralSection
import Canon.Lemmas.TensorCat.Dual.CenterCoendProd
import Canon.Lemmas.TensorCat.Dual.SeparableMop
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingModule
import Canon.TensorCat.FinBimodEnd

/-!
# Averages of natural transformations of bimodule functors

A bimodule functor between `C`–`D`-bimodule categories commutes with the action of `C × Dᴹᵒᵖ`,
and a natural transformation is a bimodule transformation exactly when it commutes with these
lineators.  For separable `C` and `D` the product has an averaging datum, so every natural
transformation of bimodule functors has an average that is a bimodule transformation.

## Main definitions and results

* `FusionFieldTheory.Dualizable.pairLinear`: a bimodule functor commutes with `C × Dᴹᵒᵖ`.
* `FusionFieldTheory.Dualizable.bimoduleAverage`: the average as a bimodule transformation.
* `FusionFieldTheory.Dualizable.exists_bimodule_regular`: bimodule transformations between
  functors of semisimple bimodule categories are von Neumann regular.
-/

open CategoryTheory MonoidalCategory MonoidalOpposite TensorCat
open scoped MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

noncomputable section

namespace FusionFieldTheory.Dualizable

universe w v

attribute [local instance] FinBimodCat.pairAction

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v + 1} k} {M N : FinBimodCat k C D}

/-- The lineator of a bimodule functor at a pair: the left one followed by the right one. -/
def pairLineator (F : M ⟶ N) (x : C.carrier × D.mop.carrier) (m : M.carrier) :
    F.toFunctor.obj (x ⊙ₗ m) ≅ x ⊙ₗ F.toFunctor.obj m where
  hom := δₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m x.2.unmop
  inv := x.1 ⊴ₗ μᵣ F.toFunctor m x.2.unmop ≫ μₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop)
  hom_inv_id := by
    rw [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
      Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.actionHomRight_id, Category.id_comp,
      Functor.LeftLinear.δₗ_comp_μₗ]
    rfl
  inv_hom_id := by
    rw [Category.assoc, Functor.LeftLinear.μₗ_comp_δₗ_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
      MonoidalLeftAction.actionHomRight_id]
    rfl

/-- A bimodule functor commutes with the action of the pairs. -/
instance pairLinear (F : M ⟶ N) : F.toFunctor.LeftLinear (C.carrier × D.mop.carrier) :=
  leftLinearOfLineator F.toFunctor (pairLineator F)
    (fun {x x'} f m => by
      change F.toFunctor.map (f.1 ⊵ₗ (m ⊙ᵣ x.2.unmop) ≫ x'.1 ⊴ₗ m ⊴ᵣ f.2.unmop) ≫
          δₗ F.toFunctor x'.1 (m ⊙ᵣ x'.2.unmop) ≫ x'.1 ⊴ₗ δᵣ F.toFunctor m x'.2.unmop =
        (δₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m x.2.unmop) ≫
          f.1 ⊵ₗ (F.toFunctor.obj m ⊙ᵣ x.2.unmop) ≫
            x'.1 ⊴ₗ F.toFunctor.obj m ⊴ᵣ f.2.unmop
      simp only [Functor.map_comp, Category.assoc]
      rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp,
        δᵣ_naturality_right, MonoidalLeftAction.actionHomRight_comp, δₗ_naturality_left_assoc,
        MonoidalLeftAction.action_exchange_assoc])
    (fun x m m' g => by
      change F.toFunctor.map (x.1 ⊴ₗ g ⊵ᵣ x.2.unmop) ≫
          δₗ F.toFunctor x.1 (m' ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m' x.2.unmop =
        (δₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m x.2.unmop) ≫
          x.1 ⊴ₗ F.toFunctor.map g ⊵ᵣ x.2.unmop
      rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp,
        δᵣ_naturality_left, MonoidalLeftAction.actionHomRight_comp, Category.assoc])
    (fun x y m => by
      change (δₗ F.toFunctor (x.1 ⊗ y.1) (m ⊙ᵣ (y.2.unmop ⊗ x.2.unmop)) ≫
            (x.1 ⊗ y.1) ⊴ₗ δᵣ F.toFunctor m (y.2.unmop ⊗ x.2.unmop)) ≫
          (BimoduleCategory.prodAssocIso x.1 y.1 (F.toFunctor.obj m) x.2.unmop y.2.unmop).hom =
        F.toFunctor.map (BimoduleCategory.prodAssocIso x.1 y.1 m x.2.unmop y.2.unmop).hom ≫
          (δₗ F.toFunctor x.1 ((y.1 ⊙ₗ (m ⊙ᵣ y.2.unmop)) ⊙ᵣ x.2.unmop) ≫
            x.1 ⊴ₗ δᵣ F.toFunctor (y.1 ⊙ₗ (m ⊙ᵣ y.2.unmop)) x.2.unmop) ≫
          x.1 ⊴ₗ (δₗ F.toFunctor y.1 (m ⊙ᵣ y.2.unmop) ≫
            y.1 ⊴ₗ δᵣ F.toFunctor m y.2.unmop) ⊵ᵣ x.2.unmop
      simp only [BimoduleCategory.prodAssocIso_hom, Functor.map_comp, Category.assoc,
        MonoidalLeftAction.tensor_actionHomRight, Iso.inv_hom_id_assoc]
      rw [δₗ_associativity_assoc, δₗ_naturality_right_assoc, δₗ_naturality_right_assoc]
      simp only [← MonoidalLeftAction.actionHomRight_comp x.1,
        MonoidalRightAction.comp_actionHomLeft]
      congr 3
      have hm : F.toFunctor.map
            (BimoduleCategory.middleAssocIso y.1 (m ⊙ᵣ y.2.unmop) x.2.unmop).inv ≫
          δᵣ F.toFunctor (y.1 ⊙ₗ (m ⊙ᵣ y.2.unmop)) x.2.unmop ≫
            δₗ F.toFunctor y.1 (m ⊙ᵣ y.2.unmop) ⊵ᵣ x.2.unmop =
          δₗ F.toFunctor y.1 ((m ⊙ᵣ y.2.unmop) ⊙ᵣ x.2.unmop) ≫
            y.1 ⊴ₗ δᵣ F.toFunctor (m ⊙ᵣ y.2.unmop) x.2.unmop ≫
              (BimoduleCategory.middleAssocIso y.1 (F.toFunctor.obj (m ⊙ᵣ y.2.unmop))
                x.2.unmop).inv := by
        rw [← cancel_mono (BimoduleCategory.middleAssocIso y.1
          (F.toFunctor.obj (m ⊙ᵣ y.2.unmop)) x.2.unmop).hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← F.middle, ← F.toFunctor.map_comp_assoc, Iso.inv_hom_id, F.toFunctor.map_id,
          Category.id_comp]
      rw [reassoc_of% hm, ← BimoduleCategory.middle_inv_natural, δₗ_naturality_right_assoc]
      simp only [← MonoidalLeftAction.actionHomRight_comp_assoc y.1, δᵣ_associativity])
    (fun m => by
      change (δₗ F.toFunctor (𝟙_ C.carrier) (m ⊙ᵣ 𝟙_ D.carrier) ≫
            (𝟙_ C.carrier) ⊴ₗ δᵣ F.toFunctor m (𝟙_ D.carrier)) ≫
          (λₗ (F.toFunctor.obj m ⊙ᵣ 𝟙_ D.carrier)).hom ≫ (ρᵣ (F.toFunctor.obj m)).hom =
        F.toFunctor.map ((λₗ (m ⊙ᵣ 𝟙_ D.carrier)).hom ≫ (ρᵣ m).hom)
      rw [Category.assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc,
        δᵣ_unitality_hom, δₗ_unitality_hom_assoc, F.toFunctor.map_comp])

/-- The lineator at a pair. -/
theorem pair_δₗ (F : M ⟶ N) (x : C.carrier × D.mop.carrier) (m : M.carrier) :
    δₗ F.toFunctor x m =
      δₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m x.2.unmop :=
  rfl

/-- A bimodule transformation commutes with the lineators at the pairs. -/
theorem isLinearTransformation_val {F G : M ⟶ N} (η : F ⟶ G) :
    IsLinearTransformation (C.carrier × D.mop.carrier) η.1 := fun x m => by
  change (δₗ F.toFunctor x.1 (m ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ F.toFunctor m x.2.unmop) ≫
      x.1 ⊴ₗ η.1.app m ⊵ᵣ x.2.unmop =
    η.1.app (x.1 ⊙ₗ (m ⊙ᵣ x.2.unmop)) ≫
      δₗ G.toFunctor x.1 (m ⊙ᵣ x.2.unmop) ≫ x.1 ⊴ₗ δᵣ G.toFunctor m x.2.unmop
  rw [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, η.2.2,
    MonoidalLeftAction.actionHomRight_comp, reassoc_of% (η.2.1 x.1 (m ⊙ᵣ x.2.unmop))]

/-- A transformation that commutes with the lineators at the pairs is a bimodule
transformation. -/
theorem isBimoduleTransformation_of_isLinear {F G : M ⟶ N} {η : F.toFunctor ⟶ G.toFunctor}
    (h : IsLinearTransformation (C.carrier × D.mop.carrier) η) :
    IsBimoduleTransformation C.carrier D.carrier η := by
  have key : ∀ (c : C.carrier) (m : M.carrier) (d : D.carrier),
      (δₗ F.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ F.toFunctor m d) ≫ c ⊴ₗ η.app m ⊵ᵣ d =
        η.app (c ⊙ₗ (m ⊙ᵣ d)) ≫ δₗ G.toFunctor c (m ⊙ᵣ d) ≫ c ⊴ₗ δᵣ G.toFunctor m d :=
    fun c m d => h (c, mop d) m
  constructor
  · intro c m
    have e := congrArg (· ≫ c ⊴ₗ (ρᵣ (G.toFunctor.obj m)).hom) (key c m (𝟙_ D.carrier))
    simp only [Category.assoc, ← MonoidalLeftAction.actionHomRight_comp,
      ← MonoidalRightAction.actionUnitIso_hom_naturality, δᵣ_unitality_hom,
      δᵣ_unitality_hom_assoc] at e
    rw [MonoidalLeftAction.actionHomRight_comp, ← δₗ_naturality_right_assoc,
      ← δₗ_naturality_right, ← η.naturality_assoc] at e
    exact (cancel_epi _).1 e
  · intro m d
    have e := congrArg (· ≫ (λₗ (G.toFunctor.obj m ⊙ᵣ d)).hom) (key (𝟙_ C.carrier) m d)
    simp only [Category.assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      ← MonoidalLeftAction.actionUnitIso_hom_naturality_assoc, δₗ_unitality_hom_assoc] at e
    rw [← η.naturality_assoc] at e
    exact (cancel_epi _).1 e

section Separable

/-- The action of a fixed pair is additive. -/
instance additive_pairAction (x : C.carrier × D.mop.carrier) :
    (MonoidalLeftAction.actionLeft M.carrier x).Additive :=
  (M.isRightExactLinear_pairActionFunctor_obj x).1

variable (hC : IsSeparable k C.carrier) (hD : IsSeparable k D.carrier)

include hC hD in
/-- The pairs have an averaging datum that is universal for functors additive in each
variable. -/
theorem exists_pairDatum :
    ∃ Δ : AveragingDatum (C.carrier × D.mop.carrier),
      ∀ (L : Type (v + 1)) [Category.{v} L] [Preadditive L] (G : C.carrier × D.mop.carrier ⥤ L),
        (∀ d, (Prod.sectL C.carrier d ⋙ G).Additive) →
          (∀ c, (Prod.sectR c D.mop.carrier ⋙ G).Additive) → Δ.IsUniversalFor G := by
  obtain ⟨Δ₁, h₁⟩ := Separable.exists_averagingDatum hC
  obtain ⟨Δ₂, h₂⟩ := Separable.exists_averagingDatum (D.isSeparable_mop hD)
  exact AveragingDatum.exists_prod Δ₁ h₁ Δ₂ h₂

/-- An averaging datum of the pairs. -/
def pairDatum : AveragingDatum (C.carrier × D.mop.carrier) :=
  (exists_pairDatum hC hD).choose

/-- The action on an object followed by an additive functor is universal for the datum. -/
theorem isUniversalFor_actionRight (m : M.carrier) {L : Type (v + 1)} [Category.{v} L]
    [Preadditive L] (G : M.carrier ⥤ L) [G.Additive] :
    (pairDatum hC hD).IsUniversalFor
      (MonoidalLeftAction.actionRight (C.carrier × D.mop.carrier) m ⋙ G) := by
  have h := M.isRightExactBilinear_curry_pairActionFunctor_flip_obj m
  refine (exists_pairDatum hC hD).choose_spec L _ (fun d => ?_) fun c => ?_
  · have := (h.2 d).1
    exact (inferInstance :
      ((Functor.curry.obj (M.pairActionFunctor.flip.obj m)).flip.obj d ⋙ G).Additive)
  · have := (h.1 c).1
    exact (inferInstance :
      ((Functor.curry.obj (M.pairActionFunctor.flip.obj m)).obj c ⋙ G).Additive)

/-- The average of a natural transformation of bimodule functors, as a bimodule
transformation. -/
def bimoduleAverage {F G : M ⟶ N} (ψ : F.toFunctor ⟶ G.toFunctor) : F ⟶ G :=
  ⟨linearAverage (pairDatum hC hD) ψ, isBimoduleTransformation_of_isLinear fun x m => by
    obtain ⟨r₁⟩ := C.rigid
    obtain ⟨r₂⟩ := D.mop.rigid
    let _ := exactPairingProd x.1 x.1ᘁ x.2 x.2ᘁ
    have := F.isRightExactLinear.1
    exact linearAverage_lineator (pairDatum hC hD) ψ x (x.1ᘁ, x.2ᘁ) m
      (isUniversalFor_actionRight hC hD _ F.toFunctor)
      (isUniversalFor_actionRight hC hD m
        (MonoidalLeftAction.actionLeft M.carrier x ⋙ F.toFunctor))⟩

/-- The average fixes bimodule transformations. -/
theorem bimoduleAverage_val {F G : M ⟶ N} (η : F ⟶ G) : bimoduleAverage hC hD η.1 = η :=
  BimoduleFunctor.hom_ext (linearAverage_eq_self _ (isLinearTransformation_val η))

/-- Averaging commutes with bimodule transformations on both sides. -/
theorem bimoduleAverage_comp {F' F G G' : M ⟶ N} (a : F' ⟶ F)
    (ψ : F.toFunctor ⟶ G.toFunctor) (b : G ⟶ G') :
    bimoduleAverage hC hD (a.1 ≫ ψ ≫ b.1) = a ≫ bimoduleAverage hC hD ψ ≫ b :=
  BimoduleFunctor.hom_ext
    (linearAverage_comp _ ψ (isLinearTransformation_val a) (isLinearTransformation_val b))

include hC hD in
/-- Bimodule transformations between functors of semisimple bimodule categories are von Neumann
regular. -/
theorem exists_bimodule_regular [IsSemisimple M.carrier] [IsSemisimple N.carrier]
    {F G : M ⟶ N} (f : F ⟶ G) : ∃ g : G ⟶ F, f ≫ g ≫ f = f := by
  have : PerfectField k := hC.1
  have := M.isFiniteAbelian
  have := N.isFiniteAbelian
  have := F.isRightExactLinear.1
  have := F.isRightExactLinear.2.1
  have := G.isRightExactLinear.1
  have := G.isRightExactLinear.2.1
  obtain ⟨P⟩ := nonempty_separableGenerator k M.carrier
  obtain ⟨θ, hθ⟩ := P.exists_regular
    (fun f => SemisimpleAbelian.exists_regular_of_isSemisimple k f) f.1
  exact ⟨bimoduleAverage hC hD θ, by rw [← bimoduleAverage_comp, hθ, bimoduleAverage_val]⟩

end Separable

end FusionFieldTheory.Dualizable
