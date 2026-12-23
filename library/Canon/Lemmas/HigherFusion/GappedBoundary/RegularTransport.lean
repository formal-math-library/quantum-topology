/-
The relative Deligne–Kelly product with a module category equivalent to the regular one.
-/
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.RelativeDeligneKelly
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Relative products with the regular module category

If the left `C`-module category `N` is equivalent to `C` by a module functor `e`, then
`R ⊠_C N` is `R`: for a universal balanced functor `B : R × N → P` and an object `n₁` with
`e n₁ ≅ 𝟙` the functor `r ↦ B (r, n₁)` is an equivalence.

* `HigherFusion.isEquivalence_flip_obj_of_regular`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

noncomputable section

namespace HigherFusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {N : Type u} [Category.{v} N]
  [MonoidalLeftAction C N] (e : N ⥤ C) [e.LeftLinear C]

/-- For a fully faithful module functor to the regular module category, an object over the
unit carries every object as an action on it. -/
def regularSection [e.Full] [e.Faithful] {n₁ : N} (ν : e.obj n₁ ≅ 𝟙_ C) (n : N) :
    e.obj n ⊙ₗ n₁ ≅ n :=
  e.preimageIso ((Functor.LeftLinear.μₗIso e (e.obj n) n₁).symm ≪≫
    whiskerLeftIso (e.obj n) ν ≪≫ ρ_ (e.obj n))

theorem map_regularSection [e.Full] [e.Faithful] {n₁ : N} (ν : e.obj n₁ ≅ 𝟙_ C) (n : N) :
    e.map (regularSection e ν n).hom =
      δₗ e (e.obj n) n₁ ≫ e.obj n ◁ ν.hom ≫ (ρ_ (e.obj n)).hom :=
  e.map_preimage _

/-- The section is compatible with the action. -/
theorem regularSection_action [e.Full] [e.Faithful] {n₁ : N} (ν : e.obj n₁ ≅ 𝟙_ C) (c : C)
    (n : N) :
    (μₗ e c n) ⊵ₗ n₁ ≫ (regularSection e ν (c ⊙ₗ n)).hom =
      (αₗ c (e.obj n) n₁).hom ≫ c ⊴ₗ (regularSection e ν n).hom := by
  apply e.map_injective
  rw [← cancel_mono (δₗ e c n), e.map_comp, e.map_comp, map_regularSection]
  simp only [Category.assoc]
  have h1 : e.map (c ⊴ₗ (regularSection e ν n).hom) ≫ δₗ e c n =
      δₗ e c (e.obj n ⊙ₗ n₁) ≫ c ◁ e.map (regularSection e ν n).hom :=
    δₗ_naturality_right e c _
  have h2 : e.map (αₗ c (e.obj n) n₁).hom ≫ δₗ e c (e.obj n ⊙ₗ n₁) ≫
      c ◁ δₗ e (e.obj n) n₁ =
        δₗ e (c ⊗ e.obj n) n₁ ≫ (α_ c (e.obj n) (e.obj n₁)).hom :=
    (δₗ_associativity e c (e.obj n) n₁).symm
  have h3 : e.map (μₗ e c n ⊵ₗ n₁) ≫ δₗ e (e.obj (c ⊙ₗ n)) n₁ =
      δₗ e (c ⊗ e.obj n) n₁ ≫ μₗ e c n ▷ e.obj n₁ :=
    δₗ_naturality_left e _ _
  rw [h1, map_regularSection, whiskerLeft_comp, whiskerLeft_comp, reassoc_of% h2,
    reassoc_of% h3, ← whisker_exchange_assoc, rightUnitor_naturality_assoc]
  rw [Functor.LeftLinear.μₗ_comp_δₗ, Category.comp_id]
  change δₗ e (c ⊗ e.obj n) n₁ ≫ (c ⊗ e.obj n) ◁ ν.hom ≫ (ρ_ (c ⊗ e.obj n)).hom = _
  simp

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive N] [Linear k N]
  {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R] [MonoidalRightAction C R]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

/-- If `e : N ⥤ C` is a right exact linear equivalence of left module categories and `n₁` lies
over the unit, then for every relative Deligne–Kelly product `B : R × N → P` the functor
`r ↦ B (r, n₁)` is an equivalence. -/
theorem isEquivalence_flip_obj_of_regular [e.IsEquivalence] (he : IsRightExactLinear k e)
    (hR : IsRightExactBilinear k (MonoidalRightAction.curriedAction C R)) [HasFiniteColimits R]
    {B : BalancedFunctor k C R N P} (hB : IsRelativeDeligneKellyProduct k B)
    {n₁ : N} (ν : e.obj n₁ ≅ 𝟙_ C) : (B.functor.flip.obj n₁).IsEquivalence := by
  have := hB.hasFiniteColimits
  let _ : (𝟭 R).RightLinear C := TensorCat.rightLinearId
  let B₀ := BalancedFunctor.ofRightAction k C R hR
  let T : BalancedFunctor k C R N R :=
    { functor := B₀.functor ⋙ (Functor.whiskeringLeft N C R).obj e
      isRightExactBilinear :=
        ⟨fun r => he.comp (B₀.isRightExactBilinear.1 r), fun n =>
            B₀.isRightExactBilinear.2 (e.obj n)⟩
      balancing := fun r c n => B₀.restrictBalancing (𝟭 R) e r c n
      balancing_naturality := fun f g h => B₀.restrictBalancing_naturality (𝟭 R) e f g h
      pentagon := fun r c c' n => B₀.restrictBalancing_pentagon (𝟭 R) e r c c' n
      triangle := fun r n => B₀.restrictBalancing_triangle (𝟭 R) e r n }
  have := hB.isEquivalence R
  have := hB.isEquivalence P
  obtain ⟨⟨K, hK⟩, ⟨κ'⟩⟩ := Functor.EssSurj.mem_essImage (F := B.postcompFunctor R) T
  let J : R ⥤ P := B.functor.flip.obj n₁
  have hJ : IsRightExactLinear k J := B.isRightExactBilinear.2 n₁
  let κ := BalancedFunctor.functorIso κ'
  let kap : ∀ r n, K.obj ((B.functor.obj r).obj n) ≅ r ⊙ᵣ e.obj n := fun r n =>
    (κ.app r).app n
  have kap_right : ∀ r {n n' : N} (g : n ⟶ n'),
      K.map ((B.functor.obj r).map g) ≫ (kap r n').hom = (kap r n).hom ≫ r ⊴ᵣ e.map g :=
    fun r _ _ g => (κ.hom.app r).naturality g
  have kap_left : ∀ {r r' : R} (f : r ⟶ r') (n : N),
      K.map ((B.functor.map f).app n) ≫ (kap r' n).hom = (kap r n).hom ≫ f ⊵ᵣ e.obj n :=
    fun f n => congrArg (fun t => t.app n) (κ.hom.naturality f)
  have hκ : ∀ r c n, K.map (B.balancing r c n).hom ≫ (kap r (c ⊙ₗ n)).hom =
      (kap (r ⊙ᵣ c) n).hom ≫ (αᵣ r c (e.obj n)).inv ≫ r ⊴ᵣ μₗ e c n := by
    intro r c n
    refine (κ'.hom.comm r c n).trans (congrArg ((kap (r ⊙ᵣ c) n).hom ≫ ·) ?_)
    change (𝟙 (r ⊙ᵣ c)) ⊵ᵣ e.obj n ≫ (αᵣ r c (e.obj n)).inv ≫ r ⊴ᵣ μₗ e c n = _
    simp
  have unit : J ⋙ K ≅ 𝟭 R := NatIso.ofComponents
    (fun r => kap r n₁ ≪≫ ((MonoidalRightAction.curriedAction C R).flip.obj r).mapIso ν ≪≫ ρᵣ r)
    fun {r r'} f => by
      have h := kap_left f n₁
      change K.map ((B.functor.map f).app n₁) ≫
          (kap r' n₁).hom ≫ r' ⊴ᵣ ν.hom ≫ (ρᵣ r').hom =
        ((kap r n₁).hom ≫ r ⊴ᵣ ν.hom ≫ (ρᵣ r).hom) ≫ f
      rw [reassoc_of% h]
      rw [← MonoidalRightAction.action_exchange_assoc]
      simp
  let ψ : (B.postcompFunctor P).obj ⟨K ⋙ J, hK.comp hJ⟩ ≅
      (B.postcompFunctor P).obj ⟨𝟭 P, isRightExactLinear_id⟩ :=
    BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun r => NatIso.ofComponents
          (fun n => J.mapIso (kap r n) ≪≫ B.balancing r (e.obj n) n₁ ≪≫
            (B.functor.obj r).mapIso (regularSection e ν n))
          fun {n n'} g => by
            have h := congrArg J.map (kap_right r g)
            simp only [J.map_comp] at h
            change J.map (K.map ((B.functor.obj r).map g)) ≫ J.map ((kap r n').hom) ≫
                (B.balancing r (e.obj n') n₁).hom ≫
                  (B.functor.obj r).map (regularSection e ν n').hom =
              (J.map ((kap r n).hom) ≫ (B.balancing r (e.obj n) n₁).hom ≫
                  (B.functor.obj r).map (regularSection e ν n).hom) ≫ (B.functor.obj r).map g
            rw [reassoc_of% h]
            have hb : J.map (r ⊴ᵣ e.map g) ≫ (B.balancing r (e.obj n') n₁).hom =
                (B.balancing r (e.obj n) n₁).hom ≫ (B.functor.obj r).map (e.map g ⊵ₗ n₁) := by
              simpa [J] using B.balancing_naturality (𝟙 r) (e.map g) (𝟙 n₁)
            have hσ : e.map g ⊵ₗ n₁ ≫ (regularSection e ν n').hom =
                (regularSection e ν n).hom ≫ g := by
              apply e.map_injective
              rw [e.map_comp, e.map_comp, map_regularSection, map_regularSection,
                reassoc_of% (δₗ_naturality_left e (e.map g) n₁)]
              change δₗ e (e.obj n) n₁ ≫ e.map g ▷ e.obj n₁ ≫ _ = _
              simp [← whisker_exchange_assoc]
            rw [reassoc_of% hb, ← Functor.map_comp, hσ, Functor.map_comp]
            simp only [Category.assoc])
        fun {r r'} f => by
          ext n
          have h := congrArg J.map (kap_left f n)
          simp only [J.map_comp] at h
          change J.map (K.map ((B.functor.map f).app n)) ≫ J.map ((kap r' n).hom) ≫
              (B.balancing r' (e.obj n) n₁).hom ≫
                (B.functor.obj r').map (regularSection e ν n).hom =
            (J.map ((kap r n).hom) ≫ (B.balancing r (e.obj n) n₁).hom ≫
                (B.functor.obj r).map (regularSection e ν n).hom) ≫ (B.functor.map f).app n
          rw [reassoc_of% h]
          have hb : J.map (f ⊵ᵣ e.obj n) ≫ (B.balancing r' (e.obj n) n₁).hom =
              (B.balancing r (e.obj n) n₁).hom ≫ (B.functor.map f).app (e.obj n ⊙ₗ n₁) := by
            simpa [J] using B.balancing_naturality f (𝟙 (e.obj n)) (𝟙 n₁)
          rw [reassoc_of% hb, ← (B.functor.map f).naturality]
          simp only [Category.assoc])
      fun r c n => by
        have h := congrArg J.map (hκ r c n)
        simp only [J.map_comp] at h
        change J.map (K.map (B.balancing r c n).hom) ≫ J.map ((kap r (c ⊙ₗ n)).hom) ≫
            (B.balancing r (e.obj (c ⊙ₗ n)) n₁).hom ≫
              (B.functor.obj r).map (regularSection e ν (c ⊙ₗ n)).hom =
          (J.map ((kap (r ⊙ᵣ c) n).hom) ≫ (B.balancing (r ⊙ᵣ c) (e.obj n) n₁).hom ≫
              (B.functor.obj (r ⊙ᵣ c)).map (regularSection e ν n).hom) ≫
            (B.balancing r c n).hom
        rw [reassoc_of% h]
        have hb : J.map (r ⊴ᵣ μₗ e c n) ≫ (B.balancing r (e.obj (c ⊙ₗ n)) n₁).hom =
            (B.balancing r (c ⊗ e.obj n) n₁).hom ≫
              (B.functor.obj r).map (μₗ e c n ⊵ₗ n₁) := by
          simpa [J] using B.balancing_naturality (𝟙 r) (μₗ e c n) (𝟙 n₁)
        have hp : J.map (αᵣ r c (e.obj n)).inv ≫ (B.balancing r (c ⊗ e.obj n) n₁).hom ≫
            (B.functor.obj r).map (αₗ c (e.obj n) n₁).hom =
              (B.balancing (r ⊙ᵣ c) (e.obj n) n₁).hom ≫
                (B.balancing r c (e.obj n ⊙ₗ n₁)).hom := by
          rw [← B.pentagon r c (e.obj n) n₁, ← Category.assoc]
          simp [J, ← NatTrans.comp_app, ← Functor.map_comp]
        have hn : (B.functor.obj (r ⊙ᵣ c)).map (regularSection e ν n).hom ≫
            (B.balancing r c n).hom = (B.balancing r c (e.obj n ⊙ₗ n₁)).hom ≫
              (B.functor.obj r).map (c ⊴ₗ (regularSection e ν n).hom) := by
          simpa using B.balancing_naturality (𝟙 r) (𝟙 c) (regularSection e ν n).hom
        rw [reassoc_of% hb, ← Functor.map_comp, regularSection_action, Functor.map_comp,
          reassoc_of% hp, ← hn]
        simp only [Category.assoc]
  let η : (⟨K ⋙ J, hK.comp hJ⟩ : (rightExactLinear k P P).FullSubcategory) ≅
      ⟨𝟭 P, isRightExactLinear_id⟩ := (B.postcompFunctor P).preimageIso ψ
  exact (CategoryTheory.Equivalence.mk J K unit.symm
      ((ObjectProperty.ι _).mapIso η)).isEquivalence_functor

end HigherFusion
