/-
Invertible centered bimodule categories carry morphisms of the centre along.
-/
import Canon.PrTensor.CenteredComposite
import Canon.Lemmas.PrTensor.RelativeProductGenerators
import Canon.Lemmas.PrTensor.BalancedCentering
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Transfer of central morphisms through invertible bimodules

Let `N` and `M` be centered bimodule categories with `N ⊠_C M` equivalent to `D`. A morphism
between values of the central functor of `C` that commutes with the half-braidings acts on `N`,
hence on `N ⊠_C M`, hence on `D`, where it is such a morphism between the values of the central
functor of `D`. Families that are jointly epimorphic go to families of the same kind, so nothing
that has maps from the unit on one side loses them on the other.

## Main results

* `HigherFusion.eq_zero_of_map_jointly_epi`: cocontinuous functors keep jointly epimorphic
  families.
* `HigherFusion.exists_centerHom_of_invertible`: the transfer.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

universe u

namespace HigherFusion

variable {k : Type u} [Field k]

/-- A cocontinuous linear functor keeps families of morphisms out of one object that are
jointly epimorphic. -/
theorem eq_zero_of_map_jointly_epi {A B : Type (u + 1)} [Category.{u} A] [Preadditive A]
    [Linear k A] [Category.{u} B] [Preadditive B] [Linear k B] [HasCoproducts.{u} A]
    {G : A ⥤ B} (hG : IsCocontinuousLinear k G) {ι : Type u} {x y : A} {f : ι → (x ⟶ y)}
    (hf : ∀ {z : A} (h : y ⟶ z), (∀ i, f i ≫ h = 0) → h = 0) {z : B} (h : G.obj y ⟶ z)
    (h0 : ∀ i, G.map (f i) ≫ h = 0) : h = 0 := by
  have := hG.1
  have := hG.2.2
  have : Epi (Sigma.desc f) := Preadditive.epi_of_cancel_zero _ fun g hg => hf g fun i => by
    rw [← Sigma.ι_desc f i, Category.assoc, hg, comp_zero]
  rw [← cancel_epi (G.map (Sigma.desc f)), comp_zero]
  refine (isColimitOfPreserves G (coproductIsCoproduct fun _ : ι => x)).hom_ext fun ⟨i⟩ => ?_
  change G.map (Sigma.ι (fun _ : ι => x) i) ≫ _ = G.map (Sigma.ι (fun _ : ι => x) i) ≫ _
  rw [← G.map_comp_assoc, Sigma.ι_desc, h0, comp_zero]

section Monoidal

variable {V : Type*} [Category V] [MonoidalCategory V]

/-- A crossing at an object isomorphic to the unit that commutes with the crossings of its two
ends, moved to the unit, is a morphism that commutes with them. -/
theorem comm_of_crossing {u v a d : V} (ι : a ≅ 𝟙_ V) (T : u ⊗ a ⟶ a ⊗ v)
    (τu : u ⊗ d ⟶ d ⊗ u) (τv : v ⊗ d ⟶ d ⊗ v)
    (h : (u ◁ (d ◁ ι.hom ≫ (ρ_ d).hom ≫ (λ_ d).inv ≫ ι.inv ▷ d)) ≫ (α_ u a d).inv ≫ T ▷ d ≫
        (α_ a v d).hom ≫ a ◁ τv ≫ (α_ a d v).inv =
      (α_ u d a).inv ≫ τu ▷ a ≫ (α_ d u a).hom ≫ d ◁ T ≫ (α_ d a v).inv ≫
        (d ◁ ι.hom ≫ (ρ_ d).hom ≫ (λ_ d).inv ≫ ι.inv ▷ d) ▷ v) :
    ((ρ_ u).inv ≫ u ◁ ι.inv ≫ T ≫ ι.hom ▷ v ≫ (λ_ v).hom) ▷ d ≫ τv =
      τu ≫ d ◁ ((ρ_ u).inv ≫ u ◁ ι.inv ≫ T ≫ ι.hom ▷ v ≫ (λ_ v).hom) := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : u ⟶ v, T = u ◁ ι.hom ≫ (ρ_ u).hom ≫ ψ ≫ (λ_ v).inv ≫ ι.inv ▷ v :=
    ⟨(ρ_ u).inv ≫ u ◁ ι.inv ≫ T ≫ ι.hom ▷ v ≫ (λ_ v).hom, by simp⟩
  have e : (ρ_ u).inv ≫ u ◁ ι.inv ≫ (u ◁ ι.hom ≫ (ρ_ u).hom ≫ ψ ≫ (λ_ v).inv ≫ ι.inv ▷ v) ≫
      ι.hom ▷ v ≫ (λ_ v).hom = ψ := by simp
  rw [e]
  have h' := congrArg (fun t => (ρ_ (u ⊗ d)).inv ≫ (α_ u d (𝟙_ V)).hom ≫ u ◁ d ◁ ι.inv ≫ t ≫
    (ι.hom ▷ d) ▷ v ≫ (λ_ d).hom ▷ v) h
  have l : (ρ_ (u ⊗ d)).inv ≫ (α_ u d (𝟙_ V)).hom ≫ u ◁ d ◁ ι.inv ≫
      (u ◁ (d ◁ ι.hom ≫ (ρ_ d).hom ≫ (λ_ d).inv ≫ ι.inv ▷ d)) ≫ (α_ u a d).inv ≫
        (u ◁ ι.hom ≫ (ρ_ u).hom ≫ ψ ≫ (λ_ v).inv ≫ ι.inv ▷ v) ▷ d ≫
        (α_ a v d).hom ≫ a ◁ τv ≫ (α_ a d v).inv ≫ (ι.hom ▷ d) ▷ v ≫ (λ_ d).hom ▷ v =
      ψ ▷ d ≫ τv := by
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc u (d ◁ ι.inv),
      ← MonoidalCategory.whiskerLeft_comp d ι.inv, Iso.inv_hom_id,
      associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc (u ◁ ι.inv) (u ◁ ι.hom),
      ← MonoidalCategory.whiskerLeft_comp u ι.inv, Iso.inv_hom_id,
      associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc,
      ← comp_whiskerRight_assoc (ι.inv ▷ d) (ι.hom ▷ d), ← comp_whiskerRight ι.inv ι.hom,
      Iso.inv_hom_id]
    monoidal
  have r : (ρ_ (u ⊗ d)).inv ≫ (α_ u d (𝟙_ V)).hom ≫ u ◁ d ◁ ι.inv ≫
      (α_ u d a).inv ≫ τu ▷ a ≫ (α_ d u a).hom ≫
        d ◁ (u ◁ ι.hom ≫ (ρ_ u).hom ≫ ψ ≫ (λ_ v).inv ≫ ι.inv ▷ v) ≫ (α_ d a v).inv ≫
        (d ◁ ι.hom ≫ (ρ_ d).hom ≫ (λ_ d).inv ≫ ι.inv ▷ d) ▷ v ≫ (ι.hom ▷ d) ▷ v ≫
          (λ_ d).hom ▷ v = τu ≫ d ◁ ψ := by
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc d (u ◁ ι.inv),
      ← MonoidalCategory.whiskerLeft_comp u ι.inv, Iso.inv_hom_id,
      associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc (d ◁ ι.inv) (d ◁ ι.hom),
      ← MonoidalCategory.whiskerLeft_comp d ι.inv, Iso.inv_hom_id,
      ← comp_whiskerRight_assoc (ι.inv ▷ d) (ι.hom ▷ d), ← comp_whiskerRight ι.inv ι.hom,
      Iso.inv_hom_id]
    monoidal
  simp only [Category.assoc] at h'
  exact l.symm.trans (h'.trans r)

end Monoidal

section Regular

variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  {Q : Type (u + 1)} [Category.{u} Q] [MonoidalLeftAction C Q]
  [MonoidalRightAction C Q] [TensorCat.BimoduleCategory C C Q]
  {R : Type (u + 1)} [Category.{u} R] [MonoidalLeftAction C R]
  [MonoidalRightAction C R] [TensorCat.BimoduleCategory C C R]
  (F : Q ⥤ R) [F.LeftLinear C] [F.RightLinear C]
  (hF : ∀ (c : C) (m : Q) (d : C),
    F.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom ≫ δₗ F c (m ⊙ᵣ d) ≫
        (c ⊴ₗ δᵣ F m d) =
      δᵣ F (c ⊙ₗ m) d ≫ (δₗ F c m ⊵ᵣ d) ≫
        (TensorCat.BimoduleCategory.middleAssocIso c (F.obj m) d).hom)

include hF

/-- The image of the middle associator under a bimodule functor, with the left lineator
first. -/
theorem map_middleAssocIso_inv_comp_δᵣ (c : C) (m : Q) (d : C) :
    F.map (TensorCat.BimoduleCategory.middleAssocIso c m d).inv ≫ δᵣ F (c ⊙ₗ m) d =
      δₗ F c (m ⊙ᵣ d) ≫ (c ⊴ₗ δᵣ F m d) ≫
        (TensorCat.BimoduleCategory.middleAssocIso c (F.obj m) d).inv ≫ (μₗ F c m ⊵ᵣ d) := by
  have h := hF c m d
  have e : (δₗ F c m ⊵ᵣ d) ≫ (μₗ F c m ⊵ᵣ d) = 𝟙 _ := by
    rw [← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.δₗ_comp_μₗ,
      MonoidalRightAction.id_actionHomLeft]
  rw [← cancel_epi (F.map (TensorCat.BimoduleCategory.middleAssocIso c m d).hom),
    ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp, reassoc_of% h,
    Iso.hom_inv_id_assoc, e, Category.comp_id]

/-- The image of the middle associator under a bimodule functor, with the right lineator
first. -/
theorem μₗ_comp_map_middleAssocIso_inv (c : C) (m : Q) (d : C) :
    μₗ F c (m ⊙ᵣ d) ≫ F.map (TensorCat.BimoduleCategory.middleAssocIso c m d).inv =
      (c ⊴ₗ δᵣ F m d) ≫ (TensorCat.BimoduleCategory.middleAssocIso c (F.obj m) d).inv ≫
        (μₗ F c m ⊵ᵣ d) ≫ μᵣ F (c ⊙ₗ m) d := by
  have h := map_middleAssocIso_inv_comp_δᵣ F hF c m d =≫ μᵣ F (c ⊙ₗ m) d
  simp only [Category.assoc, Functor.RightLinear.δᵣ_comp_μᵣ, Category.comp_id] at h
  rw [h, Functor.LeftLinear.μₗ_comp_δₗ_assoc]

variable {x z : C} (t : ∀ q : Q, x ⊙ₗ q ⟶ q ⊙ᵣ z)

/-- A family that passes the left action by a crossing does so after a bimodule functor. -/
theorem crossing_left {c : C} (τ : x ⊗ c ⟶ c ⊗ x) (q : Q)
    (h : t (c ⊙ₗ q) = (αₗ x c q).inv ≫ (τ ⊵ₗ q) ≫ (αₗ c x q).hom ≫ (c ⊴ₗ t q) ≫
      (TensorCat.BimoduleCategory.middleAssocIso c q z).inv) :
    (x ⊴ₗ μₗ F c q) ≫ μₗ F x (c ⊙ₗ q) ≫ F.map (t (c ⊙ₗ q)) ≫ δᵣ F (c ⊙ₗ q) z =
      (αₗ x c (F.obj q)).inv ≫ (τ ⊵ₗ F.obj q) ≫ (αₗ c x (F.obj q)).hom ≫
        (c ⊴ₗ (μₗ F x q ≫ F.map (t q) ≫ δᵣ F q z)) ≫
          (TensorCat.BimoduleCategory.middleAssocIso c (F.obj q) z).inv ≫ (μₗ F c q ⊵ᵣ z) := by
  rw [h]
  simp only [F.map_comp, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
  rw [map_middleAssocIso_inv_comp_δᵣ F hF]
  simp
  rw [← μₗ_naturality_left_assoc]
  simp

/-- A family that passes the right action by a crossing does so after a bimodule functor. -/
theorem crossing_right {e : C} (τ : z ⊗ e ⟶ e ⊗ z) (q : Q)
    (h : t (q ⊙ᵣ e) = (TensorCat.BimoduleCategory.middleAssocIso x q e).inv ≫ (t q ⊵ᵣ e) ≫
      (αᵣ q z e).inv ≫ (q ⊴ᵣ τ) ≫ (αᵣ q e z).hom) :
    (x ⊴ₗ μᵣ F q e) ≫ μₗ F x (q ⊙ᵣ e) ≫ F.map (t (q ⊙ᵣ e)) ≫ δᵣ F (q ⊙ᵣ e) z =
      (TensorCat.BimoduleCategory.middleAssocIso x (F.obj q) e).inv ≫
        ((μₗ F x q ≫ F.map (t q) ≫ δᵣ F q z) ⊵ᵣ e) ≫ (αᵣ (F.obj q) z e).inv ≫
          (F.obj q ⊴ᵣ τ) ≫ (αᵣ (F.obj q) e z).hom ≫ (μᵣ F q e ⊵ᵣ z) := by
  rw [h]
  simp only [F.map_comp, Category.assoc]
  rw [reassoc_of% (μₗ_comp_map_middleAssocIso_inv F hF x q e)]
  simp [← MonoidalLeftAction.actionHomRight_comp_assoc]
  have a1 : μᵣ F (q ⊙ᵣ z) e ≫ F.map (αᵣ q z e).inv =
      (δᵣ F q z ⊵ᵣ e) ≫ (αᵣ (F.obj q) z e).inv ≫ μᵣ F q (z ⊗ e) := by
    rw [← μᵣ_associativity_inv, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalRightAction.id_actionHomLeft, Category.id_comp]
  rw [← μᵣ_naturality_left_assoc, reassoc_of% a1, ← μᵣ_naturality_right_assoc]
  simp

end Regular

section Transfer

variable {A B : BrTensCat k} {C D : CentralAlg A B} {N : CenteredBimod D C}
  {M : CenteredBimod C D} {Q : CenteredBimod D D}

/-- Morphisms of the centre of `C` between values of its central functor give such morphisms
for `D` when a composite `N ⊠_C M` is equivalent to the identity 2-morphism of `D`; a jointly
epimorphic family gives a jointly epimorphic family. -/
theorem exists_centerHom_of_invertible (c : CenteredBimod.Composite N M Q)
    (e : Bicategory.Equivalence Q (CenteredBimod.regular D)) {p q : A.carrier × B.bop.carrier}
    {ι : Type u} (φ : ι → (C.functor.obj p ⟶ C.functor.obj q))
    (hφ : ∀ {z : C.carrier} (h : (C.functor.obj q).1 ⟶ z), (∀ i, (φ i).f ≫ h = 0) → h = 0) :
    ∃ ψ : ι → (D.functor.obj p ⟶ D.functor.obj q),
      ∀ {z : D.carrier} (h : (D.functor.obj q).1 ⟶ z), (∀ i, (ψ i).f ≫ h = 0) → h = 0 := by
  have hQ := c.toComposite.bimoduleStructure.2
  have hU := c.toComposite.isRelativeDeligneKellyProduct
  have hl := Q.toBimodCatB.leftAction_bilinear.1
  have hr := Q.toBimodCatB.rightAction_bilinear.1
  have := Q.toBimodCatB.isLocallyPresentable
  let U := c.toComposite.functor
  let eM : ι → ∀ n : N.carrier, (D.functor.obj p).1 ⊙ₗ n ⟶ n ⊙ᵣ (C.functor.obj q).1 :=
    fun i n => (N.centering p n).hom ≫ n ⊴ᵣ (φ i).f
  let eN : ∀ m : M.carrier, (C.functor.obj q).1 ⊙ₗ m ⟶ m ⊙ᵣ (D.functor.obj q).1 :=
    fun m => (M.centering q m).hom
  have eM_nat : ∀ i {n n' : N.carrier} (f : n ⟶ n'),
      ((D.functor.obj p).1 ⊴ₗ f) ≫ eM i n' = eM i n ≫ (f ⊵ᵣ (C.functor.obj q).1) :=
    fun i n n' f => by
      simp only [eM, Category.assoc]
      rw [reassoc_of% (N.actionHomRight_comp_centering p f),
        MonoidalRightAction.action_exchange]
  have eM_right : ∀ i (n : N.carrier) (d : C.carrier), eM i (n ⊙ᵣ d) =
      (TensorCat.BimoduleCategory.middleAssocIso (D.functor.obj p).1 n d).inv ≫
        (eM i n ⊵ᵣ d) ≫ (αᵣ n (C.functor.obj q).1 d).inv ≫
          (n ⊴ᵣ ((C.functor.obj q).2.β d).hom) ≫ (αᵣ n d (C.functor.obj q).1).hom :=
    fun i n d => by
      simp only [eM, N.centering_right, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
      have h1 := congrArg (fun t => n ⊴ᵣ t) ((φ i).comm d)
      simp only [MonoidalRightAction.actionHomRight_comp] at h1
      have h2 : (αᵣ n d (C.functor.obj p).1).hom ≫ (n ⊙ᵣ d) ⊴ᵣ (φ i).f =
          n ⊴ᵣ (d ◁ (φ i).f) ≫ (αᵣ n d (C.functor.obj q).1).hom := by simp
      have h3 : (αᵣ n (C.functor.obj p).1 d).inv ≫ n ⊴ᵣ ((φ i).f ▷ d) =
          (n ⊴ᵣ (φ i).f) ⊵ᵣ d ≫ (αᵣ n (C.functor.obj q).1 d).inv := by simp
      rw [h2, ← reassoc_of% h1, reassoc_of% h3]
  -- the families on the composite
  have ext : ∀ i, ∃ γ : (MonoidalLeftAction.curriedAction D.carrier Q.carrier).obj
        (D.functor.obj p).1 ⟶
      (MonoidalRightAction.curriedAction D.carrier Q.carrier).obj (D.functor.obj q).1,
      ∀ (n : N.carrier) (m : M.carrier), γ.app ((U.functor.obj n).obj m) =
        PrTensorLemmas.pureCentering U (eM i n) (eN m) := fun i =>
    hU.exists_natTrans_balanced (hl _) (hr _)
      (fun n m => PrTensorLemmas.pureCentering U (eM i n) (eN m))
      (fun n {_ _} g => PrTensorLemmas.pureCentering_naturality_right hQ n g (eM i n) _ _
        (M.actionHomRight_comp_centering q g))
      (fun {_ _} f m => PrTensorLemmas.pureCentering_naturality_left hQ f m _ _ (eM_nat i f)
        (eN m))
      (fun n d m => PrTensorLemmas.pureCentering_balancing hQ n m
        ((C.functor.obj q).2.β d).hom (eM i n) (eM i (n ⊙ᵣ d)) (eM_right i n d) (eN m)
        (eN (d ⊙ₗ m)) (M.centering_left q d m))
  choose γ hγ using ext
  let t : ι → ∀ w : Q.carrier, (D.functor.obj p).1 ⊙ₗ w ⟶ w ⊙ᵣ (D.functor.obj q).1 :=
    fun i w => (γ i).app w
  have nat : ∀ i {w w' : Q.carrier} (f : w ⟶ w'),
      ((D.functor.obj p).1 ⊴ₗ f) ≫ t i w' =
        t i w ≫ (f ⊵ᵣ (D.functor.obj q).1) := fun i w w' f => (γ i).naturality f
  have hleft : ∀ i (d : D.carrier) (w : Q.carrier), t i (d ⊙ₗ w) =
      (αₗ _ d w).inv ≫ (((D.functor.obj p).2.β d).hom ⊵ₗ w) ≫ (αₗ d _ w).hom ≫
        (d ⊴ₗ t i w) ≫
          (TensorCat.BimoduleCategory.middleAssocIso d w (D.functor.obj q).1).inv :=
    fun i d => PrTensorLemmas.left_of_pureCentering hQ hU hl hr
      ((D.functor.obj p).2.β d).hom (eM i) (fun n => by
        simp only [eM, N.centering_left, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
        have h := TensorCat.BimoduleCategory.middleAssocIso_hom_naturality (𝟙 d) (𝟙 n) (φ i).f
        congr 4
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        simpa using h)
      eN (t i) (nat i) (hγ i)
  have hright : ∀ i (d : D.carrier) (w : Q.carrier), t i (w ⊙ᵣ d) =
      (TensorCat.BimoduleCategory.middleAssocIso (D.functor.obj p).1 w d).inv ≫
        (t i w ⊵ᵣ d) ≫ (αᵣ w _ d).inv ≫ (w ⊴ᵣ ((D.functor.obj q).2.β d).hom) ≫
          (αᵣ w d _).hom :=
    fun i d => PrTensorLemmas.right_of_pureCentering hQ hU hl hr
      ((D.functor.obj q).2.β d).hom (eM i) eN (fun m => M.centering_right q m d)
      (t i) (nat i) (hγ i)
  -- on the regular bimodule
  let FB := e.hom.toHom.toBimoduleFunctor
  let G : Q.carrier ≌ D.carrier :=
    CategoryTheory.Equivalence.mk FB.toFunctor e.inv.toHom.toBimoduleFunctor.toFunctor
      { hom := e.unit.hom.1
        inv := e.unit.inv.1
        hom_inv_id := congrArg (fun t => t.1) e.unit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) e.unit.inv_hom_id }
      { hom := e.counit.hom.1
        inv := e.counit.inv.1
        hom_inv_id := congrArg (fun t => t.1) e.counit.hom_inv_id
        inv_hom_id := congrArg (fun t => t.1) e.counit.inv_hom_id }
  have := D.toTensCat.isPrTensor.monoidalPreadditiveB
  let F : Q.carrier ⥤ D.carrier := FB.toFunctor
  have : F.IsEquivalence := G.isEquivalence_functor
  have : F.Additive := FB.isRightExactLinear.1
  let x : Q.carrier := e.inv.toHom.toBimoduleFunctor.toFunctor.obj (𝟙_ D.carrier)
  let ι₀ : F.obj x ≅ 𝟙_ D.carrier := G.counitIso.app (𝟙_ D.carrier)
  let u : D.carrier := (D.functor.obj p).1
  let v : D.carrier := (D.functor.obj q).1
  let l : ∀ (d : D.carrier) (w : Q.carrier), d ⊗ F.obj w ≅ F.obj (d ⊙ₗ w) := fun d w =>
    Functor.LeftLinear.μₗIso FB.toFunctor d w
  let r : ∀ (w : Q.carrier) (d : D.carrier), F.obj w ⊗ d ≅ F.obj (w ⊙ᵣ d) := fun w d =>
    Functor.RightLinear.μᵣIso FB.toFunctor w d
  let T : ι → ∀ w : Q.carrier, u ⊗ F.obj w ⟶ F.obj w ⊗ v := fun i w =>
    (l u w).hom ≫ F.map (t i w) ≫ (r w v).inv
  have hnat : ∀ i {w w' : Q.carrier} (f : w ⟶ w'),
      u ◁ F.map f ≫ T i w' = T i w ≫ F.map f ▷ v := fun i w w' f => by
    have h1 : u ◁ F.map f ≫ (l u w').hom = (l u w).hom ≫ F.map (u ⊴ₗ f) :=
      μₗ_naturality_right FB.toFunctor u f
    have h2 : F.map (f ⊵ᵣ v) ≫ (r w' v).inv = (r w v).inv ≫ F.map f ▷ v :=
      δᵣ_naturality_left FB.toFunctor f v
    simp only [T, Category.assoc]
    rw [← h2, reassoc_of% h1, ← F.map_comp_assoc, ← F.map_comp_assoc, nat i f]
  have hL : ∀ i (d : D.carrier) (w : Q.carrier), u ◁ (l d w).hom ≫ T i (d ⊙ₗ w) =
      (α_ u d (F.obj w)).inv ≫ ((D.functor.obj p).2.β d).hom ▷ F.obj w ≫
        (α_ d u (F.obj w)).hom ≫ d ◁ T i w ≫ (α_ d (F.obj w) v).inv ≫ (l d w).hom ▷ v :=
    fun i d w => crossing_left FB.toFunctor FB.middle (t i) _ w (hleft i d w)
  have hR : ∀ i (d : D.carrier) (w : Q.carrier), u ◁ (r w d).hom ≫ T i (w ⊙ᵣ d) =
      (α_ u (F.obj w) d).inv ≫ T i w ▷ d ≫ (α_ (F.obj w) v d).hom ≫
        F.obj w ◁ ((D.functor.obj q).2.β d).hom ≫ (α_ (F.obj w) d v).inv ≫
          (r w d).hom ▷ v :=
    fun i d w => crossing_right FB.toFunctor FB.middle (t i) _ w (hright i d w)
  let ψ : ι → (u ⟶ v) := fun i =>
    (ρ_ u).inv ≫ u ◁ ι₀.inv ≫ T i x ≫ ι₀.hom ▷ v ≫ (λ_ v).hom
  have hψ : ∀ i (d : D.carrier), ψ i ▷ d ≫ ((D.functor.obj q).2.β d).hom =
      ((D.functor.obj p).2.β d).hom ≫ d ◁ ψ i := fun i d => by
    refine comm_of_crossing ι₀ (T i x) _ _ ?_
    let γd : d ⊗ F.obj x ⟶ F.obj x ⊗ d :=
      d ◁ ι₀.hom ≫ (ρ_ d).hom ≫ (λ_ d).inv ≫ ι₀.inv ▷ d
    obtain ⟨g, hg⟩ := F.map_surjective ((l d x).inv ≫ γd ≫ (r x d).hom)
    have e1 : u ◁ (γd ≫ (r x d).hom) = u ◁ (l d x).hom ≫ u ◁ F.map g := by
      rw [hg, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc]
    have e2 : (l d x).hom ▷ v ≫ F.map g ▷ v = (γd ≫ (r x d).hom) ▷ v := by
      rw [hg, ← comp_whiskerRight, Iso.hom_inv_id_assoc]
    have key := congrArg (fun s => u ◁ (l d x).hom ≫ s) (hnat i g)
    rw [← reassoc_of% e1, reassoc_of% (hL i d x), e2] at key
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hR i d x,
      comp_whiskerRight γd (r x d).hom v] at key
    refine (Iso.cancel_iso_hom_right _ _ (whiskerRightIso (r x d) v)).1 ?_
    simpa only [Category.assoc, whiskerRightIso_hom] using key
  refine ⟨fun i => ⟨ψ i, hψ i⟩, fun {z} h hh => ?_⟩
  -- `h` kills the family everywhere
  have hx : ∀ i, T i x ≫ F.obj x ◁ h = 0 := fun i => by
    rw [← cancel_epi ((ρ_ u).inv ≫ u ◁ ι₀.inv), comp_zero, ← cancel_mono (ι₀.hom ▷ z),
      zero_comp, Category.assoc, Category.assoc, Category.assoc, whisker_exchange,
      ← cancel_mono (λ_ z).hom, zero_comp]
    simp only [Category.assoc, leftUnitor_naturality]
    simpa only [ψ, Category.assoc] using hh i
  have hw : ∀ i (w : Q.carrier), F.map (t i w ≫ w ⊴ᵣ h) = 0 := fun i w => by
    let m : F.obj w ⊗ F.obj x ⟶ F.obj w := F.obj w ◁ ι₀.hom ≫ (ρ_ (F.obj w)).hom
    obtain ⟨g, hg⟩ := F.map_surjective ((l (F.obj w) x).inv ≫ m)
    have e1 : u ◁ m = u ◁ (l (F.obj w) x).hom ≫ u ◁ F.map g := by
      rw [hg, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_assoc]
    have e2 : (l (F.obj w) x).hom ▷ v ≫ F.map g ▷ v = m ▷ v := by
      rw [hg, ← comp_whiskerRight, Iso.hom_inv_id_assoc]
    have key := congrArg (fun s => u ◁ (l (F.obj w) x).hom ≫ s) (hnat i g)
    rw [← reassoc_of% e1, reassoc_of% (hL i (F.obj w) x), e2] at key
    have h0 : T i w ≫ F.obj w ◁ h = 0 := by
      have : IsIso m := inferInstance
      rw [← cancel_epi (u ◁ m), comp_zero, reassoc_of% key, ← whisker_exchange,
        MonoidalCategory.tensor_whiskerLeft, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hx]
      simp
    have h3 : (r w v).inv ≫ F.obj w ◁ h ≫ (r w z).hom = F.map (w ⊴ᵣ h) := by
      have h4 : F.obj w ◁ h ≫ (r w z).hom = (r w v).hom ≫ F.map (w ⊴ᵣ h) :=
        μᵣ_naturality_right FB.toFunctor w h
      rw [h4, Iso.inv_hom_id_assoc]
    rw [F.map_comp, ← h3]
    refine (Iso.cancel_iso_hom_left (l u w) _ _).1 (Eq.trans ?_ comp_zero.symm)
    calc (l u w).hom ≫ F.map (t i w) ≫ (r w v).inv ≫ F.obj w ◁ h ≫ (r w z).hom
        = (T i w ≫ F.obj w ◁ h) ≫ (r w z).hom := by simp only [T, Category.assoc]
      _ = 0 := by rw [h0, zero_comp]
  have h0 : ∀ i (w : Q.carrier), t i w ≫ w ⊴ᵣ h = 0 := fun i w =>
    F.map_injective ((hw i w).trans (F.map_zero _ _).symm)
  -- so it kills the composite, and with it the unit
  have : HasColimitsOfSize.{u, u} C.carrier := by
    obtain ⟨κ, hκ, _⟩ := IsLocallyPresentable.exists_cardinal.{u} (C := C.carrier)
      (self := C.toTensCat.isPrTensor.locallyPresentable)
    infer_instance
  have : HasCoproducts.{u} C.carrier := fun J => inferInstance
  have hpure : ∀ (n : N.carrier) (m : M.carrier),
      (U.functor.obj n).obj m ⊴ᵣ h = 0 := fun n m => by
    let K : (U.functor.obj (n ⊙ᵣ (C.functor.obj q).1)).obj m ⟶
        (U.functor.obj n).obj m ⊙ᵣ v :=
      (U.balancing n (C.functor.obj q).1 m).hom ≫ (U.functor.obj n).map (eN m) ≫
        δᵣ (U.functor.obj n) m v
    have hK : K ≫ (U.functor.obj n).obj m ⊴ᵣ h = 0 := by
      refine eq_zero_of_map_jointly_epi (ι := ι) (f := fun i => (φ i).f)
        (G := (MonoidalRightAction.curriedAction C.carrier N.carrier).flip.obj n ⋙
          U.functor.flip.obj m)
        ((N.toBimodCatB.rightAction_bilinear.2 n).comp k (hU.isCocontinuousBilinear.2 m)) hφ _
        (fun i => ?_)
      have e := h0 i ((U.functor.obj n).obj m)
      rw [show t i _ = PrTensorLemmas.pureCentering U (eM i n) (eN m) from hγ i n m] at e
      simp only [PrTensorLemmas.pureCentering, eM, Functor.map_comp, NatTrans.comp_app,
        Category.assoc] at e
      refine (cancel_epi ((U.functor.map (N.centering p n).hom).app m)).1 ?_
      refine (cancel_epi (μₗ (U.functor.flip.obj m) u n)).1 (Eq.trans ?_
        ((congrArg _ comp_zero).trans comp_zero).symm)
      simp only [K, Category.assoc]
      exact e
    have : IsIso K := inferInstance
    exact (cancel_epi K).1 (hK.trans comp_zero.symm)
  have hall := hU.natTrans_ext_balanced (hr v) (hr z)
    (γ := (MonoidalRightAction.curriedAction D.carrier Q.carrier).map h) (γ' := 0)
    (fun n m => hpure n m)
  have hx0 : x ⊴ᵣ h = 0 := (congrArg (fun s => s.app x) hall).trans (NatTrans.app_zero _)
  have h5 : F.obj x ◁ h = 0 := by
    have h4 : F.obj x ◁ h ≫ (r x z).hom = (r x v).hom ≫ F.map (x ⊴ᵣ h) :=
      μᵣ_naturality_right FB.toFunctor x h
    rw [hx0, F.map_zero, comp_zero] at h4
    exact (Iso.cancel_iso_hom_right _ _ (r x z)).1 (h4.trans zero_comp.symm)
  rw [← cancel_epi (λ_ v).hom, comp_zero, ← leftUnitor_naturality,
    ← cancel_epi (ι₀.hom ▷ v), comp_zero, ← whisker_exchange_assoc, h5, zero_comp]

end Transfer

end HigherFusion

end
