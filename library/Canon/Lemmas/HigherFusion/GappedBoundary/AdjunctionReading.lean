/-
The reading of an adjunction of the regular module category.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Adjunction
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularTransport

/-!
# An adjunction of the regular left module

Let `M : vect → C` be the regular left module of a tensor category `C`, with a generator `m₁`
over the unit, and let `M ⊣ G`. Then `g ↦ g ⊠ m₁` is an equivalence from `G` onto the
composite `G M`; the object `g₀` under the unit of the adjunction pairs with `m₁` to the unit
of `C` under the counit, and `y ↦ g₀ ⊙ᵣ y` is an equivalence `C ≅ G`: the right adjoint of
the regular left module is the regular right module.

* `HigherFusion.isEquivalence_composite_flip_obj`
* `HigherFusion.exists_regular_adjoint_generator`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

noncomputable section

namespace HigherFusion

variable {k : Type w} [Field k]

/-- An isomorphism of bimodule functors is an isomorphism of their functors. -/
def bimoduleFunctorIso {A B : TensorCatC k} {M N : BimodCatC k A B} {F G : M ⟶ N} (e : F ≅ G) :
    F.toFunctor ≅ G.toFunctor where
  hom := e.hom.1
  inv := e.inv.1
  hom_inv_id := congrArg (fun t => t.1) e.hom_inv_id
  inv_hom_id := congrArg (fun t => t.1) e.inv_hom_id

variable {Ψ : TensorCatC k} {F : BimodCatC k (TensorCatC.vect k) Ψ}
  {G : BimodCatC k Ψ (TensorCatC.vect k)} (e : F.carrier ≌ Ψ.carrier)
  [e.functor.LeftLinear Ψ.carrier]

/-- For a generator `m₁` of the regular left module, `g ↦ g ⊠ m₁` is an equivalence onto any
composite with it. -/
theorem isEquivalence_composite_flip_obj {A D : TensorCatC k} {F' : BimodCatC k A Ψ}
    (e' : F'.carrier ≌ Ψ.carrier) [e'.functor.LeftLinear Ψ.carrier]
    (he : IsRightExactLinear k e'.functor) {N : BimodCatC k Ψ D} {Q : BimodCatC k A D}
    (c : BimodCatC.Composite F' N Q) {m₁ : F'.carrier}
    (ν : e'.functor.obj m₁ ≅ 𝟙_ Ψ.carrier) :
    (c.functor.functor.flip.obj m₁).IsEquivalence :=
  isEquivalence_flip_obj_of_regular e'.functor he N.rightAction_bilinear
    c.isRelativeDeligneKellyProduct ν

/-- For an adjunction `F ⊣ G` out of the regular left module, with `m₁` over the unit, there is
an object `g₀` of `G` under the unit of the adjunction that pairs with `m₁` to the unit of the
tensor category and generates `G` freely as a right module category. -/
theorem exists_regular_adjoint_generator (he : IsRightExactLinear k e.functor)
    (a : BimodCatC.Adjunction F G) {m₁ : F.carrier} (ν : e.functor.obj m₁ ≅ 𝟙_ Ψ.carrier) :
    ∃ g₀ : G.carrier,
      Nonempty (a.unit.toFunctor.obj (𝟙_ (TensorCatC.vect k).carrier) ≅
        (a.compGF.functor.functor.obj g₀).obj m₁) ∧
      Nonempty (a.counit.toFunctor.obj ((a.compFG.functor.functor.obj m₁).obj g₀) ≅
        𝟙_ Ψ.carrier) ∧
      ((MonoidalRightAction.curriedAction Ψ.carrier G.carrier).flip.obj g₀).IsEquivalence := by
  have := isEquivalence_composite_flip_obj e he a.compGF ν
  let J : G.carrier ⥤ a.GF.carrier := a.compGF.functor.functor.flip.obj m₁
  let g₀ := J.objPreimage (a.unit.toFunctor.obj (𝟙_ (TensorCatC.vect k).carrier))
  let ι : a.unit.toFunctor.obj (𝟙_ (TensorCatC.vect k).carrier) ≅ J.obj g₀ :=
    (J.objObjPreimageIso _).symm
  let v : a.FG.carrier ⥤ Ψ.carrier := a.counit.toFunctor
  let _ : v.RightLinear Ψ.carrier := a.counit.rightLinear
  -- the left zigzag at `m₁`
  have hν₀ : Nonempty (v.obj ((a.compFG.functor.functor.obj m₁).obj g₀) ≅
      𝟙_ Ψ.carrier) := by
    obtain ⟨X, Y, cX, cY, h₁, α, α', h₂, ⟨e₁, -⟩, ⟨-, -, -, -, e₂, -⟩, -, ⟨η⟩, ⟨e₃, -⟩, ⟨θ⟩⟩ :=
      a.left_zigzag
    let p := (a.compFG.functor.functor.obj m₁).obj g₀
    let y := (cY.functor.functor.obj p).obj m₁
    have i₁ : h₁.toFunctor.obj m₁ ≅ α.toFunctor.obj y :=
      h₁.toFunctor.mapIso (ρᵣ m₁).symm ≪≫ e₁ m₁ (𝟙_ (TensorCatC.vect k).carrier) ≪≫
        (cX.functor.functor.obj m₁).mapIso ι ≪≫ (e₂ m₁ g₀ m₁).symm
    have i₂ : α'.toFunctor.obj (α.toFunctor.obj y) ≅ y := (bimoduleFunctorIso η).app y
    have i₃ : h₂.toFunctor.obj (α'.toFunctor.obj (h₁.toFunctor.obj m₁)) ≅ m₁ :=
      (bimoduleFunctorIso θ).app m₁
    have i₄ : m₁ ≅ v.obj p ⊙ₗ m₁ :=
      i₃.symm ≪≫ h₂.toFunctor.mapIso (α'.toFunctor.mapIso i₁ ≪≫ i₂) ≪≫ e₃ p m₁
    exact ⟨((ρ_ _).symm ≪≫ whiskerLeftIso _ ν.symm ≪≫
      Functor.LeftLinear.μₗIso e.functor (v.obj p) m₁ ≪≫
        e.functor.mapIso i₄.symm ≪≫ ν)⟩
  obtain ⟨ν₀⟩ := hν₀
  refine ⟨g₀, ⟨ι⟩, ⟨ν₀⟩, ?_⟩
  let ψ : Ψ.carrier ⥤ G.carrier :=
    (MonoidalRightAction.curriedAction Ψ.carrier G.carrier).flip.obj g₀
  let φ : G.carrier ⥤ Ψ.carrier :=
    a.compFG.functor.functor.obj m₁ ⋙ v
  let left : ψ ⋙ φ ≅ 𝟭 Ψ.carrier := NatIso.ofComponents
    (fun y => v.mapIso
        (Functor.RightLinear.μᵣIso (a.compFG.functor.functor.obj m₁) g₀ y).symm ≪≫
      (Functor.RightLinear.μᵣIso v _ y).symm ≪≫
        whiskerRightIso ν₀ y ≪≫ λ_ y)
    fun {y y'} f => by
      change v.map ((a.compFG.functor.functor.obj m₁).map (g₀ ⊴ᵣ f)) ≫
          v.map (δᵣ (a.compFG.functor.functor.obj m₁) g₀ y') ≫
            δᵣ v _ y' ≫ ν₀.hom ▷ y' ≫ (λ_ y').hom =
        (v.map (δᵣ (a.compFG.functor.functor.obj m₁) g₀ y) ≫
            δᵣ v _ y ≫ ν₀.hom ▷ y ≫ (λ_ y).hom) ≫ f
      rw [← Functor.map_comp_assoc, δᵣ_naturality_right, Functor.map_comp_assoc,
        δᵣ_naturality_right_assoc]
      simp [whisker_exchange_assoc]
  obtain ⟨X, Y, cX, cY, h₁, α, h₂, ⟨e₁, hn₁, -⟩, ⟨-, -, -, -, e₂, hn₂, -⟩, ⟨e₃, hn₃, -⟩, ⟨θ⟩⟩ :=
    a.right_zigzag
  let p : G.carrier → a.FG.carrier := fun g => (a.compFG.functor.functor.obj m₁).obj g
  let q : ∀ g : G.carrier, g ≅ h₂.toFunctor.obj (α.toFunctor.obj (h₁.toFunctor.obj g)) := fun g =>
    ((bimoduleFunctorIso θ).app g).symm
  let u₁ : a.GF.carrier := a.unit.toFunctor.obj (𝟙_ (TensorCatC.vect k).carrier)
  let r₁ : ∀ g : G.carrier, h₁.toFunctor.obj g ≅ (cX.functor.functor.obj u₁).obj g := fun g =>
    h₁.toFunctor.mapIso (λₗ g).symm ≪≫ e₁ (𝟙_ (TensorCatC.vect k).carrier) g
  let c : ∀ g : G.carrier, (cX.functor.functor.obj u₁).obj g ≅
      (cX.functor.functor.obj (J.obj g₀)).obj g := fun g => (cX.functor.functor.mapIso ι).app g
  let r₂ : ∀ g : G.carrier, α.toFunctor.obj ((cX.functor.functor.obj (J.obj g₀)).obj g) ≅
      (cY.functor.functor.obj g₀).obj (p g) := fun g => e₂ g₀ m₁ g
  let r₃ : ∀ g : G.carrier, h₂.toFunctor.obj ((cY.functor.functor.obj g₀).obj (p g)) ≅
      g₀ ⊙ᵣ v.obj (p g) := fun g => e₃ g₀ (p g)
  have nq : ∀ {g g' : G.carrier} (f : g ⟶ g'), f ≫ (q g').hom =
      (q g).hom ≫ h₂.toFunctor.map (α.toFunctor.map (h₁.toFunctor.map f)) :=
    fun f => (bimoduleFunctorIso θ).inv.naturality f
  have n₁ : ∀ {g g' : G.carrier} (f : g ⟶ g'), h₁.toFunctor.map f ≫ (r₁ g').hom =
      (r₁ g).hom ≫ (cX.functor.functor.obj u₁).map f := by
    intro g g' f
    have s := hn₁ (𝟙 (𝟙_ (TensorCatC.vect k).carrier)) f
    change h₁.toFunctor.map f ≫ h₁.toFunctor.map (λₗ g').inv ≫ (e₁ _ g').hom =
      (h₁.toFunctor.map (λₗ g).inv ≫ (e₁ _ g).hom) ≫ (cX.functor.functor.obj u₁).map f
    have hl := congrArg (fun t => h₁.toFunctor.map t)
      (MonoidalLeftAction.actionUnitIso_inv_naturality (C := (TensorCatC.vect k).carrier) f).symm
    simp only [Functor.map_comp] at hl
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hl).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, NatTrans.id_app, Category.id_comp,
      Category.id_comp] at s
    exact s
  have nc : ∀ {g g' : G.carrier} (f : g ⟶ g'), (cX.functor.functor.obj u₁).map f ≫ (c g').hom =
      (c g).hom ≫ (cX.functor.functor.obj (J.obj g₀)).map f :=
    fun f => (cX.functor.functor.map ι.hom).naturality f
  have n₂ : ∀ {g g' : G.carrier} (f : g ⟶ g'),
      α.toFunctor.map ((cX.functor.functor.obj (J.obj g₀)).map f) ≫ (r₂ g').hom =
        (r₂ g).hom ≫ (cY.functor.functor.obj g₀).map
          ((a.compFG.functor.functor.obj m₁).map f) := by
    intro g g' f
    have s := hn₂ (𝟙 g₀) (𝟙 m₁) f
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at s
    exact s
  have n₃ : ∀ {g g' : G.carrier} (f : g ⟶ g'),
      h₂.toFunctor.map ((cY.functor.functor.obj g₀).map
          ((a.compFG.functor.functor.obj m₁).map f)) ≫ (r₃ g').hom =
        (r₃ g).hom ≫ g₀ ⊴ᵣ v.map ((a.compFG.functor.functor.obj m₁).map f) := by
    intro g g' f
    have s := hn₃ (𝟙 g₀) ((a.compFG.functor.functor.obj m₁).map f)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at s
    exact s
  let right : 𝟭 G.carrier ≅ φ ⋙ ψ := NatIso.ofComponents
    (fun g => q g ≪≫ h₂.toFunctor.mapIso (α.toFunctor.mapIso (r₁ g ≪≫ c g) ≪≫ r₂ g) ≪≫ r₃ g)
    fun {g g'} f => by
      change f ≫ (q g').hom ≫
          h₂.toFunctor.map (α.toFunctor.map ((r₁ g').hom ≫ (c g').hom) ≫ (r₂ g').hom) ≫
            (r₃ g').hom =
        ((q g).hom ≫ h₂.toFunctor.map (α.toFunctor.map ((r₁ g).hom ≫ (c g).hom) ≫ (r₂ g).hom) ≫
          (r₃ g).hom) ≫ g₀ ⊴ᵣ v.map ((a.compFG.functor.functor.obj m₁).map f)
      rw [reassoc_of% nq]
      simp only [Functor.map_comp, Category.assoc]
      rw [← n₃]
      simp only [← Functor.map_comp_assoc]
      congr 3
      simp only [← n₂]
      simp only [← Functor.map_comp_assoc]
      congr 2
      rw [Category.assoc, ← nc, reassoc_of% n₁]
  exact (CategoryTheory.Equivalence.mk ψ φ left.symm right.symm).isEquivalence_functor

end HigherFusion
