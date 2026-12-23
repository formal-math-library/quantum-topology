/-
Products on which a module category with `α₊` an equivalence acts as on the unit.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.BoxTrace
import Canon.Lemmas.TensorCat.Picard.BraidedUnit
import Canon.Lemmas.TensorCat.Picard.ProductTransportExistence

/-!
# Cancelling a module category with invertible alpha-induction

Let `c` present `M` as `M ⊠_C P` for module categories over a braided semisimple category `C`. Let
`α₊` of `M` be an equivalence and the endomorphisms of `𝟙` act faithfully on some object of `M`.
Sending `p` to `- ⊠ p` is a fully faithful functor from `P` to the dual category of `M`: a
transformation between two of them is a morphism from the unit to the internal morphism object. Its
image is closed under the action and retracts, so some `p₀` goes to the unit, and `x ↦ x ⊙ₗ p₀` is
an equivalence of `C` with `P`.

* `FurtherTheory.PicardClosure.isEquivalent_self_of_composite`: the cancellation.
-/

noncomputable section

namespace FurtherTheory.PicardClosure

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory CategoryTheory.Limits
  MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {M P : SemisimpleModuleCat k C} (c : FinBimodCat.Composite M.toBimod P.toBimod M.toBimod)

/-- The module endofunctor `- ⊠ p` of `M`. -/
def boxEnd (p : P.toBimod.carrier) : ModuleEnd k C.carrier M.carrier where
  toFunctor := c.functor.functor.flip.obj p
  additive := (c.functor.isRightExactBilinear.2 p).1
  linear := (c.functor.isRightExactBilinear.2 p).2.1
  preservesFiniteColimits := (c.functor.isRightExactBilinear.2 p).2.2
  leftLinear := c.leftLinear p

/-- The functor `p ↦ - ⊠ p` to the dual category of `M`. -/
def boxFunctor : P.toBimod.carrier ⥤ ModuleEnd k C.carrier M.carrier where
  obj := boxEnd c
  map f := ⟨c.functor.functor.flip.map f, fun a m =>
    (c.isBimoduleBalanced.1 a m f).symm⟩
  map_id p := ModuleEnd.hom_ext fun m => (c.functor.functor.obj m).map_id p
  map_comp f g := ModuleEnd.hom_ext fun m => (c.functor.functor.obj m).map_comp f g

/-- The balancing makes `- ⊠ (x ⊙ₗ p)` the composite of `x ⊙ₗ -` and `- ⊠ p`. -/
def boxActionIso (x : C.carrier) (p : P.toBimod.carrier) :
    (boxFunctor c).obj p ⊗ M.alphaPlus.obj x ≅ (boxFunctor c).obj (x ⊙ₗ p) :=
  ModuleEnd.isoMk (NatIso.ofComponents (fun m => c.functor.balancing m x p) fun {m m'} f =>
    BalancedFunctor.balancing_naturality_left c.functor f x p) fun a m => by
    obtain ⟨-, -, -, h4, -⟩ := c.isBimoduleBalanced
    exact ((Category.assoc _ _ _).trans (h4 a m x p).symm)

/-- That iso is natural in `x`. -/
theorem boxActionIso_naturality {x y : C.carrier} (f : x ⟶ y) (p : P.toBimod.carrier) :
    (boxFunctor c).obj p ◁ M.alphaPlus.map f ≫ (boxActionIso c y p).hom =
      (boxActionIso c x p).hom ≫ (boxFunctor c).map (f ⊵ₗ p) :=
  ModuleEnd.hom_ext fun (m : M.toBimod.carrier) =>
    BalancedFunctor.balancing_naturality_middle c.functor m f p

/-- **The boxes are fully faithful when `α₊` is.** -/
theorem boxFunctor_full_faithful [M.alphaPlus.Full] [M.alphaPlus.Faithful] :
    (boxFunctor c).Full ∧ (boxFunctor c).Faithful := by
  refine ⟨⟨fun {p q} η => ?_⟩, ⟨fun {p q f f'} he => ?_⟩⟩
  · obtain ⟨h⟩ : Nonempty (InternalHom C.carrier p q) := nonempty_internalHom P p q
    choose u hu using fun m : M.toBimod.carrier =>
      (bijective_homMap_composite c (m := m) (m' := m) h).2 ((ModuleEnd.natTrans η).app m)
    let ζ : 𝟙_ (ModuleEnd k C.carrier M.carrier) ⟶ M.alphaPlus.obj h.obj :=
      ⟨{ app := fun m => u m
         naturality := fun (m m' : M.toBimod.carrier) (f : m ⟶ m') =>
           (bijective_homMap_composite c h).1 (by
           refine (c.functor.app_comp_homMap h f (u m')).symm.trans ?_
           refine Eq.trans ?_ (homMap_comp_map c h (u m) f)
           rw [hu, hu]
           exact (ModuleEnd.natTrans η).naturality f) },
        fun a (m : M.toBimod.carrier) => by
          change 𝟙 (a ⊙ₗ m) ≫ a ⊴ₗ u m =
            u (a ⊙ₗ m) ≫ (BimoduleCategory.middleAssocIso a m h.obj).hom
          rw [Category.id_comp, ← Iso.comp_inv_eq]
          refine (bijective_homMap_composite c h).1 ?_
          rw [← cancel_mono (δₗ (c.functor.functor.flip.obj q) a m), homMap_comp_δₗ, hu, hu]
          exact η.2 a m⟩
    obtain ⟨g, hg⟩ := M.alphaPlus.map_surjective (Functor.OplaxMonoidal.η M.alphaPlus ≫ ζ)
    refine ⟨(λₗ[C.carrier] p).inv ≫ g ⊵ₗ p ≫ h.ev,
      ModuleEnd.hom_ext fun (m : M.toBimod.carrier) => ?_⟩
    refine ((homMap_unit c h g m).symm.trans (congrArg (c.functor.homMap h) ?_)).trans (hu m)
    have hε : Functor.LaxMonoidal.ε M.alphaPlus ≫ M.alphaPlus.map g = ζ := by
      rw [hg, Functor.Monoidal.ε_η_assoc]
    change (λₗ (m : M.carrier)).inv ≫ g ⊵ₗ (m : M.carrier) = u m
    have hm := congrArg (fun t => (ModuleEnd.natTrans t).app (show M.carrier from m)) hε
    change (𝟙 _ ≫ (λₗ (show M.carrier from m)).inv) ≫ g ⊵ₗ (show M.carrier from m) = u m at hm
    rwa [Category.id_comp] at hm
  · obtain ⟨h⟩ : Nonempty (InternalHom C.carrier p q) := nonempty_internalHom P p q
    have key : ∀ t : p ⟶ q, (λₗ[C.carrier] p).inv ≫
        h.homEquiv _ ((λₗ[C.carrier] p).hom ≫ t) ⊵ₗ p ≫ h.ev = t := fun t => by
      rw [h.homEquiv_actionHomLeft_comp_ev, Iso.inv_hom_id_assoc]
    have hg : h.homEquiv _ ((λₗ[C.carrier] p).hom ≫ f) =
        h.homEquiv _ ((λₗ[C.carrier] p).hom ≫ f') :=
      M.alphaPlus.map_injective (ModuleEnd.hom_ext fun (m : M.toBimod.carrier) => by
        refine (cancel_epi (ρᵣ[C.carrier] m).inv).1 ((bijective_homMap_composite c h).1 ?_)
        refine ((homMap_unit c h _ m).trans ?_).trans (homMap_unit c h _ m).symm
        rw [key, key]
        exact congrArg (fun t => (ModuleEnd.natTrans t).app (show M.carrier from m)) he)
    rw [← key f, hg, key]

include c in
/-- **A module category fixed by the product with `P` cancels when its `α₊` is an equivalence and
the endomorphisms of the unit object act faithfully on some object: `P` is `C`.** -/
theorem isEquivalent_self_of_composite [IsSemisimple C.carrier] [M.alphaPlus.IsEquivalence]
    {m₀ : M.carrier} (hm₀ : ∀ e : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier, e ⊵ₗ m₀ = 0 → e = 0) :
    (self C).IsEquivalent P := by
  obtain ⟨_, _⟩ := boxFunctor_full_faithful c
  obtain ⟨_⟩ := C.rigid
  let Φ := boxFunctor c
  obtain ⟨m₁, p, π₀, hπ₀⟩ := c.isRelativeDeligneProduct.exists_epi C.rigid
    M.toBimod.rightAction_bilinear P.toBimod.leftAction_bilinear m₀
  let y := M.alphaPlus.objPreimage (Φ.obj p)
  let iy : M.alphaPlus.obj y ≅ Φ.obj p := M.alphaPlus.objObjPreimageIso (Φ.obj p)
  obtain ⟨s, hs⟩ : ∃ s : y ⊗ (yᘁ : C.carrier) ⟶ 𝟙_ C.carrier,
      η_ y (yᘁ : C.carrier) ≫ s = 𝟙 _ := by
    obtain ⟨s, hs⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k (η_ y (yᘁ : C.carrier))
    refine ⟨s, (sub_eq_zero.1 (hm₀ (𝟙 _ - η_ y (yᘁ : C.carrier) ≫ s) ?_)).symm⟩
    set e := 𝟙 (𝟙_ C.carrier) - η_ y (yᘁ : C.carrier) ≫ s with he
    have h1 : e ≫ η_ y (yᘁ : C.carrier) = 0 := by
      rw [he, Preadditive.sub_comp, Category.id_comp, Category.assoc, hs, sub_self]
    have h2 : e ▷ y = 0 := by
      rw [← cancel_mono ((λ_ y).hom ≫ (ρ_ y).inv),
        ← ExactPairing.evaluation_coevaluation y (yᘁ : C.carrier), ← comp_whiskerRight_assoc, h1,
        MonoidalPreadditive.zero_whiskerRight, zero_comp, zero_comp]
    let m₂ : M.carrier := m₁
    let i : y ⊙ₗ m₂ ⟶ (Φ.obj p).toFunctor.obj m₂ := (ModuleEnd.natTrans iy.hom).app m₂
    have hi : IsIso i := ⟨(ModuleEnd.natTrans iy.inv).app m₂,
      congrArg (fun t => (ModuleEnd.natTrans t).app m₂) iy.hom_inv_id,
      congrArg (fun t => (ModuleEnd.natTrans t).app m₂) iy.inv_hom_id⟩
    let π : (Φ.obj p).toFunctor.obj m₂ ⟶ m₀ := π₀
    have hπ : Epi π := hπ₀
    have h3 : e ⊵ₗ (y ⊙ₗ m₂) = 0 := by
      rw [MonoidalLeftAction.actionHomLeft_action, h2, ActionLinear.zero_actionHomLeft k, zero_comp,
        comp_zero]
    rw [← cancel_epi (λₗ[C.carrier] m₀).inv, ← cancel_epi (i ≫ π), comp_zero, comp_zero,
      ← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc, MonoidalLeftAction.action_exchange,
      h3, zero_comp, comp_zero]
  let a : M.alphaPlus.obj (y ⊗ (yᘁ : C.carrier)) ≅ Φ.obj ((yᘁ : C.carrier) ⊙ₗ p) :=
    (Functor.Monoidal.μIso M.alphaPlus _ _).symm ≪≫ whiskerRightIso iy _ ≪≫ boxActionIso c _ p
  obtain ⟨E, hE⟩ := Φ.map_surjective
    (a.inv ≫ M.alphaPlus.map (s ≫ η_ y (yᘁ : C.carrier)) ≫ a.hom)
  have : IsIdempotentComplete P.toBimod.carrier := by
    obtain ⟨ab, -⟩ := IsLocallyFinite.abelian (k := k) (C := P.toBimod.carrier)
    infer_instance
  obtain ⟨p₀, i, r, hir, hri⟩ := IsIdempotentComplete.idempotents_split _ E (Φ.map_injective (by
    rw [Φ.map_comp, hE]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
    rw [← Functor.map_comp_assoc _ (η_ y (yᘁ : C.carrier)) s, hs, M.alphaPlus.map_id,
      Category.id_comp]))
  let i₀ : M.alphaPlus.obj (𝟙_ C.carrier) ≅ Φ.obj p₀ :=
    { hom := M.alphaPlus.map (η_ y (yᘁ : C.carrier)) ≫ a.hom ≫ Φ.map r
      inv := Φ.map i ≫ a.inv ≫ M.alphaPlus.map s
      hom_inv_id := by
        simp only [Category.assoc]
        rw [← Functor.map_comp_assoc Φ, hri, hE]
        simp [← Functor.map_comp, hs]
      inv_hom_id := by
        have h : Φ.map i ≫ (a.inv ≫ M.alphaPlus.map (s ≫ η_ y (yᘁ : C.carrier)) ≫ a.hom) ≫
            Φ.map r = 𝟙 (Φ.obj p₀) := by
          rw [← hE, ← hri, ← Φ.map_comp, ← Φ.map_comp, Category.assoc, hir, Category.comp_id, hir,
            Φ.map_id]
        simpa using h }
  let F : C.carrier ⥤ P.carrier := MonoidalLeftAction.actionRight C.carrier (p₀ : P.carrier)
  let j : M.alphaPlus ≅ F ⋙ Φ := NatIso.ofComponents
    (fun x => (λ_ (M.alphaPlus.obj x)).symm ≪≫
      whiskerRightIso (Functor.Monoidal.εIso M.alphaPlus ≪≫ i₀) (M.alphaPlus.obj x) ≪≫
        boxActionIso c x p₀)
    fun {x x'} f => by
      let t := (Functor.Monoidal.εIso M.alphaPlus ≪≫ i₀).hom
      change M.alphaPlus.map f ≫ (λ_ (M.alphaPlus.obj x')).inv ≫ t ▷ M.alphaPlus.obj x' ≫
          (boxActionIso c x' p₀).hom = ((λ_ (M.alphaPlus.obj x)).inv ≫ t ▷ M.alphaPlus.obj x ≫
            (boxActionIso c x p₀).hom) ≫ (boxFunctor c).map (f ⊵ₗ p₀)
      rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, boxActionIso_naturality]
      simp only [Category.assoc]
  have hFΦ : (F ⋙ Φ).IsEquivalence := Functor.isEquivalence_of_iso j
  have : Φ.EssSurj := ⟨fun X => ⟨F.obj ((F ⋙ Φ).objPreimage X),
    ⟨(F ⋙ Φ).objObjPreimageIso X⟩⟩⟩
  have : Φ.IsEquivalence := {}
  let F' : C.carrier ⥤ P.toBimod.carrier := F
  have : (F' ⋙ Φ).IsEquivalence := hFΦ
  have hF : F'.IsEquivalence := Functor.isEquivalence_of_comp_right F' Φ
  let G : (self C).carrier ⥤ P.carrier := F
  let _ : G.LeftLinear C.carrier := (selfComposite P).leftLinear p₀
  exact ⟨moduleFunctor G (P.leftAction_bilinear.2 p₀), fun _ _ => rfl, hF⟩

end FurtherTheory.PicardClosure

end
