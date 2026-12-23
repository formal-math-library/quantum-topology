/-
Traces of morphisms of relative products, and the generator of a left factor of `C`.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.FunctorGenerator
import Canon.Lemmas.TensorCat.Dual.CompositeExtension
import Canon.Lemmas.TensorCat.DoubleCentralizer.Multifusion
import Canon.Lemmas.TensorCat.KongZheng.ProductPresentation
import Canon.Lemmas.TensorCat.Picard.AlphaEquivalence

/-!
# Left factors of a braided category

Let `c` present `P` as `M ⊠_C N` for module categories over a braided semisimple category `C`, and
let `n` be an object of `N`. Morphisms `m ⊠ n ⟶ m' ⊠ n` are morphisms `m ⟶ m' ⊙ᵣ [n, n]`, so a
retraction of the unit `𝟙 ⟶ [n, n]` gives them a trace, a morphism `m ⟶ m'`. It exists when the
endomorphisms of `𝟙` act faithfully on `n`, and such an `n` exists when `P` is `C`. Then `- ⊠ n` is
a module functor from `M` to `C` with a trace, so `M` has a retraction generator, over any field.

* `FurtherTheory.PicardClosure.boxTrace`: the trace.
* `FurtherTheory.PicardClosure.exists_faithful`: the faithful objects.
* `FurtherTheory.PicardClosure.nonempty_retractGenerator`: a left factor of `C` has a retraction
  generator.
* `FurtherTheory.PicardClosure.full_alphaMinus_of_product_self`: its alpha-induction by the
  reversed braiding is full.
-/

noncomputable section

namespace FurtherTheory.PicardClosure

open TensorCat TensorCat.SemisimpleModuleCat CategoryTheory CategoryTheory.Limits
  MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- The internal morphism objects of a module category. -/
theorem nonempty_internalHom (M : SemisimpleModuleCat k C) (p q : M.carrier) :
    Nonempty (InternalHom C.carrier p q) := by
  have : IsFiniteAbelian k C.carrier := C.isFiniteAbelian
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  have : HasFiniteColimits M.carrier := by
    obtain ⟨a, -⟩ := IsLocallyFinite.abelian (k := k) (C := M.carrier)
    infer_instance
  exact nonempty_internalHom_of_isFiniteAbelian (IsLocallyFinite.finite_hom (k := k))
    M.leftAction_bilinear p q

/-- If the endomorphisms of the unit object act faithfully on `m`, the unit of the internal
endomorphisms of `m` has a retraction. -/
theorem exists_retraction_unit [IsSemisimple C.carrier] (M : SemisimpleModuleCat k C)
    {m : M.carrier} (hm : ∀ e : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier, e ⊵ₗ m = 0 → e = 0)
    (ih : ∀ q : M.carrier, InternalHom C.carrier m q) :
    ∃ u' : (ih m).obj ⟶ 𝟙_ C.carrier, (ih m).unit ≫ u' = 𝟙 _ :=
  have : IsMultifusion k C.carrier := C.isMultifusion_of_isSemisimple
  DoubleCentralizer.exists_retraction_unit_of_faithful k hm ih

variable [BraidedCategory C.carrier] {M N P : SemisimpleModuleCat k C}

section Box

variable (c : FinBimodCat.Composite M.toBimod N.toBimod P.toBimod)

/-- The morphism of boxes of `g : 𝟙 ⟶ [p, q]`. -/
theorem homMap_unit {p q : N.toBimod.carrier} (h : InternalHom C.carrier p q)
    (g : 𝟙_ C.carrier ⟶ h.obj) (m : M.toBimod.carrier) :
    c.functor.homMap h ((ρᵣ[C.carrier] m).inv ≫ m ⊴ᵣ g) =
      (c.functor.functor.obj m).map ((λₗ[C.carrier] p).inv ≫ g ⊵ₗ p ≫ h.ev) := by
  have h1 : (c.functor.functor.map (ρᵣ[C.carrier] m).inv).app p ≫
      (c.functor.balancing m (𝟙_ C.carrier) p).hom =
        (c.functor.functor.obj m).map (λₗ[C.carrier] p).inv := by
    rw [← cancel_mono ((c.functor.functor.obj m).map (λₗ[C.carrier] p).hom), Category.assoc,
      c.functor.triangle, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      Iso.inv_hom_id, Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      NatTrans.id_app]
  simp only [BalancedFunctor.homMap, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [BalancedFunctor.balancing_naturality_middle_assoc, reassoc_of% h1]

/-- Composition of a morphism of boxes with one in the left variable. -/
theorem homMap_comp_map {m m' m'' : M.toBimod.carrier} {p q : N.toBimod.carrier}
    (h : InternalHom C.carrier p q) (x : m ⟶ m' ⊙ᵣ h.obj) (f : m' ⟶ m'') :
    c.functor.homMap h x ≫ (c.functor.functor.map f).app q =
      c.functor.homMap h (x ≫ f ⊵ᵣ h.obj) := by
  simp only [BalancedFunctor.homMap, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [NatTrans.naturality, BalancedFunctor.balancing_naturality_left_assoc]

/-- Composition of a morphism of boxes with a lineator. -/
theorem homMap_comp_δₗ {m m' : M.toBimod.carrier} {p q : N.toBimod.carrier}
    (h : InternalHom C.carrier p q) (x : m ⟶ m' ⊙ᵣ h.obj) (a : C.carrier) :
    c.functor.homMap h (a ⊴ₗ x ≫ (BimoduleCategory.middleAssocIso a m' h.obj).inv) ≫
        δₗ (c.functor.functor.flip.obj q) a m' =
      δₗ (c.functor.functor.flip.obj p) a m ≫ a ⊴ₗ c.functor.homMap h x := by
  obtain ⟨h1, -, -, h4, -⟩ := c.isBimoduleBalanced
  simp only [BalancedFunctor.homMap, Functor.map_comp, NatTrans.comp_app, Category.assoc,
    MonoidalLeftAction.actionHomRight_comp]
  rw [h1 a m' h.ev, reassoc_of% (h4 a m' h.obj p)]
  slice_lhs 2 3 => rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app]
  rw [Category.id_comp]
  simp only [Category.assoc]
  exact δₗ_naturality_right_assoc (c.functor.functor.flip.obj p) a x _

include c in
/-- The morphisms of boxes are given by the internal morphisms. -/
theorem bijective_homMap_composite {m m' : M.toBimod.carrier} {p q : N.toBimod.carrier}
    (h : InternalHom C.carrier p q) :
    Function.Bijective (c.functor.homMap (m := m) (m' := m') h) := by
  have : IsFiniteAbelian k C.carrier := C.isFiniteAbelian
  have : IsFiniteAbelian k M.toBimod.carrier := M.toBimod.isFiniteAbelian
  have : IsFiniteAbelian k N.toBimod.carrier := N.toBimod.isFiniteAbelian
  have : IsSemisimple N.toBimod.carrier := N.isSemisimple
  exact IsRelativeDeligneProduct.bijective_homMap.{w, w, w + 1} C.rigid
    M.toBimod.rightAction_bilinear N.toBimod.leftAction_bilinear c.isRelativeDeligneProduct m m' h

variable {n : N.toBimod.carrier} (h : InternalHom C.carrier n n) (u' : h.obj ⟶ 𝟙_ C.carrier)

/-- The trace of a morphism of boxes with second factor `n`, by a morphism from the internal
endomorphisms of `n` to the unit. -/
def boxTrace {m m' : M.toBimod.carrier}
    (φ : (c.functor.functor.obj m).obj n ⟶ (c.functor.functor.obj m').obj n) : m ⟶ m' :=
  (Equiv.ofBijective _ (bijective_homMap_composite c h)).symm φ ≫
    m' ⊴ᵣ u' ≫ (ρᵣ[C.carrier] m').hom

/-- The trace of a morphism given by an internal morphism. -/
theorem boxTrace_homMap {m m' : M.toBimod.carrier} (x : m ⟶ m' ⊙ᵣ h.obj) :
    boxTrace c h u' (c.functor.homMap h x) = x ≫ m' ⊴ᵣ u' ≫ (ρᵣ[C.carrier] m').hom :=
  congrArg (· ≫ _) ((Equiv.ofBijective _ (bijective_homMap_composite c h)).symm_apply_apply x)

/-- The trace is natural in the source. -/
theorem boxTrace_comp_left {m m' m'' : M.toBimod.carrier} (f : m ⟶ m')
    (φ : (c.functor.functor.obj m').obj n ⟶ (c.functor.functor.obj m'').obj n) :
    boxTrace c h u' ((c.functor.functor.map f).app n ≫ φ) = f ≫ boxTrace c h u' φ := by
  obtain ⟨x, rfl⟩ := (bijective_homMap_composite c h).2 φ
  rw [BalancedFunctor.app_comp_homMap, boxTrace_homMap, boxTrace_homMap, Category.assoc]

/-- The trace is natural in the target. -/
theorem boxTrace_comp_right {m m' m'' : M.toBimod.carrier}
    (φ : (c.functor.functor.obj m).obj n ⟶ (c.functor.functor.obj m').obj n) (f : m' ⟶ m'') :
    boxTrace c h u' (φ ≫ (c.functor.functor.map f).app n) = boxTrace c h u' φ ≫ f := by
  obtain ⟨x, rfl⟩ := (bijective_homMap_composite c h).2 φ
  rw [homMap_comp_map, boxTrace_homMap, boxTrace_homMap]
  simp only [Category.assoc]
  rw [← MonoidalRightAction.action_exchange_assoc,
    MonoidalRightAction.actionUnitIso_hom_naturality]

/-- The trace of the identity, for a retraction of the unit. -/
theorem boxTrace_id (hu : h.unit ≫ u' = 𝟙 _) (m : M.toBimod.carrier) :
    boxTrace c h u' (𝟙 ((c.functor.functor.obj m).obj n)) = 𝟙 m := by
  have h1 := homMap_unit c h h.unit m
  rw [InternalHom.unit_ev, Iso.inv_hom_id, CategoryTheory.Functor.map_id] at h1
  rw [← h1, boxTrace_homMap, Category.assoc, ← MonoidalRightAction.actionHomRight_comp_assoc, hu,
    MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.inv_hom_id]

/-- The trace is compatible with the action. -/
theorem boxTrace_action (a : C.carrier) {m m' : M.toBimod.carrier}
    (φ : (c.functor.functor.obj m).obj n ⟶ (c.functor.functor.obj m').obj n) :
    boxTrace c h u' (δₗ (c.functor.functor.flip.obj n) a m ≫ a ⊴ₗ φ ≫
      μₗ (c.functor.functor.flip.obj n) a m') = a ⊴ₗ boxTrace c h u' φ := by
  obtain ⟨x, rfl⟩ := (bijective_homMap_composite c h).2 φ
  have h1 := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m') u'
  have h2 := BimoduleCategory.triangle_right (D := C.carrier) a m'
  simp only [MonoidalLeftAction.id_actionHom, MonoidalRightAction.id_actionHom,
    MonoidalLeftAction.actionHomRight_id] at h1
  rw [← Category.assoc, ← homMap_comp_δₗ, Category.assoc, Functor.LeftLinear.δₗ_comp_μₗ]
  refine (congrArg (boxTrace c h u') (Category.comp_id _)).trans ?_
  rw [boxTrace_homMap, boxTrace_homMap, ← h2, Category.assoc, reassoc_of% h1]
  simp only [MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id_assoc]

include u' in
/-- Multiplication by `n` is injective on morphisms when the unit has a retraction. -/
theorem eq_of_box_eq (hu : h.unit ≫ u' = 𝟙 _) {m m' : M.toBimod.carrier} {f g : m ⟶ m'}
    (e : (c.functor.functor.map f).app n = (c.functor.functor.map g).app n) : f = g := by
  have key (f : m ⟶ m') : boxTrace c h u' ((c.functor.functor.map f).app n) = f := by
    rw [← Category.comp_id ((c.functor.functor.map f).app n), boxTrace_comp_left,
      boxTrace_id c h u' hu, Category.comp_id]
  rw [← key f, e, key]

end Box

variable [IsSemisimple C.carrier]

/-- The factors of `C` as a product have objects on which the endomorphisms of the unit object act
faithfully. -/
theorem exists_faithful (c : FinBimodCat.Composite M.toBimod N.toBimod (self C).toBimod) :
    (∃ m : M.carrier, ∀ e : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier, e ⊵ₗ m = 0 → e = 0) ∧
      ∃ n : N.carrier, ∀ e : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier, e ⊵ₗ n = 0 → e = 0 := by
  obtain ⟨m, n, π₀, hπ₀⟩ := c.isRelativeDeligneProduct.exists_epi C.rigid
    M.toBimod.rightAction_bilinear N.toBimod.leftAction_bilinear (𝟙_ C.carrier)
  have key (e : 𝟙_ C.carrier ⟶ 𝟙_ C.carrier)
      (he : (c.functor.functor.flip.obj n).map (e ⊵ₗ m) = 0) : e = 0 := by
    let X : C.carrier := (c.functor.functor.flip.obj n).obj m
    let π : X ⟶ 𝟙_ C.carrier := π₀
    have h1 := δₗ_naturality_left (c.functor.functor.flip.obj n) e m
    rw [he, zero_comp] at h1
    have h2 : e ▷ X = 0 := by
      have h3 := congrArg (μₗ (c.functor.functor.flip.obj n) (𝟙_ C.carrier) m ≫ ·) h1.symm
      exact (Functor.LeftLinear.μₗ_comp_δₗ_assoc _ _ _ _).symm.trans (h3.trans comp_zero)
    have : Epi π := hπ₀
    rw [← cancel_epi π, comp_zero]
    calc π ≫ e = (λ_ X).inv ≫ e ▷ X ≫ 𝟙_ C.carrier ◁ π ≫ (λ_ _).hom := by
          rw [← whisker_exchange_assoc]
          simp [unitors_equal, unitors_inv_equal]
      _ = 0 := by rw [h2, zero_comp, comp_zero]
  refine ⟨⟨m, fun e he => key e ?_⟩, n, fun e he => key e ?_⟩
  · have := (c.functor.isRightExactBilinear.2 n).1
    exact (congrArg (c.functor.functor.flip.obj n).map he).trans
      ((c.functor.functor.flip.obj n).map_zero _ _)
  · have := (c.functor.isRightExactBilinear.1 m).1
    have h1 := BalancedFunctor.balancing_naturality_middle c.functor m e n
    have h2 : (c.functor.functor.obj m).map (e ⊵ₗ n) = 0 :=
      (congrArg (c.functor.functor.obj m).map he).trans ((c.functor.functor.obj m).map_zero _ _)
    rw [h2, comp_zero] at h1
    exact (cancel_mono (c.functor.balancing m (𝟙_ C.carrier) n).hom).1 (h1.trans zero_comp.symm)

/-- **A left factor of `C` has a retraction generator.** -/
theorem nonempty_retractGenerator
    (c : FinBimodCat.Composite M.toBimod N.toBimod (self C).toBimod) :
    Nonempty (RetractGenerator k C.carrier M.carrier) := by
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  obtain ⟨_⟩ := C.rigid
  obtain ⟨-, n, hn⟩ := exists_faithful c
  have ih (q : N.carrier) : InternalHom C.carrier n q := (nonempty_internalHom N n q).some
  obtain ⟨u', hu⟩ := exists_retraction_unit N hn ih
  let F : M.carrier ⥤ C.carrier := c.functor.functor.flip.obj n
  have hF : IsRightExactLinear k F := c.functor.isRightExactBilinear.2 n
  let _ : F.LeftLinear C.carrier := c.leftLinear n
  obtain ⟨G, ⟨adj⟩, -⟩ := IsFiniteAbelian.exists_rightAdjoint_of_isSemisimple hF
  obtain ⟨_, _, -⟩ := hF
  exact ⟨retractGeneratorOfTrace k adj (fun φ => boxTrace c (ih n) u' φ)
    (fun m => boxTrace_id c (ih n) u' hu m) (fun f φ => boxTrace_comp_left c (ih n) u' f φ)
    (fun φ f => boxTrace_comp_right c (ih n) u' φ f)
    (fun a _ _ φ => boxTrace_action c (ih n) u' a φ)⟩

/-- **Alpha-induction by the reversed braiding is full on a left factor of `C`.** -/
theorem full_alphaMinus_of_product_self (c : Product M N (self C)) :
    M.alphaMinus.Full := ⟨fun {x y} ζ => by
  obtain ⟨-, n, hn⟩ := exists_faithful c.1
  have ih (q : N.carrier) : InternalHom C.carrier n q := (nonempty_internalHom N n q).some
  obtain ⟨u', hu⟩ := exists_retraction_unit N hn ih
  have := full_alphaMinus_self (C := C)
  obtain ⟨γ, hγ⟩ := (c.1.isInducedIso_actCenter (Center.ofBraidedObj x)).exists_hom
    (c.1.isInducedIso_actCenter (Center.ofBraidedObj y)) (toBimodHom ζ) (𝟙 (𝟙 N.toBimod))
  obtain ⟨g, hg⟩ := (self C).alphaMinus.map_surjective (ofBimodHom γ)
  refine ⟨g, ModuleEnd.hom_ext fun (m : M.toBimod.carrier) => eq_of_box_eq c.1 (ih n) u' hu ?_⟩
  have h1 := hγ m n
  have h2 : γ.1.app ((c.1.functor.functor.obj m).obj n) =
      g ⊵ₗ (c.1.functor.functor.obj m).obj n :=
    (congrArg (fun t => (ModuleEnd.natTrans t).app _) hg).symm
  refine ((cancel_epi (c.1.actCenterComparison (Center.ofBraidedObj x) m n).hom).1 ?_).symm
  refine Eq.trans ?_ (actionHomLeft_box c g m n)
  refine Eq.trans ?_ ((congrArg (· ≫ _) h2).symm.trans h1).symm
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
    (Category.comp_id _)).symm⟩

end FurtherTheory.PicardClosure

end
