/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.AlgebraicTopology.HQFT.HomIso
import Canon.Lemmas.HQFT.GCobordism.Proofs.Functor
import Canon.Lemmas.HQFT.GCobordism.Proofs.Theory

/-!
# Homotopy quantum field theories are symmetric monoidal functors

Let `X` be a `K(G, 1)` with a base point.  Turaev and Virelizier define a homotopy quantum field
theory of dimension three with target `X` as a symmetric strong monoidal functor from the category
`Cob^G` of `G`-surfaces and `G`-cobordisms to modules.  Turaev's axioms give the same notion: the
category of these functors and their monoidal transformations is equivalent to the category of the
theories.

## Main definitions and results

* `HQFT.GCob.theory E k`: the functor from symmetric monoidal functors to theories.
* `HQFT.GCob.isEquivalence_theory`: it is an equivalence of categories.

## See more

* V. Turaev, *Homotopy field theory in dimension 2 and group-algebras*, §1.2.
* V. Turaev, A. Virelizier, *On 3-dimensional homotopy quantum field theory III*, §4.2.
-/

open Set CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v w w'

noncomputable section

namespace HQFT.GCob

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {E : PointedEilenbergMacLaneOne G X x} {k : Type w'} [CommRing k]

section

variable {F F' : GCob E ⥤ ModuleCat.{w'} k} [F.Braided] [F'.Braided]

/-- A monoidal transformation gives a morphism of theories. -/
def toHQFTMap (α : F ⟶ F') [NatTrans.IsMonoidal α] : toHQFT F ⟶ toHQFT F' where
  app M := (α.app (of M.toHomotopy)).hom
  app_act f := congrArg ModuleCat.Hom.hom (α.naturality (cyl f.toHomotopy))
  app_tensor {M N L} D := by
    refine congrArg ModuleCat.Hom.hom (?_ : α.app _ ≫ F'.map (join D).inv ≫ δ F' _ _ =
      (F.map (join D).inv ≫ δ F _ _) ≫ (α.app _ ⊗ₘ α.app _))
    rw [← α.naturality_assoc, Category.assoc, ← cancel_epi (F.map (join D).hom),
      ← cancel_epi (μ F _ _)]
    simp
  app_unit M h := by
    refine congrArg ModuleCat.Hom.hom (?_ : α.app _ ≫ F'.map (unitIso M h).inv ≫ η F' =
      F.map (unitIso M h).inv ≫ η F)
    rw [← α.naturality_assoc, ← cancel_epi (F.map (unitIso M h).hom), ← cancel_epi (ε F)]
    simp
  app_τ W := congrArg ModuleCat.Hom.hom (α.naturality (ofXCobordism W))

variable {M N : XManifold.{0} X x 2}

/-- Every morphism between X-surfaces is a composite of X-homeomorphisms and an X-cobordism. -/
theorem exists_eq_comp (p : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy) :
    ∃ (W : XCobordism.{0} X x 2) (a : M.XHomeomorph W.xBase₀) (b : N.XHomeomorph W.xBase₁),
      cyl a.toHomotopy ≫ ofXCobordism W = p ≫ cyl b.toHomotopy := by
  obtain ⟨W, a, b, rfl⟩ := exists_hom_ofX p
  refine ⟨W, a, b, (cyl_comp_hom _ _ _).trans (Eq.trans ?_ (hom_comp_cyl _ _ _).symm)⟩
  exact congrArg (fun c => hom (.ofX W a.toHomotopy c))
    (HomotopyXManifold.XHomeomorph.ext_apply fun m => (b.toDiffeomorph.apply_symm_apply m).symm)

/-- The component of a morphism of theories at an X-surface. -/
def component (ρ : toHQFT F ⟶ toHQFT F') (M : XManifold.{0} X x 2) :
    F.obj (of M.toHomotopy) ⟶ F'.obj (of M.toHomotopy) :=
  ModuleCat.ofHom (Hom.app ρ M)

/-- Morphisms of theories are natural for all morphisms. -/
@[reassoc]
theorem component_naturality (ρ : toHQFT F ⟶ toHQFT F')
    (p : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy) :
    F.map p ≫ component ρ N = component ρ M ≫ F'.map p := by
  obtain ⟨W, a, b, h⟩ := exists_eq_comp p
  have ha : F.map (cyl a.toHomotopy) ≫ component ρ W.xBase₀ =
      component ρ M ≫ F'.map (cyl a.toHomotopy) :=
    congrArg ModuleCat.ofHom (Hom.app_act ρ a)
  have hb : F.map (cyl b.toHomotopy) ≫ component ρ W.xBase₁ =
      component ρ N ≫ F'.map (cyl b.toHomotopy) :=
    congrArg ModuleCat.ofHom (Hom.app_act ρ b)
  have hW : F.map (ofXCobordism W) ≫ component ρ W.xBase₁ =
      component ρ W.xBase₀ ≫ F'.map (ofXCobordism W) :=
    congrArg ModuleCat.ofHom (Hom.app_τ ρ W)
  rw [← cancel_mono (F'.map (isoMk b.toHomotopy).hom), isoMk_hom, Category.assoc, ← hb,
    ← F.map_comp_assoc, ← h, F.map_comp_assoc, hW, reassoc_of% ha, Category.assoc, ← F'.map_comp,
    ← F'.map_comp, h]

/-- A morphism of theories gives a transformation. -/
def ofHQFTMap (ρ : toHQFT F ⟶ toHQFT F') : F ⟶ F' where
  app S := F.map (strictIso S).hom ≫ component ρ S.strict ≫ F'.map (strictIso S).inv
  naturality S T p := by
    have h := component_naturality ρ ((strictIso S).inv ≫ p ≫ (strictIso T).hom)
    rw [← cancel_epi (F.map (strictIso S).inv), ← cancel_mono (F'.map (strictIso T).hom)]
    simpa using h

/-- The transformation of a morphism of theories, on X-surfaces. -/
theorem ofHQFTMap_app (ρ : toHQFT F ⟶ toHQFT F') (M : XManifold.{0} X x 2) :
    (ofHQFTMap ρ).app (of M.toHomotopy) = component ρ M := by
  simp [ofHQFTMap, component_naturality_assoc]

/-- The components of a morphism of theories on disjoint unions. -/
theorem μ_comp_component (ρ : toHQFT F ⟶ toHQFT F') {L : XManifold.{0} X x 2}
    (p : of M.toHomotopy ⊗ of N.toHomotopy ⟶ (of L.toHomotopy : GCob E)) :
    μ F _ _ ≫ F.map p ≫ component ρ L =
      (component ρ M ⊗ₘ component ρ N) ≫ μ F' _ _ ≫ F'.map p := by
  let D := ComplementaryLemmas.DisjointSum.union M N
  have h : component ρ _ ≫ F'.map (join D).inv ≫ δ F' _ _ =
      (F.map (join D).inv ≫ δ F _ _) ≫ (component ρ M ⊗ₘ component ρ N) :=
    congrArg ModuleCat.ofHom (Hom.app_tensor ρ D)
  have h' : μ F _ _ ≫ F.map (join D).hom ≫ component ρ _ =
      (component ρ M ⊗ₘ component ρ N) ≫ μ F' _ _ ≫ F'.map (join D).hom := by
    rw [← cancel_mono (F'.map (join D).inv), ← cancel_mono (δ F' _ _)]
    simp [h]
  have e : p = (join D).hom ≫ (join D).inv ≫ p := (Iso.hom_inv_id_assoc _ _).symm
  rw [e, F.map_comp, Category.assoc, component_naturality, reassoc_of% h', ← F'.map_comp]

/-- The transformation of a morphism of theories is monoidal. -/
instance isMonoidal_ofHQFTMap (ρ : toHQFT F ⟶ toHQFT F') :
    NatTrans.IsMonoidal (ofHQFTMap ρ) where
  unit := by
    have h0 : IsEmpty (𝟙_ (GCob E)).strict.M :=
      inferInstanceAs (IsEmpty (HomotopyXManifold.empty X x 2).M)
    have h : component ρ _ ≫ F'.map (unitIso _ h0).inv ≫ η F' = F.map (unitIso _ h0).inv ≫ η F :=
      congrArg ModuleCat.ofHom (Hom.app_unit ρ _ h0)
    rw [unitIso_strict] at h
    rw [← cancel_mono (η F')]
    simp [ofHQFTMap, h]
  tensor S T := by
    have h := μ_comp_component ρ
      (((strictIso S).inv ⊗ₘ (strictIso T).inv) ≫ (strictIso (S ⊗ T)).hom)
    rw [← cancel_epi (F.map (strictIso S).inv ⊗ₘ F.map (strictIso T).inv),
      ← cancel_mono (F'.map (strictIso (S ⊗ T)).hom)]
    simp only [ofHQFTMap, Category.assoc, Iso.map_inv_hom_id, Category.comp_id,
      tensorHom_comp_tensorHom_assoc, Iso.map_inv_hom_id_assoc]
    rw [μ_natural_assoc, ← F.map_comp_assoc, h, ← tensorHom_comp_tensorHom, Category.assoc,
      μ_natural_assoc, F'.map_comp]

end

/-- The theory of the functor of a theory is the theory. -/
def ofFunctor (H : HQFT.{0} X x 2 k) : toHQFT (H.functor E) ⟶ H where
  app M := (H.functorIso E M).hom.hom
  app_act f := by
    refine congrArg ModuleCat.Hom.hom (?_ : (H.functor E).map (cyl f.toHomotopy) ≫
      (H.functorIso E _).hom = (H.functorIso E _).hom ≫ ModuleCat.ofHom (H.act f).toLinearMap)
    rw [functor_map_comp_functorIso, map_cyl]
  app_tensor {M N L} D := by
    refine congrArg ModuleCat.Hom.hom (?_ : (H.functorIso E L).hom ≫
      (H.tensorIso D).toModuleIso.hom = ((H.functor E).map (join D).inv ≫ δ (H.functor E) _ _) ≫
        ((H.functorIso E M).hom ⊗ₘ (H.functorIso E N).hom))
    rw [← Iso.eq_comp_inv, ← bimap_join (E := E), Category.assoc, Category.assoc,
      ← H.μ_functor_comp_functorIso (join (E := E) D).hom]
    simp
  app_unit M h := by
    refine congrArg ModuleCat.Hom.hom (?_ : (H.functorIso E M).hom ≫ (H.unitHom M h).inv =
      (H.functor E).map (unitIso M h).inv ≫ η (H.functor E))
    rw [Iso.comp_inv_eq, Category.assoc, ← H.ε_functor_comp_functorIso (E := E) h]
    simp
  app_τ W := by
    refine congrArg ModuleCat.Hom.hom (?_ : (H.functor E).map (ofXCobordism W) ≫
      (H.functorIso E _).hom = (H.functorIso E _).hom ≫ ModuleCat.ofHom (H.τ W))
    rw [functor_map_comp_functorIso, map_ofXCobordism]

variable (E k) in
/-- **The homotopy quantum field theory of a symmetric strong monoidal functor** from the category
`Cob^G` of `G`-surfaces and `G`-cobordisms to modules.  It takes a surface with a map to `X` to the
value on its homotopy class, an X-cobordism to the map of its morphism, and an X-homeomorphism to
the map of its mapping cylinder. -/
def theory : BraidedFunctor (GCob E) (ModuleCat.{w'} k) ⥤ HQFT.{0} X x 2 k where
  obj F := toHQFT F.toFunctor
  map α := toHQFTMap α.hom

/-- **Homotopy quantum field theories are symmetric monoidal functors.**  Over `X = K(G, 1)`, the
theories that satisfy Turaev's axioms in dimension three and their morphisms are, up to an
equivalence of categories, the symmetric strong monoidal functors `Cob^G → Mod_k` and their monoidal
transformations. -/
instance isEquivalence_theory : (theory E k).IsEquivalence where
  faithful := ⟨fun {F F'} α β h => by
    have h (M : XManifold.{0} X x 2) : α.hom.app (of M.toHomotopy) = β.hom.app (of M.toHomotopy) :=
      ModuleCat.hom_ext (congrArg (fun ρ : toHQFT F.toFunctor ⟶ toHQFT F'.toFunctor =>
        Hom.app ρ M) h)
    refine BraidedFunctor.Hom.ext (NatTrans.ext (funext fun S => ?_))
    rw [← cancel_mono (F'.map (strictIso S).hom), ← α.hom.naturality, ← β.hom.naturality, h]⟩
  full := ⟨fun {F F'} ρ => ⟨⟨ofHQFTMap ρ, isMonoidal_ofHQFTMap ρ⟩, Hom.ext (funext fun M =>
    congrArg ModuleCat.Hom.hom (ofHQFTMap_app ρ M))⟩⟩
  essSurj := ⟨fun H => ⟨⟨H.functor E, inferInstance⟩, nonempty_iso_iff.2 ⟨ofFunctor H, fun M =>
    (H.functorIso E M).toLinearEquiv.bijective⟩⟩⟩

end HQFT.GCob

end
