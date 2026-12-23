import Canon.Lemmas.TensorCat.FreeMod.Forget
import Canon.Lemmas.TensorCat.FreeMod.Monoidal
import Canon.TensorCat.LocalModule.Braided

/-!
# From morphisms of free modules to local modules

Let `φ : L ⟶ A` be a homomorphism of algebras in a braided monoidal category `P`.  A morphism
`p : W ⟶ M` to a local module `M` over `A` extends to the free `L`-module on `W`, so it can be
composed with the morphisms `f : V ⟶ W ⊗ L` of free `L`-modules.

* `FurtherTheorems.RelativeProduct.extend φ f p : V ⟶ M`: the composition.
* `FurtherTheorems.RelativeProduct.tensorHom_extend_tensorπ`: it respects tensor products.
* `FurtherTheorems.RelativeProduct.kleisliLift φ σ u`: a natural transformation `σ` between the free
  `L`-modules of two functors `F'` and `F`, and a natural transformation `u` from `F` to the objects
  of a family of local modules over `A`, give one from `F'` to these objects.  It is monoidal when
  `σ` and `u` are (`FurtherTheorems.RelativeProduct.isMonoidal_kleisliLift`), and it generates the
  modules freely when `σ` is an isomorphism and `u` does so
  (`FurtherTheorems.RelativeProduct.isIso_kleisliLift_act`).
-/

universe v v₁ u u₁

open CategoryTheory MonoidalCategory Limits TensorCat TensorCat.LocalMod
open scoped MonObj

namespace FurtherTheorems.RelativeProduct

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  {L A : P} [MonObj A] (φ : L ⟶ A)

/-- A morphism `f : V ⟶ W ⊗ L`, followed by a morphism from `W` to a module over `A` and the action
of `L` on this module. -/
def extend {V W : P} {M : LocalMod A} (f : V ⟶ W ⊗ L) (p : W ⟶ M.X) : V ⟶ M.X :=
  f ≫ (p ⊗ₘ φ) ≫ M.act

/-- The extension is natural in the object `V`. -/
theorem comp_extend {V' V W : P} {M : LocalMod A} (g : V' ⟶ V) (f : V ⟶ W ⊗ L) (p : W ⟶ M.X) :
    g ≫ extend φ f p = extend φ (g ≫ f) p :=
  (Category.assoc _ _ _).symm

/-- The extension is natural in the module `M`. -/
theorem extend_comp {V W : P} {M N : LocalMod A} (f : V ⟶ W ⊗ L) (p : W ⟶ M.X) (g : M ⟶ N) :
    extend φ f p ≫ g.1 = extend φ f (p ≫ g.1) := by
  rw [extend, extend, Category.assoc, Category.assoc, g.2, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- The extension is natural in the object `W`. -/
theorem extend_whiskerRight {V W W' : P} {M : LocalMod A} (f : V ⟶ W ⊗ L) (g : W ⟶ W')
    (p : W' ⟶ M.X) : extend φ (f ≫ g ▷ L) p = extend φ f (g ≫ p) := by
  rw [extend, extend, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

variable [MonObj L]

/-- Extending the unit of a free module gives back the morphism. -/
theorem extend_unit [IsMonHom φ] {W : P} {M : LocalMod A} (p : W ⟶ M.X) :
    extend φ (FreeMod.unit L W) p = p := by
  rw [extend, FreeMod.unit, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    IsMonHom.one_hom, Category.id_comp, MonoidalCategory.tensorHom_def, Category.assoc, M.act_one,
    rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The extension of a morphism to a free module respects the actions. -/
theorem act_extend [IsMonHom φ] {W : P} {M : LocalMod A} (p : W ⟶ M.X) :
    FreeMod.act L W ≫ (p ⊗ₘ φ) ≫ M.act = (((p ⊗ₘ φ) ≫ M.act) ⊗ₘ φ) ≫ M.act := by
  have h1 : (((p ⊗ₘ φ) ≫ M.act) ⊗ₘ φ) ≫ M.act = ((p ⊗ₘ φ) ⊗ₘ φ) ≫ M.act ▷ A ≫ M.act := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have h2 : (p ⊗ₘ (φ ⊗ₘ φ) ≫ μ[A]) = (p ⊗ₘ (φ ⊗ₘ φ)) ≫ M.X ◁ μ[A] := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h1, FreeMod.act, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    IsMonHom.mul_hom, Category.id_comp, h2, Category.assoc, M.act_mul,
    ← associator_naturality_assoc, Iso.hom_inv_id_assoc]

section Tensor

variable [IsCommMonObj A] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

omit [MonObj L] in
/-- Moving `A` to the right and acting on a tensor product of local modules is acting on its first
factor. -/
theorem slide_tensorπ_act (M N : LocalMod A) :
    FreeMod.slide A M.X N.X ≫ tensorπ M N ▷ A ≫ (M ⊗ N).act = M.act ▷ N.X ≫ tensorπ M N := by
  rw [tensorπ_act, tensorπ_condition, FreeMod.slide, lact_eq_inv]
  simp

/-- The extension of the tensor product of two morphisms of free modules is the tensor product of
the extensions. -/
theorem tensorHom_extend_tensorπ [IsMonHom φ] {V V' W W' : FreeMod L} {M N : LocalMod A}
    (f : V ⟶ W) (g : V' ⟶ W') (p : W.obj ⟶ M.X) (q : W'.obj ⟶ N.X) :
    extend φ (f ⊗ₘ g).hom ((p ⊗ₘ q) ≫ tensorπ M N) =
      (extend φ f.hom p ⊗ₘ extend φ g.hom q) ≫ tensorπ M N := by
  have h1 : (W.obj ◁ g.hom ≫ (α_ W.obj W'.obj L).inv) ≫ (((p ⊗ₘ q) ≫ tensorπ M N) ⊗ₘ φ) ≫
      (M ⊗ N).act = (p ⊗ₘ extend φ g.hom q) ≫ tensorπ M N := by
    have h2 : (((p ⊗ₘ q) ≫ tensorπ M N) ⊗ₘ φ) ≫ (M ⊗ N).act =
        ((p ⊗ₘ q) ⊗ₘ φ) ≫ tensorπ M N ▷ A ≫ (M ⊗ N).act := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    rw [h2, tensorπ_act, Category.assoc, associator_naturality_assoc, Iso.inv_hom_id_assoc,
      ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp, extend, Category.assoc]
  have h3 : (W.obj ◁ g.hom ≫ (α_ W.obj W'.obj L).inv) ▷ L ≫
      ((((p ⊗ₘ q) ≫ tensorπ M N) ⊗ₘ φ) ≫ (M ⊗ N).act ⊗ₘ φ) ≫ (M ⊗ N).act =
      ((p ⊗ₘ extend φ g.hom q) ⊗ₘ φ) ≫ tensorπ M N ▷ A ≫ (M ⊗ N).act := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, h1, Category.id_comp, Category.comp_id]
  have h4 : FreeMod.slide L W.obj V'.obj ≫ ((p ⊗ₘ extend φ g.hom q) ⊗ₘ φ) =
      ((p ⊗ₘ φ) ⊗ₘ extend φ g.hom q) ≫ FreeMod.slide A M.X N.X := by
    rw [FreeMod.slide, FreeMod.slide, associator_naturality_assoc, ← id_tensorHom, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_inv_naturality, Category.comp_id,
      Category.assoc, Category.assoc, ← associator_inv_naturality, tensorHom_comp_tensorHom_assoc,
      Category.id_comp]
  have h5 : f.hom ▷ V'.obj ≫ FreeMod.slide L W.obj V'.obj ≫
      ((p ⊗ₘ extend φ g.hom q) ⊗ₘ φ) ≫ tensorπ M N ▷ A ≫ (M ⊗ N).act =
      (extend φ f.hom p ⊗ₘ extend φ g.hom q) ≫ tensorπ M N := by
    rw [reassoc_of% h4, slide_tensorπ_act, ← tensorHom_id, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id, extend, extend, Category.assoc]
  rw [FreeMod.tensorHom_eq, FreeMod.comp_hom, FreeMod.whiskerRight_hom, FreeMod.whiskerLeft_hom,
    extend, Category.assoc, Category.assoc, Category.assoc, act_extend, ← h5, ← h3]

end Tensor

section Lift

variable [IsMonHom φ] {D : Type u₁} [Category.{v₁} D] {F F' : D ⥤ P}

/-- A natural transformation `σ` from the free `L`-modules on the values of `F'` to those on the
values of `F`, followed by a natural transformation `u` from `F` to the objects of a family of local
modules over `A`. -/
def kleisliLift (σ : F' ⋙ FreeMod.free L ⟶ F ⋙ FreeMod.free L) {G : D ⥤ LocalMod A}
    (u : F ⟶ G ⋙ LocalMod.forget A) : F' ⟶ G ⋙ LocalMod.forget A where
  app x := extend φ (σ.app x).hom (u.app x)
  naturality x y f := by
    have h1 : F'.map f ≫ (σ.app y).hom = (σ.app x).hom ≫ F.map f ▷ L :=
      ((FreeMod.inc_comp_hom _ _).symm.trans (congrArg FreeMod.Hom.hom (σ.naturality f))).trans
        (FreeMod.comp_inc_hom _ _)
    have key (s : F'.obj x ⟶ F.obj x ⊗ L) (t : F'.obj y ⟶ F.obj y ⊗ L) (p : F.obj x ⟶ (G.obj x).X)
        (q : F.obj y ⟶ (G.obj y).X) (hs : F'.map f ≫ t = s ≫ F.map f ▷ L)
        (hp : F.map f ≫ q = p ≫ (G.map f).1) :
        F'.map f ≫ extend φ t q = extend φ s p ≫ (G.map f).1 := by
      rw [comp_extend, hs, extend_whiskerRight, hp, extend_comp]
    exact key _ _ _ _ h1 (u.naturality f)

/-- If `σ` is an isomorphism and `u` generates the modules freely, so does `kleisliLift φ σ u`. -/
theorem isIso_kleisliLift_act [IsIso φ] (σ : F' ⋙ FreeMod.free L ⟶ F ⋙ FreeMod.free L)
    {G : D ⥤ LocalMod A} (u : F ⟶ G ⋙ LocalMod.forget A) (x : D) [IsIso (σ.app x)]
    (hu : IsIso (u.app x ▷ A ≫ (G.obj x).act)) :
    IsIso ((kleisliLift φ σ u).app x ▷ A ≫ (G.obj x).act) := by
  have h0 (V : FreeMod L) : FreeMod.undMap (𝟙 V) = 𝟙 _ := FreeMod.unit_whiskerRight_act V.obj
  have h1 : IsIso (FreeMod.undMap (σ.app x)) :=
    ⟨FreeMod.undMap (inv (σ.app x)), by rw [← FreeMod.undMap_comp, IsIso.hom_inv_id, h0],
      by rw [← FreeMod.undMap_comp, IsIso.inv_hom_id, h0]⟩
  have key (s : F'.obj x ⟶ F.obj x ⊗ L) (p : F.obj x ⟶ (G.obj x).X) :
      F'.obj x ◁ φ ≫ extend φ s p ▷ A ≫ (G.obj x).act =
        (s ▷ L ≫ FreeMod.act L (F.obj x)) ≫ F.obj x ◁ φ ≫ p ▷ A ≫ (G.obj x).act := by
    rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc, Category.assoc, act_extend, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.id_comp, extend]
  have h2 : IsIso (F'.obj x ◁ φ ≫ (kleisliLift φ σ u).app x ▷ A ≫ (G.obj x).act) := by
    refine (key (σ.app x).hom (u.app x)).symm ▸ ?_
    exact IsIso.comp_isIso' h1 (IsIso.comp_isIso' inferInstance hu)
  exact IsIso.of_isIso_comp_left (F'.obj x ◁ φ) _

section Monoidal

variable [IsCommMonObj L] [IsCommMonObj A] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [MonoidalCategory D] [F.Monoidal] [F'.Monoidal]

/-- If `σ` and `u` are monoidal, so is `kleisliLift φ σ u`. -/
theorem isMonoidal_kleisliLift (σ : F' ⋙ FreeMod.free L ⟶ F ⋙ FreeMod.free L)
    [NatTrans.IsMonoidal σ] {G : D ⥤ LocalMod A} [G.LaxMonoidal] (u : F ⟶ G ⋙ LocalMod.forget A)
    [NatTrans.IsMonoidal u] : NatTrans.IsMonoidal (kleisliLift φ σ u) where
  unit := by
    have hε (H : D ⥤ P) [H.Monoidal] : Functor.LaxMonoidal.ε (H ⋙ FreeMod.free L) =
        FreeMod.inc (Functor.LaxMonoidal.ε H) :=
      (Functor.LaxMonoidal.comp_ε _ _).trans (Category.id_comp _)
    have h1 := NatTrans.IsMonoidal.unit (τ := σ)
    rw [hε, hε] at h1
    have h2 : Functor.LaxMonoidal.ε F' ≫ (σ.app (𝟙_ D)).hom =
        Functor.LaxMonoidal.ε F ≫ FreeMod.unit L (F.obj (𝟙_ D)) :=
      (FreeMod.inc_comp_hom _ _).symm.trans (congrArg FreeMod.Hom.hom h1)
    have key (s : F'.obj (𝟙_ D) ⟶ F.obj (𝟙_ D) ⊗ L) (p : F.obj (𝟙_ D) ⟶ (G.obj (𝟙_ D)).X)
        (hs : Functor.LaxMonoidal.ε F' ≫ s =
          Functor.LaxMonoidal.ε F ≫ FreeMod.unit L (F.obj (𝟙_ D))) :
        Functor.LaxMonoidal.ε F' ≫ extend φ s p = Functor.LaxMonoidal.ε F ≫ p := by
      rw [comp_extend, hs, ← comp_extend, extend_unit]
    exact (key _ _ h2).trans (NatTrans.IsMonoidal.unit (τ := u))
  tensor x y := by
    have hμ (H : D ⥤ P) [H.Monoidal] : Functor.LaxMonoidal.μ (H ⋙ FreeMod.free L) x y =
        FreeMod.inc (Functor.LaxMonoidal.μ H x y) :=
      (Functor.LaxMonoidal.comp_μ _ _ _ _).trans (Category.id_comp _)
    have h1 := NatTrans.IsMonoidal.tensor (τ := σ) x y
    rw [hμ, hμ] at h1
    have h2 : Functor.LaxMonoidal.μ F' x y ≫ (σ.app (x ⊗ y)).hom =
        (σ.app x ⊗ₘ σ.app y).hom ≫ Functor.LaxMonoidal.μ F x y ▷ L :=
      ((FreeMod.inc_comp_hom _ _).symm.trans (congrArg FreeMod.Hom.hom h1)).trans
        (FreeMod.comp_inc_hom _ _)
    have h3 : Functor.LaxMonoidal.μ F x y ≫ u.app (x ⊗ y) = (u.app x ⊗ₘ u.app y) ≫
        tensorπ (G.obj x) (G.obj y) ≫ (Functor.LaxMonoidal.μ G x y).1 :=
      NatTrans.IsMonoidal.tensor (τ := u) x y
    have key (s : F'.obj (x ⊗ y) ⟶ F.obj (x ⊗ y) ⊗ L) (p : F.obj (x ⊗ y) ⟶ (G.obj (x ⊗ y)).X)
        (r : F'.obj x ⊗ F'.obj y ⟶ (F.obj x ⊗ F.obj y) ⊗ L)
        (q : F.obj x ⊗ F.obj y ⟶ (G.obj x ⊗ G.obj y).X)
        (hs : Functor.LaxMonoidal.μ F' x y ≫ s = r ≫ Functor.LaxMonoidal.μ F x y ▷ L)
        (hp : Functor.LaxMonoidal.μ F x y ≫ p = q ≫ (Functor.LaxMonoidal.μ G x y).1) :
        Functor.LaxMonoidal.μ F' x y ≫ extend φ s p =
          extend φ r q ≫ (Functor.LaxMonoidal.μ G x y).1 := by
      rw [comp_extend, hs, extend_whiskerRight, hp, ← extend_comp]
    refine (key _ _ _ _ h2 (h3.trans (Category.assoc _ _ _).symm)).trans ?_
    exact (congrArg (· ≫ _) (tensorHom_extend_tensorπ φ (σ.app x) (σ.app y) _ _)).trans
      (Category.assoc _ _ _)

end Monoidal

end Lift

end FurtherTheorems.RelativeProduct
