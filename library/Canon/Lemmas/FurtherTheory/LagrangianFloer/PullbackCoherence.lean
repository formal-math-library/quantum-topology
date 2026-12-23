/-
Coherence of the inverse images of sheaves along composite maps.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingMap

/-!
# Coherence of inverse images

The isomorphisms of the inverse images of sheaves along composite maps are associative.  So maps of
inverse images along two commutative squares, one after the other, compose.

## Main results

* `FurtherTheory.LagrangianFloer.sheafPullbackComp_assoc`
* `FurtherTheory.LagrangianFloer.map_restrictHom_comp`
-/

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable (k : Type) [Ring k] {U V W W' : TopCat.{0}}

/-- Adjuncts for two left adjoints of a functor. -/
theorem homEquiv_leftAdjointUniq_hom_comp {C D : Type*} [Category C] [Category D] {F F' : C ⥤ D}
    {G : D ⥤ C} (α : F ⊣ G) (β : F' ⊣ G) {X : C} {Y : D} (y : F'.obj X ⟶ Y) :
    α.homEquiv X Y ((α.leftAdjointUniq β).hom.app X ≫ y) = β.homEquiv X Y y := by
  rw [α.homEquiv_naturality_right, α.homEquiv_leftAdjointUniq_hom_app, β.homEquiv_unit]

/-- The adjunct of a map from the inverse image along a composite. -/
theorem homEquiv_sheafPullbackComp_hom_comp (a : W ⟶ V) (b : V ⟶ U) {F : U.Sheaf (ModuleCat.{0} k)}
    {E : W.Sheaf (ModuleCat.{0} k)}
    (y : (TopCat.Sheaf.pullback (ModuleCat.{0} k) (a ≫ b)).obj F ⟶ E) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) b).homEquiv _ _
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) a).homEquiv _ _
        ((sheafPullbackComp k a b).hom.app F ≫ y)) =
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (a ≫ b)).homEquiv _ _ y := by
  exact homEquiv_leftAdjointUniq_hom_comp
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) b).comp
      (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) a))
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (a ≫ b)) y

/-- Inverse images along composites are associative. -/
theorem sheafPullbackComp_assoc (a : W' ⟶ W) (b : W ⟶ V) (c : V ⟶ U)
    (F : U.Sheaf (ModuleCat.{0} k)) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) a).map ((sheafPullbackComp k b c).hom.app F) ≫
        (sheafPullbackComp k a (b ≫ c)).hom.app F =
      (sheafPullbackComp k a b).hom.app ((TopCat.Sheaf.pullback (ModuleCat.{0} k) c).obj F) ≫
        (sheafPullbackComp k (a ≫ b) c).hom.app F := by
  let A {X Y : TopCat.{0}} (f : X ⟶ Y) :=
    TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f
  refine ((A a).homEquiv _ _).injective (((A b).homEquiv _ _).injective
    (((A c).homEquiv _ _).injective ?_))
  refine (congrArg (fun y => (A c).homEquiv _ _ ((A b).homEquiv _ _ y))
    ((A a).homEquiv_naturality_left _ _)).trans ?_
  refine (homEquiv_sheafPullbackComp_hom_comp k b c _).trans ?_
  have h₁ := homEquiv_sheafPullbackComp_hom_comp k (a ≫ b) c (F := F) (𝟙 _)
  have h₂ := homEquiv_sheafPullbackComp_hom_comp k a (b ≫ c) (F := F) (𝟙 _)
  rw [Category.comp_id] at h₁ h₂
  exact h₂.trans (h₁.symm.trans (congrArg ((A c).homEquiv _ _)
    (homEquiv_sheafPullbackComp_hom_comp k a b _)).symm)

/-- The map from the inverse image along a composite, for maps to the direct images. -/
theorem sheafPullbackComp_comp_homEquiv_symm (a : W ⟶ V) (b : V ⟶ U)
    {F : U.Sheaf (ModuleCat.{0} k)} {F' : V.Sheaf (ModuleCat.{0} k)}
    {F'' : W.Sheaf (ModuleCat.{0} k)}
    (s : F ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) b).obj F')
    (s' : F' ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) a).obj F'') :
    (sheafPullbackComp k a b).hom.app F ≫ ((TopCat.Sheaf.pullbackPushforwardAdjunction
        (ModuleCat.{0} k) (a ≫ b)).homEquiv F F'').symm
          (s ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) b).map s') =
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) a).map
          (((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) b).homEquiv _ _).symm s) ≫
        ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) a).homEquiv _ _).symm
          s' := by
  let A {X Y : TopCat.{0}} (f : X ⟶ Y) :=
    TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f
  refine ((A a).homEquiv _ _).injective (((A b).homEquiv _ _).injective ?_)
  refine (homEquiv_sheafPullbackComp_hom_comp k a b _).trans
    ((((A (a ≫ b)).homEquiv F F'').apply_symm_apply _).trans ?_)
  have h₁ := (A a).homEquiv_naturality_left (((A b).homEquiv _ _).symm s)
    (((A a).homEquiv _ _).symm s')
  have h₂ := (A b).homEquiv_naturality_right (((A b).homEquiv _ _).symm s) s'
  rw [Equiv.apply_symm_apply] at h₁ h₂
  exact ((congrArg ((A b).homEquiv _ _) h₁).trans h₂).symm

/-- The inverse images along equal maps. -/
abbrev pullbackCongr {a b : V ⟶ U} (e : a = b) :
    TopCat.Sheaf.pullback (ModuleCat.{0} k) a ≅ TopCat.Sheaf.pullback (ModuleCat.{0} k) b :=
  eqToIso (by rw [e])

theorem pullbackCongr_trans {a b c : V ⟶ U} (e : a = b) (e' : b = c)
    (F : U.Sheaf (ModuleCat.{0} k)) :
    (pullbackCongr k e).hom.app F ≫ (pullbackCongr k e').hom.app F =
      (pullbackCongr k (e.trans e')).hom.app F := by
  subst e e'
  simp

theorem map_pullbackCongr_comp (a : W ⟶ V) {b b' : V ⟶ U} (e : b = b')
    (F : U.Sheaf (ModuleCat.{0} k)) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) a).map ((pullbackCongr k e).hom.app F) ≫
        (sheafPullbackComp k a b').hom.app F =
      (sheafPullbackComp k a b).hom.app F ≫
        (pullbackCongr k (congrArg (a ≫ ·) e)).hom.app F := by
  subst e
  simp

theorem pullbackCongr_comp {a a' : W ⟶ V} (b : V ⟶ U) (e : a = a')
    (F : U.Sheaf (ModuleCat.{0} k)) :
    (pullbackCongr k e).hom.app ((TopCat.Sheaf.pullback (ModuleCat.{0} k) b).obj F) ≫
        (sheafPullbackComp k a' b).hom.app F =
      (sheafPullbackComp k a b).hom.app F ≫
        (pullbackCongr k (congrArg (· ≫ b) e)).hom.app F := by
  subst e
  simp

/-- The inverse images along the two sides of a commutative square. -/
abbrev squareIso {P P' U U' : TopCat.{0}} {i : P ⟶ U} {G : U' ⟶ U} {j : P' ⟶ P} {i' : P' ⟶ U'}
    (h : j ≫ i = i' ≫ G) :
    TopCat.Sheaf.pullback (ModuleCat.{0} k) i ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} k) j ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} k) G ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} k) i' :=
  sheafPullbackComp k j i ≪≫ eqToIso (by rw [h]) ≪≫ (sheafPullbackComp k i' G).symm

theorem squareIso_hom_comp {P P' U U' : TopCat.{0}} {i : P ⟶ U} {G : U' ⟶ U} {j : P' ⟶ P}
    {i' : P' ⟶ U'} (h : j ≫ i = i' ≫ G) (F : U.Sheaf (ModuleCat.{0} k)) :
    (squareIso k h).hom.app F ≫ (sheafPullbackComp k i' G).hom.app F =
      (sheafPullbackComp k j i).hom.app F ≫ (pullbackCongr k h).hom.app F := by
  simp

/-- **Two squares one after the other.** -/
theorem squareIso_squareIso {P P' P'' U U' U'' : TopCat.{0}} {i : P ⟶ U} {G : U' ⟶ U} {j : P' ⟶ P}
    {i' : P' ⟶ U'} (h : j ≫ i = i' ≫ G) {G' : U'' ⟶ U'} {j' : P'' ⟶ P'} {i'' : P'' ⟶ U''}
    (h' : j' ≫ i' = i'' ≫ G') (h'' : (j' ≫ j) ≫ i = i'' ≫ G' ≫ G) (F : U.Sheaf (ModuleCat.{0} k)) :
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) j').map ((squareIso k h).hom.app F) ≫
        (squareIso k h').hom.app ((TopCat.Sheaf.pullback (ModuleCat.{0} k) G).obj F) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{0} k) i'').map ((sheafPullbackComp k G' G).hom.app F) =
      (sheafPullbackComp k j' j).hom.app ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F) ≫
        (squareIso k h'').hom.app F := by
  have key {C : Type _} [Category C] {X₀ X₁ X₂ X₃ X₄ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ : C} {p : X₀ ⟶ X₁}
      {q : X₁ ⟶ X₂} {r : X₂ ⟶ X₃} {s : X₃ ⟶ X₄} {r' : X₂ ⟶ Y₁} {s' : Y₁ ⟶ X₄} {t : X₁ ⟶ Y₂}
      {u : Y₂ ⟶ Y₁} {v : Y₂ ⟶ Y₃} {w : Y₃ ⟶ X₄} {m : X₁ ⟶ Y₄} {n : Y₄ ⟶ Y₃} {a : X₀ ⟶ Y₅}
      {b : Y₅ ⟶ Y₄} {c : Y₅ ⟶ Y₆} {d : Y₆ ⟶ Y₃} {f : X₀ ⟶ Y₇} {g : Y₇ ⟶ Y₆}
      (e₁ : r ≫ s = r' ≫ s') (e₂ : q ≫ r' = t ≫ u) (e₃ : u ≫ s' = v ≫ w) (e₄ : m ≫ n = t ≫ v)
      (e₅ : p ≫ m = a ≫ b) (e₆ : b ≫ n = c ≫ d) (e₇ : a ≫ c = f ≫ g) :
      (p ≫ q ≫ r) ≫ s = f ≫ g ≫ d ≫ w := by
    rw [Category.assoc, Category.assoc, e₁, reassoc_of% e₂, e₃, ← reassoc_of% e₄, reassoc_of% e₅,
      reassoc_of% e₆, reassoc_of% e₇]
  let L := TopCat.Sheaf.pullback (ModuleCat.{0} k) j'
  refine (cancel_mono ((sheafPullbackComp k i'' (G' ≫ G)).hom.app F)).1 ?_
  refine (key (sheafPullbackComp_assoc k i'' G' G F) (squareIso_hom_comp k h' _)
    (pullbackCongr_comp k G h' F) (sheafPullbackComp_assoc k j' i' G F)
    ((L.map_comp _ _).symm.trans ((congrArg L.map (squareIso_hom_comp k h F)).trans
      (L.map_comp _ _))) (map_pullbackCongr_comp k j' h F)
      (sheafPullbackComp_assoc k j' j i F)).trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (pullbackCongr_trans k (congrArg (j' ≫ ·) h)
    (congrArg (· ≫ G) h') F)).trans (squareIso_hom_comp k h'' F).symm)

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [CommRing k] {P P' P'' U U' U'' : TopCat.{0}} {i : P ⟶ U} {G : U' ⟶ U}
  {j : P' ⟶ P} {i' : P' ⟶ U'} (h : j ≫ i = i' ≫ G) {G' : U'' ⟶ U'} {j' : P'' ⟶ P'}
  {i'' : P'' ⟶ U''} (h' : j' ≫ i' = i'' ≫ G') (h'' : (j' ≫ j) ≫ i = i'' ≫ G' ≫ G)

/-- Inverse images of complexes along a composite. -/
abbrev inverseImageComp (a : P'' ⟶ P') (b : P' ⟶ P) :
    inverseImageFunctor k b ⋙ inverseImageFunctor k a ≅ inverseImageFunctor k (a ≫ b) :=
  NatIso.mapHomologicalComplex (sheafPullbackComp k a b) _

variable {A : SheafComplex k U} {A' : SheafComplex k U'} {A'' : SheafComplex k U''}

/-- The adjunct of a composite. -/
theorem inverseImageComp_comp_homEquiv_symm (s : A ⟶ (directImageFunctor k G).obj A')
    (s' : A' ⟶ (directImageFunctor k G').obj A'') :
    (inverseImageComp G' G).hom.app A ≫ ((imageAdjunction k (G' ≫ G)).homEquiv A A'').symm
        (s ≫ (directImageFunctor k G).map s') =
      (inverseImageFunctor k G').map (((imageAdjunction k G).homEquiv _ _).symm s) ≫
        ((imageAdjunction k G').homEquiv _ _).symm s' :=
  HomologicalComplex.Hom.ext (funext fun n =>
    sheafPullbackComp_comp_homEquiv_symm k G' G (s.f n) (s'.f n))

/-- **The maps of inverse images along two squares.** -/
theorem map_restrictHom_comp (s : A ⟶ (directImageFunctor k G).obj A')
    (s' : A' ⟶ (directImageFunctor k G').obj A'') :
    (inverseImageFunctor k j').map (restrictHom k h s) ≫ restrictHom k h' s' =
      (inverseImageComp j' j).hom.app ((inverseImageFunctor k i).obj A) ≫
        restrictHom k (G := G' ≫ G) h'' (s ≫ (directImageFunctor k G).map s') := by
  have key {C : Type _} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : C} {p : X₀ ⟶ X₁} {q : X₁ ⟶ X₂}
      {r : X₂ ⟶ X₃} {t : X₃ ⟶ X₄} {q' : X₁ ⟶ X₅} {r' : X₅ ⟶ X₃} {u : X₅ ⟶ X₆} {v : X₆ ⟶ X₄}
      {w : X₀ ⟶ X₇} {x : X₇ ⟶ X₆} (e₁ : q ≫ r = q' ≫ r') (e₂ : r' ≫ t = u ≫ v)
      (e₃ : p ≫ q' ≫ u = w ≫ x) : (p ≫ q) ≫ r ≫ t = w ≫ x ≫ v := by
    rw [Category.assoc, reassoc_of% e₁, e₂, ← reassoc_of% e₃]
  let L {X Y : TopCat.{0}} (f : X ⟶ Y) := inverseImageFunctor k f
  refine (congrArg (· ≫ restrictHom k h' s') ((L j').map_comp _ _)).trans
    (key ((pullbackSquareIso k h').hom.naturality _) (((L i'').map_comp _ _).symm.trans
      ((congrArg (L i'').map (inverseImageComp_comp_homEquiv_symm s s').symm).trans
        ((L i'').map_comp _ _))) ?_)
  exact HomologicalComplex.Hom.ext (funext fun n => squareIso_squareIso k h h' h'' (A.X n))

end FurtherTheory.LagrangianFloer

end
