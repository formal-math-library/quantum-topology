/-
Vanishing cycles as a functor to the complexes of sheaves on varying spaces.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.IdentityPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.InverseImageIso
import Canon.Lemmas.MicrolocalSheaf.Derived.FibreSegments

/-!
# Complexes of sheaves on varying spaces

Complexes of sheaves on all spaces form a category, in which vanishing cycles are a functor.
-/

noncomputable section

namespace FurtherNotions.PerverseFamilies

/-!
### Complexes of sheaves on varying spaces

The complexes of sheaves of `k`-modules on all spaces form a category: a map from a complex `K` on
`S` to a complex `K'` on `S'` is a continuous map `c : S' → S` with a morphism `c^* K → K'` of the
derived category.

#### Main definitions

* `FurtherNotions.PerverseFamilies.SpaceComplex k`: this category.
-/

section SpaceComplex

open CategoryTheory Limits TopologicalSpace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section Coherence

variable (k : Type) [Ring k] {V W : TopCat.{0}}

/-- Inverse images along a map, after those along the identity. -/
theorem sheafPullbackComp_id_right (a : W ⟶ V) (F : V.Sheaf (ModuleCat.{0} k)) :
    (sheafPullbackComp k a (𝟙 V)).hom.app F =
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) a).map ((sheafPullbackId k V).hom.app F) := by
  let A {X Y : TopCat.{0}} (f : X ⟶ Y) :=
    TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f
  let ι := (sheafPullbackId k V).hom.app F
  refine ((A a).homEquiv _ _).injective (((A (𝟙 V)).homEquiv _ _).injective ?_)
  refine (congrArg (fun y => (A (𝟙 V)).homEquiv _ _ ((A a).homEquiv _ _ y))
    (Category.comp_id _).symm).trans
    ((homEquiv_sheafPullbackComp_hom_comp k a (𝟙 V) (F := F) (𝟙 _)).trans ?_)
  refine ((A a).homEquiv_id F).trans (Eq.symm ?_)
  refine (congrArg ((A (𝟙 V)).homEquiv _ _) (((A a).homEquiv_unit _ _ _).trans
    ((A a).unit.naturality ι).symm)).trans ?_
  refine ((A (𝟙 V)).homEquiv_naturality_right ι ((A a).unit.app F)).trans ?_
  exact (congrArg (· ≫ _) (homEquiv_sheafPullbackId k V F)).trans (Category.id_comp _)

/-- Inverse images along the identity, after those along a map. -/
theorem sheafPullbackComp_id_left (a : W ⟶ V) (F : V.Sheaf (ModuleCat.{0} k)) :
    (sheafPullbackComp k (𝟙 W) a).hom.app F =
      (sheafPullbackId k W).hom.app ((TopCat.Sheaf.pullback (ModuleCat.{0} k) a).obj F) := by
  let A {X Y : TopCat.{0}} (f : X ⟶ Y) :=
    TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) f
  refine ((A (𝟙 W)).homEquiv _ _).injective (((A a).homEquiv _ _).injective ?_)
  refine (congrArg (fun y => (A a).homEquiv _ _ ((A (𝟙 W)).homEquiv _ _ y))
    (Category.comp_id _).symm).trans
    ((homEquiv_sheafPullbackComp_hom_comp k (𝟙 W) a (F := F) (𝟙 _)).trans ?_)
  exact congrArg ((A a).homEquiv _ _) (homEquiv_sheafPullbackId k W _).symm

end Coherence

variable (k : Type) [CommRing k]

/-- The complexes of sheaves of `k`-modules on all spaces. -/
structure SpaceComplex : Type 1 where
  /-- The space. -/
  space : TopCat.{0}
  /-- The complex of sheaves. -/
  complex : SheafComplex k space

namespace SpaceComplex

variable {k}

/-- A map from a complex `K` on `S` to a complex `K'` on `S'`: a continuous map `c : S' → S` and a
morphism `c^* K → K'` of the derived category. -/
@[ext]
structure Hom (A B : SpaceComplex k) where
  /-- The continuous map. -/
  base : B.space ⟶ A.space
  /-- The morphism from the inverse image. -/
  map : DerivedCategory.Q.obj ((inverseImageFunctor k base).obj A.complex) ⟶
    DerivedCategory.Q.obj B.complex

/-- The identity of a complex. -/
def id (A : SpaceComplex k) : Hom A A :=
  ⟨𝟙 A.space, DerivedCategory.Q.map (inverseImageId A.complex).hom⟩

/-- The composite of two maps. -/
def comp {A B C : SpaceComplex k} (f : Hom A B) (g : Hom B C) : Hom A C :=
  ⟨g.base ≫ f.base, DerivedCategory.Q.map ((inverseImageComp g.base f.base).inv.app A.complex) ≫
    derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) g.base) f.map ≫ g.map⟩

/-- The identity functor on a morphism of the derived category. -/
theorem derivedMap_idFunctor {S : TopCat.{0}} {K V : SheafComplex k S}
    (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj V) : derivedMap (𝟭 _) φ = φ := by
  obtain ⟨W, s, hs, g, rfl⟩ := DerivedCategory.right_fac φ
  have h {K V : SheafComplex k S} (f : K ⟶ V) :
      derivedMap (𝟭 _) (DerivedCategory.Q.map f) = DerivedCategory.Q.map f := derivedMap_map _ f
  refine (cancel_epi (DerivedCategory.Q.map s)).1 ?_
  refine (congrArg (· ≫ _) (h s).symm).trans ((derivedMap_comp _ _ _).symm.trans ?_)
  exact (congrArg _ (IsIso.hom_inv_id_assoc _ _)).trans
    ((h g).trans (IsIso.hom_inv_id_assoc _ _).symm)

instance isIso_Q_map {S : TopCat.{0}} {K V : SheafComplex k S} (e : K ≅ V) :
    IsIso (DerivedCategory.Q.map e.hom) :=
  (DerivedCategory.Q.mapIso e).isIso_hom

/-- The identity is neutral on the left. -/
theorem id_comp' {A B : SpaceComplex k} (f : Hom A B) : comp (id A) f = f := by
  refine Hom.ext rfl (heq_of_eq ?_)
  have e : (inverseImageFunctor k f.base).map (inverseImageId A.complex).hom =
      (inverseImageComp f.base (𝟙 A.space)).hom.app A.complex :=
    HomologicalComplex.Hom.ext (funext fun n =>
      (sheafPullbackComp_id_right k f.base (A.complex.X n)).symm)
  have e' : derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) f.base) (id A).map =
      DerivedCategory.Q.map ((inverseImageComp f.base (𝟙 A.space)).hom.app A.complex) :=
    (derivedMap_map _ _).trans (congrArg DerivedCategory.Q.map e)
  refine (congrArg (fun a => _ ≫ a ≫ f.map) e').trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f.map)
    ((DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
      ((inverseImageComp f.base (𝟙 A.space)).inv_hom_id_app A.complex)).trans
        (DerivedCategory.Q.map_id _)))).trans (Category.id_comp _))

/-- The identity is neutral on the right. -/
theorem comp_id' {A B : SpaceComplex k} (f : Hom A B) : comp f (id B) = f := by
  refine Hom.ext rfl (heq_of_eq ?_)
  have e₁ := derivedMap_natural (sheafPullbackId k B.space).hom f.map
  have e₂ : (inverseImageComp (𝟙 B.space) f.base).hom.app A.complex =
      (inverseImageId (inverseImage k f.base A.complex)).hom :=
    HomologicalComplex.Hom.ext (funext fun n =>
      sheafPullbackComp_id_left k f.base (A.complex.X n))
  refine (congrArg (_ ≫ ·) e₁.symm).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg₂ (· ≫ ·) ?_ (derivedMap_idFunctor _)).trans
    (Category.id_comp _))
  refine (congrArg (fun a => _ ≫ DerivedCategory.Q.map a) e₂.symm).trans ?_
  exact (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
      ((inverseImageComp (𝟙 B.space) f.base).inv_hom_id_app A.complex)).trans
        (DerivedCategory.Q.map_id _))

/-- Composition of maps between complexes on varying spaces is associative. -/
theorem assoc' {A B C D : SpaceComplex k} (f : Hom A B) (g : Hom B C) (h : Hom C D) :
    comp (comp f g) h = comp f (comp g h) := by
  refine Hom.ext rfl (heq_of_eq ?_)
  let L {Y Z : TopCat.{0}} (f : Y ⟶ Z) := TopCat.Sheaf.pullback (ModuleCat.{0} k) f
  have key {X₀ X₁ X₂ X₃ X₄ X₅ Y₁ Y₂ : DerivedCategory (D.space.Sheaf (ModuleCat.{0} k))}
      {a : X₀ ⟶ X₁} {b : X₁ ⟶ X₂} {c : X₂ ⟶ X₃} {d : X₃ ⟶ X₄} {e : X₄ ⟶ X₅} {a' : X₀ ⟶ Y₁}
      {c' : Y₁ ⟶ Y₂} {b' : Y₂ ⟶ X₃} {b'' : Y₁ ⟶ X₂} (h₁ : a ≫ b = a' ≫ b'')
      (h₂ : b'' ≫ c = c' ≫ b') : a ≫ (b ≫ c ≫ d) ≫ e = a' ≫ c' ≫ b' ≫ d ≫ e := by
    simp only [Category.assoc]
    rw [reassoc_of% h₁, reassoc_of% h₂]
  refine (congrArg (fun a => _ ≫ a ≫ h.map) ((derivedMap_comp _ _ _).trans (congrArg (_ ≫ ·)
    (derivedMap_comp _ _ _)))).trans (key
      (b'' := DerivedCategory.Q.map ((inverseImageComp h.base g.base).inv.app _)) ?_ ?_)
  · refine (congrArg (_ ≫ ·) (derivedMap_map _ _)).trans
      ((DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map ?_).trans
        (DerivedCategory.Q.map_comp _ _)))
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    have e : (L h.base).mapIso ((sheafPullbackComp k g.base f.base).app (A.complex.X n)) ≪≫
        (sheafPullbackComp k h.base (g.base ≫ f.base)).app (A.complex.X n) =
        (sheafPullbackComp k h.base g.base).app ((L f.base).obj (A.complex.X n)) ≪≫
          (sheafPullbackComp k (h.base ≫ g.base) f.base).app (A.complex.X n) :=
      Iso.ext (sheafPullbackComp_assoc k h.base g.base f.base (A.complex.X n))
    exact congrArg Iso.inv e
  · refine (congrArg (_ ≫ ·) (derivedMap_derivedMap _ _ _)).trans ?_
    exact derivedMap_natural (sheafPullbackComp k h.base g.base).inv f.map

instance : Category (SpaceComplex k) where
  Hom := Hom
  id := id
  comp := comp
  id_comp := id_comp'
  comp_id := comp_id'
  assoc := assoc'

variable {A B C : SpaceComplex k}

/-- The morphism of a composite is the inverse image of the first morphism, followed by the second
one. -/
theorem comp_map (f : A ⟶ B) (g : B ⟶ C) : (f ≫ g).map =
    DerivedCategory.Q.map ((inverseImageComp g.base f.base).inv.app A.complex) ≫
      derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) g.base) f.map ≫ g.map :=
  rfl

/-- A map is cartesian if it presents its target as the inverse image of its source. -/
abbrev IsCartesian (f : A ⟶ B) : Prop :=
  IsIso f.map

instance isIso_derivedMap {S T : TopCat.{0}} (c : T ⟶ S) {K V : SheafComplex k S}
    (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj V) [IsIso φ] :
    IsIso (derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) φ) :=
  (derivedIso (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) (asIso φ)).isIso_hom

/-- After a cartesian map, a map is cartesian if and only if the composite is. -/
theorem isCartesian_comp_iff (f : A ⟶ B) [IsCartesian f] (g : B ⟶ C) :
    IsCartesian (f ≫ g) ↔ IsCartesian g :=
  have := isIso_Q_map ((inverseImageComp g.base f.base).app A.complex).symm
  (isIso_comp_left_iff (DerivedCategory.Q.map ((inverseImageComp g.base f.base).inv.app A.complex))
    (derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) g.base) f.map ≫ g.map)).trans
      (isIso_comp_left_iff _ _)

instance isCartesian_comp (f : A ⟶ B) [IsCartesian f] (g : B ⟶ C) [hg : IsCartesian g] :
    IsCartesian (f ≫ g) :=
  (isCartesian_comp_iff f g).2 hg

/-- **Maps factor through cartesian ones**, if the continuous maps do. -/
theorem exists_comp_eq (f : A ⟶ B) [IsCartesian f] (h : A ⟶ C) (c : C.space ⟶ B.space)
    (hc : c ≫ f.base = h.base) : ∃ g : B ⟶ C, g.base = c ∧ f ≫ g = h := by
  obtain ⟨b, h⟩ := h
  obtain rfl : c ≫ f.base = b := hc
  refine ⟨⟨c, inv (derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) c) f.map) ≫
    DerivedCategory.Q.map ((inverseImageComp c f.base).hom.app A.complex) ≫ h⟩, rfl,
    Hom.ext rfl (heq_of_eq ?_)⟩
  refine (comp_map _ _).trans ?_
  refine (congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h)
    ((DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
      ((inverseImageComp c f.base).inv_hom_id_app A.complex)).trans
        (DerivedCategory.Q.map_id _)))).trans (Category.id_comp _))

/-- Maps out of the target of a cartesian map agree if they do after this map. -/
theorem eq_of_comp_eq (f : A ⟶ B) [IsCartesian f] {g g' : B ⟶ C} (hb : g.base = g'.base)
    (h : f ≫ g = f ≫ g') : g = g' := by
  obtain ⟨c, g⟩ := g
  obtain ⟨c', g'⟩ := g'
  obtain rfl : c = c' := hb
  refine Hom.ext rfl (heq_of_eq ?_)
  have e := eq_of_heq (Hom.ext_iff.1 h).2
  rw [comp_map, comp_map] at e
  exact (cancel_epi _).1 ((cancel_epi _).1 e)

end SpaceComplex

end SpaceComplex

/-!
### Vanishing cycles as a functor

The functions on spaces with double covers and subsets form a category, with pull backs as its maps.
Their vanishing cycles are a functor to the complexes of sheaves on varying spaces.

#### Main definitions

* `FurtherNotions.PerverseFamilies.Potential`: the functions with double covers and subsets.
* `FurtherNotions.PerverseFamilies.Potential.cyclesObj k`, `cyclesMap k`: the vanishing cycles.
-/

section Potential

open CategoryTheory Limits TopologicalSpace FurtherTheory.LagrangianFloer Topology Set

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- A function on a space with a double cover and a subset. -/
structure Potential : Type 1 where
  /-- The space. -/
  carrier : Type
  /-- The topology of the space. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- The function. -/
  function : carrier → ℂ
  /-- The double cover. -/
  {cover : Type}
  /-- The topology of the double cover. -/
  [topologicalSpaceCover : TopologicalSpace cover]
  /-- The projection of the double cover. -/
  {projection : cover → carrier}
  isDoubleCovering : IsDoubleCovering projection
  /-- The subset on which the vanishing cycles are taken. -/
  zeros : Set carrier

namespace Potential

instance (A : Potential) : TopologicalSpace A.carrier := A.topologicalSpace
instance (A : Potential) : TopologicalSpace A.cover := A.topologicalSpaceCover

/-- A map from `A` to `B` presents the function of `B` as a pull back of that of `A`: it is a map of
the spaces, from that of `B` to that of `A`, with a map of the double covers. -/
@[ext]
structure Hom (A B : Potential) where
  /-- The map of spaces. -/
  map : C(B.carrier, A.carrier)
  /-- The map of double covers. -/
  lift : C(B.cover, A.cover)
  function_eq : ∀ u, B.function u = A.function (map u)
  mapsTo : MapsTo map B.zeros A.zeros
  projection_lift : ∀ y, A.projection (lift y) = map (B.projection y)
  eq_of_lift_eq : ∀ y z, B.projection y = B.projection z → lift y = lift z → y = z

instance : Category Potential where
  Hom := Hom
  id A := ⟨.id _, .id _, fun _ => rfl, mapsTo_id _, fun _ => rfl, fun _ _ _ h => h⟩
  comp {A B C} f g := ⟨f.map.comp g.map, f.lift.comp g.lift,
    fun u => (g.function_eq u).trans (f.function_eq _), f.mapsTo.comp g.mapsTo,
    fun y => (f.projection_lift _).trans (congrArg f.map (g.projection_lift y)),
    fun y z h h' => g.eq_of_lift_eq y z h (f.eq_of_lift_eq _ _ ((g.projection_lift y).trans
      ((congrArg g.map h).trans (g.projection_lift z).symm)) h')⟩

variable (k : Type) [CommRing k]

/-- The vanishing cycles of a function, with coefficients in the local system of the double cover,
on the subset. -/
def cyclesObj (A : Potential) : SpaceComplex k :=
  ⟨TopCat.of A.zeros, (vanishingCycleFunctor k (U := TopCat.of A.carrier) A.function
    (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ : TopCat.of A.zeros ⟶ _)).obj
      (localSystem k A.isDoubleCovering)⟩

/-- Pull back of vanishing cycles. -/
def cyclesMap {A B : Potential} (g : Hom A B) : A.cyclesObj k ⟶ B.cyclesObj k :=
  ⟨restrictMap g.map g.mapsTo, DerivedCategory.Q.map (vanishingCyclesMap k
    (j := restrictMap g.map g.mapsTo) (G := TopCat.ofHom g.map) rfl (exp_coverLog g.function_eq)
      (localSystemMap k A.isDoubleCovering B.isDoubleCovering g.map g.lift g.projection_lift
        g.eq_of_lift_eq))⟩

/-- The pull back of vanishing cycles along a composite is the composite of the two pull backs. -/
theorem cyclesMap_comp {A B C : Potential} (f : A ⟶ B) (g : B ⟶ C) :
    cyclesMap k (f ≫ g) = cyclesMap k f ≫ cyclesMap k g := by
  refine SpaceComplex.Hom.ext rfl (heq_of_eq ?_)
  let j := restrictMap f.map f.mapsTo
  let j' := restrictMap g.map g.mapsTo
  have h := Q_map_vanishingCyclesMap_comp (k := k) (G := TopCat.ofHom f.map)
    (G' := TopCat.ofHom g.map) (i := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (i' := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (i'' := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)
    (j := j) (j' := j') rfl rfl rfl (exp_coverLog f.function_eq)
    (exp_coverLog g.function_eq) (exp_coverLog (G := TopCat.ofHom (f.map.comp g.map))
      (f ≫ g).function_eq) (fun _ => rfl)
    (localSystemMap k A.isDoubleCovering B.isDoubleCovering f.map f.lift f.projection_lift
      f.eq_of_lift_eq)
    (localSystemMap k B.isDoubleCovering C.isDoubleCovering g.map g.lift g.projection_lift
      g.eq_of_lift_eq)
  refine Eq.trans ?_ (congrArg (DerivedCategory.Q.map ((inverseImageComp j' j).inv.app _) ≫ ·)
    (h.symm.trans (congrArg (· ≫ _) (derivedMap_map (TopCat.Sheaf.pullback (ModuleCat.{0} k) j')
      _).symm)))
  refine Eq.trans ?_ (((DerivedCategory.Q.mapIso ((inverseImageComp j' j).app _)).inv_hom_id_assoc
    _).symm)
  exact congrArg (fun c => DerivedCategory.Q.map (vanishingCyclesMap k
    (G := TopCat.ofHom (f.map.comp g.map)) (j := restrictMap (f.map.comp g.map) (f ≫ g).mapsTo) rfl
      (exp_coverLog (f ≫ g).function_eq) c))
    (localSystemMap_comp k A.isDoubleCovering B.isDoubleCovering C.isDoubleCovering f.map f.lift
      f.projection_lift f.eq_of_lift_eq g.map g.lift g.projection_lift g.eq_of_lift_eq _ _).symm

/-- **Pull back along open embeddings is cartesian.** -/
theorem isCartesian_cyclesMap_of_isOpenEmbedding {A B : Potential} (g : A ⟶ B)
    (h : IsOpenEmbedding g.map) : SpaceComplex.IsCartesian (cyclesMap k g) :=
  have := isIso_adjunct_localSystemMap (k := k) (hp := A.isDoubleCovering) B.isDoubleCovering g.map
    g.lift g.projection_lift g.eq_of_lift_eq
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2
    (quasiIso_vanishingCyclesMap g.function_eq _ (G := TopCat.ofHom g.map) h _ inferInstance)

/-- The pull back of vanishing cycles along the identity is the identity. -/
theorem cyclesMap_id (A : Potential) : cyclesMap k (𝟙 A) = 𝟙 (A.cyclesObj k) := by
  have h : SpaceComplex.IsCartesian (cyclesMap k (𝟙 A)) :=
    isCartesian_cyclesMap_of_isOpenEmbedding k (𝟙 A) .id
  refine SpaceComplex.eq_of_comp_eq (cyclesMap k (𝟙 A)) rfl ?_
  rw [← cyclesMap_comp, Category.comp_id, Category.comp_id]

end Potential

end Potential

/-!
### Isomorphisms of complexes of sheaves are local

#### Main results

* `FurtherNotions.PerverseFamilies.isIso_of_derivedMap`: isomorphisms of the derived category are local.
* `FurtherNotions.PerverseFamilies.SpaceComplex.isCartesian_of_local`: cartesian maps are local.
-/

section Local

open CategoryTheory Limits TopologicalSpace FurtherTheory.LagrangianFloer TopCat.Sheaf.Microlocal

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [CommRing k] {S : TopCat.{0}}

/-- The germs of an inverse image. -/
theorem quasiIsoAt_stalk_inverseImage {T : TopCat.{0}} (j : T ⟶ S) {K L : SheafComplex k S}
    (φ : K ⟶ L) (t : T) (n : ℤ) :
    QuasiIsoAt (((moduleStalk k (j t)).mapHomologicalComplex (ComplexShape.up ℤ)).map φ) n ↔
      QuasiIsoAt (((moduleStalk k t).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((inverseImageFunctor k j).map φ)) n := by
  let P (M : SheafComplex k S) :
      ((moduleStalk k (j t)).mapHomologicalComplex (ComplexShape.up ℤ)).obj M ⟶
        ((moduleStalk k t).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((inverseImageFunctor k j).obj M) :=
    { f := fun m => pullbackStalkHom j (M.X m) t
      comm' := fun m m' _ => pullbackStalkHom_naturality j (M.d m m') t }
  have hP (M : SheafComplex k S) : IsIso (P M) :=
    have : ∀ m, IsIso ((P M).f m) := fun m => isIso_pullbackStalkHom j (M.X m) t
    HomologicalComplex.Hom.isIso_of_components _
  have hK := hP K
  have hL := hP L
  have e : ((moduleStalk k (j t)).mapHomologicalComplex (ComplexShape.up ℤ)).map φ ≫ P L =
      P K ≫ ((moduleStalk k t).mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((inverseImageFunctor k j).map φ) :=
    HomologicalComplex.Hom.ext (funext fun m => (pullbackStalkHom_naturality j (φ.f m) t).symm)
  rw [← quasiIsoAt_iff_comp_right _ (P L), e, quasiIsoAt_iff_comp_left]

/-- **Quasi-isomorphisms are local.** -/
theorem quasiIso_of_inverseImage {ι : Type*} {T : ι → TopCat.{0}} (j : ∀ i, T i ⟶ S)
    (hj : ∀ s, ∃ i t, j i t = s) {K L : SheafComplex k S} (φ : K ⟶ L)
    (h : ∀ i, QuasiIso ((inverseImageFunctor k (j i)).map φ)) : QuasiIso φ := by
  refine ⟨fun n => (quasiIsoAt_iff_stalk φ n).2 fun s => ?_⟩
  obtain ⟨i, t, rfl⟩ := hj s
  exact (quasiIsoAt_stalk_inverseImage (j i) φ t n).2
    ((quasiIsoAt_iff_stalk _ n).1 ((h i).quasiIsoAt n) t)

/-- **Isomorphisms are local.** -/
theorem isIso_of_derivedMap {ι : Type*} {T : ι → TopCat.{0}} (j : ∀ i, T i ⟶ S)
    (hj : ∀ s, ∃ i t, j i t = s) {K L : SheafComplex k S}
    (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj L)
    (h : ∀ i, IsIso (derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) (j i)) φ)) : IsIso φ := by
  obtain ⟨W, s, hs, g, rfl⟩ := DerivedCategory.right_fac φ
  have hg : QuasiIso g := by
    refine quasiIso_of_inverseImage j hj g fun i => ?_
    rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
    have hi := h i
    have e := derivedMap_map (TopCat.Sheaf.pullback (ModuleCat.{0} k) (j i)) g
    have e' : derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) (j i)) (DerivedCategory.Q.map g) =
      derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) (j i)) (DerivedCategory.Q.map s) ≫
        derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) (j i))
          (inv (DerivedCategory.Q.map s) ≫ DerivedCategory.Q.map g) := by
      rw [← derivedMap_comp, IsIso.hom_inv_id_assoc]
    refine (congrArg IsIso (e.symm.trans e')).mpr ?_
    infer_instance
  have : IsIso (DerivedCategory.Q.map g) := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 hg
  infer_instance

namespace SpaceComplex

variable {A B : SpaceComplex k}

/-- **Cartesian maps are local.** -/
theorem isCartesian_of_local {ι : Type*} (C : ι → SpaceComplex k) (r : ∀ i, B ⟶ C i)
    (hr : ∀ i, IsCartesian (r i)) (hj : ∀ s, ∃ i t, (r i).base t = s) (f : A ⟶ B)
    (h : ∀ i, IsCartesian (f ≫ r i)) : IsCartesian f := by
  refine isIso_of_derivedMap (fun i => (r i).base) hj f.map fun i => ?_
  have hi := h i
  have := isIso_Q_map ((inverseImageComp (r i).base f.base).app A.complex).symm
  have h₁ := (isIso_comp_left_iff (DerivedCategory.Q.map
    ((inverseImageComp (r i).base f.base).inv.app A.complex))
      (derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) (r i).base) f.map ≫ (r i).map)).1 hi
  have := hr i
  exact (isIso_comp_right_iff _ (r i).map).1 h₁

end SpaceComplex

end Local

/-!
### Complexes of sheaves on the product with the unit interval

Inverse image to the product with the unit interval is full on bounded below complexes.

#### Main results

* `FurtherNotions.PerverseFamilies.SpaceComplex.exists_comp_eq_right`
-/

section Segments

open CategoryTheory Limits TopologicalSpace FurtherTheory.LagrangianFloer TopCat.Sheaf.Microlocal

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

section Segment

variable (k : Type) [Ring k] (W : TopCat.{0})

/-- The projection of the product with the unit interval. -/
def segmentProj : TopCat.of (W × unitInterval) ⟶ W :=
  TopCat.ofHom ContinuousMap.fst

/-- Complexes of sheaves are the direct images of their inverse images on the product with the unit
interval. -/
instance isIso_unit_segmentProj [T2Space W] :
    IsIso (directImageAdjunction k (segmentProj W)).unit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun A => ?_
  have h := isIso_homEquiv_of_segments (R := k) (q := segmentProj W) (S := Set.univ) isClosed_univ
    ?_ (fun y => ?_) (A := A) (𝟙 _) (fun n z hz => (hz trivial).elim) fun n z hz => ?_
  · rwa [Adjunction.homEquiv_id] at h
  · exact isClosedMap_fst_of_compactSpace.comp
      isClosed_univ.isClosedEmbedding_subtypeVal.isClosedMap
  · refine ⟨⟨fun t => (y, Set.projIcc 0 1 zero_le_one t), by fun_prop⟩, 0, 1, zero_le_one,
      fun t => rfl, fun s hs t ht h => ?_, ?_⟩
    · have h' := congrArg (fun z : W × unitInterval => (z.2 : ℝ)) h
      simpa [Set.projIcc_of_mem zero_le_one hs, Set.projIcc_of_mem zero_le_one ht] using h'
    · ext ⟨x, t⟩
      refine ⟨fun h => ⟨t, t.2, Prod.ext (Eq.symm h.2) (Set.projIcc_val zero_le_one t)⟩, ?_⟩
      rintro ⟨s, -, h⟩
      exact ⟨trivial, (congrArg Prod.fst h).symm⟩
  · rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    infer_instance

end Segment

/-- The complex is cohomologically bounded below. -/
def SpaceComplex.IsBoundedBelow {k : Type} [CommRing k] (A : SpaceComplex k) : Prop :=
  ∃ n, (DerivedCategory.Q.obj A.complex).IsGE n

variable {k : Type} [CommRing k]

/-- The inverse image of a complex which is bounded below is bounded below. -/
theorem exists_isGE_inverseImage {S W : TopCat.{0}} (q : S ⟶ W) {K : SheafComplex k W}
    (hK : ∃ n, (DerivedCategory.Q.obj K).IsGE n) :
    ∃ n, (DerivedCategory.Q.obj ((inverseImageFunctor k q).obj K)).IsGE n := by
  let K' : DPlus k W := ⟨DerivedCategory.Q.obj K, hK⟩
  obtain ⟨n, hn⟩ := ((inverseImagePlus k q).obj K').property
  have : DerivedCategory.TStructure.t.IsGE ((DerivedCategory.Q ⋙
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) q).mapDerivedCategory).obj K) n := hn
  exact ⟨n, DerivedCategory.TStructure.t.isGE_of_iso
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) q).mapDerivedCategoryFactors.app K) n⟩

/-- Inverse image is full if the complexes are the direct images of their inverse images. -/
theorem exists_derivedMap_eq {S W : TopCat.{0}} (q : S ⟶ W)
    [h : IsIso (directImageAdjunction k q).unit] {K L : SheafComplex k W}
    (hK : ∃ n, (DerivedCategory.Q.obj K).IsGE n) (hL : ∃ n, (DerivedCategory.Q.obj L).IsGE n)
    (φ : DerivedCategory.Q.obj ((inverseImageFunctor k q).obj K) ⟶
      DerivedCategory.Q.obj ((inverseImageFunctor k q).obj L)) :
    ∃ ψ, derivedMap (TopCat.Sheaf.pullback (ModuleCat.{0} k) q) ψ = φ := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) q
  let K' : DPlus k W := ⟨DerivedCategory.Q.obj K, hK⟩
  let L' : DPlus k W := ⟨DerivedCategory.Q.obj L, hL⟩
  let φ' : (inverseImagePlus k q).obj K' ⟶ (inverseImagePlus k q).obj L' :=
    ⟨F.mapDerivedCategoryFactors.hom.app K ≫ φ ≫ F.mapDerivedCategoryFactors.inv.app L⟩
  let ψ := (directImageAdjunction k q).fullyFaithfulLOfIsIsoUnit.preimage φ'
  have e : F.mapDerivedCategory.map ψ.hom = φ'.hom := congrArg (fun a => a.hom)
    ((directImageAdjunction k q).fullyFaithfulLOfIsIsoUnit.map_preimage φ')
  refine ⟨ψ.hom, ?_⟩
  rw [derivedMap, e]
  let a := F.mapDerivedCategoryFactors
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((a.inv_hom_id_app_assoc K _).trans
    ((Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (a.inv_hom_id_app L)).trans
      (Category.comp_id _))))

namespace SpaceComplex

variable {A B C : SpaceComplex k}

/-- **Maps to an inverse image are inverse images of maps**, if complexes are the direct images of
their inverse images and the continuous maps factor. -/
theorem exists_comp_eq_right (hA : A.IsBoundedBelow) (hB : B.IsBoundedBelow) (v : B ⟶ C)
    [IsCartesian v] [IsIso (directImageAdjunction k v.base).unit] (h : A ⟶ C)
    (c : B.space ⟶ A.space) (hc : v.base ≫ c = h.base) : ∃ g : A ⟶ B, g.base = c ∧ g ≫ v = h := by
  obtain ⟨b, h⟩ := h
  obtain rfl : v.base ≫ c = b := hc
  obtain ⟨ψ, hψ⟩ := exists_derivedMap_eq v.base (exists_isGE_inverseImage c hA) hB
    (DerivedCategory.Q.map ((inverseImageComp v.base c).hom.app A.complex) ≫ h ≫ inv v.map)
  refine ⟨⟨c, ψ⟩, rfl, Hom.ext rfl (heq_of_eq ?_)⟩
  refine (congrArg (fun a => DerivedCategory.Q.map ((inverseImageComp v.base c).inv.app A.complex) ≫
    a ≫ v.map) hψ).trans ?_
  have e := (DerivedCategory.Q.mapIso
    ((inverseImageComp v.base c).app A.complex)).inv_hom_id_assoc h
  refine Eq.trans ?_ e
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
  exact (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (IsIso.inv_hom_id _)).trans
    (Category.comp_id _))

end SpaceComplex

end Segments

end FurtherNotions.PerverseFamilies

end
