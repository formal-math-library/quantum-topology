/-
The total category of a diagram of categories.
-/
import Canon.Published2.PseudoColimit

/-!
# The total category of a diagram of categories

A morphism of the total category, from `x` over `s` to `y` over `t`, is the composite of the
morphism from `x` to its image over `t` and of a morphism of the category over `t`.  It is
cocartesian if and only if the second of these is an isomorphism.

## Main definitions

* `Published2.PseudoColimit.vertical s k`: a morphism `k` of the category over `s`, in the total
  category.
* `Published2.PseudoColimit.lift f x`: the morphism from `x` to its image under the functor of `f`.
* `Published2.PseudoColimit.inclusion F s`: the category over `s` in the total category.

## Main results

* `Published2.PseudoColimit.cocartesian_iff`: the cocartesian morphisms.
-/

namespace Published2.PseudoColimit

open CategoryTheory Bicategory Pseudofunctor Pseudofunctor.Grothendieck

universe v₁ v₂ u₁ u₂

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{v₂, u₂}}

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- A morphism whose part in the fibre is an isomorphism is cocartesian. -/
theorem cocartesian_of_isIso {a b : ∫ F} (φ : a ⟶ b) [IsIso φ.fiber] :
    cocartesian (forget F) φ where
  toIsHomLift := IsHomLift.map (forget F) φ
  universal_property' {b'} g φ' hφ' := by
    have h : φ'.base = φ.base ≫ g := by
      simpa using IsHomLift.fac' (forget F) ((forget F).map φ ≫ g) φ'
    refine ⟨⟨g, (F.map g.toLoc).toFunctor.map (inv φ.fiber) ≫
      (F.mapComp φ.base.toLoc g.toLoc).inv.toNatTrans.app a.fiber ≫
      eqToHom (by simp [h]) ≫ φ'.fiber⟩, ⟨IsHomLift.map (forget F) (⟨g, _⟩ : b ⟶ b'), ?_⟩, ?_⟩
    · ext
      · simp [h]
      · simp [← Cat.Hom₂.comp_app_assoc]
    · rintro χ ⟨hχ, rfl⟩
      obtain ⟨rfl⟩ : g = χ.base := by simpa using IsHomLift.fac (forget F) g χ
      ext
      · simp
      · simp [← Cat.Hom₂.comp_app_assoc]

/-- A morphism of the category over `s` as a morphism of the total category. -/
def vertical (s : 𝒮) {x y : F.obj ⟨s⟩} (k : x ⟶ y) : (⟨s, x⟩ : ∫ F) ⟶ ⟨s, y⟩ :=
  ⟨𝟙 s, (F.mapId ⟨s⟩).hom.toNatTrans.app x ≫ k⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
attribute [local simp] PrelaxFunctor.map₂_eqToHom in
/-- The composite of a morphism with a vertical one. -/
theorem comp_vertical {a : ∫ F} {s : 𝒮} {x y : F.obj ⟨s⟩} (φ : a ⟶ ⟨s, x⟩) (k : x ⟶ y) :
    φ ≫ vertical s k = ⟨φ.base, φ.fiber ≫ k⟩ := by
  ext
  · simp [vertical]
  · simp [vertical, F.mapComp_id_right_hom_app, Strict.rightUnitor_eqToIso,
      ← Cat.Hom₂.comp_app_assoc]

/-- A morphism over an identity comes from exactly one morphism of the fibre. -/
theorem existsUnique_vertical {s : 𝒮} {x y : F.obj ⟨s⟩} (χ : (⟨s, x⟩ : ∫ F) ⟶ ⟨s, y⟩)
    (h : χ.base = 𝟙 s) : ∃! k, vertical s k = χ := by
  obtain ⟨f, k⟩ := χ
  obtain rfl : f = 𝟙 s := h
  refine ⟨(F.mapId ⟨s⟩).inv.toNatTrans.app x ≫ k,
    congrArg (Hom.mk (X := ⟨s, x⟩) (Y := ⟨s, y⟩) (𝟙 s))
      (Cat.Hom.hom_inv_id_toNatTrans_app_assoc (F.mapId ⟨s⟩) x k), fun l hl => ?_⟩
  rw [← cancel_epi ((F.mapId ⟨s⟩).hom.toNatTrans.app x)]
  exact ((Hom.congr hl).trans (Category.id_comp _)).trans
    (Cat.Hom.hom_inv_id_toNatTrans_app_assoc (F.mapId ⟨s⟩) x k).symm

/-- A morphism of the total category is cocartesian if and only if its part in the fibre is an
isomorphism. -/
theorem cocartesian_iff {a b : ∫ F} (φ : a ⟶ b) : cocartesian (forget F) φ ↔ IsIso φ.fiber := by
  refine ⟨fun h => (isIso_iff_coyoneda_map_bijective φ.fiber).2 fun c => ⟨fun k k' e => ?_,
    fun ψ => ?_⟩, fun _ => cocartesian_of_isIso φ⟩
  all_goals have : (forget F).IsStronglyCocartesian φ.base φ := h
  · have hk (k : b.fiber ⟶ c) : (forget F).IsHomLift (𝟙 b.base) (vertical b.base k) :=
      IsHomLift.map (forget F) (vertical b.base k)
    have := hk k
    have := hk k'
    refine (existsUnique_vertical (vertical b.base k) rfl).unique rfl (Eq.symm
      (Functor.IsCocartesian.ext (forget F) φ.base φ _ _ ?_))
    rw [comp_vertical, comp_vertical]
    exact congrArg _ e
  · let φ' : a ⟶ ⟨b.base, c⟩ := ⟨φ.base, ψ⟩
    have : (forget F).IsHomLift φ.base φ' := IsHomLift.map (forget F) φ'
    obtain ⟨χ, ⟨hχ, e⟩, -⟩ := Functor.IsCocartesian.universal_property (p := forget F)
      (f := φ.base) (φ := φ) φ'
    obtain ⟨k, rfl, -⟩ := existsUnique_vertical χ
      (@IsHomLift.eq_of_isHomLift _ _ _ _ (forget F) b ⟨b.base, c⟩ (𝟙 b.base) χ hχ).symm
    rw [comp_vertical] at e
    exact ⟨k, by simpa [φ'] using Hom.congr e⟩

/-- The morphism from an object to its image under a functor of the diagram. -/
def lift {s t : 𝒮} (f : s ⟶ t) (x : F.obj ⟨s⟩) :
    (⟨s, x⟩ : ∫ F) ⟶ ⟨t, (F.map f.toLoc).toFunctor.obj x⟩ :=
  ⟨f, 𝟙 _⟩

/-- These morphisms are cocartesian. -/
theorem cocartesian_lift {s t : 𝒮} (f : s ⟶ t) (x : F.obj ⟨s⟩) :
    cocartesian (forget F) (lift f x) :=
  have : IsIso (lift f x).fiber := inferInstanceAs (IsIso (𝟙 _))
  cocartesian_of_isIso (lift f x)

/-- Each morphism is a cocartesian morphism followed by a vertical one. -/
theorem lift_comp_vertical {a b : ∫ F} (φ : a ⟶ b) :
    lift φ.base a.fiber ≫ vertical b.base φ.fiber = φ := by
  rw [comp_vertical]
  exact congrArg _ (Category.id_comp _)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The morphisms `lift f x` are natural in `x`. -/
theorem vertical_comp_lift {s t : 𝒮} (f : s ⟶ t) {x y : F.obj ⟨s⟩} (k : x ⟶ y) :
    vertical s k ≫ lift f y = lift f x ≫ vertical t ((F.map f.toLoc).toFunctor.map k) := by
  rw [comp_vertical]
  ext
  · simp [vertical, lift]
  · simp [vertical, lift, F.mapComp_id_left_hom_app, Strict.leftUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom, ← Functor.map_comp_assoc]

/-- The morphism `lift` of an identity. -/
theorem lift_id (s : 𝒮) (x : F.obj ⟨s⟩) :
    lift (𝟙 s) x ≫ vertical s ((F.mapId ⟨s⟩).hom.toNatTrans.app x) = 𝟙 _ :=
  (comp_vertical _ _).trans
    (congrArg (Hom.mk (X := ⟨s, x⟩) (Y := ⟨s, x⟩) (𝟙 s)) (Category.id_comp _))

/-- The morphism `lift` of a composite. -/
theorem lift_comp {s t u : 𝒮} (f : s ⟶ t) (g : t ⟶ u) (x : F.obj ⟨s⟩) :
    lift (f ≫ g) x ≫ vertical u ((F.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x) =
      lift f x ≫ lift g _ := by
  refine (comp_vertical _ _).trans (congrArg (Hom.mk (X := ⟨s, x⟩) (Y := ⟨u, _⟩) (f ≫ g)) ?_)
  simp [lift]

/-- The category over `s` in the total category. -/
def inclusion (F : LocallyDiscrete 𝒮 ⥤ᵖ Cat.{v₂, u₂}) (s : 𝒮) : F.obj ⟨s⟩ ⥤ ∫ F where
  obj x := ⟨s, x⟩
  map k := vertical s k
  map_id x := congrArg (Hom.mk (X := ⟨s, x⟩) (Y := ⟨s, x⟩) (𝟙 s)) (Category.comp_id _)
  map_comp {x _ z} k l := by
    rw [comp_vertical]
    exact congrArg (Hom.mk (X := ⟨s, x⟩) (Y := ⟨s, z⟩) (𝟙 s)) (Category.assoc _ _ _).symm

end Published2.PseudoColimit
