import Canon.CategoryTheory.Bicategory.Linear.KLinear
import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.Bicategory.SameCell

/-!
# The 2-category of squares over a 2-functor

An *end* of a pseudofunctor `F` between strict 2-categories is a 1-morphism into one of its values.
The squares between ends compose strictly, so the ends form a category.  If `F` is linear, the
members of a family of ends are the objects of a linear 2-category, whose 2-morphisms are the pairs
of 2-morphisms that lie over each other.

## Main definitions

* `CategoryTheory.Pseudofunctor.OverEnd F`: the ends of `F`, with the squares between them.
* `CategoryTheory.Pseudofunctor.OverEnd.twoCat e`: the 2-category of a family of ends.

## Main results

* `CategoryTheory.Pseudofunctor.OverEnd.hom_ext_overCell`: squares are equal when equalities of
  their sides lie over each other.
-/

universe w u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- An end of `F`: a 1-morphism into a value of `F`. -/
structure OverEnd (F : A ⥤ᵖ D) where
  /-- The source. -/
  src : D
  /-- The object at whose value it ends. -/
  tgt : A
  /-- The 1-morphism. -/
  mor : src ⟶ F.obj tgt

namespace OverEnd

variable {F : A ⥤ᵖ D}

/-- A square between two ends. -/
structure Hom (e e' : F.OverEnd) where
  /-- The 1-morphism between the sources. -/
  fst : e.src ⟶ e'.src
  /-- The 1-morphism that it lies over. -/
  snd : e.tgt ⟶ e'.tgt
  /-- The square. -/
  iso : fst ≫ e'.mor ≅ e.mor ≫ F.map snd

instance categoryStruct : CategoryStruct F.OverEnd where
  Hom := Hom
  id e := ⟨𝟙 e.src, 𝟙 e.tgt, F.idOver e.mor⟩
  comp f g := ⟨f.fst ≫ g.fst, f.snd ≫ g.snd, F.compOver f.iso g.iso⟩

/-- **Squares are equal** when equalities between their sides lie over each other. -/
theorem hom_ext_overCell {e e' : F.OverEnd} {f g : e ⟶ e'} {t : f.fst ⟶ g.fst}
    {s : f.snd ⟶ g.snd} (h : F.OverCell f.iso g.iso t s) (ht : ∃ p, t = eqToHom p)
    (hs : ∃ p, s = eqToHom p) : f = g := by
  obtain ⟨p, rfl⟩ := ht
  obtain ⟨q, rfl⟩ := hs
  obtain ⟨a, b, i⟩ := f
  obtain ⟨a', b', i'⟩ := g
  have p' : a = a' := p
  have q' : b = b' := q
  subst p' q'
  have hi : i'.hom = i.hom := by simpa [OverCell, LegsComm] using h
  rw [Iso.ext hi]

/-- Equal squares lie over each other. -/
theorem overCell_of_eq {e e' : F.OverEnd} {f g : e ⟶ e'} (h : f = g) :
    F.OverCell f.iso g.iso (eqToHom (congrArg Hom.fst h)) (eqToHom (congrArg Hom.snd h)) := by
  subst h
  exact OverCell.refl _

section

variable [Bicategory.Strict A] [Bicategory.Strict D]

instance category : Category F.OverEnd where
  id_comp f := hom_ext_overCell (OverCell.leftUnitor_hom f.iso)
    ⟨Strict.id_comp _, congrArg Iso.hom (Strict.leftUnitor_eqToIso _)⟩
    ⟨Strict.id_comp _, congrArg Iso.hom (Strict.leftUnitor_eqToIso _)⟩
  comp_id f := hom_ext_overCell (OverCell.rightUnitor_hom f.iso)
    ⟨Strict.comp_id _, congrArg Iso.hom (Strict.rightUnitor_eqToIso _)⟩
    ⟨Strict.comp_id _, congrArg Iso.hom (Strict.rightUnitor_eqToIso _)⟩
  assoc f g h := hom_ext_overCell (OverCell.associator_hom f.iso g.iso h.iso)
    (SameCell.associator_hom _ _ _) (SameCell.associator_hom _ _ _)

end

section Linear

open HigherFusion

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B ⥤ᵖ C} [F.IsLinear k]

namespace Hom

variable {e e' : F.OverEnd}

/-- The pairs of 2-morphisms between the sides of two squares that lie over each other. -/
def legs (f g : Hom e e') : Submodule k ((f.fst ⟶ g.fst) × (f.snd ⟶ g.snd)) where
  carrier := {p | F.OverCell f.iso g.iso p.1 p.2}
  add_mem' {p q} hp hq := by
    have : (F.mapFunctor e.tgt e'.tgt).Additive := IsLinear.additive k _ _
    have h : F.map₂ (p.2 + q.2) = F.map₂ p.2 + F.map₂ q.2 := (F.mapFunctor _ _).map_add
    change (p.1 + q.1) ▷ e'.mor ≫ g.iso.hom = f.iso.hom ≫ e.mor ◁ F.map₂ (p.2 + q.2)
    rw [h, LocallyLinear.add_whiskerRight (k := k), LocallyLinear.whiskerLeft_add (k := k),
      Preadditive.add_comp, Preadditive.comp_add]
    exact congrArg₂ (· + ·) hp hq
  zero_mem' := by
    have : (F.mapFunctor e.tgt e'.tgt).Additive := IsLinear.additive k _ _
    have h : F.map₂ (0 : f.snd ⟶ g.snd) = 0 := (F.mapFunctor _ _).map_zero _ _
    have h₁ : (0 : f.fst ⟶ g.fst) ▷ e'.mor = 0 := by
      simpa using LocallyLinear.smul_whiskerRight (k := k) 0 (0 : f.fst ⟶ g.fst) e'.mor
    have h₂ : e.mor ◁ (0 : F.map f.snd ⟶ F.map g.snd) = 0 := by
      simpa using LocallyLinear.whiskerLeft_smul (k := k) e.mor 0 (0 : F.map f.snd ⟶ F.map g.snd)
    change (0 : f.fst ⟶ g.fst) ▷ e'.mor ≫ g.iso.hom =
      f.iso.hom ≫ e.mor ◁ F.map₂ (0 : f.snd ⟶ g.snd)
    rw [h, h₁, h₂, Limits.zero_comp, Limits.comp_zero]
  smul_mem' r p hp := by
    have : (F.mapFunctor e.tgt e'.tgt).Additive := IsLinear.additive k _ _
    have : (F.mapFunctor e.tgt e'.tgt).Linear k := IsLinear.linear _ _
    have h : F.map₂ (r • p.2) = r • F.map₂ p.2 := (F.mapFunctor _ _).map_smul _ _
    change (r • p.1) ▷ e'.mor ≫ g.iso.hom = f.iso.hom ≫ e.mor ◁ F.map₂ (r • p.2)
    rw [h, LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
    exact congrArg (r • ·) hp

instance category : Category (Hom e e') where
  Hom f g := legs f g
  id f := ⟨(𝟙 f.fst, 𝟙 f.snd), OverCell.refl f.iso⟩
  comp η θ := ⟨(η.1.1 ≫ θ.1.1, η.1.2 ≫ θ.1.2), OverCell.comp η.2 θ.2⟩
  id_comp _ := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  comp_id _ := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  assoc _ _ _ := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

instance preadditive : Preadditive (Hom e e') where
  homGroup f g := inferInstanceAs (AddCommGroup (legs f g))
  add_comp _ _ _ _ _ _ :=
    Subtype.ext (Prod.ext (Preadditive.add_comp _ _ _ _ _ _) (Preadditive.add_comp _ _ _ _ _ _))
  comp_add _ _ _ _ _ _ :=
    Subtype.ext (Prod.ext (Preadditive.comp_add _ _ _ _ _ _) (Preadditive.comp_add _ _ _ _ _ _))

instance linear : Linear k (Hom e e') where
  homModule f g := inferInstanceAs (Module k (legs f g))
  smul_comp _ _ _ _ _ _ :=
    Subtype.ext (Prod.ext (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))
  comp_smul _ _ _ _ _ _ :=
    Subtype.ext (Prod.ext (Linear.comp_smul _ _ _ _ _ _) (Linear.comp_smul _ _ _ _ _ _))

/-- A pair of 2-morphisms that lie over each other, as a 2-morphism. -/
abbrev homMk {f g : Hom e e'} (t : f.fst ⟶ g.fst) (s : f.snd ⟶ g.snd)
    (h : F.OverCell f.iso g.iso t s) : f ⟶ g :=
  ⟨(t, s), h⟩

/-- 2-morphisms with equal members are equal. -/
theorem hom_ext {f g : Hom e e'} {η θ : f ⟶ g} (h₁ : η.1.1 = θ.1.1) (h₂ : η.1.2 = θ.1.2) :
    η = θ :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- A pair of invertible 2-morphisms that lie over each other, as an isomorphism. -/
@[simps]
def isoMk {f g : Hom e e'} (t : f.fst ≅ g.fst) (s : f.snd ≅ g.snd)
    (h : F.OverCell f.iso g.iso t.hom s.hom) : f ≅ g where
  hom := homMk t.hom s.hom h
  inv := homMk t.inv s.inv h.inv
  hom_inv_id := hom_ext t.hom_inv_id s.hom_inv_id
  inv_hom_id := hom_ext t.inv_hom_id s.inv_hom_id

/-- An isomorphism of squares made of equalities is an equality. -/
theorem isoMk_eq_eqToIso {f g : Hom e e'} (h : f = g) {t : f.fst ≅ g.fst} {s : f.snd ≅ g.snd}
    {hts : F.OverCell f.iso g.iso t.hom s.hom} {ht : f.fst = g.fst} {hs : f.snd = g.snd}
    (ht' : t = eqToIso ht) (hs' : s = eqToIso hs) : isoMk t s hts = eqToIso h := by
  subst ht' hs' h
  rfl

end Hom

/-- The 2-category of a family of ends: its 1-morphisms are the squares between them, its
2-morphisms the pairs of 2-morphisms that lie over each other. -/
abbrev bicategory {W : Type u} (e : W → F.OverEnd) : Bicategory.{u, u} W where
  Hom v w := Hom (e v) (e w)
  id v := 𝟙 (e v)
  comp f g := CategoryStruct.comp (obj := F.OverEnd) f g
  homCategory v w := inferInstanceAs (Category (Hom (e v) (e w)))
  whiskerLeft f _ _ η := Hom.homMk (f.fst ◁ η.1.1) (f.snd ◁ η.1.2) (η.2.whiskerLeft f.iso)
  whiskerRight η h := Hom.homMk (η.1.1 ▷ h.fst) (η.1.2 ▷ h.snd) (η.2.whiskerRight h.iso)
  associator f g h := Hom.isoMk (α_ f.fst g.fst h.fst) (α_ f.snd g.snd h.snd)
    (OverCell.associator_hom f.iso g.iso h.iso)
  leftUnitor f := Hom.isoMk (λ_ f.fst) (λ_ f.snd) (OverCell.leftUnitor_hom f.iso)
  rightUnitor f := Hom.isoMk (ρ_ f.fst) (ρ_ f.snd) (OverCell.rightUnitor_hom f.iso)
  whiskerLeft_id _ _ := Hom.hom_ext (whiskerLeft_id _ _) (whiskerLeft_id _ _)
  whiskerLeft_comp _ _ _ _ _ _ := Hom.hom_ext (whiskerLeft_comp _ _ _) (whiskerLeft_comp _ _ _)
  id_whiskerLeft _ := Hom.hom_ext (id_whiskerLeft _) (id_whiskerLeft _)
  comp_whiskerLeft _ _ _ _ _ := Hom.hom_ext (comp_whiskerLeft _ _ _) (comp_whiskerLeft _ _ _)
  id_whiskerRight _ _ := Hom.hom_ext (id_whiskerRight _ _) (id_whiskerRight _ _)
  comp_whiskerRight _ _ _ := Hom.hom_ext (comp_whiskerRight _ _ _) (comp_whiskerRight _ _ _)
  whiskerRight_id _ := Hom.hom_ext (whiskerRight_id _) (whiskerRight_id _)
  whiskerRight_comp _ _ _ := Hom.hom_ext (whiskerRight_comp _ _ _) (whiskerRight_comp _ _ _)
  whisker_assoc _ _ _ _ _ := Hom.hom_ext (whisker_assoc _ _ _) (whisker_assoc _ _ _)
  whisker_exchange _ _ := Hom.hom_ext (whisker_exchange _ _) (whisker_exchange _ _)
  pentagon _ _ _ _ := Hom.hom_ext (pentagon _ _ _ _) (pentagon _ _ _ _)
  triangle _ _ := Hom.hom_ext (triangle _ _) (triangle _ _)

/-- The 2-category of a family of ends, as a linear 2-category. -/
def twoCat {W : Type u} (e : W → F.OverEnd) : LinearTwoCat.{w, u} k where
  Obj := W
  bicategory := bicategory e
  strict :=
    letI := bicategory e
    { id_comp := fun f => Category.id_comp (X := e _) f
      comp_id := fun f => Category.comp_id (Y := e _) f
      assoc := fun f g h => Category.assoc (W := e _) f g h
      leftUnitor_eqToIso := fun _ => Hom.isoMk_eq_eqToIso _ (Strict.leftUnitor_eqToIso _)
        (Strict.leftUnitor_eqToIso _)
      rightUnitor_eqToIso := fun _ => Hom.isoMk_eq_eqToIso _ (Strict.rightUnitor_eqToIso _)
        (Strict.rightUnitor_eqToIso _)
      associator_eqToIso := fun _ _ _ => Hom.isoMk_eq_eqToIso _ (Strict.associator_eqToIso _ _ _)
        (Strict.associator_eqToIso _ _ _) }
  preadditive v w := Hom.preadditive (e := e v) (e' := e w)
  linear v w := Hom.linear (e := e v) (e' := e w)
  locallyLinear :=
    letI := bicategory e
    letI (v w : W) : Preadditive (v ⟶ w) := Hom.preadditive (e := e v) (e' := e w)
    letI (v w : W) : Linear k (v ⟶ w) := Hom.linear (e := e v) (e' := e w)
    { homFinite := fun v w => ⟨fun f g => by
        have := (LocallyLinear.homFinite (k := k) (e v).src (e w).src).finiteDimensional_hom
          f.fst g.fst
        have := (LocallyLinear.homFinite (k := k) (e v).tgt (e w).tgt).finiteDimensional_hom
          f.snd g.snd
        exact inferInstanceAs (FiniteDimensional k (Hom.legs f g))⟩
      whiskerLeft_add := fun _ _ _ _ _ => Hom.hom_ext (LocallyLinear.whiskerLeft_add (k := k) _ _ _)
        (LocallyLinear.whiskerLeft_add (k := k) _ _ _)
      whiskerLeft_smul := fun _ _ _ _ _ => Hom.hom_ext (LocallyLinear.whiskerLeft_smul _ _ _)
        (LocallyLinear.whiskerLeft_smul _ _ _)
      add_whiskerRight := fun _ _ _ => Hom.hom_ext (LocallyLinear.add_whiskerRight (k := k) _ _ _)
        (LocallyLinear.add_whiskerRight (k := k) _ _ _)
      smul_whiskerRight := fun _ _ _ => Hom.hom_ext (LocallyLinear.smul_whiskerRight _ _ _)
        (LocallyLinear.smul_whiskerRight _ _ _) }

variable {W : Type u} (e : W → F.OverEnd)

/-- The sources of the ends, as a strict 2-functor. -/
def srcFun : LinearTwoFun (twoCat (k := k) e) C fun v => (e v).src where
  map _ _ :=
    { obj := Hom.fst
      map := fun η => η.1.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  linear _ _ := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The objects at whose values the ends end, as a strict 2-functor. -/
def tgtFun : LinearTwoFun (twoCat (k := k) e) B fun v => (e v).tgt where
  map _ _ :=
    { obj := Hom.snd
      map := fun η => η.1.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  linear _ _ := ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerLeft _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map_whiskerRight _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {e}

/-- If the second end is an equivalence, the 2-morphisms between two squares are those that they lie
over. -/
theorem tgtFun_faithful {v w : twoCat (k := k) e} (h : Bicategory.IsEquivalence (e w).mor) :
    ((tgtFun (k := k) e).map v w).Faithful where
  map_injective {f g η θ} hηθ := by
    have hηθ' : η.1.2 = θ.1.2 := hηθ
    refine Hom.hom_ext ((F.existsUnique_underCell h f.iso g.iso θ.1.2).unique ?_ θ.2) hηθ'
    rw [← hηθ']
    exact η.2

/-- If the second end is an equivalence, every 2-morphism between the 1-morphisms that two squares
lie over is one that a 2-morphism lies over. -/
theorem tgtFun_full {v w : twoCat (k := k) e} (h : Bicategory.IsEquivalence (e w).mor) :
    ((tgtFun (k := k) e).map v w).Full where
  map_surjective {f g} s := by
    obtain ⟨t, ht, -⟩ := F.existsUnique_underCell h f.iso g.iso s
    exact ⟨Hom.homMk t s ht, rfl⟩

omit [F.IsLinear k] in
/-- If the second end is an equivalence, every 1-morphism has a square over it. -/
theorem exists_tgtFun_obj {v w : W} (h : Bicategory.IsEquivalence (e w).mor)
    (f : (e v).tgt ⟶ (e w).tgt) : ∃ g : Hom (e v) (e w), g.snd = f := by
  obtain ⟨u, ⟨i⟩⟩ := F.exists_under h (e v).mor f
  exact ⟨⟨u, f, i⟩, rfl⟩

end Linear

end OverEnd

end CategoryTheory.Pseudofunctor
