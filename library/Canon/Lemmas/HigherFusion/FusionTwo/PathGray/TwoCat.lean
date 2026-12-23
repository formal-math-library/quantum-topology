import Canon.HigherFusion.FusionTwo.Classification.Action
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Cells

/-!
# The 2-category of equivalences in a linear 2-category

The equivalences between objects of a strict linear 2-category `B` are the objects of another one,
whose 1-morphisms are the squares between them and whose 2-morphisms are the pairs of 2-morphisms
that commute with the squares.

## Main definitions

* `FurtherNotions.PathGray.Path B`: the equivalences of `B`.
* `FurtherNotions.PathGray.Path.Hom x y`: the squares between two of them.
* `FurtherNotions.PathGray.pathTwoCat B`: their 2-category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] (B : LinearTwoCat.{w, u} k)

/-- An equivalence between two objects of a linear 2-category. -/
structure Path where
  /-- The source. -/
  src : B
  /-- The target. -/
  tgt : B
  /-- The 1-morphism. -/
  mor : src ⟶ tgt
  /-- It is an equivalence. -/
  isEquivalence : IsEquivalence mor

namespace Path

variable {B}

/-- Equivalences with equal 1-morphisms are equal. -/
theorem ext_arr {x y : Path B} (h : arr x.mor = arr y.mor) : x = y := by
  obtain ⟨a, b, f, hf⟩ := x
  obtain ⟨a', b', f', hf'⟩ := y
  cases h
  rfl

/-- A square between two equivalences. -/
structure Hom (x y : Path B) where
  /-- The 1-morphism between the sources. -/
  src : x.src ⟶ y.src
  /-- The 1-morphism between the targets. -/
  tgt : x.tgt ⟶ y.tgt
  /-- The 2-morphism in the square. -/
  iso : src ≫ y.mor ≅ x.mor ≫ tgt

namespace Hom

variable {x y : Path B}

/-- The pairs of 2-morphisms between the sides of two squares that commute with the squares. -/
def legs (f g : Hom x y) : Submodule k ((f.src ⟶ g.src) × (f.tgt ⟶ g.tgt)) where
  carrier := {p | LegsComm f.iso g.iso p.1 p.2}
  add_mem' {p q} hp hq := by
    change (p.1 + q.1) ▷ y.mor ≫ g.iso.hom = f.iso.hom ≫ x.mor ◁ (p.2 + q.2)
    rw [LocallyLinear.add_whiskerRight (k := k), LocallyLinear.whiskerLeft_add (k := k),
      Preadditive.add_comp, Preadditive.comp_add]
    exact congrArg₂ (· + ·) hp hq
  zero_mem' := by
    have h₁ : (0 : f.src ⟶ g.src) ▷ y.mor = 0 := by
      simpa using LocallyLinear.smul_whiskerRight (k := k) 0 (0 : f.src ⟶ g.src) y.mor
    have h₂ : x.mor ◁ (0 : f.tgt ⟶ g.tgt) = 0 := by
      simpa using LocallyLinear.whiskerLeft_smul (k := k) x.mor 0 (0 : f.tgt ⟶ g.tgt)
    change (0 : f.src ⟶ g.src) ▷ y.mor ≫ g.iso.hom = f.iso.hom ≫ x.mor ◁ (0 : f.tgt ⟶ g.tgt)
    rw [h₁, h₂, Limits.zero_comp, Limits.comp_zero]
  smul_mem' r p hp := by
    change (r • p.1) ▷ y.mor ≫ g.iso.hom = f.iso.hom ≫ x.mor ◁ (r • p.2)
    rw [LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul, Linear.smul_comp,
      Linear.comp_smul]
    exact congrArg (r • ·) hp

instance category : Category (Hom x y) where
  Hom f g := legs f g
  id f := ⟨(𝟙 f.src, 𝟙 f.tgt), LegsComm.refl f.iso⟩
  comp η θ := ⟨(η.1.1 ≫ θ.1.1, η.1.2 ≫ θ.1.2), LegsComm.comp η.2 θ.2⟩
  id_comp _ := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  comp_id _ := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  assoc _ _ _ := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

instance preadditive : Preadditive (Hom x y) where
  homGroup f g := inferInstanceAs (AddCommGroup (legs f g))
  add_comp _ _ _ _ _ _ :=
    Subtype.ext (Prod.ext (Preadditive.add_comp _ _ _ _ _ _) (Preadditive.add_comp _ _ _ _ _ _))
  comp_add _ _ _ _ _ _ :=
    Subtype.ext (Prod.ext (Preadditive.comp_add _ _ _ _ _ _) (Preadditive.comp_add _ _ _ _ _ _))

instance linear : Linear k (Hom x y) where
  homModule f g := inferInstanceAs (Module k (legs f g))
  smul_comp _ _ _ _ _ _ :=
    Subtype.ext (Prod.ext (Linear.smul_comp _ _ _ _ _ _) (Linear.smul_comp _ _ _ _ _ _))
  comp_smul _ _ _ _ _ _ :=
    Subtype.ext (Prod.ext (Linear.comp_smul _ _ _ _ _ _) (Linear.comp_smul _ _ _ _ _ _))

/-- A pair of 2-morphisms that commutes with two squares, as a 2-morphism. -/
abbrev homMk {f g : Hom x y} (s : f.src ⟶ g.src) (t : f.tgt ⟶ g.tgt)
    (h : LegsComm f.iso g.iso s t) : f ⟶ g :=
  ⟨(s, t), h⟩

/-- 2-morphisms with equal components are equal. -/
theorem hom_ext {f g : Hom x y} {η θ : f ⟶ g} (h₁ : η.1.1 = θ.1.1) (h₂ : η.1.2 = θ.1.2) : η = θ :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- A pair of invertible 2-morphisms that commutes with two squares, as an isomorphism. -/
@[simps]
def isoMk {f g : Hom x y} (s : f.src ≅ g.src) (t : f.tgt ≅ g.tgt)
    (h : LegsComm f.iso g.iso s.hom t.hom) : f ≅ g where
  hom := homMk s.hom t.hom h
  inv := homMk s.inv t.inv (LegsComm.inv s t h)
  hom_inv_id := hom_ext s.hom_inv_id t.hom_inv_id
  inv_hom_id := hom_ext s.inv_hom_id t.inv_hom_id

end Hom

instance categoryStruct : CategoryStruct.{u} (Path B) where
  Hom := Hom
  id x := ⟨𝟙 x.src, 𝟙 x.tgt, λ_ x.mor ≪≫ (ρ_ x.mor).symm⟩
  comp f g := ⟨f.src ≫ g.src, f.tgt ≫ g.tgt, sqVPaste f.iso g.iso⟩

instance homCategory (x y : Path B) : Category.{u} (x ⟶ y) := inferInstanceAs (Category (Hom x y))

section

variable {a b c d a' b' c' d' : B} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c} {v' : b' ⟶ c'}
  {t : c ⟶ d} {t' : c' ⟶ d'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} {o : d ⟶ d'}

/-- The two ways of pasting three squares differ by associators of the sides. -/
theorem legsComm_associator (σ : u ≫ y ≅ x ≫ u') (τ : v ≫ z ≅ y ≫ v') (υ : t ≫ o ≅ z ≫ t') :
    LegsComm (sqVPaste (sqVPaste σ τ) υ) (sqVPaste σ (sqVPaste τ υ)) (α_ u v t).hom
      (α_ u' v' t').hom := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Pasting an identity square before a square. -/
theorem legsComm_leftUnitor (σ : u ≫ y ≅ x ≫ u') :
    LegsComm (sqVPaste (λ_ x ≪≫ (ρ_ x).symm) σ) σ (λ_ u).hom (λ_ u').hom := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Pasting an identity square after a square. -/
theorem legsComm_rightUnitor (σ : u ≫ y ≅ x ≫ u') :
    LegsComm (sqVPaste σ (λ_ y ≪≫ (ρ_ y).symm)) σ (ρ_ u).hom (ρ_ u').hom := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- Pasting a square before two squares. -/
theorem legsComm_whiskerLeft (σ : u ≫ y ≅ x ≫ u') {v₂ : b ⟶ c} {v₂' : b' ⟶ c'}
    {τ : v ≫ z ≅ y ≫ v'} {τ₂ : v₂ ≫ z ≅ y ≫ v₂'} {r : v ⟶ v₂} {s : v' ⟶ v₂'}
    (h : LegsComm τ τ₂ r s) : LegsComm (sqVPaste σ τ) (sqVPaste σ τ₂) (u ◁ r) (u' ◁ s) := by
  simpa using (LegsComm.refl σ).sqVPaste h

/-- Pasting a square after two squares. -/
theorem legsComm_whiskerRight {u₂ : a ⟶ b} {u₂' : a' ⟶ b'} {σ : u ≫ y ≅ x ≫ u'}
    {σ₂ : u₂ ≫ y ≅ x ≫ u₂'} {r : u ⟶ u₂} {s : u' ⟶ u₂'} (h : LegsComm σ σ₂ r s)
    (τ : v ≫ z ≅ y ≫ v') : LegsComm (sqVPaste σ τ) (sqVPaste σ₂ τ) (r ▷ v) (s ▷ v') := by
  simpa using h.sqVPaste (LegsComm.refl τ)

end

instance bicategory : Bicategory.{u, u} (Path B) where
  homCategory := homCategory
  whiskerLeft f _ _ η := Hom.homMk (f.src ◁ η.1.1) (f.tgt ◁ η.1.2)
    (legsComm_whiskerLeft f.iso η.2)
  whiskerRight η h := Hom.homMk (η.1.1 ▷ h.src) (η.1.2 ▷ h.tgt) (legsComm_whiskerRight η.2 h.iso)
  associator f g h := Hom.isoMk (α_ f.src g.src h.src) (α_ f.tgt g.tgt h.tgt)
    (legsComm_associator f.iso g.iso h.iso)
  leftUnitor f := Hom.isoMk (λ_ f.src) (λ_ f.tgt) (legsComm_leftUnitor f.iso)
  rightUnitor f := Hom.isoMk (ρ_ f.src) (ρ_ f.tgt) (legsComm_rightUnitor f.iso)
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

/-- Squares are equal when transports between their sides commute with them. -/
theorem Hom.ext_legsComm {x y : Path B} {f g : x ⟶ y} {σ : f.src ⟶ g.src} {τ : f.tgt ⟶ g.tgt}
    (h : LegsComm f.iso g.iso σ τ) (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (hσ : σ = eqToHom hs) (hτ : τ = eqToHom ht) : f = g := by
  obtain ⟨s, t, i⟩ := f
  obtain ⟨s', t', i'⟩ := g
  have hs' : s = s' := hs
  have ht' : t = t' := ht
  subst hs' ht' hσ hτ
  have hi : i'.hom = i.hom := by simpa [LegsComm] using h
  rw [Iso.ext hi]

/-- An isomorphism of squares made of transports is a transport. -/
theorem Hom.eq_eqToIso {x y : Path B} {f g : x ⟶ y} (h : f = g) {s : f.src ≅ g.src}
    {t : f.tgt ≅ g.tgt} {hst : LegsComm f.iso g.iso s.hom t.hom} {hs : f.src = g.src}
    {ht : f.tgt = g.tgt} (hs' : s = eqToIso hs) (ht' : t = eqToIso ht) :
    isoMk s t hst = eqToIso h := by
  subst hs' ht' h
  rfl

instance strict : Bicategory.Strict (Path B) where
  id_comp f := Hom.ext_legsComm (legsComm_leftUnitor f.iso) (Strict.id_comp _) (Strict.id_comp _)
    (congrArg Iso.hom (Strict.leftUnitor_eqToIso _))
    (congrArg Iso.hom (Strict.leftUnitor_eqToIso _))
  comp_id f := Hom.ext_legsComm (legsComm_rightUnitor f.iso) (Strict.comp_id _) (Strict.comp_id _)
    (congrArg Iso.hom (Strict.rightUnitor_eqToIso _))
    (congrArg Iso.hom (Strict.rightUnitor_eqToIso _))
  assoc f g h := Hom.ext_legsComm (legsComm_associator f.iso g.iso h.iso) (Strict.assoc _ _ _)
    (Strict.assoc _ _ _) (congrArg Iso.hom (Strict.associator_eqToIso _ _ _))
    (congrArg Iso.hom (Strict.associator_eqToIso _ _ _))
  leftUnitor_eqToIso _ := Hom.eq_eqToIso _ (Strict.leftUnitor_eqToIso _)
    (Strict.leftUnitor_eqToIso _)
  rightUnitor_eqToIso _ := Hom.eq_eqToIso _ (Strict.rightUnitor_eqToIso _)
    (Strict.rightUnitor_eqToIso _)
  associator_eqToIso _ _ _ := Hom.eq_eqToIso _ (Strict.associator_eqToIso _ _ _)
    (Strict.associator_eqToIso _ _ _)

instance homPreadditive (x y : Path B) : Preadditive (x ⟶ y) :=
  inferInstanceAs (Preadditive (Hom x y))

instance homLinear (x y : Path B) : Linear k (x ⟶ y) :=
  inferInstanceAs (Linear k (Hom x y))

instance locallyLinear : LocallyLinear k (Path B) where
  homFinite x y := ⟨fun f g => by
    have := (LocallyLinear.homFinite (k := k) x.src y.src).finiteDimensional_hom f.src g.src
    have := (LocallyLinear.homFinite (k := k) x.tgt y.tgt).finiteDimensional_hom f.tgt g.tgt
    exact inferInstanceAs (FiniteDimensional k (Hom.legs f g))⟩
  whiskerLeft_add _ _ _ _ _ := Hom.hom_ext (LocallyLinear.whiskerLeft_add (k := k) _ _ _)
    (LocallyLinear.whiskerLeft_add (k := k) _ _ _)
  whiskerLeft_smul _ _ _ _ _ := Hom.hom_ext (LocallyLinear.whiskerLeft_smul _ _ _)
    (LocallyLinear.whiskerLeft_smul _ _ _)
  add_whiskerRight _ _ _ := Hom.hom_ext (LocallyLinear.add_whiskerRight (k := k) _ _ _)
    (LocallyLinear.add_whiskerRight (k := k) _ _ _)
  smul_whiskerRight _ _ _ := Hom.hom_ext (LocallyLinear.smul_whiskerRight _ _ _)
    (LocallyLinear.smul_whiskerRight _ _ _)

end Path

/-- The 2-category of equivalences in a linear 2-category. -/
abbrev pathTwoCat : LinearTwoCat.{w, u} k where
  Obj := Path B

end FurtherNotions.PathGray
