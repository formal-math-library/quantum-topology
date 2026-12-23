/-
Morphisms up to the signs of their source.
-/
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.GroupTheory.ResiduallyFinite

/-!
# Objects with signs

An object of a category may carry a finite group of automorphisms, its signs. Morphisms between such
objects carry the signs of the target back to those of the source, and they are taken up to the
signs of the source. If the automorphisms of the object form a residually finite group, then so do
those up to signs.

## Main definitions

* `FurtherProofs.IntegralNaturality.SignedObject`: objects with signs, which form a category.
* `FurtherProofs.IntegralNaturality.SignedObject.homMk`: the class of a morphism.
* `FurtherProofs.IntegralNaturality.SignedObject.isoMk`: the class of an isomorphism.

## Main results

* `FurtherProofs.IntegralNaturality.SignedObject.homMk_eq_iff`: equality up to signs.
* `FurtherProofs.IntegralNaturality.SignedObject.residuallyFinite_aut`: automorphisms up to signs.
-/

open CategoryTheory

universe u v

namespace FurtherProofs.IntegralNaturality

/-- The image of a residually finite group under a homomorphism with finite kernel is residually
finite. -/
theorem residuallyFinite_of_surjective {G G' : Type*} [Group G] [Group G']
    [Group.ResiduallyFinite G] {π : G →* G'} [Finite π.ker] (hπ : Function.Surjective π) :
    Group.ResiduallyFinite G' := by
  refine Group.residuallyFinite_iff_exists_finiteIndex.2 fun g' hg' => ?_
  obtain ⟨g, rfl⟩ := hπ g'
  choose N hN using fun k : π.ker => Group.exists_finiteIndexNormalSubgroup_notMem (g * k) fun e =>
    hg' (by simpa [MonoidHom.mem_ker.1 k.2] using congrArg π e)
  have : (⨅ k, (N k).toSubgroup).FiniteIndex := Subgroup.finiteIndex_iInf fun k => inferInstance
  refine ⟨(⨅ k, (N k).toSubgroup).map π, ⟨fun h => this.index_ne_zero ?_⟩, ?_⟩
  · exact Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd _ hπ)
  · rintro ⟨n, hn, e⟩
    refine hN ⟨g⁻¹ * n, MonoidHom.mem_ker.2 (by rw [map_mul, map_inv, e, inv_mul_cancel])⟩ ?_
    rw [mul_inv_cancel_left]
    exact Subgroup.mem_iInf.1 hn _

/-- An object with a finite group of automorphisms, its *signs*. -/
structure SignedObject (K : Type u) [Category.{v} K] where
  /-- The object. -/
  obj : K
  /-- Its signs. -/
  signs : Subgroup (Aut obj)
  [finite : Finite signs]

namespace SignedObject

variable {K : Type u} [Category.{v} K] {X Y Z : SignedObject K}

instance : Finite X.signs := X.finite

/-- The morphism carries the signs of the target back to signs of the source. -/
def KeepsSigns (X Y : SignedObject K) (f : X.obj ⟶ Y.obj) : Prop :=
  ∀ t ∈ Y.signs, ∃ s ∈ X.signs, f ≫ t.hom = s.hom ≫ f

/-- Identities keep signs. -/
theorem keepsSigns_id : KeepsSigns X X (𝟙 X.obj) := fun s hs =>
  ⟨s, hs, (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- Composites keep signs. -/
theorem KeepsSigns.comp {f : X.obj ⟶ Y.obj} {g : Y.obj ⟶ Z.obj} (hf : KeepsSigns X Y f)
    (hg : KeepsSigns Y Z g) : KeepsSigns X Z (f ≫ g) := fun r hr => by
  obtain ⟨t, ht, e⟩ := hg r hr
  obtain ⟨s, hs, e'⟩ := hf t ht
  exact ⟨s, hs, by rw [Category.assoc, e, ← Category.assoc, e', Category.assoc]⟩

/-- Morphisms that keep signs, up to the signs of the source. -/
def homSetoid (X Y : SignedObject K) : Setoid {f : X.obj ⟶ Y.obj // KeepsSigns X Y f} where
  r f g := ∃ s ∈ X.signs, s.hom ≫ f.1 = g.1
  iseqv :=
    { refl := fun f => ⟨1, one_mem _, Category.id_comp _⟩
      symm := by
        rintro f g ⟨s, hs, e⟩
        exact ⟨s⁻¹, inv_mem hs, by rw [← e]; exact s.inv_hom_id_assoc f.1⟩
      trans := by
        rintro f g h ⟨s, hs, e⟩ ⟨t, ht, e'⟩
        exact ⟨s * t, mul_mem hs ht, by
          rw [← e', ← e]
          exact Category.assoc _ _ _⟩ }

instance : Category (SignedObject K) where
  Hom X Y := Quotient (homSetoid X Y)
  id X := Quotient.mk _ ⟨𝟙 X.obj, keepsSigns_id⟩
  comp := Quotient.map₂ (fun f g => ⟨f.1 ≫ g.1, f.2.comp g.2⟩) (by
    rintro f f' ⟨s, hs, e⟩ g g' ⟨t, ht, e'⟩
    obtain ⟨r, hr, h⟩ := f.2 t ht
    refine ⟨r * s, mul_mem hr hs, ?_⟩
    show (s.hom ≫ r.hom) ≫ f.1 ≫ g.1 = f'.1 ≫ g'.1
    rw [← e, ← e', Category.assoc, Category.assoc, ← Category.assoc r.hom, ← h, Category.assoc])
  id_comp f := by
    induction f using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (Category.id_comp _))
  comp_id f := by
    induction f using Quotient.inductionOn
    exact congrArg (Quotient.mk _) (Subtype.ext (Category.comp_id _))
  assoc f g h := by
    induction f, g, h using Quotient.inductionOn₃
    exact congrArg (Quotient.mk _) (Subtype.ext (Category.assoc _ _ _))

variable {f g : X.obj ⟶ Y.obj}

/-- The class of a morphism that keeps signs. -/
def homMk (f : X.obj ⟶ Y.obj) (hf : KeepsSigns X Y f) : X ⟶ Y :=
  Quotient.mk (homSetoid X Y) ⟨f, hf⟩

/-- Classes are equal when the morphisms are equal up to signs of the source. -/
theorem homMk_eq_iff {hf : KeepsSigns X Y f} {hg : KeepsSigns X Y g} :
    homMk f hf = homMk g hg ↔ ∃ s ∈ X.signs, s.hom ≫ f = g :=
  Quotient.eq (r := homSetoid X Y)

/-- Each morphism is a class. -/
theorem exists_homMk (φ : X ⟶ Y) : ∃ f hf, homMk f hf = φ :=
  Quotient.inductionOn φ fun f => ⟨f.1, f.2, rfl⟩

/-- The class of a composite. -/
theorem homMk_comp {h : Y.obj ⟶ Z.obj} (hf : KeepsSigns X Y f) (hh : KeepsSigns Y Z h) :
    homMk f hf ≫ homMk h hh = homMk (f ≫ h) (hf.comp hh) :=
  rfl

/-- The class of an isomorphism. -/
def isoMk (e : X.obj ≅ Y.obj) (h : KeepsSigns X Y e.hom) (h' : KeepsSigns Y X e.inv) : X ≅ Y where
  hom := homMk e.hom h
  inv := homMk e.inv h'
  hom_inv_id := congrArg (Quotient.mk _) (Subtype.ext e.hom_inv_id)
  inv_hom_id := congrArg (Quotient.mk _) (Subtype.ext e.inv_hom_id)

/-- The class of a monomorphism is a monomorphism. -/
theorem mono_homMk [Mono f] (hf : KeepsSigns X Y f) : Mono (homMk f hf) where
  right_cancellation φ ψ h := by
    obtain ⟨φ, hφ, rfl⟩ := exists_homMk φ
    obtain ⟨ψ, hψ, rfl⟩ := exists_homMk ψ
    rw [homMk_comp, homMk_comp] at h
    obtain ⟨s, hs, e⟩ := homMk_eq_iff.1 h
    exact homMk_eq_iff.2 ⟨s, hs, (cancel_mono f).1 (by rw [Category.assoc, e])⟩

/-- Signs keep signs. -/
theorem keepsSigns_of_mem {s : Aut X.obj} (hs : s ∈ X.signs) : KeepsSigns X X s.hom := fun t ht =>
  ⟨s⁻¹ * (t * s), mul_mem (inv_mem hs) (mul_mem ht hs), by
    show _ = ((s.hom ≫ t.hom) ≫ s.inv) ≫ s.hom
    rw [Category.assoc, s.inv_hom_id, Category.comp_id]⟩

variable (X) in
/-- The automorphisms that keep signs, as those of the object with signs. -/
def keepers : Subgroup (Aut X.obj) where
  carrier := {f | KeepsSigns X X f.hom ∧ KeepsSigns X X f.inv}
  mul_mem' hf hg := ⟨hg.1.comp hf.1, hf.2.comp hg.2⟩
  one_mem' := ⟨keepsSigns_id, keepsSigns_id⟩
  inv_mem' hf := ⟨hf.2, hf.1⟩

variable (X) in
/-- The classes of these automorphisms. -/
def keepersHom : keepers X →* Aut X where
  toFun f := isoMk f.1 f.2.1 f.2.2
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every automorphism of the object with signs is a class of one of the object. -/
theorem surjective_keepersHom : Function.Surjective (keepersHom X) := fun φ => by
  obtain ⟨f, hf, ef⟩ := exists_homMk φ.hom
  obtain ⟨g, hg, eg⟩ := exists_homMk φ.inv
  have h := φ.hom_inv_id
  have h' := φ.inv_hom_id
  rw [← ef, ← eg, homMk_comp] at h h'
  obtain ⟨s, hs, e⟩ := homMk_eq_iff.1 h
  obtain ⟨t, ht, e'⟩ := homMk_eq_iff.1 h'
  have h₁ : f ≫ g ≫ s.hom = 𝟙 _ := by
    rw [← Category.assoc, (Iso.hom_comp_eq_id s).1 e, s.inv_hom_id]
  have h₂ : g ≫ f ≫ t.hom = 𝟙 _ := by
    rw [← Category.assoc, (Iso.hom_comp_eq_id t).1 e', t.inv_hom_id]
  have h₃ : s.hom ≫ f = f ≫ t.hom := by
    rw [← Category.comp_id (s.hom ≫ f), ← h₂, ← Category.assoc, Category.assoc s.hom, e,
      Category.id_comp]
  exact ⟨⟨⟨f, g ≫ s.hom, h₁, by rw [Category.assoc, h₃, h₂]⟩, hf, hg.comp (keepsSigns_of_mem hs)⟩,
    Iso.ext ef⟩

/-- Only signs have the class of the identity. -/
theorem finite_ker_keepersHom : Finite (keepersHom X).ker := by
  refine Finite.of_injective (β := X.signs) (fun f => ⟨f.1.1, ?_⟩) fun f g h =>
    Subtype.ext (Subtype.ext (congrArg (fun s : X.signs => s.1) h))
  obtain ⟨s, hs, e⟩ := homMk_eq_iff.1 (congrArg Iso.hom f.2)
  exact (Iso.ext ((Iso.hom_comp_eq_id s).1 e) : f.1.1 = s⁻¹) ▸ inv_mem hs

/-- **Automorphisms up to signs** are a residually finite group, if those of the object are. -/
theorem residuallyFinite_aut [Group.ResiduallyFinite (Aut X.obj)] :
    Group.ResiduallyFinite (Aut X) :=
  have := finite_ker_keepersHom (X := X)
  residuallyFinite_of_surjective surjective_keepersHom

end SignedObject

end FurtherProofs.IntegralNaturality
