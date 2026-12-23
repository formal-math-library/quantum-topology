import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ChernMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.LocalRings
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.TorsionClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.UnitSections

/-!
# Classes of torsion cocycles on fibre products

Let a smooth map `f` of quotient stacks be the composite of a local equivalence and of a map with
affine fibre products with charts. Then the extensions of the inverse image of the free sheaf of a
chart by the constant sheaf of a closed substack are the classes of torsion cocycles on the closed
subscheme of the fibre product.

## Main definitions

* `FurtherNotions.WebsterWilliamson.fibreFreeIso`: the inverse images of the free sheaf of a chart and
  of that of its fibre product.
* `FurtherNotions.WebsterWilliamson.IsFibreClass`: the class of a torsion cocycle on the closed
  subscheme of a fibre product.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isFibreClass`, `isFibreClass_zero_iff`: every extension
  belongs to a torsion cocycle, and the torsion cocycles with class zero.
* `FurtherNotions.WebsterWilliamson.IsClassOf.isFibreClass`: the classes of the source of `f`.
-/

universe w

open CategoryTheory Abelian WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S S' P : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F]

theorem freeYonedaMap_comp_freePullback {R : Type} [CommRing R] {φ : Map P S} {hφ : φ.IsSmooth}
    {p p' : Chart P F} {q q' : Chart S F} {a : p' ⟶ p} {g : (chartMap hφ).obj p ⟶ q}
    {g' : (chartMap hφ).obj p' ⟶ q'} {b : q' ⟶ q} (h : (chartMap hφ).map a ≫ g = g' ≫ b) :
    freeYonedaMap a ≫ freePullback R g =
      freePullback R g' ≫ (inverseImage hφ R).map (freeYonedaMap b) := by
  let X := Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of R R)
  refine sectionEquiv.injective ?_
  rw [sectionEquiv_freeYonedaMap_comp, sectionEquiv_freePullback_comp,
    ← Category.comp_id (freeYonedaMap b), sectionEquiv_freeYonedaMap_comp,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← h]
  refine (congrArg (X.obj.map _) (AddEquiv.apply_symm_apply _ _)).trans ?_
  rw [op_comp, Functor.map_comp]
  rfl

variable {ℓ : ℕ} [Fact ℓ.Prime]

section Free

variable {φ : Map P S} {hφ : φ.IsSmooth} {t : Map S' P} (ht : t.IsSmooth) {f : Map S' S}
  (hf : f.IsSmooth) (h : φ.comp t = f) {v : Chart S F ⥤ Chart P F} (adj : chartMap hφ ⊣ v)

variable (ℓ) in
/-- The inverse images of the free sheaf of a chart and of that of its fibre product. -/
def fibreFreeIso (q : Chart S F) : (inverseImage ht ℤ_[ℓ]).obj
    (Sheaf.freeYoneda (etaleTopology P F) (v.obj q) (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) ≅
      (inverseImage hf ℤ_[ℓ]).obj
        (Sheaf.freeYoneda (etaleTopology S F) q (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ])) :=
  (inverseImage ht ℤ_[ℓ]).mapIso (inverseImageFreeIso ℤ_[ℓ] adj q) ≪≫
    (compositeIso F ℓ hφ ht hf h).app _

/-- The isomorphism takes the constant section one to the constant section one. -/
theorem fibreFreeIso_hom_comp [NeZero (ℓ : k)] (hp : ∀ q, (adj.counit.app q).power = 0)
    (q : Chart S F) (b : ℤ) :
    (fibreFreeIso ℓ ht hf h adj q).hom ≫ (inverseImage hf ℤ_[ℓ]).map (chartUnit q b) ≫
      (constantIso F hf ℓ b).hom =
        (inverseImage ht ℤ_[ℓ]).map (chartUnit (v.obj q) b) ≫ (constantIso F ht ℓ b).hom := by
  have h₁ : chartUnit (v.obj q) b = (inverseImageFreeIso ℤ_[ℓ] adj q).hom ≫
      (inverseImage hφ ℤ_[ℓ]).map (chartUnit q b) ≫ (constantIso F hφ ℓ b).hom := by
    rw [inverseImageFreeIso_hom]
    exact (freePullback_comp_map_chartUnit (hp q) b).symm
  have h₂ : (inverseImage ht ℤ_[ℓ]).map ((inverseImage hφ ℤ_[ℓ]).map (chartUnit q b)) ≫
      (compositeIso F ℓ hφ ht hf h).hom.app _ = _ :=
    (compositeIso F ℓ hφ ht hf h).hom.naturality (chartUnit q b)
  rw [h₁, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
    map_constantIso_comp F ℓ hφ ht hf h b, reassoc_of% h₂]
  exact Category.assoc ..

theorem fibreFreeIso_hom_comp_map {p q : Chart S F} (g : p ⟶ q) :
    (fibreFreeIso ℓ ht hf h adj p).hom ≫ (inverseImage hf ℤ_[ℓ]).map (freeYonedaMap g) =
      (inverseImage ht ℤ_[ℓ]).map (freeYonedaMap (v.map g)) ≫
        (fibreFreeIso ℓ ht hf h adj q).hom := by
  have h₁ : (inverseImage ht ℤ_[ℓ]).map ((inverseImage hφ ℤ_[ℓ]).map (freeYonedaMap g)) ≫
      (compositeIso F ℓ hφ ht hf h).hom.app _ = _ :=
    (compositeIso F ℓ hφ ht hf h).hom.naturality (freeYonedaMap g)
  have h₂ : freeYonedaMap (v.map g) ≫ (inverseImageFreeIso ℤ_[ℓ] adj q).hom =
      (inverseImageFreeIso ℤ_[ℓ] adj p).hom ≫ (inverseImage hφ ℤ_[ℓ]).map (freeYonedaMap g) := by
    rw [inverseImageFreeIso_hom, inverseImageFreeIso_hom]
    exact freeYonedaMap_comp_freePullback (adj.counit.naturality g)
  have h₃ := congrArg (inverseImage ht ℤ_[ℓ]).map h₂
  rw [Functor.map_comp, Functor.map_comp] at h₃
  refine (Category.assoc ..).trans (Eq.trans ?_ ((reassoc_of% h₃) _).symm)
  exact congrArg _ h₁.symm

end Free

variable [NeZero (ℓ : k)] {t : Map S' P} {E : Equations P}
  {L : Sheaf (etaleTopology S' F) (ModuleCat.{0} ℤ_[ℓ])} {b : ℤ}

/-- The constant sheaf of a closed substack does not change under a local equivalence. -/
theorem exists_map_restriction_comp_eq (ht : t.IsLocalEquivalence) {U : OpenPart S'}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S'.Points A),
      x ∈ U.1 A ↔ t.onPoints x ∈ E.openPart.1 A) {s : constantSheaf F ℓ ∅ b ⟶ L}
    (hs : IsOpenQuotient (openSubstack_of_hom F U) s) :
    ∃ e : (inverseImage ht.isSmooth ℤ_[ℓ]).obj
      ((E.directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) ≅ L,
        (inverseImage ht.isSmooth ℤ_[ℓ]).map (E.restriction F _ _) ≫ e.hom =
          (constantIso F ht.isSmooth ℓ b).hom ≫ s := by
  obtain ⟨e, he⟩ := (IsOpenQuotient.iso_comp (constantIso F ht.isSmooth ℓ b).inv
    (((E.isOpenQuotient_restriction _ _).inverseImage ht.isSmooth).congr
      fun p ↦ (hU _ p.point).symm)).exists_iso hs
  exact ⟨e, (Iso.inv_comp_eq _).1 ((Category.assoc ..).symm.trans he)⟩

variable [IsAlgClosed F]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (J : UnitsResolution.{0, 0} k) {φ : Map P S} {hφ : φ.IsSmooth} (ht : t.IsLocalEquivalence)
  {f : Map S' S} (hf : f.IsSmooth) (h : φ.comp t = f) {v : Chart S F ⥤ Chart P F}
  (adj : chartMap hφ ⊣ v) (e : (inverseImage ht.isSmooth ℤ_[ℓ]).obj
    ((E.directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) ≅ L) {n : ℕ} {p q : Chart S F}

/-- The extension `x` belongs to the torsion cocycle `z` on the closed subscheme of the fibre
product. -/
def IsFibreClass (z : J.obj n ((E.closedChart F).obj (v.obj q)).ring)
    (x : Ext ((inverseImage hf ℤ_[ℓ]).obj (Sheaf.freeYoneda (etaleTopology S F) q
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) L n) : Prop :=
  ∃ y, E.IsClassOf J z y ∧ mapExtIso (fibreFreeIso ℓ ht.isSmooth hf h adj q) e n y = x

variable {J ht hf h adj e} {z z' : J.obj n ((E.closedChart F).obj (v.obj q)).ring}
  {x x' : Ext ((inverseImage hf ℤ_[ℓ]).obj (Sheaf.freeYoneda (etaleTopology S F) q
    (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) L n}

theorem isFibreClass_iff : IsFibreClass J ht hf h adj e z x ↔
    ∃ y, E.IsClassOf J z y ∧ mapExtIso (fibreFreeIso ℓ ht.isSmooth hf h adj q) e n y = x :=
  .rfl

theorem IsFibreClass.smul_eq_zero (H : IsFibreClass J ht hf h adj e z x)
    (hl : ∀ q, (v.obj q).level = q.level) : ℓ ^ q.level • z = 0 ∧ J.d n _ z = 0 := by
  obtain ⟨y, hy, -⟩ := isFibreClass_iff.1 H
  rw [← hl]
  exact hy.smul_eq_zero

/-- A torsion cocycle has only one class. -/
theorem IsFibreClass.unique (H : IsFibreClass J ht hf h adj e z x)
    (H' : IsFibreClass J ht hf h adj e z x') : x = x' := by
  obtain ⟨y, hy, rfl⟩ := isFibreClass_iff.1 H
  obtain ⟨y', hy', rfl⟩ := isFibreClass_iff.1 H'
  rw [hy.unique hy']

variable (x) in
/-- Every extension belongs to a torsion cocycle. -/
theorem exists_isFibreClass : ∃ z, IsFibreClass J ht hf h adj e z x := by
  obtain ⟨y, hy⟩ := (bijective_mapExtIso (fibreFreeIso ℓ ht.isSmooth hf h adj q) e
    (ht.bijective_mapExtAddHom _ _ n)).2 x
  obtain ⟨z, hz⟩ := exists_isClassOf_closed E y
  exact ⟨z, isFibreClass_iff.2 ⟨y, hz, hy⟩⟩

theorem IsFibreClass.add (H : IsFibreClass J ht hf h adj e z x)
    (H' : IsFibreClass J ht hf h adj e z' x') :
    IsFibreClass J ht hf h adj e (z + z') (x + x') := by
  obtain ⟨y, hy, rfl⟩ := isFibreClass_iff.1 H
  obtain ⟨y', hy', rfl⟩ := isFibreClass_iff.1 H'
  exact isFibreClass_iff.2 ⟨_, hy.add hy', map_add ..⟩

theorem IsFibreClass.zsmul (H : IsFibreClass J ht hf h adj e z x) (m : ℤ) :
    IsFibreClass J ht hf h adj e (m • z) (m • x) := by
  obtain ⟨y, hy, rfl⟩ := isFibreClass_iff.1 H
  exact isFibreClass_iff.2 ⟨_, hy.zsmul m, map_zsmul ..⟩

/-- The torsion cocycles with class zero are the coboundaries of torsion elements. -/
theorem isFibreClass_zero_iff (hl : ∀ q, (v.obj q).level = q.level) :
    IsFibreClass J ht hf h adj e z 0 ↔ J.IsTorsionBoundary (ℓ ^ q.level) n z := by
  rw [isFibreClass_iff, ← hl, ← closed_zero_iff (b := b)]
  refine ⟨?_, fun H ↦ ⟨0, H, map_zero _⟩⟩
  rintro ⟨y, hy, h₀⟩
  rwa [(map_eq_zero_iff _ (bijective_mapExtIso (fibreFreeIso ℓ ht.isSmooth hf h adj q) e
    (ht.bijective_mapExtAddHom _ _ n)).1).1 h₀] at hy

/-- The restriction along a morphism that keeps the scalars and the level. -/
theorem IsFibreClass.map (H : IsFibreClass J ht hf h adj e z x) (g : p ⟶ q) (hg : g.power = 0)
    (hg' : p.level = q.level) (hp : ∀ q, (adj.counit.app q).power = 0)
    (hl : ∀ q, (v.obj q).level = q.level) :
    IsFibreClass J ht hf h adj e (J.map n (E.closedAlgHom (v.map g)) z)
      ((Ext.mk₀ ((inverseImage hf ℤ_[ℓ]).map (freeYonedaMap g))).comp x (zero_add n)) := by
  have h₁ : (v.map g).power + (adj.counit.app q).power = (adj.counit.app p).power + g.power :=
    congrArg Chart.Hom.power (adj.counit.naturality g)
  rw [hp, hp, hg, add_zero, add_zero] at h₁
  obtain ⟨y, hy, rfl⟩ := isFibreClass_iff.1 H
  exact isFibreClass_iff.2 ⟨_, hy.map (v.map g) h₁ (by rw [hl, hl, hg']),
    (comp_mapExtIso e (fibreFreeIso_hom_comp_map ..) y).symm⟩

/-- The restriction of a class of the source of the map. -/
theorem IsClassOf.isFibreClass {b' : ℤ} {c : J.obj n (v.obj q).ring}
    {y : Ext (C := Sheaf (etaleTopology P F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b')
      (constantSheaf F ℓ ∅ b) n}
    (H : IsClassOf J c ((Ext.mk₀ (chartUnit (v.obj q) b')).comp y (zero_add n)))
    (hp : ∀ q, (adj.counit.app q).power = 0) {s : constantSheaf F ℓ ∅ b ⟶ L}
    (he : (inverseImage ht.isSmooth ℤ_[ℓ]).map (E.restriction F _ _) ≫ e.hom =
      (constantIso F ht.isSmooth ℓ b).hom ≫ s)
    {x : Ext (C := Sheaf (etaleTopology S' F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ b')
      (constantSheaf F ℓ ∅ b) n}
    (hx : (y.mapExactFunctor (inverseImage ht.isSmooth ℤ_[ℓ])).comp
        (Ext.mk₀ (constantIso F ht.isSmooth ℓ b).hom) (add_zero n) =
      (Ext.mk₀ (constantIso F ht.isSmooth ℓ b').hom).comp x (zero_add n)) :
    IsFibreClass J ht hf h adj e (J.map n (Ideal.Quotient.mkₐ k (E.ideal (v.obj q).point)) c)
      ((Ext.mk₀ ((inverseImage hf ℤ_[ℓ]).map (chartUnit q b') ≫ (constantIso F hf ℓ b').hom)).comp
        (x.comp (Ext.mk₀ s) (add_zero n)) (zero_add n)) :=
  isFibreClass_iff.2 ⟨_, H.restriction E, mapExtIso_comp_comp
    (U := inverseImage ht.isSmooth ℤ_[ℓ]) _ (fibreFreeIso_hom_comp ht.isSmooth hf h adj hp q b')
      he hx⟩

end FurtherNotions.WebsterWilliamson
