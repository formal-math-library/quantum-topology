/-
Local properties of linear Gray categories whose objects are products through one object.
-/
import Canon.Lemmas.BraidedDualizability.AdjointCorrector
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.RetractAdjoint
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.DualPair
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Endomorphisms

/-!
# Products through one object

Let all objects of a linear Gray category `D` be images under a strict functor or products of images
and of an endomorphism of one object `o`.  Then `D` has duals and adjoints and is locally finite
semisimple if the source of the functor and the endomorphisms of `o` are.

## Main definitions

* `IsLocallyFinite x y`: the 1-morphisms form a finite semisimple category and have adjoints.
* `IsAdjointPair x y`: dual pairs whose evaluation and coevaluation have adjoints.

## Main results

* `isLocallyFinite_of_endomorphisms`: 1-morphisms out of products through one object.
* `isLocallyFinite_of_products`: the linear Gray categories above.
-/

universe w u

open CategoryTheory Bicategory HigherFusion
open FurtherProofs.CoherentSections
open BraidedDualizability.ThreeCells (nonempty_adjunction_of_iso_left
  nonempty_adjunction_of_iso_right)

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

/-! ### Adjoints -/

section

variable {B C : LinearTwoCat.{w, u} k} {a b : B}

/-- Isomorphic 1-morphisms have the same adjoints. -/
theorem hasAdjoints_of_iso {f g : a ⟶ b} (e : f ≅ g) (h : HasAdjoints f) : HasAdjoints g := by
  obtain ⟨⟨_, ⟨a₁⟩⟩, _, ⟨a₂⟩⟩ := h
  exact ⟨⟨_, nonempty_adjunction_of_iso_left a₁ e⟩, _, nonempty_adjunction_of_iso_right a₂ e⟩

/-- Equalities of objects have adjoints. -/
theorem hasAdjoints_eqToHom (h : a = b) : HasAdjoints (eqToHom h) :=
  ⟨⟨_, ⟨ArrowClasses.eqToHomAdjunction h⟩⟩, _, ⟨ArrowClasses.eqToHomAdjunction h.symm⟩⟩

/-- Strict 2-functors preserve adjoints. -/
theorem hasAdjoints_map {F : B → C} (Φ : LinearTwoFun B C F) {f : a ⟶ b} (h : HasAdjoints f) :
    HasAdjoints ((Φ.map a b).obj f) := by
  obtain ⟨⟨_, ⟨a₁⟩⟩, _, ⟨a₂⟩⟩ := h
  exact ⟨⟨_, ⟨mapAdjunction Φ a₁⟩⟩, _, ⟨mapAdjunction Φ a₂⟩⟩

/-- The 1-morphisms between two objects form a finite semisimple category and have adjoints. -/
structure IsLocallyFinite (a b : B) : Prop where
  /-- The category is finite semisimple. -/
  isFiniteSemisimple : Linear.IsFiniteSemisimple k (a ⟶ b)
  /-- The 1-morphisms have adjoints. -/
  hasAdjoints (f : a ⟶ b) : HasAdjoints f

/-- Strict 2-functors that are equivalences on 1-morphisms preserve local finiteness. -/
theorem IsLocallyFinite.map {F : B → C} (Φ : LinearTwoFun B C F) [(Φ.map a b).IsEquivalence]
    (h : IsLocallyFinite a b) : IsLocallyFinite (F a) (F b) := by
  obtain ⟨_, _⟩ := Φ.linear a b
  exact ⟨isFiniteSemisimple_of_isEquivalence (Φ.map a b) h.1, fun f =>
    hasAdjoints_of_iso ((Φ.map a b).objObjPreimageIso f) (hasAdjoints_map Φ (h.2 _))⟩

end

/-! ### Dual pairs -/

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

/-- A dual pair whose evaluation and coevaluation have adjoints. -/
def IsAdjointPair (x : D.hom i j) (y : D.hom j i) : Prop :=
  ∃ (ev : D.tensor y x ⟶ D.unit j) (coev : D.unit i ⟶ D.tensor x y),
    ArrowClasses.IsDual ev coev ∧ HasAdjoints ev ∧ HasAdjoints coev

variable {x : D.hom i j} {y : D.hom j i}

theorem IsAdjointPair.isDualPair (h : IsAdjointPair x y) : D.IsDualPair x y :=
  ArrowClasses.isDualPair_iff.2 (h.imp fun _ h => h.imp fun _ h => h.1)

section

variable {x' : D.hom j l} {y' : D.hom l j}

/-- The evaluation of a product of dual pairs. -/
def tensorEv (ev : D.tensor y x ⟶ D.unit j) (ev' : D.tensor y' x' ⟶ D.unit l) :
    D.tensor (D.tensor y' y) (D.tensor x x') ⟶ D.unit l :=
  eqToHom (by rw [D.tensor_assoc, D.tensor_assoc]) ≫
    ((D.left y').map _ _).obj (((D.right x').map _ _).obj ev) ≫
      eqToHom (by rw [D.unit_tensor]) ≫ ev'

/-- The coevaluation of a product of dual pairs. -/
def tensorCoev (coev : D.unit i ⟶ D.tensor x y) (coev' : D.unit j ⟶ D.tensor x' y') :
    D.unit i ⟶ D.tensor (D.tensor x x') (D.tensor y' y) :=
  coev ≫ eqToHom (by rw [D.unit_tensor]) ≫
    ((D.left x).map _ _).obj (((D.right y).map _ _).obj coev') ≫
      eqToHom (by rw [D.tensor_assoc, D.tensor_assoc])

variable {ev : D.tensor y x ⟶ D.unit j} {coev : D.unit i ⟶ D.tensor x y}
  {ev' : D.tensor y' x' ⟶ D.unit l} {coev' : D.unit j ⟶ D.tensor x' y'}

open ArrowClasses in
/-- Products of dual pairs are dual pairs. -/
theorem isDual_tensor (h : IsDual ev coev) (h' : IsDual ev' coev') :
    IsDual (tensorEv ev ev') (tensorCoev coev coev') := by
  obtain ⟨h₁, h₂⟩ := h
  obtain ⟨h₁', h₂'⟩ := h'
  have he : cls (tensorEv ev ev') = tensorLeft D y' (tensorRight D x' (cls ev)) * cls ev' := by
    simp only [tensorEv, cls_comp, cls_eqToHom, one_mul, ← map_cls]
  have hc : cls (tensorCoev coev coev') =
      cls coev * tensorLeft D x (tensorRight D y (cls coev')) := by
    simp only [tensorCoev, cls_comp, cls_eqToHom, one_mul, mul_one, ← map_cls]
  have h₃ := congrArg (fun t => tensorRight D x' (tensorLeft D x t)) (interchange D coev' ev)
  have h₄ := congrArg (fun t => tensorRight D y (tensorLeft D y' t)) (interchange D ev coev')
  have h₅ := congrArg (tensorRight D x') h₁
  have h₆ := congrArg (tensorLeft D x) h₁'
  have h₇ := congrArg (tensorLeft D y') h₂
  have h₈ := congrArg (tensorRight D y) h₂'
  simp only [tensorLeft_tensor, tensorRight_tensor, tensorLeft_unit, tensorRight_unit, map_mul,
    map_one, tensorLeft_tensorRight] at h₃ h₄ h₅ h₆ h₇ h₈
  refine ⟨?_, ?_⟩
  · rw [hc, he]
    simp only [tensorLeft_tensor, tensorRight_tensor, map_mul, tensorLeft_tensorRight]
    rw [mul_assoc, ← mul_assoc _ _ (tensorLeft D x (tensorLeft D x' (cls ev'))), h₃, mul_assoc, h₆,
      mul_one, h₅]
  · rw [hc, he]
    simp only [tensorLeft_tensor, tensorRight_tensor, map_mul, tensorLeft_tensorRight]
    rw [mul_assoc, ← mul_assoc _ _ (tensorRight D y (tensorRight D y' (cls ev'))), ← h₄, mul_assoc,
      h₈, mul_one, h₇]

end

/-- Products of dual pairs with adjoints are such pairs. -/
theorem IsAdjointPair.tensor (h : IsAdjointPair x y) {x' : D.hom j l} {y' : D.hom l j}
    (h' : IsAdjointPair x' y') : IsAdjointPair (D.tensor x x') (D.tensor y' y) := by
  obtain ⟨ev, coev, h, he, hc⟩ := h
  obtain ⟨ev', coev', h', he', hc'⟩ := h'
  exact ⟨tensorEv ev ev', tensorCoev coev coev', isDual_tensor h h', (hasAdjoints_eqToHom _).comp
    ((hasAdjoints_map (D.left y') (hasAdjoints_map (D.right x') he)).comp
      ((hasAdjoints_eqToHom _).comp he')), hc.comp ((hasAdjoints_eqToHom _).comp ((hasAdjoints_map
        (D.left x) (hasAdjoints_map (D.right y) hc')).comp (hasAdjoints_eqToHom _)))⟩

/-- Local finiteness is seen on the 1-morphisms to the units. -/
theorem isLocallyFinite_iff_unit (h : IsAdjointPair x y) (w : D.hom j i) :
    IsLocallyFinite w y ↔ IsLocallyFinite (D.tensor w x) (D.unit j) := by
  obtain ⟨ev, coev, h, he, hc⟩ := h
  have := isEquivalence_toPairing w h
  obtain ⟨_, _⟩ := (D.right x).linear w y
  have : (postcomp (D.tensor w x) ev).Additive :=
    ⟨fun {_ _ _ _} => LocallyLinear.add_whiskerRight (k := k) _ _ _⟩
  have : (postcomp (D.tensor w x) ev).Linear k :=
    ⟨fun _ _ => LocallyLinear.smul_whiskerRight (k := k) _ _ _⟩
  have : (toPairing ev w).asEquivalence.functor.Additive :=
    inferInstanceAs ((D.right x).map w y ⋙ postcomp _ ev).Additive
  have : (toPairing ev w).asEquivalence.functor.Linear k :=
    inferInstanceAs (((D.right x).map w y ⋙ postcomp _ ev).Linear k)
  let E := (toPairing ev w).asEquivalence
  refine ⟨fun h₁ => ⟨isFiniteSemisimple_of_isEquivalence E.functor h₁.1, fun f =>
    hasAdjoints_of_iso ((toPairing ev w).objObjPreimageIso f) ((hasAdjoints_map (D.right x)
      (h₁.2 _)).comp he)⟩, fun h₁ =>
    ⟨isFiniteSemisimple_of_isEquivalence E.inverse h₁.1, fun f => ?_⟩⟩
  have e : Nonempty (((D.left y).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc y x y).symm ≫ ((D.right y).map _ _).obj ev ≅
        eqToHom ((D.tensor_unit y).trans (D.unit_tensor y).symm)) := by
    rw [← ArrowClasses.cls_eq_iff]
    simpa only [ArrowClasses.cls_comp, ArrowClasses.cls_eqToHom, one_mul, ArrowClasses.map_cls]
      using h.2
  exact hasAdjoints_of_iso (unitIsoApp e.some f) (((hasAdjoints_eqToHom _).comp
    ((hasAdjoints_map _ hc).comp (hasAdjoints_eqToHom _))).comp
      ((hasAdjoints_map _ (h₁.2 _)).comp (hasAdjoints_eqToHom _)))

/-- The same with the dual on the other side. -/
theorem isLocallyFinite_iff_unit' (h : IsAdjointPair x y) (w : D.hom i j) :
    IsLocallyFinite w x ↔ IsLocallyFinite (D.tensor y w) (D.unit j) := by
  obtain ⟨ev, coev, h, h'⟩ := h
  exact isLocallyFinite_iff_unit (D := GrayCategories.reverse D) (x := y) (y := x)
    ⟨ev, coev, ⟨h.2, h.1⟩, h'⟩ w

/-- Products through an object have locally finite 1-morphisms if its endomorphisms do. -/
theorem isLocallyFinite_of_endomorphisms (hD : ∀ {i j : ι} (x : D.hom i j),
      (∃ y, IsAdjointPair x y) ∧ ∃ y, IsAdjointPair y x) {o : ι}
    (h : ∀ r s : D.hom o o, IsLocallyFinite r s) (y : D.hom i o) (y' : D.hom o j) (t : D.hom i j) :
    IsLocallyFinite (D.tensor y y') t := by
  obtain ⟨x, hx⟩ := (hD t).2
  obtain ⟨z, hz⟩ := (hD y).2
  obtain ⟨x', hx'⟩ := (hD z).2
  rw [isLocallyFinite_iff_unit hx, D.tensor_assoc, ← isLocallyFinite_iff_unit' hz,
    isLocallyFinite_iff_unit hx']
  exact h _ _

/-- **Linear Gray categories whose objects are images or products through one object** have duals
and adjoints and are locally finite semisimple if the source of the images and the endomorphisms of
the object are. -/
theorem isLocallyFinite_of_products {R : LinearGrayCat.{w, u} k ι} (Ψ : R ⟶ D)
    (hΨ : ∀ i j x y, ((Ψ.fn i j).map x y).IsEquivalence) (hR : R.HasDuals)
    (hR' : ∀ {i j} (x y : R.hom i j), IsLocallyFinite x y) {o : ι}
    (ho : ∀ r : D.hom o o, (∃ s, D.IsDualPair r s) ∧ ∃ s, D.IsDualPair s r)
    (ho' : ∀ r s : D.hom o o, IsLocallyFinite r s)
    (hD : ∀ {i j} (x : D.hom i j), (∃ a, Ψ.obj i j a = x) ∨ ∃ (a : R.hom i o) (r : D.hom o o)
      (b : R.hom o j), D.tensor (Ψ.obj i o a) (D.tensor r (Ψ.obj o j b)) = x) :
    D.HasDuals ∧ ∀ {i j} (x y : D.hom i j), IsLocallyFinite x y := by
  have h₁ {i j} (a b : R.hom i j) {x y : D.hom i j} (hx : Ψ.obj i j a = x) (hy : Ψ.obj i j b = y) :
      IsLocallyFinite x y := by
    subst hx hy
    have := hΨ i j a b
    exact (hR' a b).map (Ψ.fn i j)
  have h₂ {i j} {a : R.hom i j} {b : R.hom j i} (h : R.IsDualPair a b) :
      IsAdjointPair (Ψ.obj i j a) (Ψ.obj j i b) := by
    obtain ⟨ev, coev, h⟩ := ArrowClasses.isDualPair_iff.1 (isDualPair_map Ψ h)
    exact ⟨ev, coev, h, (h₁ _ _ (Ψ.obj_tensor b a) (Ψ.obj_unit j)).2 ev,
      (h₁ _ _ (Ψ.obj_unit i) (Ψ.obj_tensor a b)).2 coev⟩
  have h₃ {r s : D.hom o o} (h : D.IsDualPair r s) : IsAdjointPair r s := by
    obtain ⟨ev, coev, h⟩ := ArrowClasses.isDualPair_iff.1 h
    exact ⟨ev, coev, h, (ho' _ _).2 ev, (ho' _ _).2 coev⟩
  have h₄ {i j} (x : D.hom i j) : (∃ y, IsAdjointPair x y) ∧ ∃ y, IsAdjointPair y x := by
    obtain ⟨a, rfl⟩ | ⟨a, r, b, rfl⟩ := hD x
    · obtain ⟨⟨y, hy⟩, z, hz⟩ := hR a
      exact ⟨⟨_, h₂ hy⟩, _, h₂ hz⟩
    · obtain ⟨⟨y, hy⟩, z, hz⟩ := hR a
      obtain ⟨⟨y', hy'⟩, z', hz'⟩ := hR b
      obtain ⟨⟨s, hs⟩, t, ht⟩ := ho r
      exact ⟨⟨_, (h₂ hy).tensor ((h₃ hs).tensor (h₂ hy'))⟩, _,
        (((h₂ hz').tensor (h₃ ht)).tensor (h₂ hz))⟩
  refine ⟨fun x => ?_, fun {i j} x y => ?_⟩
  · exact ⟨(h₄ x).1.imp fun _ h => h.isDualPair, (h₄ x).2.imp fun _ h => h.isDualPair⟩
  · obtain ⟨a, ha⟩ | ⟨a, r, b, rfl⟩ := hD x
    · obtain ⟨z, hz⟩ := (h₄ y).2
      rw [isLocallyFinite_iff_unit hz]
      obtain ⟨b, hb⟩ | ⟨b, r, c, rfl⟩ := hD z
      · exact h₁ _ _ ((Ψ.obj_tensor a b).trans (congrArg₂ D.tensor ha hb)) (Ψ.obj_unit i)
      · rw [← D.tensor_assoc]
        exact isLocallyFinite_of_endomorphisms h₄ ho' _ _ _
    · exact isLocallyFinite_of_endomorphisms h₄ ho' _ _ _

end FurtherProofs.MultifusionClassification
