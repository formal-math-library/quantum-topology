/-
Invertible objects of linear Gray categories.
-/
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Endomorphisms
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Surjective

/-!
# Invertible objects

An object of a linear Gray category is invertible if its evaluation and its coevaluation are
equivalences.  Tensoring with an invertible object is an equivalence, and an object is invertible
if this holds for the endomorphisms of its two ends.

## Main results

* `ArrowClasses.IsDual.isEquivalence_ev`, `ArrowClasses.IsDual.isEquivalence_coev`: objects that act
  by equivalences are invertible.
* `MultifusionClassification.isEquivalence_left_of_invertible`,
  `MultifusionClassification.isEquivalence_right_of_invertible`: invertible objects act by
  equivalences.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

namespace ArrowClasses

section

variable {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F) {a b : B} {f g : a ⟶ b}

/-- Strict 2-functors preserve equivalences. -/
theorem isEquivalence_map (h : Bicategory.IsEquivalence f) :
    Bicategory.IsEquivalence ((Φ.map a b).obj f) := by
  obtain ⟨g, h₁, h₂⟩ := exists_cls_of_isEquivalence h
  refine isEquivalence_of_cls (g := (Φ.map b a).obj g) ?_ ?_
  · rw [← map_cls, ← map_cls, ← map_mul, h₁, map_one]
  · rw [← map_cls, ← map_cls, ← map_mul, h₂, map_one]

/-- A strict 2-functor is injective on classes of 1-morphisms where it is an equivalence. -/
theorem cls_eq_of_map [(Φ.map a b).IsEquivalence] (h : map Φ (cls f) = map Φ (cls g)) :
    cls f = cls g := by
  rw [map_cls, map_cls, cls_eq_iff] at h
  exact cls_eq_iff.2 (h.map (Φ.map a b).preimageIso)

end

variable {x : D.hom i j} {y : D.hom j i} {ev : D.tensor y x ⟶ D.unit j}
  {coev : D.unit i ⟶ D.tensor x y}

/-- The evaluation of an object is an equivalence if tensoring with the object is one on the
endomorphisms of its target. -/
theorem IsDual.isEquivalence_ev (h : IsDual ev coev)
    (hx : ∀ a b : D.hom j j, ((D.left x).map a b).IsEquivalence) :
    Bicategory.IsEquivalence ev := by
  let c : D.tensor x (D.unit j) ⟶ D.tensor x (D.tensor y x) :=
    eqToHom (D.tensor_unit x) ≫ eqToHom (D.unit_tensor x).symm ≫ ((D.right x).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc x y x)
  obtain ⟨s, hs⟩ := (hx (D.unit j) (D.tensor y x)).essSurj.mem_essImage c
  have hs : tensorLeft D x (cls s) = tensorRight D x (cls coev) := by
    rw [map_cls, cls_eq_iff.2 hs]
    simp only [c, cls_comp, cls_eqToHom, one_mul, mul_one, map_cls]
  refine isEquivalence_of_cls (g := s) ?_ ?_
  · have e := interchange D ev s
    simp only [tensorLeft_unit, tensorRight_unit, tensorLeft_tensor, tensorRight_tensor] at e
    rw [e, hs, tensorLeft_tensorRight, ← map_mul, h.2, map_one]
  · rw [← cls_comp, ← cls_id (D.unit j)]
    refine cls_eq_of_map (D.left x) ?_
    rw [cls_comp, cls_id, map_mul, map_one, hs, h.1]

/-- The coevaluation of an object is an equivalence if tensoring with the object is one on the
endomorphisms of its source. -/
theorem IsDual.isEquivalence_coev (h : IsDual ev coev)
    (hx : ∀ a b : D.hom i i, ((D.right x).map a b).IsEquivalence) :
    Bicategory.IsEquivalence coev := by
  let c : D.tensor (D.tensor x y) x ⟶ D.tensor (D.unit i) x :=
    eqToHom (D.tensor_assoc x y x) ≫ ((D.left x).map _ _).obj ev ≫ eqToHom (D.tensor_unit x) ≫
      eqToHom (D.unit_tensor x).symm
  obtain ⟨s, hs⟩ := (hx (D.tensor x y) (D.unit i)).essSurj.mem_essImage c
  have hs : tensorRight D x (cls s) = tensorLeft D x (cls ev) := by
    rw [map_cls, cls_eq_iff.2 hs]
    simp only [c, cls_comp, cls_eqToHom, one_mul, mul_one, map_cls]
  refine isEquivalence_of_cls (g := s) ?_ ?_
  · rw [← cls_comp, ← cls_id (D.unit i)]
    refine cls_eq_of_map (D.right x) ?_
    rw [cls_comp, cls_id, map_mul, map_one, hs, h.1]
  · have e := interchange D s coev
    simp only [tensorLeft_unit, tensorRight_unit, tensorLeft_tensor, tensorRight_tensor] at e
    rw [e, hs, ← tensorLeft_tensorRight, ← map_mul, h.2, map_one]

end ArrowClasses

namespace MultifusionClassification

open ArrowClasses (isEquivalence_map)
open CoherentSections (isEquivalence_precomp isEquivalence_postcomp)
open GrayCategories (reverse)

variable {x : D.hom i j}

/-- Tensoring with equivalent objects is an equivalence for both or neither. -/
theorem isEquivalence_left_map_of_equivalence {x' : D.hom i j} {f : x ⟶ x'}
    (hf : Bicategory.IsEquivalence f) (a b : D.hom j l) [((D.left x').map a b).IsEquivalence] :
    ((D.left x).map a b).IsEquivalence := by
  have := isEquivalence_precomp (isEquivalence_map (D.right a) hf) (D.tensor x' b)
  have := isEquivalence_postcomp (isEquivalence_map (D.right b) hf) (D.tensor x a)
  let e : (D.left x').map a b ⋙ precomp _ (((D.right a).map x x').obj f) ≅
      (D.left x).map a b ⋙ postcomp _ (((D.right b).map x x').obj f) :=
    NatIso.ofComponents (D.interchange f) fun θ => D.interchange_natural_right f θ
  have := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_right _ (postcomp _ (((D.right b).map x x').obj f))

variable {y : D.hom j i} {ev : D.tensor y x ⟶ D.unit j} (h : Bicategory.IsEquivalence ev)
  {coev : D.unit i ⟶ D.tensor x y} (h' : Bicategory.IsEquivalence coev)

include h h'

/-- **Invertible objects act by equivalences** from the left. -/
theorem isEquivalence_left_of_invertible : (D.left (l := l) x).IsEquivalence := by
  obtain ⟨r, ⟨e₁⟩, ⟨e₂⟩⟩ := h'
  have hr : Bicategory.IsEquivalence r := ⟨coev, ⟨e₂.symm⟩, ⟨e₁.symm⟩⟩
  refine ⟨fun a b => ?_, fun c => ⟨D.tensor y c, ?_⟩⟩
  · have h₁ : ((D.left x).map a b ⋙ (D.left y).map _ _).IsEquivalence := by
      have := (isEquivalence_left_unit D).1 a b
      have := isEquivalence_left_map_of_equivalence h a b
      exact isEquivalence_of_heq (D.tensor_assoc y x a) (D.tensor_assoc y x b)
        (D.left_tensor y x a b).symm
    have h₂ (a b : D.hom i l) : ((D.left y).map a b ⋙ (D.left x).map _ _).IsEquivalence := by
      have := (isEquivalence_left_unit D).1 a b
      have := isEquivalence_left_map_of_equivalence hr a b
      exact isEquivalence_of_heq (D.tensor_assoc x y a) (D.tensor_assoc x y b)
        (D.left_tensor x y a b).symm
    have := h₂ (D.tensor x a) (D.tensor x b)
    exact Functor.isEquivalence_of_comp_comp _ ((D.left y).map _ _) ((D.left x).map _ _)
  · obtain ⟨s, ⟨η⟩, ⟨ε⟩⟩ := isEquivalence_map (D.right c) hr
    have e : Nonempty (Bicategory.Equivalence (D.tensor (D.tensor x y) c) _) :=
      ⟨.mkOfAdjointifyCounit η ε⟩
    rwa [D.unit_tensor, D.tensor_assoc] at e

/-- **Invertible objects act by equivalences** from the right. -/
theorem isEquivalence_right_of_invertible : (D.right (i := l) x).IsEquivalence := by
  obtain ⟨r, ⟨e₁⟩, ⟨e₂⟩⟩ := h
  obtain ⟨s, ⟨e₃⟩, ⟨e₄⟩⟩ := h'
  exact isEquivalence_left_of_invertible (D := reverse D) (x := x) (y := y) (ev := s)
    ⟨coev, ⟨e₄.symm⟩, ⟨e₃.symm⟩⟩ (coev := r) ⟨ev, ⟨e₂.symm⟩, ⟨e₁.symm⟩⟩

end MultifusionClassification

end FurtherProofs
