import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Universal
import Canon.Lemmas.FurtherProofs.UniversalMonoid.Basic
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential
import Canon.Lemmas.StatementNotions.HomotopyOneCategory
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence

/-!
# Words of isomorphism classes of 1-morphisms

The isomorphism classes of the 1-morphisms of a bicategory are elements of one monoid, in which
equalities of their ends need not be mentioned. Products with objects of a linear Gray category act
on these monoids, and dual pairs of objects are equations in them.

## Main definitions

* `ArrowClasses B`: the monoid; `ArrowClasses.cls f`: the element of a 1-morphism.
* `ArrowClasses.tensorLeft D a`, `ArrowClasses.tensorRight D b`: products with an object.
* `ArrowClasses.IsDual ev coev`: the zigzags of `ev` and `coev` are trivial.

## Main results

* `ArrowClasses.IsDual.isEquivalence`: a 1-morphism between duals is an equivalence if the
  evaluations correspond along an equivalence.
* `ArrowClasses.exists_isDual_of_values`: dual pairs are detected by functors that together detect
  equivalences.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion StatementNotions HomotopyOneCategory
open ShortProofs.WeakEquivalence (toPseudofunctor)

namespace FurtherProofs

/-- The universal monoid of the isomorphism classes of 1-morphisms of a bicategory. -/
abbrev ArrowClasses (B : Type u) [Bicategory.{w, v} B] := UniversalMonoid (HomotopyOneCategory B)

namespace ArrowClasses

open GrayCategories (arr)

section

variable {B : Type u} [Bicategory.{w, v} B] {a b c a' b' : B}

/-- The element of a 1-morphism. -/
def cls (f : a ⟶ b) : ArrowClasses B := UniversalMonoid.word (homMk f)

theorem cls_comp (f : a ⟶ b) (g : b ⟶ c) : cls (f ≫ g) = cls f * cls g :=
  UniversalMonoid.word_comp (homMk f) (homMk g)

theorem cls_id (a : B) : cls (𝟙 a) = 1 :=
  UniversalMonoid.word_id (⟨a⟩ : HomotopyOneCategory B)

theorem cls_eqToHom (h : a = b) : cls (eqToHom h) = 1 := by
  subst h; exact cls_id a

/-- Parallel 1-morphisms have the same element when they are isomorphic. -/
theorem cls_eq_iff {f g : a ⟶ b} : cls f = cls g ↔ Nonempty (f ≅ g) :=
  UniversalMonoid.word_inj.trans homMk_eq_iff

theorem cls_arr {f : a ⟶ b} {f' : a' ⟶ b'} (h : arr f = arr f') : cls f = cls f' := by
  obtain ⟨rfl, rfl, h, -⟩ := GrayCategories.cell_eq_iff.1 h
  rw [eq_of_heq h]

theorem hom_ext {M : Type*} [Monoid M] {φ ψ : ArrowClasses B →* M}
    (h : ∀ {a b : B} (f : a ⟶ b), φ (cls f) = ψ (cls f)) : φ = ψ :=
  UniversalMonoid.hom_ext fun η => Quotient.inductionOn η fun f => h f

/-- A 1-morphism is an equivalence when its element is invertible by one of a 1-morphism. -/
theorem isEquivalence_of_cls {f : a ⟶ b} {g : b ⟶ a} (h : cls f * cls g = 1)
    (h' : cls g * cls f = 1) : Bicategory.IsEquivalence f := by
  rw [← cls_comp, ← cls_id a, cls_eq_iff] at h
  rw [← cls_comp, ← cls_id b, cls_eq_iff] at h'
  exact ⟨g, h.map Iso.symm, h'⟩

theorem exists_cls_of_isEquivalence {f : a ⟶ b} (h : Bicategory.IsEquivalence f) :
    ∃ g : b ⟶ a, cls f * cls g = 1 ∧ cls g * cls f = 1 := by
  obtain ⟨g, h₁, h₂⟩ := h
  refine ⟨g, ?_, ?_⟩
  · rw [← cls_comp, ← cls_id a, cls_eq_iff]; exact h₁.map Iso.symm
  · rw [← cls_comp, ← cls_id b, cls_eq_iff]; exact h₂

end

/-- An equality of objects as an adjunction. -/
def eqToHomAdjunction {B : Type u} [Bicategory.{w, v} B] {a b : B} (h : a = b) :
    eqToHom h ⊣ eqToHom h.symm := by
  subst h; exact Bicategory.Adjunction.id a

/-- Adjoints of trivial 1-morphisms are trivial. -/
theorem cls_eq_one_iff_of_adjunction {B : Type u} [Bicategory.{w, v} B] {a : B} {f g : a ⟶ a}
    (adj : f ⊣ g) : cls f = 1 ↔ cls g = 1 := by
  rw [← cls_id a, cls_eq_iff, cls_eq_iff]
  exact ⟨fun ⟨e⟩ => ⟨Bicategory.conjugateIsoEquiv adj (Bicategory.Adjunction.id a) e.symm⟩,
    fun ⟨e⟩ => ⟨((Bicategory.conjugateIsoEquiv adj (Bicategory.Adjunction.id a)).symm e).symm⟩⟩

variable {k : Type w} [Field k]

section

variable {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)

/-- The action of a strict 2-functor. -/
abbrev map : ArrowClasses B →* ArrowClasses C :=
  UniversalMonoid.map (HomotopyOneCategory.map (toPseudofunctor Φ))

theorem map_cls {a b : B} (f : a ⟶ b) : map Φ (cls f) = cls ((Φ.map a b).obj f) := rfl

end

variable {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- Tensoring on the left with an object. -/
abbrev tensorLeft (a : D.hom i j) : ArrowClasses (D.hom j l) →* ArrowClasses (D.hom i l) :=
  map (D.left a)

/-- Tensoring on the right with an object. -/
abbrev tensorRight (b : D.hom j l) : ArrowClasses (D.hom i j) →* ArrowClasses (D.hom i l) :=
  map (D.right b)

/-- Tensoring on the left is associative. -/
theorem tensorLeft_tensor (a : D.hom i j) (b : D.hom j l) (s : ArrowClasses (D.hom l m)) :
    tensorLeft D (D.tensor a b) s = tensorLeft D a (tensorLeft D b s) :=
  DFunLike.congr_fun (hom_ext (φ := tensorLeft D (D.tensor a b))
    (ψ := (tensorLeft D a).comp (tensorLeft D b))
    fun f => cls_arr (GrayCategories.arr_left_tensor D a b f).symm) s

/-- Tensoring on the right is associative. -/
theorem tensorRight_tensor (a : D.hom j l) (b : D.hom l m) (s : ArrowClasses (D.hom i j)) :
    tensorRight D (D.tensor a b) s = tensorRight D b (tensorRight D a s) :=
  DFunLike.congr_fun (hom_ext (φ := tensorRight D (D.tensor a b))
    (ψ := (tensorRight D b).comp (tensorRight D a))
    fun f => cls_arr (GrayCategories.arr_right_tensor D a b f).symm) s

/-- Tensoring on the left commutes with tensoring on the right. -/
theorem tensorLeft_tensorRight (a : D.hom i j) (b : D.hom l m) (s : ArrowClasses (D.hom j l)) :
    tensorLeft D a (tensorRight D b s) = tensorRight D b (tensorLeft D a s) :=
  DFunLike.congr_fun (hom_ext (φ := (tensorLeft D a).comp (tensorRight D b))
    (ψ := (tensorRight D b).comp (tensorLeft D a))
    fun f => cls_arr (GrayCategories.arr_left_right D a b f)) s

/-- Tensoring on the left with a unit changes nothing. -/
theorem tensorLeft_unit (s : ArrowClasses (D.hom i j)) : tensorLeft D (D.unit i) s = s := by
  refine DFunLike.congr_fun (hom_ext (φ := tensorLeft D (D.unit i)) (ψ := MonoidHom.id _)
    fun {a b} f => cls_arr ?_) s
  have h := GrayCategories.cell_functor (D.unit_tensor a) (D.unit_tensor b) (D.left_unit a b) (𝟙 f)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h

/-- Tensoring on the right with a unit changes nothing. -/
theorem tensorRight_unit (s : ArrowClasses (D.hom i j)) : tensorRight D (D.unit j) s = s := by
  refine DFunLike.congr_fun (hom_ext (φ := tensorRight D (D.unit j)) (ψ := MonoidHom.id _)
    fun {a b} f => cls_arr ?_) s
  have h := GrayCategories.cell_functor (D.tensor_unit a) (D.tensor_unit b) (D.right_unit a b) (𝟙 f)
  rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h

/-- The interchange of two 1-morphisms is an equation. -/
theorem interchange {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    tensorRight D b (cls f) * tensorLeft D a' (cls g) =
      tensorLeft D a (cls g) * tensorRight D b' (cls f) := by
  rw [map_cls, map_cls, map_cls, map_cls, ← cls_comp, ← cls_comp, cls_eq_iff]
  exact ⟨D.interchange f g⟩

section Duals

variable {D} {x x' : D.hom i j} {y y' : D.hom j i}

/-- The two zigzags of a dual pair. -/
def IsDual (ev : D.tensor y x ⟶ D.unit j) (coev : D.unit i ⟶ D.tensor x y) : Prop :=
  tensorRight D x (cls coev) * tensorLeft D x (cls ev) = 1 ∧
    tensorLeft D y (cls coev) * tensorRight D y (cls ev) = 1

theorem isDualPair_iff : D.IsDualPair x y ↔
    ∃ (ev : D.tensor y x ⟶ D.unit j) (coev : D.unit i ⟶ D.tensor x y), IsDual ev coev := by
  refine exists₂_congr fun ev coev => and_congr ?_ ?_
  all_goals
    rw [← cls_eq_iff]
    simp only [cls_comp, cls_eqToHom, one_mul, mul_one, cls_id, map_cls]

/-- A zigzag is idempotent if the other one is trivial. -/
theorem zigzag_mul_zigzag (ev : D.tensor y x ⟶ D.unit j) (coev : D.unit i ⟶ D.tensor x y)
    (h : tensorRight D x (cls coev) * tensorLeft D x (cls ev) = 1) :
    tensorLeft D y (cls coev) * tensorRight D y (cls ev) *
        (tensorLeft D y (cls coev) * tensorRight D y (cls ev)) =
      tensorLeft D y (cls coev) * tensorRight D y (cls ev) := by
  have h₁ := interchange D coev coev
  have h₂ := interchange D ev ev
  have h₃ := interchange D ev (((D.left y).map _ _).obj coev)
  rw [← map_cls] at h₃
  simp only [tensorLeft_tensor, tensorRight_tensor, tensorLeft_unit, tensorRight_unit] at h₁ h₂ h₃
  have h₄ := congrArg (fun t => tensorRight D y (tensorLeft D y t)) h
  simp only [map_mul, map_one, tensorLeft_tensorRight] at h₄
  calc
    _ = tensorLeft D y (cls coev) * (tensorRight D y (cls ev) * tensorLeft D y (cls coev)) *
        tensorRight D y (cls ev) := by simp only [mul_assoc]
    _ = tensorLeft D y (cls coev * tensorLeft D x (tensorLeft D y (cls coev))) *
        tensorRight D y (tensorRight D x (tensorRight D y (cls ev)) * cls ev) := by
      rw [h₃, map_mul, map_mul]; simp only [mul_assoc]
    _ = tensorLeft D y (cls coev) * (tensorLeft D y (tensorRight D y (tensorRight D x (cls coev))) *
        tensorRight D y (tensorLeft D y (tensorLeft D x (cls ev)))) * tensorRight D y (cls ev) := by
      rw [h₁, h₂, map_mul, map_mul]; simp only [mul_assoc]
    _ = _ := by
      rw [tensorLeft_tensorRight, tensorLeft_tensorRight, h₄, mul_one]

/-- A 1-morphism that is dual to an equivalence is an equivalence. -/
theorem IsDual.isEquivalence {ev : D.tensor y x ⟶ D.unit j} {coev : D.unit i ⟶ D.tensor x y}
    (h : IsDual ev coev) {ev' : D.tensor y' x' ⟶ D.unit j} {coev' : D.unit i ⟶ D.tensor x' y'}
    (h' : IsDual ev' coev') {f : x' ⟶ x} (hf : Bicategory.IsEquivalence f) {n : y' ⟶ y}
    (hn : tensorRight D x' (cls n) * tensorLeft D y (cls f) * cls ev = cls ev') :
    Bicategory.IsEquivalence n := by
  obtain ⟨g, -, hg⟩ := exists_cls_of_isEquivalence hf
  have hg' := congrArg (tensorLeft D y) hg
  let m : y ⟶ y' := eqToHom (D.tensor_unit y).symm ≫
    ((D.left y).map _ _).obj (coev' ≫ ((D.right y').map _ _).obj f) ≫
      eqToHom (D.tensor_assoc y x y').symm ≫ ((D.right y').map _ _).obj ev ≫
        eqToHom (D.unit_tensor y')
  have hm : cls m = tensorLeft D y (cls coev') * tensorRight D y' (tensorLeft D y (cls f)) *
      tensorRight D y' (cls ev) := by
    simp only [m, cls_comp, cls_eqToHom, one_mul, mul_one, ← map_cls, map_mul,
      tensorLeft_tensorRight]
  have e₁ := interchange D n coev'
  simp only [tensorRight_unit, tensorRight_tensor] at e₁
  have e₂ := interchange D (m ≫ n) f
  have e₃ := interchange D (m ≫ n) coev
  have e₄ := interchange D ev ev'
  have e₅ := interchange D f ev'
  simp only [tensorLeft_tensor, tensorRight_tensor, tensorLeft_unit, tensorRight_unit]
    at e₃ e₄ e₅
  refine isEquivalence_of_cls (g := m) ?_ ?_
  · rw [hm, mul_assoc, ← mul_assoc, e₁, mul_assoc, ← map_mul, ← map_mul, ← mul_assoc, hn, h'.2]
  · have h₁ : tensorRight D x' (cls (m ≫ n)) * (tensorLeft D y (cls f) * cls ev) =
        tensorLeft D y (cls f) * cls ev := by
      have e₆ := congrArg (tensorLeft D y) e₅
      have e₇ := congrArg (tensorLeft D y) h'.1
      rw [map_mul, map_mul] at e₆
      rw [map_mul, map_one] at e₇
      rw [cls_comp, map_mul, mul_assoc, ← mul_assoc (tensorRight D x' (cls n)), hn, hm]
      simp only [map_mul, mul_assoc]
      rw [e₄, ← tensorLeft_tensorRight, ← tensorLeft_tensorRight, ← tensorLeft_tensorRight,
        ← mul_assoc (tensorLeft D y (tensorRight D x' (tensorRight D y' (cls f)))), e₆,
        mul_assoc, ← mul_assoc, e₇, one_mul]
    have h₂ : tensorRight D x (cls (m ≫ n)) * cls ev = cls ev := by
      rw [← mul_assoc, e₂, mul_assoc] at h₁
      rw [map_mul, map_one] at hg'
      rw [← one_mul (tensorRight D x (cls (m ≫ n)) * cls ev), ← hg', mul_assoc, h₁, ← mul_assoc,
        hg', one_mul]
    rw [← cls_comp, ← mul_one (cls (m ≫ n)), ← h.2, ← mul_assoc, e₃, mul_assoc, ← map_mul, h₂]

/-- Adjoints of the evaluation and the coevaluation of a dual pair form the reversed pair. -/
theorem isDual_reverse_iff {ev : D.tensor y x ⟶ D.unit j} {coev : D.unit i ⟶ D.tensor x y}
    {ev' : D.unit j ⟶ D.tensor y x} {coev' : D.tensor x y ⟶ D.unit i} (a : ev ⊣ ev')
    (b : coev ⊣ coev') : IsDual ev coev ↔ IsDual coev' ev' := by
  have adj₁ := (eqToHomAdjunction (D.unit_tensor x).symm).comp
    ((MultifusionClassification.mapAdjunction (D.right x) b).comp
      ((eqToHomAdjunction (D.tensor_assoc x y x)).comp
        ((MultifusionClassification.mapAdjunction (D.left x) a).comp
          (eqToHomAdjunction (D.tensor_unit x)))))
  have adj₂ := (eqToHomAdjunction (D.tensor_unit y).symm).comp
    ((MultifusionClassification.mapAdjunction (D.left y) b).comp
      ((eqToHomAdjunction (D.tensor_assoc y x y).symm).comp
        ((MultifusionClassification.mapAdjunction (D.right y) a).comp
          (eqToHomAdjunction (D.unit_tensor y)))))
  have h₁ := cls_eq_one_iff_of_adjunction adj₁
  have h₂ := cls_eq_one_iff_of_adjunction adj₂
  simp only [cls_comp, cls_eqToHom, one_mul, mul_one, ← map_cls] at h₁ h₂
  exact (and_congr h₁ h₂).trans and_comm

/-- The coevaluation of a dual pair is determined by the evaluation. -/
theorem IsDual.cls_eq {ev : D.tensor y x ⟶ D.unit j} {coev coev' : D.unit i ⟶ D.tensor x y}
    (h : IsDual ev coev) (h' : tensorRight D x (cls coev') * tensorLeft D x (cls ev) = 1) :
    cls coev' = cls coev := by
  have h₁ := interchange D coev' coev
  have h₂ := congrArg (tensorLeft D x) h.2
  have h₃ := congrArg (tensorRight D y) h'
  simp only [tensorLeft_tensor, tensorRight_tensor, tensorLeft_unit, tensorRight_unit] at h₁
  rw [map_mul, map_one] at h₂ h₃
  rw [← mul_one (cls coev'), ← h₂, ← mul_assoc, h₁, mul_assoc, tensorLeft_tensorRight, h₃, mul_one]

/-- Comparisons of two objects with the same dual compose. -/
theorem comparison_mul_comparison (ev : D.tensor y x ⟶ D.unit j) (coev : D.unit i ⟶ D.tensor x y)
    (ev' : D.tensor y x' ⟶ D.unit j) (coev' : D.unit i ⟶ D.tensor x' y)
    (h : tensorLeft D y (cls coev') * tensorRight D y (cls ev') = 1) :
    tensorRight D x (cls coev') * tensorLeft D x' (cls ev) *
        (tensorRight D x' (cls coev) * tensorLeft D x (cls ev')) =
      tensorRight D x (cls coev) * tensorLeft D x (cls ev) := by
  have h₁ := interchange D coev coev'
  have h₂ := interchange D ev' ev
  have h₃ := interchange D coev (((D.left x').map _ _).obj ev)
  rw [← map_cls] at h₃
  have h₄ := congrArg (fun t => tensorRight D x (tensorLeft D x t)) h
  simp only [tensorLeft_tensor, tensorRight_tensor, tensorLeft_unit, tensorRight_unit] at h₁ h₂ h₃
  simp only [map_mul, map_one, tensorLeft_tensorRight] at h₄
  calc
    _ = tensorRight D x (cls coev') * (tensorLeft D x' (cls ev) * tensorRight D x' (cls coev)) *
        tensorLeft D x (cls ev') := by simp only [mul_assoc]
    _ = tensorRight D x (cls coev' * tensorRight D y (tensorRight D x' (cls coev))) *
        tensorLeft D x (tensorLeft D y (tensorLeft D x' (cls ev)) * cls ev') := by
      rw [← h₃, map_mul, map_mul]; simp only [mul_assoc]
    _ = tensorRight D x (cls coev) *
        (tensorRight D x (tensorLeft D x (tensorLeft D y (cls coev'))) *
          tensorLeft D x (tensorRight D x (tensorRight D y (cls ev')))) *
        tensorLeft D x (cls ev) := by
      rw [← h₁, ← h₂, map_mul, map_mul]; simp only [mul_assoc]
    _ = _ := by
      rw [tensorLeft_tensorRight, tensorLeft_tensorRight, h₄, mul_one]

/-- Two objects with the same dual are equivalent. -/
theorem IsDual.isEquivalence_comparison {ev : D.tensor y x ⟶ D.unit j}
    {coev : D.unit i ⟶ D.tensor x y} (h : IsDual ev coev) {ev' : D.tensor y x' ⟶ D.unit j}
    {coev' : D.unit i ⟶ D.tensor x' y} (h' : IsDual ev' coev') {f : x ⟶ x'}
    (hf : cls f = tensorRight D x (cls coev') * tensorLeft D x' (cls ev)) :
    Bicategory.IsEquivalence f := by
  let g : x' ⟶ x := eqToHom (D.unit_tensor x').symm ≫ ((D.right x').map _ _).obj coev ≫
    eqToHom (D.tensor_assoc x y x') ≫ ((D.left x).map _ _).obj ev' ≫ eqToHom (D.tensor_unit x)
  have hg : cls g = tensorRight D x' (cls coev) * tensorLeft D x (cls ev') := by
    simp only [g, cls_comp, cls_eqToHom, one_mul, mul_one, ← map_cls]
  refine isEquivalence_of_cls (g := g) ?_ ?_
  · rw [hf, hg, comparison_mul_comparison ev coev ev' coev' h'.2, h.1]
  · rw [hf, hg, comparison_mul_comparison ev' coev' ev coev h.2, h'.1]

section Functor

variable {ι' : Type} {E : LinearGrayCat.{w, u} k ι'} {F : ι → ι'} (Φ : LinearGrayCat.Functor D E F)
  {l : ι}

/-- Strict functors preserve products with objects on the left. -/
theorem map_tensorLeft (a : D.hom i j) (s : ArrowClasses (D.hom j l)) :
    map (Φ.fn i l) (tensorLeft D a s) = tensorLeft E (Φ.obj i j a) (map (Φ.fn j l) s) :=
  DFunLike.congr_fun (hom_ext (φ := (map (Φ.fn i l)).comp (tensorLeft D a))
    (ψ := (tensorLeft E (Φ.obj i j a)).comp (map (Φ.fn j l))) fun f => cls_arr (by
      have h := GrayCategories.cell_fn_left Φ a (𝟙 f)
      simp only [CategoryTheory.Functor.map_id] at h
      exact h)) s

/-- Strict functors preserve products with objects on the right. -/
theorem map_tensorRight (b : D.hom j l) (s : ArrowClasses (D.hom i j)) :
    map (Φ.fn i l) (tensorRight D b s) = tensorRight E (Φ.obj j l b) (map (Φ.fn i j) s) :=
  DFunLike.congr_fun (hom_ext (φ := (map (Φ.fn i l)).comp (tensorRight D b))
    (ψ := (tensorRight E (Φ.obj j l b)).comp (map (Φ.fn i j))) fun f => cls_arr (by
      have h := GrayCategories.cell_fn_right Φ b (𝟙 f)
      simp only [CategoryTheory.Functor.map_id] at h
      exact h)) s

/-- The image of a 1-morphism from a product to a unit. -/
def mapEv (e : D.tensor y x ⟶ D.unit j) :
    E.tensor (Φ.obj j i y) (Φ.obj i j x) ⟶ E.unit (F j) :=
  eqToHom (Φ.obj_tensor y x).symm ≫ ((Φ.fn j j).map _ _).obj e ≫ eqToHom (Φ.obj_unit j)

/-- The image of a 1-morphism from a unit to a product. -/
def mapCoev (c : D.unit i ⟶ D.tensor x y) :
    E.unit (F i) ⟶ E.tensor (Φ.obj i j x) (Φ.obj j i y) :=
  eqToHom (Φ.obj_unit i).symm ≫ ((Φ.fn i i).map _ _).obj c ≫ eqToHom (Φ.obj_tensor x y)

theorem cls_mapEv (e : D.tensor y x ⟶ D.unit j) :
    cls (mapEv Φ e) = ArrowClasses.map (Φ.fn j j) (cls e) := by
  simp only [mapEv, cls_comp, cls_eqToHom, one_mul, mul_one, map_cls]

theorem cls_mapCoev (c : D.unit i ⟶ D.tensor x y) :
    cls (mapCoev Φ c) = ArrowClasses.map (Φ.fn i i) (cls c) := by
  simp only [mapCoev, cls_comp, cls_eqToHom, one_mul, mul_one, map_cls]

/-- Strict functors preserve dual pairs. -/
theorem IsDual.map {ev : D.tensor y x ⟶ D.unit j} {coev : D.unit i ⟶ D.tensor x y}
    (h : IsDual ev coev) : IsDual (mapEv Φ ev) (mapCoev Φ coev) := by
  have h₁ := congrArg (ArrowClasses.map (Φ.fn i j)) h.1
  have h₂ := congrArg (ArrowClasses.map (Φ.fn j i)) h.2
  rw [map_mul, map_one, map_tensorLeft, map_tensorRight, ← cls_mapEv, ← cls_mapCoev] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Strict functors preserve adjunctions between evaluations and coevaluations. -/
def mapAdjunction {e : D.tensor x y ⟶ D.unit i} {c : D.unit i ⟶ D.tensor x y} (adj : c ⊣ e) :
    mapCoev Φ c ⊣ mapEv Φ e := by
  have h := (eqToHomAdjunction (Φ.obj_unit i).symm).comp
    ((MultifusionClassification.mapAdjunction (Φ.fn i i) adj).comp
      (eqToHomAdjunction (Φ.obj_tensor x y)))
  rw [Bicategory.Strict.assoc] at h
  exact h

end Functor

theorem IsDual.congr {ev ev' : D.tensor y x ⟶ D.unit j} {coev : D.unit i ⟶ D.tensor x y}
    (h : IsDual ev coev) (h' : cls ev' = cls ev) : IsDual ev' coev := by
  rwa [IsDual, h']

/-- Dual pairs are detected by strict functors that together detect equivalences, if one evaluation
is given on each side. -/
theorem exists_isDual_of_values {κ : Type*} {E : κ → LinearGrayCat.{w, u} k ι}
    (Φ : ∀ p, LinearGrayCat.Functor D (E p) fun i => i)
    (hΦ : ∀ {i j : ι} {a b : D.hom i j} (f : a ⟶ b),
      (∀ p, Bicategory.IsEquivalence ((((Φ p).fn i j).map a b).obj f)) → Bicategory.IsEquivalence f)
    (hE : ∀ p {i j : ι} {a b : (E p).hom i j} (f : a ⟶ b), Bicategory.HasAdjoints f)
    {e : D.tensor y x ⟶ D.unit j} {e' : D.tensor x' y ⟶ D.unit i} {c : D.unit i ⟶ D.tensor x' y}
    (adj : c ⊣ e') (he : ∀ p, ∃ coev, IsDual (mapEv (Φ p) e) coev)
    (he' : ∀ p, ∃ coev, IsDual (mapEv (Φ p) e') coev) : ∃ coev, IsDual e coev := by
  let b : x ⟶ x' := eqToHom (D.unit_tensor x).symm ≫ ((D.right x).map _ _).obj c ≫
    eqToHom (D.tensor_assoc x' y x) ≫ ((D.left x').map _ _).obj e ≫ eqToHom (D.tensor_unit x')
  have hb : cls b = tensorRight D x (cls c) * tensorLeft D x' (cls e) := by
    simp only [b, cls_comp, cls_eqToHom, one_mul, mul_one, ← map_cls]
  have hb' : Bicategory.IsEquivalence b := hΦ b fun p => by
    obtain ⟨coev, h⟩ := he p
    obtain ⟨coev', h'⟩ := he' p
    obtain ⟨d, ⟨adj'⟩⟩ := (hE p coev').2
    refine h.isEquivalence_comparison ((isDual_reverse_iff adj' (mapAdjunction (Φ p) adj)).2 h') ?_
    rw [← map_cls, hb, map_mul, map_tensorLeft, map_tensorRight, cls_mapEv, cls_mapCoev]
  obtain ⟨a, h₁, h₂⟩ := exists_cls_of_isEquivalence hb'
  let coev : D.unit i ⟶ D.tensor x y := c ≫ ((D.right y).map _ _).obj a
  have hc : cls coev = cls c * tensorRight D y (cls a) := cls_comp _ _
  have h₃ : tensorRight D x (cls coev) * tensorLeft D x (cls e) = 1 := by
    have h := interchange D a e
    simp only [tensorRight_tensor, tensorRight_unit] at h
    rw [hc, map_mul, mul_assoc, h, ← mul_assoc, ← hb, h₁]
  let z : y ⟶ y := eqToHom (D.tensor_unit y).symm ≫ ((D.left y).map _ _).obj coev ≫
    eqToHom (D.tensor_assoc y x y).symm ≫ ((D.right y).map _ _).obj e ≫ eqToHom (D.unit_tensor y)
  have hz : cls z = tensorLeft D y (cls coev) * tensorRight D y (cls e) := by
    simp only [z, cls_comp, cls_eqToHom, one_mul, mul_one, ← map_cls]
  have hz' : Bicategory.IsEquivalence z := hΦ z fun p => by
    obtain ⟨v, h⟩ := he p
    have h₄ := congrArg (ArrowClasses.map ((Φ p).fn i j)) h₃
    rw [map_mul, map_one, map_tensorLeft, map_tensorRight, ← cls_mapEv, ← cls_mapCoev] at h₄
    have h₅ : cls ((((Φ p).fn j i).map y y).obj z) = 1 := by
      rw [← map_cls, hz, map_mul, map_tensorLeft, map_tensorRight, ← cls_mapEv, ← cls_mapCoev,
        h.cls_eq h₄, h.2]
    have h₆ := (mul_one _).trans h₅
    exact isEquivalence_of_cls (g := 𝟙 _) (by rwa [cls_id]) (by rw [cls_id, one_mul, h₅])
  obtain ⟨z', h₄, -⟩ := exists_cls_of_isEquivalence hz'
  refine ⟨coev, h₃, ?_⟩
  have h₅ := zigzag_mul_zigzag e coev h₃
  rw [← hz] at h₅ ⊢
  rw [← mul_one (cls z), ← h₄, ← mul_assoc, h₅, h₄]

end Duals

end ArrowClasses

end FurtherProofs
