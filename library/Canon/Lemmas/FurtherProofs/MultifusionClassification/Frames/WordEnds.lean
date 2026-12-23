/-
Words of 2-morphisms with their ends and their images.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Lifts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.FunctorWords

/-!
# Words that are 2-morphisms

In the universal monoid of the 2-morphisms of a linear Gray category, words whose ends fit together
are 2-morphisms, and strict functors carry them to words of the same form.  So a law holds for some
data if it holds for their images under a faithful functor.

## Main definitions

* `IsOver F p q x x'`: the element `x` is a 2-morphism from `p` to `q` with image `x'`.

## Main results

* `IsOver.map_eq`, `IsOver.eq_of_map`: equal 2-morphisms have equal images, and conversely.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)

section

variable {B : Type*} [Bicategory B] [Strict B] {p q r : Quiver.Total B}

/-- Composition of 1-morphisms is associative. -/
theorem hcomp_assoc (h : p.right = q.left) (h' : q.right = r.left) :
    hcomp (hcomp p q) r = hcomp p (hcomp q r) := by
  obtain ⟨a, b, p⟩ := p
  obtain ⟨b', c, q⟩ := q
  obtain ⟨c', d, r⟩ := r
  cases h; cases h'
  simp only [← arr_comp_eq, Strict.assoc]

/-- Composing with an identity changes nothing. -/
theorem id_hcomp {a : B} (h : a = p.left) : hcomp (idArr a) p = p := by
  subst h
  exact (arr_comp_eq (𝟙 p.left) p.hom).symm.trans (congrArg arr (Strict.id_comp p.hom))

end

variable {k : Type w} [Field k]

section

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)

/-- The element `x` is a 2-morphism from `p` to `q` with image `x'`. -/
def IsOver (p q : Quiver.Total B) (x : Cells B) (x' : Cells C) : Prop :=
  ∃ c : Cell B, arr c.dom = p ∧ arr c.cod = q ∧ Cells.cell c.hom = x ∧ mapFun F x = x'

namespace IsOver

variable {F} {p q q' r : Quiver.Total B} {x y : Cells B} {x' y' : Cells C}

theorem congr {p' : Quiver.Total B} (h : IsOver F p q x x') (e : p = p') (e' : q = q') :
    IsOver F p' q' x x' :=
  e ▸ e' ▸ h

/-- Equal 2-morphisms have equal images. -/
theorem map_eq (h : IsOver F p q x x') (h' : IsOver F p q y y') (e : x = y) : x' = y' := by
  obtain ⟨-, -, -, -, rfl⟩ := h
  obtain ⟨-, -, -, -, rfl⟩ := h'
  rw [e]

/-- 2-morphisms with equal images are equal if the functor is faithful. -/
theorem eq_of_map (hF : ∀ x y, (F.map x y).IsEquivalence) (h : IsOver F p q x x')
    (h' : IsOver F p q y y') (e : x' = y') : x = y := by
  obtain ⟨⟨a, b, p, q, θ⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨⟨a', b', p', q', η⟩, h, h', rfl, rfl⟩ := h'
  cases h; cases h'
  have := hF a b
  exact congrArg Cells.cell ((F.map a b).map_injective (Cells.cell_injective e))

theorem mul (h : IsOver F p q x x') (e : q = q') (h' : IsOver F q' r y y') :
    IsOver F p r (x * y) (x' * y') := by
  obtain ⟨⟨a, b, p, q, θ⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨⟨a', b', q', r, η⟩, rfl, rfl, rfl, rfl⟩ := h'
  cases e
  exact ⟨cell (θ ≫ η), rfl, rfl, Cells.cell_comp _ _, map_mul _ _ _⟩

theorem left (h : IsOver F p q x x') {r' : Quiver.Total C} (e : mapArr F r = r')
    (hr : r.right = p.left) :
    IsOver F (hcomp r p) (hcomp r q) (left r.hom x) (Cells.left r'.hom x') := by
  obtain ⟨⟨a, b, p, q, θ⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨c, d, r⟩ := r
  cases hr; cases e
  exact ⟨cell (r ◁ θ), arr_comp_eq _ _, arr_comp_eq _ _, (Cells.left_cell _ _).symm,
    Cells.mapFun_left F r θ⟩

theorem right (h : IsOver F p q x x') (hr : p.right = r.left) :
    IsOver F (hcomp p r) (hcomp q r) (right r.hom x) (Cells.right (mapArr F r).hom x') := by
  obtain ⟨⟨a, b, p, q, θ⟩, rfl, rfl, rfl, rfl⟩ := h
  obtain ⟨c, d, r⟩ := r
  cases hr
  exact ⟨cell (θ ▷ r), arr_comp_eq _ _, arr_comp_eq _ _, (Cells.right_cell _ _).symm,
    Cells.mapFun_right F r θ⟩

end IsOver

end

namespace IsOver

variable {ι ι' : Type} {D : LinearGrayCat.{w, u} k ι} {D' : LinearGrayCat.{w, u} k ι'} {f : ι → ι'}
  {Φ : LinearGrayCat.Functor D D' f} {i j l : ι}

theorem tensorLeft {p q : Quiver.Total (D.hom j l)} {x : Cells (D.hom j l)}
    {x' : Cells (D'.hom (f j) (f l))} (h : IsOver (Φ.fn j l) p q x x') (a : D.hom i j) :
    IsOver (Φ.fn i l) (leftArr D a p) (leftArr D a q) (tensorLeft D a x)
      (Cells.tensorLeft D' (Φ.obj i j a) x') := by
  obtain ⟨c, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨leftCell D a c, rfl, rfl, rfl, Cells.mapFun_tensorLeft Φ a _⟩

theorem tensorRight {p q : Quiver.Total (D.hom i j)} {x : Cells (D.hom i j)}
    {x' : Cells (D'.hom (f i) (f j))} (h : IsOver (Φ.fn i j) p q x x') (b : D.hom j l) :
    IsOver (Φ.fn i l) (rightArr D b p) (rightArr D b q) (tensorRight D b x)
      (Cells.tensorRight D' (Φ.obj j l b) x') := by
  obtain ⟨c, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rightCell D b c, rfl, rfl, rfl, Cells.mapFun_tensorRight Φ b _⟩

variable (p : Quiver.Total (D.hom i j)) (q : Quiver.Total (D.hom j l))

theorem cross : IsOver (Φ.fn i l) (hcomp (rightArr D q.left p) (leftArr D p.right q))
    (hcomp (leftArr D p.left q) (rightArr D q.right p)) (Cells.cross D p.hom q.hom)
      (Cells.cross D' (mapArr (Φ.fn i j) p).hom (mapArr (Φ.fn j l) q).hom) :=
  ⟨MultifusionClassification.cross D p q, arr_dom_cross D p q, arr_cod_cross D p q, rfl,
    Cells.mapFun_cross Φ _ _⟩

theorem crossInv : IsOver (Φ.fn i l) (hcomp (leftArr D p.left q) (rightArr D q.right p))
    (hcomp (rightArr D q.left p) (leftArr D p.right q)) (Cells.crossInv D p.hom q.hom)
      (Cells.crossInv D' (mapArr (Φ.fn i j) p).hom (mapArr (Φ.fn j l) q).hom) :=
  ⟨MultifusionClassification.crossInv D p q, arr_cod_cross D p q, arr_dom_cross D p q, rfl,
    Cells.mapFun_crossInv Φ _ _⟩

end IsOver

section Ends

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}

section

variable {a : D.hom i j} {p q : Quiver.Total (D.hom j l)} {r : Quiver.Total (D.hom i l)}

theorem left_leftArr : (leftArr D a p).left = D.tensor a p.left := rfl

theorem right_leftArr : (leftArr D a p).right = D.tensor a p.right := rfl

/-- Tensoring composites on the left. -/
theorem hcomp_leftArr (h : p.right = q.left) (h' : D.tensor a q.right = r.left) :
    hcomp (leftArr D a (hcomp p q)) r = hcomp (leftArr D a p) (hcomp (leftArr D a q) r) :=
  (congrArg (hcomp · r) (leftArr_hcomp_of D a h)).trans (hcomp_assoc (congrArg (D.tensor a) h) h')

end

variable {b : D.hom j l} {p q : Quiver.Total (D.hom i j)} {r : Quiver.Total (D.hom i l)}

theorem left_rightArr : (rightArr D b p).left = D.tensor p.left b := rfl

theorem right_rightArr : (rightArr D b p).right = D.tensor p.right b := rfl

/-- Tensoring composites on the right. -/
theorem hcomp_rightArr (h : p.right = q.left) (h' : D.tensor q.right b = r.left) :
    hcomp (rightArr D b (hcomp p q)) r = hcomp (rightArr D b p) (hcomp (rightArr D b q) r) :=
  (congrArg (hcomp · r) (rightArr_hcomp_of D b h)).trans
    (hcomp_assoc (congrArg (D.tensor · b) h) h')

end Ends

end FurtherProofs.MultifusionClassification
