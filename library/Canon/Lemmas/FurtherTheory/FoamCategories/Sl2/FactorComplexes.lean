/-
The complexes of the factors of a composite and of parts of a composite.
-/
import Canon.Lemmas.FoamCategories.Complexes.InvertibleComplex
import Canon.Lemmas.FoamCategories.Complexes.RightUnit
import Canon.Lemmas.FoamCategories.Sl2.CompositeCube

/-!
# The complexes of factors

The complex of a crossing, unless both labels are `1`, is the rung that exchanges the labels, in
degree `0`. The complex of a composite is the horizontal composite of those of its parts.

* `FurtherTheory.SkewHowe.nonempty_crossing_iso_rung`,
  `FurtherTheory.SkewHowe.nonempty_crossing_iso_nil`: crossings of uprights not both labelled `1`.
* `FurtherTheory.SkewHowe.nonempty_wordComplex_append`: parts of a composite.
-/

open CategoryTheory Bicategory Limits PresentedBicategory HomologicalComplex
open FoamCat FoamCat.Sl2

noncomputable section

namespace FurtherTheory.SkewHowe

variable {m : ℕ} {ℓ ℓ' μ : Labels m}

/-- A rung in the direction `1` adds its label to the left upright, the opposite one takes it
from there. -/
theorem left_of_rung_act {l : Rung m} (h : l.act (some ℓ) = some ℓ') :
    (ℓ' l.step.left : ℤ) = ℓ l.step.left + l.step.1 * l.label := by
  rw [Rung.act] at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  have hne := l.step.source_ne_target
  rcases Int.units_eq_one_or l.step.1 with he | he
  · have ht : l.step.target = l.step.left := by simp [Step.target, he]
    rw [← ht]
    simp [he]
  · have hs : l.step.source = l.step.left := by simp [Step.source, he]
    rw [← hs, Function.update_of_ne hne]
    simp only [Function.update_self, he]
    push_cast [Nat.cast_sub hc.1]
    ring

/-- A rung at a node is determined by what it does to a sequence of labels. -/
theorem rung_eq_of_act {l l' : Rung m} (hn : l.step.2 = l'.step.2) (h : l.act (some ℓ) = some ℓ')
    (h' : l'.act (some ℓ) = some ℓ') : l = l' := by
  have hl := left_of_rung_act h
  have hl' := left_of_rung_act h'
  rw [show l'.step.left = l.step.left from Fin.ext (by simp [Step.left, hn])] at hl'
  rcases l with ⟨e, i⟩ | ⟨e, i⟩ <;> rcases l' with ⟨e', i'⟩ | ⟨e', i'⟩ <;>
    obtain rfl : i = i' := hn <;>
    rcases Int.units_eq_one_or e with rfl | rfl <;> rcases Int.units_eq_one_or e' with rfl | rfl <;>
    first
      | rfl
      | (simp [Rung.step, Rung.label] at hl hl'; omega)

/-- A rung changes the sequence of labels. -/
theorem rung_act_ne {l : Rung m} (h : l.act (some ℓ) = some ℓ) : False := by
  have hl := left_of_rung_act h
  rcases l with ⟨e, i⟩ | ⟨e, i⟩ <;> rcases Int.units_eq_one_or e with rfl | rfl <;>
    simp [Rung.step, Rung.label] at hl

/-- **A crossing whose labels a rung exchanges is this rung**, in degree `0`, whatever its sign. -/
theorem nonempty_crossing_iso_rung (a : Step m)
    (h : (Letter.crossing a).act (some ℓ) = some ℓ') {l : Rung m} (hn : l.step.2 = a.2)
    (hl : wordAct Rung.act [l] (some ℓ) = some ℓ')
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ'))] :
    Nonempty ((Letter.crossing a).complex h ≅
      (single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web [l] 0 hl)) := by
  have h11 : ¬BothOne ℓ a.2 := fun h11 => by
    obtain rfl : ℓ = ℓ' :=
      Option.some.inj ((crossing_act_eq_self (a := a) h11.2 h11.1).symm.trans h)
    exact rung_act_ne hl
  obtain ⟨w, hw, hlen, hnode, e⟩ := nonempty_crossing_iso_single a h h11
  rcases w with _ | ⟨l', _ | ⟨l'', w⟩⟩
  · obtain rfl : ℓ = ℓ' := Option.some.inj hw
    exact (rung_act_ne hl).elim
  · obtain rfl : l' = l := rung_eq_of_act ((hnode l' (by simp)).trans hn.symm) hw hl
    exact e
  · simp at hlen

/-- **A crossing of two uprights labelled `0`, or `2`, is the identity web**, in degree `0`,
whatever its sign. -/
theorem nonempty_crossing_iso_nil (a : Step m)
    (h : (Letter.crossing a).act (some ℓ) = some ℓ) (h1 : ℓ a.left ≠ 1)
    [HasZeroObject (FoamZero.obj m (some ℓ) ⟶ FoamZero.obj m (some ℓ))] :
    Nonempty ((Letter.crossing a).complex h ≅
      (single _ (ComplexShape.up ℤ) 0).obj (FoamZero.web [] 0 rfl)) := by
  obtain ⟨w, hw, hlen, -, e⟩ := nonempty_crossing_iso_single a h fun h11 => h1 h11.2
  rcases w with _ | ⟨l, _ | ⟨l', w⟩⟩
  · exact e
  · exact (rung_act_ne hw).elim
  · simp at hlen

/-- The complex of one factor is the complex of the factor. -/
theorem nonempty_wordComplex_single (L : Letter m) (h : L.act (some ℓ) = some ℓ') :
    Nonempty ((wordComplex [L] h).1 ≅ L.complex h) :=
  ⟨hcompComplexLeftUnitor _⟩

/-- Isomorphic factors give isomorphic horizontal composites. -/
def hcompComplexIsoLeft {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c : B}
    {K K' : BoundedHomComplex a b} (e : K.1 ≅ K'.1) (L : BoundedHomComplex b c) :
    (hcompComplex K L).1 ≅ (hcompComplex K' L).1 where
  hom := hcompComplexMap e.hom (𝟙 L.1)
  inv := hcompComplexMap e.inv (𝟙 L.1)
  hom_inv_id := by rw [← hcompComplexMap_comp, e.hom_inv_id, Category.comp_id, hcompComplexMap_id]
  inv_hom_id := by rw [← hcompComplexMap_comp, e.inv_hom_id, Category.comp_id, hcompComplexMap_id]

/-- **The complex of a composite of two composites is the horizontal composite.** -/
theorem nonempty_wordComplex_append {v : List (Letter m)}
    (hv : wordAct Letter.act v (some ℓ) = some μ) :
    ∀ {w : List (Letter m)} {ν : Labels m} (hw : wordAct Letter.act w (some μ) = some ν)
      (hwv : wordAct Letter.act (w ++ v) (some ℓ) = some ν),
      Nonempty ((wordComplex (w ++ v) hwv).1 ≅
        (hcompComplex (wordComplex v hv) (wordComplex w hw)).1)
  | [], ν, hw, hwv => by
    obtain rfl := Option.some.inj hw
    exact ⟨(hcompComplexRightUnitor _).symm⟩
  | L :: w, ν, hw, hwv => by
    obtain ⟨ξ, hξ⟩ : ∃ ξ, wordAct Letter.act w (some μ) = some ξ := by
      rcases h : wordAct Letter.act w (some μ) with _ | ξ
      · rw [wordAct_cons, h] at hw
        cases L <;> simp [Letter.act] at hw
      · exact ⟨ξ, rfl⟩
    have hwv' : wordAct Letter.act (w ++ v) (some ℓ) = some ξ := by
      rw [wordAct_append, hv, hξ]
    have hL : L.act (some ξ) = some ν := by
      rw [← hξ]
      exact hw
    obtain ⟨e⟩ := nonempty_wordComplex_append hv hξ hwv'
    have h₁ : wordComplex (L :: w ++ v) hwv = _ := wordComplex_cons hwv' hL hwv
    have h₂ : wordComplex (L :: w) hw = _ := wordComplex_cons hξ hL hw
    rw [h₁, h₂]
    exact ⟨hcompComplexIsoLeft e _ ≪≫ hcompComplexAssociator _ _ _⟩

end FurtherTheory.SkewHowe
