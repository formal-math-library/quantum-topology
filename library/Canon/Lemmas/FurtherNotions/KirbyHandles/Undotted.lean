/-
The category of framed tangles without directions and without dots.
-/
import Canon.CategoryTheory.Monoidal.Presented
import Canon.Lemmas.Kirby.Handlebody.Twist

/-!
# Undotted tangles

Framed tangles without directions are presented by crossings, minima and maxima: the relations are
those of a braided category, the two zigzags, and that a curl may change sides.  A diagram of an
undotted tangle is a diagram of a Kirby tangle without dotted unknots.

## Main definitions

* `FurtherNotions.KirbyHandles.Undotted`: the braided category of undotted tangles.
* `FurtherNotions.KirbyHandles.Undotted.minima`, `FurtherNotions.KirbyHandles.Undotted.maxima`: nested
  minima and maxima.
* `FurtherNotions.KirbyHandles.Undotted.toKirby`: the class of Kirby tangles of an undotted tangle.
-/

open CategoryTheory MonoidalCategory
open CategoryTheory.PROB (Word Congr Presented)

namespace FurtherNotions.KirbyHandles

open Kirby

/-- The curl without coherence isomorphisms. -/
theorem curl_eq {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] {A A' : C}
    (η : 𝟙_ C ⟶ A ⊗ A') (e : A ⊗ A' ⟶ 𝟙_ C) :
    Curl.curl η e = (ρ_ A).inv ≫ A ◁ η ≫ (α_ A A A').inv ≫ (β_ A A).hom ▷ A' ≫
      (α_ A A A').hom ≫ A ◁ e ≫ (ρ_ A).hom := by
  rw [Curl.curl]
  monoidal

/-- The turning points of a strand. -/
inductive Turn : ℕ → ℕ → Type
  | cup : Turn 0 2
  | cap : Turn 2 0

/-- The relations between undotted tangles that hold besides those of a braided category. -/
inductive TurnRelation : ∀ a b : ℕ, Word Turn a b → Word Turn a b → Prop
  | zigzag_left : TurnRelation 1 1
      (((Word.op Turn.cup).tensor (.id 1)).comp ((Word.id 1).tensor (.op Turn.cap))) (.id 1)
  | zigzag_right : TurnRelation 1 1
      (((Word.id 1).tensor (.op Turn.cup)).comp ((Word.op Turn.cap).tensor (.id 1))) (.id 1)
  | kink_side : TurnRelation 1 1
      (((Word.id 1).tensor (.op Turn.cup)).comp
        (((Word.braid 1 1).tensor (.id 1)).comp ((Word.id 1).tensor (.op Turn.cap))))
      (((Word.op Turn.cup).tensor (.id 1)).comp
        (((Word.id 1).tensor (.braid 1 1)).comp ((Word.op Turn.cap).tensor (.id 1))))

/-- The braided category of framed tangles without directions. -/
abbrev Undotted : Type :=
  Presented TurnRelation

namespace Undotted

/-- The diagram of a Kirby tangle given by a word in crossings, minima and maxima. -/
def diagram : {a b : ℕ} → Word Turn a b → KirbyDiagram a b
  | _, _, .op .cup => .cup
  | _, _, .op .cap => .cap
  | _, _, .id a => .id a
  | _, _, .comp f g => (diagram f).comp (diagram g)
  | _, _, .tensor f g => (diagram f).tensor (diagram g)
  | _, _, .braid a b => .crossing a b
  | _, _, .braidInv a b => .crossingInv a b

/-- A word that only names its number of strands in another way has the diagram of straight
strands. -/
theorem diagram_cast {a b : ℕ} (h : a = b) :
    diagram (Word.cast h) = KirbyDiagram.strands h := by
  subst h
  rfl

open KirbyDiagram KirbyTangleCat in
/-- A curl may change sides. -/
theorem twoDeformation_kink_side : TwoDeformation
    (((KirbyDiagram.id 1).tensor cup).comp
      (((crossing 1 1).tensor (.id 1)).comp ((KirbyDiagram.id 1).tensor cap))) kinkLeft := by
  refine TwoDeformation.trans (g := bundleKink true 1) ?_ .kink_side
  refine Quotient.exact (s := deformationSetoid _ _) ?_
  have h : bundleTwist true strand =
      strand ◁ cupOne ≫ (β_ strand strand).hom ▷ strand ≫ strand ◁ capOne := by
    rw [bundleTwist, bundleKink, homMk_comp, homMk_comp, homMk_comp, homMk_comp, homMk_strands]
    change (strand ◁ cupAt strand ≫ 𝟙 _) ≫ ((β_ strand strand).hom ▷ strand) ≫ 𝟙 _ ≫
      strand ◁ capAt strand = _
    rw [nestedCup_strand, nestedCap_strand, Category.comp_id, Category.id_comp]
  exact h.symm

open KirbyDiagram in
/-- Words that are equal by the relations of undotted tangles have diagrams that differ by
2-deformations. -/
theorem twoDeformation_diagram {a b : ℕ} {f g : Word Turn a b} (h : Congr TurnRelation f g) :
    TwoDeformation (diagram f) (diagram g) := by
  induction h with
  | rel h =>
    cases h with
    | zigzag_left => exact .zigzag_left
    | zigzag_right => exact .zigzag_right
    | kink_side => exact twoDeformation_kink_side
  | refl f => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => exact ih.comp_congr ih'
  | tensor_congr _ _ ih ih' => exact ih.tensor_congr ih'
  | id_comp f => exact .id_comp _
  | comp_id f => exact .comp_id _
  | assoc f g h => exact .assoc _ _ _
  | tensor_id a b => exact .tensor_id _ _
  | tensor_comp f g f' g' => exact .tensor_comp _ _ _ _
  | tensor_assoc f g h =>
    simp only [diagram, diagram_cast]
    exact .tensor_assoc _ _ _
  | zero_tensor f =>
    simp only [diagram, diagram_cast]
    exact .zero_tensor _
  | tensor_zero f => exact .tensor_zero _
  | braid_inv a b => exact .crossing_inv _ _
  | inv_braid a b => exact .inv_crossing _ _
  | braid_natural f g => exact .crossing_natural _ _
  | braid_add_right a b c =>
    simp only [diagram, diagram_cast]
    exact .crossing_add_right _ _ _
  | braid_add_left a b c =>
    simp only [diagram, diagram_cast]
    exact .crossing_add_left _ _ _

/-- The class of Kirby tangles of an undotted tangle. -/
def toKirby : Undotted ⥤ KirbyTangleCat where
  obj X := .mk X.rank
  map := Quotient.lift (fun f => KirbyTangleCat.homMk (diagram f))
    fun _ _ h => KirbyTangleCat.homMk_sound (twoDeformation_diagram h)
  map_id _ := rfl
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

/-- Some parallel strands. -/
abbrev bundle (n : ℕ) : Undotted :=
  Presented.mk n

/-- A minimum. -/
def cupOne : 𝟙_ Undotted ⟶ bundle 1 ⊗ bundle 1 :=
  Presented.homMk (.op .cup)

/-- A maximum. -/
def capOne : bundle 1 ⊗ bundle 1 ⟶ 𝟙_ Undotted :=
  Presented.homMk (.op .cap)

/-- Nested minima: the strands of a bundle are joined to those of its mirror image. -/
def minima : (n : ℕ) → (𝟙_ Undotted ⟶ bundle n ⊗ bundle n)
  | 0 => 𝟙 _
  | n + 1 => minima n ≫ (bundle n ◁ cupOne) ▷ bundle n ≫
      eqToHom (congrArg Presented.mk (show n + 2 + n = n + 1 + (n + 1) by omega))

/-- The innermost pair of ends is joined by a maximum. -/
def innerCap (n : ℕ) : bundle (n + 1) ⊗ bundle (n + 1) ⟶ bundle n ⊗ bundle n :=
  eqToHom (congrArg Presented.mk (show n + 1 + (n + 1) = n + 2 + n by omega)) ≫
    (bundle n ◁ capOne) ▷ bundle n

/-- Nested maxima. -/
def maxima : (n : ℕ) → (bundle n ⊗ bundle n ⟶ 𝟙_ Undotted)
  | 0 => 𝟙 _
  | n + 1 => innerCap n ≫ maxima n

/-- A bundle with a full twist: the blackboard parallel of a curl. -/
def curl (n : ℕ) : bundle n ⟶ bundle n :=
  Curl.curl (minima n) (maxima n)

end Undotted

end FurtherNotions.KirbyHandles
