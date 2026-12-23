/-
The category of 2-equivalence classes of Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.PartMoves
import Canon.Lemmas.Kirby.EmbeddedTangle.Plain
import Canon.Lemmas.Kirby.EmbeddedTangle.PlainMoves
import Canon.Lemmas.Kirby.EmbeddedTangle.Stack

/-!
# Classes of Kirby tangles in the cube

The classes of Kirby tangles in the cube up to 2-equivalence are the morphisms of a category.  Its
objects are the finite subsets of the open unit interval, which are the possible ends.  Vertical
juxtaposition is the composition, and horizontal juxtaposition is a functor in two variables.

## Main definitions

* `Kirby.Ends`: the objects, and `Kirby.Ends.category`: the category.
* `Kirby.Ends.besideHom`: horizontal juxtaposition.
* `Kirby.Ends.plain`: the class of the Kirby tangles without dotted unknots that an undotted tangle
  draws.
-/

open CategoryTheory MonoidalCategory Function Metric Set TangleB FurtherNotions.KirbyHandles
open FurtherNotions.KirbyHandles.Undotted

noncomputable section

namespace Kirby

open CubeTangle

/-- The ends of Kirby tangles in the cube: finite subsets of the open unit interval. -/
structure Ends where
  /-- The ends. -/
  points : Finset ℝ
  mem_Ioo : ∀ x ∈ points, x ∈ Ioo (0 : ℝ) 1

namespace Ends

/-- 2-equivalence of Kirby tangles with given ends, as an equivalence relation. -/
def twoSetoid (X Y : Finset ℝ) : Setoid (CubeTangle X Y) :=
  Relation.EqvGen.setoid fun K K' => K.IsIsotopic K' ∨ K.IsPush K' ∨ K.IsPair K' ∨ K.IsSlide K'

/-- **The category of Kirby tangles in the cube up to 2-equivalence**: the morphisms are composed by
vertical juxtaposition. -/
instance category : Category Ends where
  Hom X Y := Quotient (twoSetoid X.points Y.points)
  id X := Quotient.mk _ (exists_isPlain_strands X.mem_Ioo rfl).choose
  comp f g := Quotient.map₂ (fun K K' => (exists_isStack K K').choose) (fun K₁ K₁' h K₂ K₂' h' =>
    (exists_isStack K₁ K₂).choose_spec.twoEquivalent (exists_isStack K₁' K₂').choose_spec h h') f g
  id_comp {X Y} f := Quotient.inductionOn f fun K => by
    obtain ⟨h, h'⟩ := (exists_isPlain_strands X.mem_Ioo rfl).choose_spec
    exact Quotient.sound (.symm _ _ (.rel _ _ (Or.inl
      ((exists_isStack _ K).choose_spec.isIsotopic_of_strands_below h' h.1))))
  comp_id {X Y} f := Quotient.inductionOn f fun K => by
    obtain ⟨h, h'⟩ := (exists_isPlain_strands Y.mem_Ioo rfl).choose_spec
    exact Quotient.sound (.symm _ _ (.rel _ _ (Or.inl
      ((exists_isStack K _).choose_spec.isIsotopic_of_strands_above h' h.1))))
  assoc f g h := Quotient.inductionOn₃ f g h fun K₁ K₂ K₃ => Quotient.sound (.rel _ _ (Or.inl
    ((exists_isStack K₁ K₂).choose_spec.assoc (exists_isStack _ K₃).choose_spec
      (exists_isStack K₂ K₃).choose_spec (exists_isStack K₁ _).choose_spec)))

variable {X Y Z X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Ends}

/-- The class of a Kirby tangle in the cube. -/
def classOf (K : CubeTangle X.points Y.points) : X ⟶ Y :=
  Quotient.mk _ K

theorem exists_classOf_eq (f : X ⟶ Y) : ∃ K, classOf K = f :=
  Quotient.exists_rep f

theorem classOf_eq_iff {K K' : CubeTangle X.points Y.points} :
    classOf K = classOf K' ↔ K.TwoEquivalent K' :=
  Quotient.eq

/-- Vertical strands represent the identity. -/
theorem exists_classOf_eq_id (X : Ends) : ∃ S : CubeTangle X.points X.points,
    S.undotted = {p | p.1 ∈ X.points ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} ∧ S.disks = ∅ ∧
      classOf S = 𝟙 X :=
  have h := (exists_isPlain_strands X.mem_Ioo rfl).choose_spec
  ⟨_, h.2, h.1.1, rfl⟩

/-- Vertical juxtapositions represent the composites. -/
theorem classOf_eq_comp {K₁ : CubeTangle X.points Y.points} {K₂ : CubeTangle Y.points Z.points}
    {K : CubeTangle X.points Z.points} (h : K₁.IsStack K₂ K) :
    classOf K = classOf K₁ ≫ classOf K₂ :=
  classOf_eq_iff.2 (h.twoEquivalent (exists_isStack K₁ K₂).choose_spec (.refl _) (.refl _))

/-- Kirby tangles with the same points and the same disks have the same class. -/
theorem classOf_congr {K K' : CubeTangle X.points Y.points} (hu : K.undotted = K'.undotted)
    (hd : K.disks = K'.disks) : classOf K = classOf K' :=
  classOf_eq_iff.2 (.rel _ _ (Or.inl (isIsotopic_of_undotted_eq hu hd)))

/-! ### Horizontal juxtaposition -/

/-- The ends of two Kirby tangles that stand in the halves of the cube. -/
def beside (X Y : Ends) : Ends :=
  ⟨endHalves X.points Y.points, fun _ => mem_Ioo_of_mem_endHalves X.mem_Ioo Y.mem_Ioo⟩

theorem exists_isHalves_beside (K₁ : CubeTangle X₁.points Y₁.points)
    (K₂ : CubeTangle X₂.points Y₂.points) :
    ∃ K : CubeTangle (X₁.beside X₂).points (Y₁.beside Y₂).points, K₁.IsHalves K₂ K :=
  exists_isHalves K₁ K₂ (fun _ => mem_endHalves) fun _ => mem_endHalves

/-- **Horizontal juxtaposition** of classes: the Kirby tangles stand in the halves of the cube. -/
def besideHom (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) : X₁.beside X₂ ⟶ Y₁.beside Y₂ :=
  Quotient.map₂ (fun K₁ K₂ => (exists_isHalves_beside K₁ K₂).choose) (fun K₁ K₁' h K₂ K₂' h' =>
    (exists_isHalves_beside K₁ K₂).choose_spec.twoEquivalent
      (exists_isHalves_beside K₁' K₂').choose_spec h h') f g

/-- Kirby tangles in the halves of the cube represent horizontal juxtapositions. -/
theorem classOf_eq_besideHom {K₁ : CubeTangle X₁.points Y₁.points}
    {K₂ : CubeTangle X₂.points Y₂.points}
    {K : CubeTangle (X₁.beside X₂).points (Y₁.beside Y₂).points} (h : K₁.IsHalves K₂ K) :
    classOf K = besideHom (classOf K₁) (classOf K₂) :=
  classOf_eq_iff.2 (h.twoEquivalent (exists_isHalves_beside K₁ K₂).choose_spec (.refl _) (.refl _))

theorem besideHom_id (X Y : Ends) : besideHom (𝟙 X) (𝟙 Y) = 𝟙 (X.beside Y) := by
  obtain ⟨S₁, h₁, d₁, e₁⟩ := exists_classOf_eq_id X
  obtain ⟨S₂, h₂, d₂, e₂⟩ := exists_classOf_eq_id Y
  obtain ⟨S, h, d, e⟩ := exists_classOf_eq_id (X.beside Y)
  obtain ⟨K, hK⟩ := exists_isHalves_beside S₁ S₂
  rw [← e₁, ← e₂, ← e, ← classOf_eq_besideHom hK]
  refine classOf_congr ?_ (by rw [hK.2, d₁, d₂, d, image_empty, image_empty, union_empty])
  ext ⟨x, y, z⟩
  rw [hK.mem_undotted_iff, h₁, h₂, h]
  simp only [mem_ofPred_eq, beside, mem_endHalves]
  exact or_and_right.symm

theorem besideHom_comp (f₁ : X₁ ⟶ Y₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Y₂) (g₂ : Y₂ ⟶ Z₂) :
    besideHom (f₁ ≫ g₁) (f₂ ≫ g₂) = besideHom f₁ f₂ ≫ besideHom g₁ g₂ := by
  obtain ⟨K₁, rfl⟩ := exists_classOf_eq f₁
  obtain ⟨K₂, rfl⟩ := exists_classOf_eq f₂
  obtain ⟨L₁, rfl⟩ := exists_classOf_eq g₁
  obtain ⟨L₂, rfl⟩ := exists_classOf_eq g₂
  obtain ⟨M₁, h₁⟩ := exists_isStack K₁ L₁
  obtain ⟨M₂, h₂⟩ := exists_isStack K₂ L₂
  obtain ⟨M, hM⟩ := exists_isHalves_beside M₁ M₂
  obtain ⟨N₁, h₁'⟩ := exists_isHalves_beside K₁ K₂
  obtain ⟨N₂, h₂'⟩ := exists_isHalves_beside L₁ L₂
  obtain ⟨N, hN⟩ := exists_isStack N₁ N₂
  rw [← classOf_eq_comp h₁, ← classOf_eq_comp h₂, ← classOf_eq_besideHom hM,
    ← classOf_eq_besideHom h₁', ← classOf_eq_besideHom h₂', ← classOf_eq_comp hN]
  refine classOf_congr ?_ ?_
  · rw [hM.1, h₁.1, h₂.1, hN.1, h₁'.1, h₂'.1]
    simp only [image_union, image_image]
    exact union_union_union_comm _ _ _ _
  · rw [hM.2, h₁.2, h₂.2, hN.2, h₁'.2, h₂'.2]
    simp only [image_union, image_image]
    exact union_union_union_comm _ _ _ _

/-! ### Kirby tangles without dotted unknots -/

variable {A B C D : Undotted}

/-- The class of the Kirby tangles without dotted unknots that an undotted tangle draws. -/
def plain (T : A ⟶ B) (hX : X.points.card = A.rank) (hY : Y.points.card = B.rank) : X ⟶ Y :=
  classOf (exists_isPlain T hX hY X.mem_Ioo Y.mem_Ioo).choose

theorem classOf_eq_plain {T : A ⟶ B} {K : CubeTangle X.points Y.points} (h : K.IsPlain T)
    (hX : X.points.card = A.rank) (hY : Y.points.card = B.rank) : classOf K = plain T hX hY :=
  classOf_eq_iff.2 (.rel _ _ (Or.inl
    (h.isIsotopic (exists_isPlain T hX hY X.mem_Ioo Y.mem_Ioo).choose_spec)))

theorem exists_classOf_eq_plain (T : A ⟶ B) (hX : X.points.card = A.rank)
    (hY : Y.points.card = B.rank) : ∃ K, K.IsPlain T ∧ classOf K = plain T hX hY :=
  ⟨_, (exists_isPlain T hX hY X.mem_Ioo Y.mem_Ioo).choose_spec, rfl⟩

theorem plain_id (hX hX' : X.points.card = A.rank) : plain (𝟙 A) hX hX' = 𝟙 X := by
  obtain ⟨n⟩ := A
  obtain rfl : n = X.points.card := hX.symm
  exact (classOf_eq_plain (exists_isPlain_strands X.mem_Ioo rfl).choose_spec.1 _ _).symm

theorem plain_comp_plain (T : A ⟶ B) (T' : B ⟶ C) (hX : X.points.card = A.rank)
    (hY hY' : Y.points.card = B.rank) (hZ : Z.points.card = C.rank) :
    plain T hX hY ≫ plain T' hY' hZ = plain (T ≫ T') hX hZ := by
  obtain ⟨K₁, h₁, e₁⟩ := exists_classOf_eq_plain T hX hY
  obtain ⟨K₂, h₂, e₂⟩ := exists_classOf_eq_plain T' hY' hZ
  obtain ⟨K, hK⟩ := exists_isStack K₁ K₂
  rw [← e₁, ← e₂, ← classOf_eq_comp hK, classOf_eq_plain (h₁.stack h₂ hK)]

theorem card_beside (X Y : Ends) :
    (X.beside Y).points.card = X.points.card + Y.points.card :=
  card_endHalves X.mem_Ioo Y.mem_Ioo

theorem besideHom_plain (T : A ⟶ B) (S : C ⟶ D) (hX₁ : X₁.points.card = A.rank)
    (hY₁ : Y₁.points.card = B.rank) (hX₂ : X₂.points.card = C.rank)
    (hY₂ : Y₂.points.card = D.rank) : besideHom (plain T hX₁ hY₁) (plain S hX₂ hY₂) =
      plain (T ⊗ₘ S) ((card_beside _ _).trans (congrArg₂ (· + ·) hX₁ hX₂))
        ((card_beside _ _).trans (congrArg₂ (· + ·) hY₁ hY₂)) := by
  obtain ⟨K₁, h₁, e₁⟩ := exists_classOf_eq_plain T hX₁ hY₁
  obtain ⟨K₂, h₂, e₂⟩ := exists_classOf_eq_plain S hX₂ hY₂
  obtain ⟨K, hK⟩ := exists_isHalves_beside K₁ K₂
  rw [← e₁, ← e₂, ← classOf_eq_besideHom hK, classOf_eq_plain (h₁.halves h₂ hK)]

/-! ### Strands between any ends -/

/-- Strands that join two sets of ends with the same number of elements. -/
def spacer (h : X.points.card = Y.points.card) : X ⟶ Y :=
  plain (𝟙 (bundle X.points.card)) rfl h.symm

theorem exists_classOf_eq_spacer (h : X.points.card = Y.points.card) :
    ∃ S, S.IsPlain (𝟙 (bundle X.points.card)) ∧ classOf S = spacer h :=
  exists_classOf_eq_plain _ _ _

theorem plain_id_eq (hX : X.points.card = A.rank) (hY : Y.points.card = A.rank) :
    plain (𝟙 A) hX hY = spacer (hX.trans hY.symm) := by
  obtain ⟨n⟩ := A
  obtain rfl : n = X.points.card := hX.symm
  rfl

@[simp]
theorem spacer_self (h : X.points.card = X.points.card) : spacer h = 𝟙 X :=
  plain_id _ _

@[reassoc (attr := simp)]
theorem spacer_comp_plain (h : X.points.card = Y.points.card) (T : A ⟶ B)
    (hY : Y.points.card = A.rank) (hZ : Z.points.card = B.rank) :
    spacer h ≫ plain T hY hZ = plain T (h.trans hY) hZ := by
  rw [← plain_id_eq (h.trans hY) hY, plain_comp_plain, Category.id_comp]

@[reassoc (attr := simp)]
theorem plain_comp_spacer (h : Y.points.card = Z.points.card) (T : A ⟶ B)
    (hX : X.points.card = A.rank) (hY : Y.points.card = B.rank) :
    plain T hX hY ≫ spacer h = plain T hX (h.symm.trans hY) := by
  rw [← plain_id_eq hY (h.symm.trans hY), plain_comp_plain, Category.comp_id]

@[reassoc (attr := simp)]
theorem spacer_comp_spacer (h : X.points.card = Y.points.card)
    (h' : Y.points.card = Z.points.card) : spacer h ≫ spacer h' = spacer (h.trans h') := by
  rw [spacer, plain_comp_spacer]
  rfl

@[simp]
theorem besideHom_spacer (h₁ : X₁.points.card = Y₁.points.card)
    (h₂ : X₂.points.card = Y₂.points.card) : besideHom (spacer h₁) (spacer h₂) =
      spacer (by rw [card_beside, card_beside, h₁, h₂]) := by
  rw [spacer, spacer, besideHom_plain, id_tensorHom_id, plain_id_eq]

theorem besideHom_spacer_left {X Y : Ends} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : X.points.card = X₁.points.card) (h' : Y₁.points.card = Y.points.card) :
    besideHom (spacer h ≫ f ≫ spacer h') g = spacer (by rw [card_beside, card_beside, h]) ≫
      besideHom f g ≫ spacer (by rw [card_beside, card_beside, h']) := by
  rw [← besideHom_spacer h (Eq.refl X₂.points.card), ← besideHom_spacer h' (Eq.refl Y₂.points.card),
    ← besideHom_comp, ← besideHom_comp, spacer_self, spacer_self, Category.id_comp,
    Category.comp_id]

theorem besideHom_spacer_right {X Y : Ends} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (h : X.points.card = X₂.points.card) (h' : Y₂.points.card = Y.points.card) :
    besideHom f (spacer h ≫ g ≫ spacer h') = spacer (by rw [card_beside, card_beside, h]) ≫
      besideHom f g ≫ spacer (by rw [card_beside, card_beside, h']) := by
  rw [← besideHom_spacer (Eq.refl X₁.points.card) h, ← besideHom_spacer (Eq.refl Y₁.points.card) h',
    ← besideHom_comp, ← besideHom_comp, spacer_self, spacer_self, Category.id_comp,
    Category.comp_id]

/-- The standard ends. -/
def standard (n : ℕ) : Ends :=
  ⟨endPoints n, fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    have h : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    exact ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩⟩

theorem card_standard (n : ℕ) : (standard n).points.card = n := by
  refine (Finset.card_image_of_injective _ fun i j h => ?_).trans (Finset.card_range n)
  have h' := (div_left_inj' (by positivity : (n : ℝ) + 1 ≠ 0)).1 h
  exact_mod_cast add_right_cancel h'

end Ends

end Kirby

end
