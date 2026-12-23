/-
The classes of Kirby tangles in the cube and the diagrams.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.BesideLaws

/-!
# The Kirby tangles in the class of a diagram

A diagram is put together from elementary pieces by vertical and horizontal juxtaposition.  So it
has a class of Kirby tangles in the cube up to 2-equivalence.

## Main definitions

* `Kirby.KirbyDiagram.eval`: the class of a diagram.
* `Kirby.CubeTangle.HasClass`: the Kirby tangles in the class of a diagram, with any ends.
* `Kirby.CubeTangle.Related`: diagrams with the same class.

## Main results

* `Kirby.CubeTangle.HasClass.twoEquivalent`: Kirby tangles in the class of one diagram are
  2-equivalent.
* `Kirby.CubeTangle.HasClass.stack`, `Kirby.CubeTangle.HasClass.halves`: juxtapositions.
* `Kirby.CubeTangle.hasClass_of_isPlain`: Kirby tangles without dotted unknots.
-/

open CategoryTheory MonoidalCategory Function Metric Set TangleB FurtherNotions.KirbyHandles
open FurtherNotions.KirbyHandles.Undotted

noncomputable section

namespace Kirby

namespace CubeTangle

/-- Vertical strands over the standard ends, all of which pass through a flat round disk. -/
theorem exists_isRow_endPoints (n : ℕ) : ∃ (K : CubeTangle (endPoints n) (endPoints n)) (x r z : ℝ),
    K.IsRow x r z ∧ ∀ e ∈ endPoints n, |e - x| < r := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have h : ∀ e ∈ endPoints n, |e - 1 / 2| < 1 / 2 - 1 / (n + 1) / 3 := fun e he => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 he
    have h3 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hi
    have h4 : 1 / ((n : ℝ) + 1) ≤ (i + 1) / (n + 1) := div_le_div_of_nonneg_right (by simp) hn.le
    have h5 : ((i : ℝ) + 1) / (n + 1) ≤ 1 - 1 / (n + 1) := by
      rw [one_sub_div hn.ne', add_sub_cancel_right]
      exact div_le_div_of_nonneg_right h3 hn.le
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  obtain ⟨K, hK⟩ := exists_isRow (X := endPoints n) (Ends.standard n).mem_Ioo
    (x := 1 / 2) (r := 1 / 2 - 1 / (n + 1) / 3) (z := 1 / 2) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ fun e he => (h e he).ne
  exact ⟨K, _, _, _, hK, h⟩

end CubeTangle

open Ends CubeTangle

namespace KirbyDiagram

variable {a b c d : ℕ}

/-- The class of a diagram. -/
def eval : {a b : ℕ} → KirbyDiagram a b → (standard a ⟶ standard b)
  | _, _, .id a => 𝟙 (standard a)
  | _, _, .comp f g => f.eval ≫ g.eval
  | _, _, .tensor f g => spacer (by simp [card_standard, card_beside]) ≫ besideHom f.eval g.eval ≫
      spacer (by simp [card_standard, card_beside])
  | _, _, .crossing a b => plain (β_ (bundle a) (bundle b)).hom (card_standard _) (card_standard _)
  | _, _, .crossingInv a b =>
      plain (β_ (bundle a) (bundle b)).inv (card_standard _) (card_standard _)
  | _, _, .cup => plain cupOne (card_standard _) (card_standard _)
  | _, _, .cap => plain capOne (card_standard _) (card_standard _)
  | _, _, .ring n => classOf (exists_isRow_endPoints n).choose

theorem eval_strands (h : a = b) :
    (strands h).eval = spacer (by rw [card_standard, card_standard, h]) := by
  subst h
  exact (spacer_self _).symm

/-- The class of a diagram without dotted unknots. -/
theorem eval_diagram (w : PROB.Word Turn a b) : (diagram w).eval =
    plain (PROB.Presented.homMk w : bundle a ⟶ bundle b) (card_standard a) (card_standard b) := by
  induction w with
  | op g => cases g <;> rfl
  | id a => exact (plain_id _ _).symm
  | comp f g hf hg =>
    rw [diagram, eval, hf, hg, plain_comp_plain]
    rfl
  | tensor f g hf hg =>
    rw [diagram, eval, hf, hg, besideHom_plain, plain_comp_spacer, spacer_comp_plain]
    rfl
  | braid a b => rfl
  | braidInv a b => rfl

end KirbyDiagram

namespace CubeTangle

variable {X Y Z X₁ Y₁ X₂ Y₂ : Finset ℝ} {a b c d : ℕ} {f : KirbyDiagram a b} {g : KirbyDiagram c d}
  {K K' : CubeTangle X Y}

/-- The lower ends of a Kirby tangle in the cube. -/
abbrev bottom (K : CubeTangle X Y) : Ends :=
  ⟨X, fun x hx => K.fst_mem_Ioo ((K.mem_source_iff x).1 hx)⟩

/-- The upper ends of a Kirby tangle in the cube. -/
abbrev top (K : CubeTangle X Y) : Ends :=
  ⟨Y, fun x hx => K.fst_mem_Ioo ((K.mem_target_iff x).1 hx)⟩

/-- The Kirby tangle `K` is in the class of the diagram `f`, after its ends are joined to the
standard ones by strands. -/
def HasClass (f : KirbyDiagram a b) (K : CubeTangle X Y) : Prop :=
  ∃ (hX : X.card = a) (hY : Y.card = b), (classOf K : K.bottom ⟶ K.top) =
    spacer (hX.trans (card_standard a).symm) ≫ f.eval ≫ spacer ((card_standard b).trans hY.symm)

theorem HasClass.card_eq (h : HasClass f K) : X.card = a ∧ Y.card = b :=
  ⟨h.1, h.2.1⟩

/-- The class of a diagram consists of whole classes. -/
theorem HasClass.of_twoEquivalent (h : HasClass f K) (e : K.TwoEquivalent K') : HasClass f K' :=
  ⟨h.1, h.2.1, (classOf_eq_iff.2 e).symm.trans h.2.2⟩

/-- **Kirby tangles in the class of one diagram**, with the same ends, are 2-equivalent. -/
theorem HasClass.twoEquivalent (h : HasClass f K) (h' : HasClass f K') : K.TwoEquivalent K' :=
  classOf_eq_iff.1 (h.2.2.trans h'.2.2.symm)

/-- Every diagram has Kirby tangles, with any ends. -/
theorem exists_hasClass (f : KirbyDiagram a b) (hX : X.card = a) (hY : Y.card = b)
    (h : ∀ x ∈ X ∪ Y, x ∈ Ioo (0 : ℝ) 1) : ∃ K : CubeTangle X Y, HasClass f K := by
  obtain ⟨K, hK⟩ := exists_classOf_eq (X := ⟨X, fun x hx => h x (Finset.mem_union_left _ hx)⟩)
    (Y := ⟨Y, fun x hx => h x (Finset.mem_union_right _ hx)⟩)
    (spacer (hX.trans (card_standard a).symm) ≫ f.eval ≫ spacer ((card_standard b).trans hY.symm))
  exact ⟨K, hX, hY, hK⟩

/-- **Vertical juxtapositions** are in the class of the stacked diagram. -/
theorem HasClass.stack {f : KirbyDiagram a b} {g : KirbyDiagram b c} {K₁ : CubeTangle X Z}
    {K₂ : CubeTangle Z Y} (h₁ : HasClass f K₁) (h₂ : HasClass g K₂) (h : K₁.IsStack K₂ K) :
    HasClass (f.comp g) K := by
  refine ⟨h₁.1, h₂.2.1, (classOf_eq_comp (X := K.bottom) (Y := K₁.top) (Z := K.top) h).trans ?_⟩
  rw [h₁.2.2, h₂.2.2]
  simp [KirbyDiagram.eval]

/-- **Horizontal juxtapositions** are in the class of the juxtaposed diagram. -/
theorem HasClass.halves {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂} (h₁ : HasClass f K₁)
    (h₂ : HasClass g K₂) (h : K₁.IsHalves K₂ K) : HasClass (f.tensor g) K := by
  obtain ⟨rfl, rfl⟩ := h.eq_endHalves
  refine ⟨(card_beside K₁.bottom K₂.bottom).trans (congrArg₂ (· + ·) h₁.1 h₂.1),
    (card_beside K₁.top K₂.top).trans (congrArg₂ (· + ·) h₁.2.1 h₂.2.1),
    (classOf_eq_besideHom (X₁ := K₁.bottom) (X₂ := K₂.bottom) (Y₁ := K₁.top) (Y₂ := K₂.top)
      h).trans ?_⟩
  rw [h₁.2.2, h₂.2.2]
  simp [KirbyDiagram.eval, besideHom_spacer_left, besideHom_spacer_right]
  rfl

/-- **Horizontal juxtapositions** with any ends are in the class of the juxtaposed diagram. -/
theorem HasClass.beside {K₁ : CubeTangle X₁ Y₁} {K₂ : CubeTangle X₂ Y₂} (h₁ : HasClass f K₁)
    (h₂ : HasClass g K₂) (h : K₁.IsBeside K₂ K) (hX : X.card = a + c) (hY : Y.card = b + d) :
    HasClass (f.tensor g) K := by
  refine ⟨hX, hY, (classOf_eq_of_isBeside (X := K.bottom) (Y := K.top) (X₁ := K₁.bottom)
    (X₂ := K₂.bottom) (Y₁ := K₁.top) (Y₂ := K₂.top) h ?_ ?_).trans ?_⟩
  · rw [card_beside, h₁.1, h₂.1, hX]
  · rw [card_beside, h₁.2.1, h₂.2.1, hY]
  · rw [h₁.2.2, h₂.2.2]
    simp [KirbyDiagram.eval, besideHom_spacer_left, besideHom_spacer_right]

/-- A Kirby tangle without dotted unknots is in the class of its diagram. -/
theorem hasClass_of_isPlain {w : PROB.Word Turn a b}
    (h : K.IsPlain (PROB.Presented.homMk w : bundle a ⟶ bundle b)) : HasClass (diagram w) K := by
  obtain ⟨hX, hY⟩ := h.card_eq
  refine ⟨hX, hY, (classOf_eq_plain (X := K.bottom) (Y := K.top) h hX hY).trans ?_⟩
  simp [KirbyDiagram.eval_diagram]

/-! ### Diagrams with the same class -/

/-- Some Kirby tangles in the classes of the diagrams `D` and `E` are 2-equivalent. -/
def Related (D E : KirbyDiagram a b) : Prop :=
  ∃ (X Y : Finset ℝ) (K K' : CubeTangle X Y), HasClass D K ∧ HasClass E K' ∧ K.TwoEquivalent K'

variable {f' : KirbyDiagram a b}

theorem related_iff : Related f f' ↔ f.eval = f'.eval := by
  constructor
  · rintro ⟨X, Y, K, K', ⟨hX, hY, h⟩, ⟨_, _, h'⟩, e⟩
    have e' := (h.symm.trans (classOf_eq_iff.2 e)).trans h'
    have h₁ := card_standard a
    have h₂ := card_standard b
    simpa using congrArg (fun g => spacer (h₁.trans hX.symm) ≫ g ≫ spacer (hY.trans h₂.symm)) e'
  · intro e
    obtain ⟨K, hK⟩ := exists_classOf_eq f.eval
    have h := card_standard a
    have h' := card_standard b
    exact ⟨_, _, K, K, ⟨h, h', by simpa using hK⟩, ⟨h, h', by simpa [e] using hK⟩, .refl _⟩

theorem Related.hasClass_iff (h : Related f f') : HasClass f K ↔ HasClass f' K := by
  rw [HasClass, HasClass, related_iff.1 h]

/-- Diagrams are related as soon as the class of the first one contains that of the second one. -/
theorem related_of_forall
    (h : ∀ {X Y : Finset ℝ} {K : CubeTangle X Y}, HasClass f K → HasClass f' K) :
    Related f f' := by
  obtain ⟨K, hK⟩ := exists_classOf_eq f.eval
  have hf : HasClass f K := ⟨card_standard a, card_standard b, by simpa using hK⟩
  exact ⟨_, _, K, K, hf, h hf, .refl _⟩

namespace Related

theorem refl (f : KirbyDiagram a b) : Related f f :=
  related_iff.2 rfl

theorem symm (h : Related f f') : Related f' f :=
  related_iff.2 (related_iff.1 h).symm

theorem trans {f₁ f₂ f₃ : KirbyDiagram a b} (h : Related f₁ f₂) (h' : Related f₂ f₃) :
    Related f₁ f₃ :=
  related_iff.2 ((related_iff.1 h).trans (related_iff.1 h'))

theorem comp {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c} (h : Related f f')
    (h' : Related g g') : Related (f.comp g) (f'.comp g') :=
  related_iff.2 (congrArg₂ (· ≫ ·) (related_iff.1 h) (related_iff.1 h'))

theorem tensor {g' : KirbyDiagram c d} (h : Related f f') (h' : Related g g') :
    Related (f.tensor g) (f'.tensor g') :=
  related_iff.2 (by rw [KirbyDiagram.eval, KirbyDiagram.eval, related_iff.1 h, related_iff.1 h'])

end Related

open KirbyDiagram (eval_strands strands)

theorem related_id_comp (f : KirbyDiagram a b) : Related ((KirbyDiagram.id a).comp f) f :=
  related_iff.2 (Category.id_comp _)

theorem related_comp_id (f : KirbyDiagram a b) : Related (f.comp (KirbyDiagram.id b)) f :=
  related_iff.2 (Category.comp_id _)

theorem related_assoc {a b c d : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c)
    (h : KirbyDiagram c d) : Related ((f.comp g).comp h) (f.comp (g.comp h)) :=
  related_iff.2 (Category.assoc _ _ _)

theorem related_tensor_id (a b : ℕ) :
    Related ((KirbyDiagram.id a).tensor (KirbyDiagram.id b)) (KirbyDiagram.id (a + b)) :=
  related_iff.2 (by simp [KirbyDiagram.eval, besideHom_id])

theorem related_tensor_comp {a b c a' b' c' : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c)
    (f' : KirbyDiagram a' b') (g' : KirbyDiagram b' c') :
    Related ((f.comp g).tensor (f'.comp g')) ((f.tensor f').comp (g.tensor g')) :=
  related_iff.2 (by simp [KirbyDiagram.eval, besideHom_comp])

theorem related_tensor_assoc {a b c a' b' c' : ℕ} (f : KirbyDiagram a a')
    (g : KirbyDiagram b b') (h : KirbyDiagram c c') :
    Related (((f.tensor g).tensor h).comp (strands (Nat.add_assoc a' b' c')))
      ((strands (Nat.add_assoc a b c)).comp (f.tensor (g.tensor h))) :=
  related_iff.2 (by simp [KirbyDiagram.eval, eval_strands, besideHom_spacer_left,
    besideHom_spacer_right, besideHom_assoc])

theorem related_zero_tensor (f : KirbyDiagram a b) :
    Related (((KirbyDiagram.id 0).tensor f).comp (strands (Nat.zero_add b)))
      ((strands (Nat.zero_add a)).comp f) :=
  related_iff.2 (by simp [KirbyDiagram.eval, eval_strands, besideHom_id_left (E := standard 0) rfl])

theorem related_tensor_zero (f : KirbyDiagram a b) : Related (f.tensor (KirbyDiagram.id 0)) f :=
  related_iff.2 (by simp [KirbyDiagram.eval, besideHom_id_right (E := standard 0) rfl])

/-- Strands that only name their number in another way may be left out. -/
theorem hasClass_strands_comp (h : c = a) :
    HasClass ((strands h).comp f) K ↔ HasClass f K := by
  subst h
  exact (related_id_comp f).hasClass_iff

theorem hasClass_comp_strands (h : b = c) :
    HasClass (f.comp (strands h)) K ↔ HasClass f K := by
  subst h
  exact (related_comp_id f).hasClass_iff

end CubeTangle

end Kirby

end
