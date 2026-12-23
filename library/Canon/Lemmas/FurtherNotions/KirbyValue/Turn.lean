/-
Ribbon diagrams with some ribbons run backwards.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.RedirectValue

/-!
# Ribbon diagrams with some ribbons run backwards

The ribbons of a ribbon diagram inside a closed set are run backwards, when the other ribbons miss
a neighbourhood of this set.  If all ribbons have the colour of one strand, the value of the diagram
does not change.

## Main definitions

* `FurtherNotions.KirbyValue.turnFigure`: a figure with the ribbons in a set run backwards.

## Main results

* `FurtherNotions.KirbyValue.presentedVal_eq_of_turnFigure`: the values of two diagrams, one of which is
  the other one with some ribbons run backwards.
-/

open CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set Relation

universe v u

noncomputable section

namespace FurtherNotions.KirbyValue

variable {C : Type u} [Category.{v} C]

open Classical in
/-- The figure `F` with the ribbons in the set `P` run backwards. -/
def turnFigure (P : Set (ℝ × ℝ × ℝ)) (F : Figure C) : Figure C :=
  ({z | (z.1, if z.1 ∈ P then -z.2.1 else z.2.1, z.2.2) ∈ F.1}, F.2)

variable [MonoidalCategory C] [RightRigidCategory C] {X : C} {A B : Boundary C}
  {P Q : Set (ℝ × ℝ × ℝ)}

/-- All ribbons of a diagram have the colour `X` and lie in the union of two sets. -/
structure IsSplit (X : C) (P Q : Set (ℝ × ℝ × ℝ)) (D : Diagram A B) : Prop where
  colour_eq : ∀ z ∈ D.figure.1, z.2.2.2 = X
  mem : ∀ z ∈ D.figure.1, z.1 ∈ P ∪ Q

variable {D : Diagram A B}

/-- All ribbons of a diagram that is split in this way have the colour `X`. -/
theorem IsSplit.ribbon_eq (h : IsSplit X P Q D) (r : Fin D.graph.ribbons) :
    D.colouring.ribbon r = X :=
  h.colour_eq _ (D.mem_figure_fst r (left_mem_Icc.2 zero_le_one) 0)

/-- The two parts `P` and `Q` of space are closed and disjoint, and the first one lies in the open
cube. -/
structure IsPair (P Q : Set (ℝ × ℝ × ℝ)) : Prop where
  isClosed_left : IsClosed P
  isClosed_right : IsClosed Q
  disjoint : Disjoint P Q
  subset_openCube : P ⊆ openCube

/-- A curve in the union of the two parts stays in one of them. -/
theorem IsPair.mem_iff (h : IsPair P Q) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : Continuous γ)
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ P ∪ Q) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) : γ s ∈ P ↔ γ s' ∈ P := by
  rcases isPreconnected_iff_subset_of_disjoint_closed.1
    (isPreconnected_Icc.image γ hγ.continuousOn) P Q h.isClosed_left h.isClosed_right
    (image_subset_iff.2 hm) (by rw [h.disjoint.inter_eq, inter_empty]) with h₃ | h₃
  · exact iff_of_true (h₃ (mem_image_of_mem _ hs)) (h₃ (mem_image_of_mem _ hs'))
  · exact iff_of_false (fun h₄ => h.disjoint.le_bot ⟨h₄, h₃ (mem_image_of_mem _ hs)⟩)
      fun h₄ => h.disjoint.le_bot ⟨h₄, h₃ (mem_image_of_mem _ hs')⟩

/-- A ribbon lies in `P` as a whole exactly when its middle does. -/
theorem IsSplit.strand_mem_iff (h : IsSplit X P Q D) (hP : IsPair P Q) (r : Fin D.graph.ribbons)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : D.strand r (1 / 2) ∈ P ↔ D.strand r s ∈ P :=
  hP.mem_iff (D.strand_contDiff r).continuous (fun _ ht => h.mem _ (D.mem_figure_fst r ht 0))
    ⟨by norm_num, by norm_num⟩ hs

open Classical in
/-- The directions of the ribbons of a diagram when those in `P` are run backwards. -/
def turnDir (P : Set (ℝ × ℝ × ℝ)) (D : Diagram A B) (r : Fin D.graph.ribbons) : Bool :=
  if D.strand r (1 / 2) ∈ P then !D.graph.dir r else D.graph.dir r

/-- The ribbons with a free end keep their directions. -/
theorem IsSplit.turnDir_eq (h : IsSplit X P Q D) (hP : IsPair P Q) (b : Fin D.graph.ribbons × Bool)
    (hb : D.graph.IsFree b) : turnDir P D b.1 = D.graph.dir b.1 := by
  refine if_neg fun h₁ => ?_
  have h₂ := hP.subset_openCube ((h.strand_mem_iff hP b.1 (level_mem_Icc b.2)).1 h₁)
  obtain ⟨top, a, -, -, -, h₃, -⟩ := D.free_end b hb
  rw [h₃] at h₂
  cases top
  · exact lt_irrefl _ h₂.2.1
  · exact lt_irrefl _ h₂.2.2

variable (hX : Xᘁ = X)

/-- The diagram with the ribbons in `P` run backwards. -/
abbrev turn (h : IsSplit X P Q D) (hP : IsPair P Q) : Diagram A B :=
  redirect D (turnDir P D) hX h.ribbon_eq (h.turnDir_eq hP)

/-- The figure of the diagram with the ribbons in `P` run backwards. -/
theorem figure_turn (h : IsSplit X P Q D) (hP : IsPair P Q) :
    (turn hX h hP).figure = turnFigure P D.figure := by
  classical
  have hs {r : Fin D.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :=
    h.strand_mem_iff hP r hs
  refine Prod.ext (Set.ext fun z => ?_) (congrArg range (funext fun c => Prod.ext rfl ?_))
  · constructor
    · rintro ⟨r, s, h₁, a, ha, b, hb, c, rfl⟩
      refine ⟨r, s, h₁, a, ha, b, hb, c, Prod.ext rfl (Prod.ext ?_ rfl)⟩
      change (if D.strand r s ∈ P then -((a * outward (turnDir P D r)) • deriv (D.strand r) s) else
        (a * outward (turnDir P D r)) • deriv (D.strand r) s) = _
      by_cases h₂ : D.strand r s ∈ P
      · rw [if_pos h₂, turnDir, if_pos ((hs h₁).2 h₂), outward_not, mul_neg, neg_smul, neg_neg]
      · rw [if_neg h₂, turnDir, if_neg fun h => h₂ ((hs h₁).1 h)]
    · rintro ⟨r, s, h₁, a, ha, b, hb, c, h₃⟩
      refine ⟨r, s, h₁, a, ha, b, hb, c, ?_⟩
      obtain ⟨z₁, z₂, z₃⟩ := z
      obtain ⟨rfl, h₄⟩ := Prod.mk.inj h₃
      obtain ⟨h₄, rfl⟩ := Prod.mk.inj h₄
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change z₂ = (a * outward (turnDir P D r)) • deriv (D.strand r) s
      by_cases h₂ : D.strand r s ∈ P
      · rw [if_pos h₂] at h₄
        rw [turnDir, if_pos ((hs h₁).2 h₂), outward_not, mul_neg, neg_smul, ← h₄, neg_neg]
      · rw [if_neg h₂] at h₄
        rw [turnDir, if_neg fun h => h₂ ((hs h₁).1 h)]
        exact h₄
  · exact arrow_redirect hX h.ribbon_eq (h.turnDir_eq hP) c

variable {W Y : Diagram A B} {c : Fin W.graph.coupons} {x₀ x₁ : ℝ}

/-- A diagram is split when the diagram from which one of its coupons is erased is split. -/
theorem IsSplit.of_isErasure (hY : IsSplit X P Q Y) (h : W.IsErasure c x₀ x₁ Y) :
    IsSplit X P Q W :=
  ⟨fun z hz => hY.1 z (h.figure_subset hz), fun z hz => hY.2 z (h.figure_subset hz)⟩

/-- To run the ribbons in `P` backwards is compatible with the erasure of a coupon. -/
theorem isErasure_turn (hW : IsSplit X P Q W) (hY : IsSplit X P Q Y) (hP : IsPair P Q)
    (h : W.IsErasure c x₀ x₁ Y) :
    (turn hX hW hP).IsErasure c x₀ x₁ (turn hX hY hP) where
  mark := by
    obtain ⟨b, t, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.mark.exists_legs
    refine ⟨h.mark.mem₀, h.mark.mem₁, ⟨b, t, h₁, h₂, h₃, h₄, h₅, ?_⟩, ?_⟩
    · have hc₀ : W.plaque c (chord x₀ x₁ 0) = W.strand b.1 (level b.2) := by
        rw [h₃, chord, zero_mul, add_zero]
      have hc₁ : W.plaque c (chord x₀ x₁ 1) = W.strand t.1 (level t.2) := by
        rw [h₄, chord, one_mul, add_sub_cancel]
      have hm (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) : W.plaque c (chord x₀ x₁ q) ∈ P ∪ Q := by
        rcases eq_or_lt_of_le hq.1 with rfl | h₇
        · rw [hc₀]
          exact hW.mem _ (W.mem_figure_fst b.1 (level_mem_Icc b.2) 0)
        rcases eq_or_lt_of_le hq.2 with rfl | h₈
        · rw [hc₁]
          exact hW.mem _ (W.mem_figure_fst t.1 (level_mem_Icc t.2) 0)
        obtain ⟨z, hz, e⟩ := h.chord_mem q ⟨h₇, h₈⟩
        exact e ▸ hY.mem z hz
      have h₇ : W.strand b.1 (1 / 2) ∈ P ↔ W.strand t.1 (1 / 2) ∈ P := by
        rw [hW.strand_mem_iff hP b.1 (level_mem_Icc b.2), hW.strand_mem_iff hP t.1
          (level_mem_Icc t.2), ← hc₀, ← hc₁]
        exact hP.mem_iff ((W.plaque_contDiff c).continuous.comp (continuous_chord x₀ x₁)) hm
          (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      change ((b.2 == turnDir P W b.1) == true) = ((t.2 == turnDir P W t.1) == false)
      change ((b.2 == W.graph.dir b.1) == true) = ((t.2 == W.graph.dir t.1) == false) at h₆
      unfold turnDir
      by_cases h₈ : W.strand t.1 (1 / 2) ∈ P
      · rw [if_pos h₈, if_pos (h₇.2 h₈)]
        revert h₆
        cases b.2 <;> cases t.2 <;> cases W.graph.dir b.1 <;> cases W.graph.dir t.1 <;> simp
      · rwa [if_neg h₈, if_neg fun h => h₈ (h₇.1 h)]
    · obtain ⟨Z, hZ⟩ := h.mark.identity
      exact ⟨Z, (arrow_redirect hX hW.ribbon_eq (hW.turnDir_eq hP) c).trans hZ⟩
  coupons := by
    rw [figure_turn, figure_turn, arrow_redirect hX hW.ribbon_eq (hW.turnDir_eq hP) c]
    exact h.coupons
  ribbons := by
    rw [figure_turn, figure_turn]
    ext z
    exact Set.ext_iff.1 h.ribbons _
  chord_mem q hq := by
    classical
    obtain ⟨z, hz, e⟩ := h.chord_mem q hq
    refine ⟨(z.1, if z.1 ∈ P then -z.2.1 else z.2.1, z.2.2), ?_, e⟩
    rw [figure_turn]
    change (z.1, if z.1 ∈ P then -(if z.1 ∈ P then -z.2.1 else z.2.1) else
      if z.1 ∈ P then -z.2.1 else z.2.1, z.2.2) ∈ Y.figure.1
    split_ifs
    · rwa [neg_neg]
    · exact hz
  front z hz q hq e := by
    rw [figure_turn] at hz
    exact h.front _ hz q hq e

/-- The presentations of a diagram give presentations of the diagram with some ribbons run
backwards. -/
theorem exists_presents_turn {W D : Diagram A B} (hD : IsSplit X P Q D) (hP : IsPair P Q)
    (h : W.Presents D) : ∃ hW : IsSplit X P Q W, (turn hX hW hP).Presents (turn hX hD hP) := by
  suffices h' : ∃ hW : IsSplit X P Q W,
      ReflTransGen (ErasesIn univ) (turn hX hW hP) (turn hX hD hP) from
    h'.imp fun hW h' => ⟨h.1, h'⟩
  refine h.2.head_induction_on ⟨hD, .refl⟩ ?_
  rintro W₀ W₁ ⟨c, x₀, x₁, her, -⟩ - ⟨h₁, ih⟩
  have h₀ := h₁.of_isErasure her
  exact ⟨h₀, ih.head ⟨c, x₀, x₁, isErasure_turn hX h₀ h₁ hP her, subset_univ _⟩⟩

section Strand

open Kirby Kirby.KirbyTangleCat FurtherNotions.KirbyPlug

attribute [local instance] rightRigidCategory Kirby.KirbyTangleCat.strandPairing

/-- **The value of a diagram of strands does not change when some ribbons are run backwards.** -/
theorem presentedVal_eq_of_turnFigure {E : Enlargement.{u} kirbyRings} {A B : Boundary E.Obj}
    {D D' : Diagram A B} (hD : IsSplit ⟨strand⟩ P Q D) (hP : IsPair P Q)
    (h : D'.figure = turnFigure P D.figure) (hA : A.IsCentred) (hB : B.IsCentred) :
    D'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB =
      D.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  obtain ⟨W, hW⟩ := D.exists_presents
  obtain ⟨hs, hW'⟩ := exists_presents_turn rfl hD hP hW
  rw [presentedVal_eq_of_figure_eq _ hA hB (h.trans (figure_turn rfl hD hP).symm),
    presentedVal_eq_of_presents _ hA hB hW', presentedVal_eq_of_presents _ hA hB hW]
  exact val_redirect hs.ribbon_eq (hs.turnDir_eq hP) hW.1 hA hB

end Strand

end FurtherNotions.KirbyValue

end
