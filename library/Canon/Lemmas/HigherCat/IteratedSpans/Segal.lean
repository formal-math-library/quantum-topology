import Canon.Lemmas.HigherCat.DiagramGluing
import Canon.Lemmas.HigherCat.IteratedSpans.Coextension
import Canon.Lemmas.HigherCat.IteratedSpans.Concatenation
import Canon.Lemmas.HigherCat.IteratedSpans.Steps

/-!
# The Segal condition of iterated spans

A grid of iterated spans with `a + b` steps in a direction is glued from its first `a` and its last
`b` steps, with an equivalence at their common place.  Hence the spaces of grids of iterated spans
form a Segal space in each direction.

## Main results

* `HigherCat.isSegalSpace_slice_spans`
-/

open CategoryTheory Simplicial Opposite Limits CartesianMonoidalCategory
open Supplements EquivalenceCategory CobordismSingularities.Pullback

noncomputable section

namespace HigherCat

open SpanShape

/-! ### Extensions by points -/

theorem eqToIso_inv_app_snd {A B C : Type*} [Category A] [Category B] [Category C]
    {F G : A ⥤ B × C} (h : F = G) (a : A) :
    ((eqToIso h).inv.app a).2 = eqToHom (congrArg (fun H => (H.obj a).2) h.symm) := by
  subst h
  rfl

theorem isWeakEquivalence_map_of_le {P : Type*} [PartialOrder P] (F : Pᵒᵖ ⥤ SSet.{0}) {x y : P}
    (h : y ≤ x) (h' : x ≤ y) : IsWeakEquivalence (F.map (homOfLE h).op) := by
  obtain rfl := le_antisymm h h'
  exact (congrArg IsWeakEquivalence (F.map_id _)).mpr (isWeakEquivalence_id _)

section

variable {R : Type} [SmallCategory R] {X Y : Type} [PartialOrder X] [PartialOrder Y] {e : X →o Y}
  {ν : Y →o X} (h₁ : ∀ x, ν (e x) = x) (h₂ : ∀ x y, e x ≤ y → e (ν y) ≤ y)
  {F : Yᵒᵖ × R ⥤ SSet.{0}} {d : Yᵒᵖ × R}

/-- The extension is a point at a shape that does not meet the part. -/
def isTerminalCoextend (G : Xᵒᵖ × R ⥤ SSet.{0}) (hd : ¬IsMet e ν d) :
    IsTerminal (((coextend R h₂).obj G).obj d) :=
  pointOff.isTerminal (IsMet.of_hom h₂) hd

/-- The extension of a diagram with contractible values has contractible values. -/
theorem isWeakEquivalence_toUnit_coextend {G : Xᵒᵖ × R ⥤ SSet.{0}}
    (h : IsWeakEquivalence (toUnit (G.obj ((reindexing R ν).obj d)))) :
    IsWeakEquivalence (toUnit (((coextend R h₂).obj G).obj d)) := by
  by_cases hd : IsMet e ν d
  · exact comp_toUnit (coextendEval h₂ G hd) ▸
      (isWeakEquivalence_of_isIso (coextendEval h₂ G hd)).comp h
  · exact .of_isTerminal (isTerminalCoextend h₂ G hd) isTerminalTensorUnit _

theorem isWeakEquivalence_coextendAdjunction_unit (hd : IsMet e ν d)
    (hd' : d.1.unop ≤ e (ν d.1.unop)) :
    IsWeakEquivalence (((coextendAdjunction h₁ h₂).unit.app F).app d) :=
  (isWeakEquivalence_of_isIso (coextendEval h₂ (reindexing R e ⋙ F) hd)).of_comp_right
    (isWeakEquivalence_map_of_le (Prod.sectL _ d.2 ⋙ F) hd hd')

theorem homEquiv_coextendAdjunction_eval {G : Xᵒᵖ × R ⥤ SSet.{0}} (g : reindexing R e ⋙ F ⟶ G)
    (hd : IsMet e ν d) :
    ((coextendAdjunction h₁ h₂).homEquiv F G g).app d ≫ coextendEval h₂ G hd =
      F.map (Prod.mkHom (homOfLE hd).op (𝟙 d.2)) ≫ g.app ((reindexing R ν).obj d) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- A map of the extensions of two diagrams that is given on a common part of their shapes, at a
shape that meets both. -/
theorem homEquiv_whiskerRight_eval {X₁ X₂ : Type} [PartialOrder X₁] [PartialOrder X₂]
    {e₁ : X₁ →o Y} {ν₁ : Y →o X₁} {i₁ : X →o X₁} {i₂ : X →o X₂} (h₁' : ∀ x, ν₁ (e₁ x) = x)
    (h₂' : ∀ x y, e₁ x ≤ y → e₁ (ν₁ y) ≤ y) {B : X₁ᵒᵖ × R ⥤ SSet.{0}} {A : X₂ᵒᵖ × R ⥤ SSet.{0}}
    (φ : reindexing R i₁ ⋙ B ⟶ reindexing R i₂ ⋙ A)
    (ε : reindexing R e ⟶ reindexing R i₁ ⋙ reindexing R e₁)
    (hε : (ε.app ((reindexing R ν).obj d)).2 = 𝟙 d.2) (hd : IsMet e ν d) (hd' : IsMet e₁ ν₁ d)
    (h : i₁ (ν d.1.unop) ≤ ν₁ d.1.unop) :
    ((coextendAdjunction h₁ h₂).homEquiv _ _ (Functor.whiskerRight ε ((coextend R h₂').obj B) ≫
      Functor.whiskerLeft (reindexing R i₁) ((coextendAdjunction h₁' h₂').counit.app B) ≫ φ)).app
        d ≫ coextendEval h₂ _ hd =
      coextendEval h₂' B hd' ≫ B.map (Prod.mkHom (homOfLE h).op (𝟙 d.2)) ≫
        φ.app ((reindexing R ν).obj d) := by
  refine (homEquiv_coextendAdjunction_eval h₁ h₂ _ hd).trans ?_
  have h₃ {a b c : X₁ᵒᵖ × R} {u : (reindexing R ν₁).obj d ⟶ a} {v : a ⟶ b} {w : b ⟶ c}
      {x : (reindexing R ν₁).obj d ⟶ c} (h : u.2 ≫ v.2 ≫ w.2 = x.2) :
      B.map u ≫ B.map v ≫ B.map w = B.map x := by
    rw [← B.map_comp, ← B.map_comp]
    exact congrArg B.map (Prod.ext (Subsingleton.elim _ _) h)
  exact congrArg (fun t => coextendEval h₂' B hd' ≫ t ≫ φ.app ((reindexing R ν).obj d))
    (h₃ ((Category.id_comp _).trans ((Category.comp_id _).trans hε)))

end

/-! ### The two parts of a grid -/

section

variable {R : Type} {n : ℕ} {m : SegalGamma} {i : Fin n} {k : Fin n → SimplexCategory} {a b : ℕ}
  {x : SliceShape m i k (a + b)} {r : R}

theorem isMet_before_iff : IsMet (slice i k (stepsBefore a b)) (slice i k (toBefore a b))
    (op x, r) ↔ ((x.box i).fst : ℕ) ≤ a :=
  slice_before_le_iff

theorem isMet_after_iff : IsMet (slice i k (stepsAfter a b)) (slice i k (toAfter a b))
    (op x, r) ↔ a ≤ ((x.box i).snd : ℕ) :=
  slice_after_le_iff

theorem isMet_place_iff : IsMet (SpanShape.map (𝟙 m)
    ((sliceFunctor i k).map (lastPlace a) ≫ (sliceFunctor i k).map (stepsBefore a b)))
      (slice i k (SimplexCategory.const _ _ 0)) (op x, r) ↔
        ((x.box i).fst : ℕ) ≤ a ∧ a ≤ ((x.box i).snd : ℕ) :=
  slice_place_le_iff

end

variable {R : Type} [SmallCategory R] (S : Set R) {n : ℕ} (m : SegalGamma) (i : Fin n)
  (k : Fin n → SimplexCategory) (a b : ℕ)

theorem IsSpanDiagram.reindexing_comp {S : Set R} {m : SegalGamma} {k k' : Fin n → SimplexCategory}
    {X : (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}} (hX : IsSpanDiagram S m k X) (κ : k' ⟶ k) :
    IsSpanDiagram S m k' (reindexing R (SpanShape.map (𝟙 m) κ) ⋙ X) :=
  ⟨fun r => (hX.1 r).comp (𝟙 m) κ, fun r hr _ => hX.2 r hr _⟩

/-- The extension by points of grids on the first `a` of `a + b` steps. -/
abbrev extendBefore : Coextension (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋a + b⦌))
    (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋a⦌)) (reindexing R (slice i k (stepsBefore a b))) :=
  spanCoextension S (κ := (sliceFunctor i k).map (stepsBefore a b))
    (ν := (sliceFunctor i k).map (toBefore a b)) slice_toBefore slice_before_le

/-- The extension by points of grids on the last `b` of `a + b` steps. -/
abbrev extendAfter : Coextension (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋a + b⦌))
    (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋b⦌)) (reindexing R (slice i k (stepsAfter a b))) :=
  spanCoextension S (κ := (sliceFunctor i k).map (stepsAfter a b))
    (ν := (sliceFunctor i k).map (toAfter a b)) slice_toAfter slice_after_le

/-- The extension by points of grids on the common place of the first and the last steps. -/
abbrev extendPlace : Coextension (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋a + b⦌))
    (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋0⦌))
    (reindexing R (slice i k (lastPlace a)) ⋙ reindexing R (slice i k (stepsBefore a b))) :=
  spanCoextension S
    (κ := (sliceFunctor i k).map (lastPlace a) ≫ (sliceFunctor i k).map (stepsBefore a b))
    (ν := (sliceFunctor i k).map (SimplexCategory.const _ _ 0)) slice_toPlace slice_place_le

theorem sliceFunctor_map_const_comp :
    (sliceFunctor i k).map (SimplexCategory.const _ _ 0) ≫ (sliceFunctor i k).map (stepsAfter a b) =
      (sliceFunctor i k).map (lastPlace a) ≫ (sliceFunctor i k).map (stepsBefore a b) := by
  rw [← Functor.map_comp, ← Functor.map_comp, const_stepsAfter]

variable (R)

theorem reindexing_const_comp : reindexing R (slice i k (SimplexCategory.const _ _ 0)) ⋙
    reindexing R (slice (m := m) i k (stepsAfter a b)) =
      reindexing R (slice i k (lastPlace a)) ⋙ reindexing R (slice i k (stepsBefore a b)) :=
  congrArg (fun κ => reindexing R (SpanShape.map (𝟙 m) κ)) (sliceFunctor_map_const_comp i k a b)

/-- The common place is the first one of the last steps and the last one of the first steps. -/
abbrev placeIso : reindexing R (slice i k (SimplexCategory.const _ _ 0)) ⋙
    reindexing R (slice (m := m) i k (stepsAfter a b)) ≅
      reindexing R (slice i k (lastPlace a)) ⋙ reindexing R (slice i k (stepsBefore a b)) :=
  eqToIso (reindexing_const_comp R m i k a b)

variable {R}

/-- Pairs of grids on the first and on the last steps, with an equivalence at the common place. -/
abbrev GridPair : Type 1 :=
  Comma (spanReindex S (𝟙 m) ((sliceFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0)))
    (spanReindex S (𝟙 m) ((sliceFunctor i k).map (lastPlace a)))

/-! ### Gluing the two parts -/

section

variable {S m i k a b} (c : GridPair S m i k a b)

/-- The first part of a pair at the common place. -/
abbrev GridPair.place : (SliceShape m i k 0)ᵒᵖ × R ⥤ SSet.{0} :=
  reindexing R (slice i k (lastPlace a)) ⋙ c.right.diagram

/-- The map from the extension of the first part of a pair to that of the common place. -/
abbrev legBefore : (extendBefore S m i k a b).functor.obj c.right.diagram ⟶
    (extendPlace S m i k a b).functor.obj c.place :=
  (leftLeg (extendBefore S m i k a b) (extendPlace S m i k a b)).app c

/-- The map from the extension of the second part of a pair to that of the common place. -/
abbrev legAfter : (extendAfter S m i k a b).functor.obj c.left.diagram ⟶
    (extendPlace S m i k a b).functor.obj c.place :=
  (rightLeg (extendAfter S m i k a b) (extendPlace S m i k a b) (placeIso R m i k a b)).app c

section

variable {x : SliceShape m i k (a + b)} (r : R) (h₁ : ((x.box i).fst : ℕ) ≤ a)
  (h₂ : a ≤ ((x.box i).snd : ℕ))

theorem legBefore_eval : (legBefore c).app (op x, r) ≫
      coextendEval slice_place_le c.place (isMet_place_iff.2 ⟨h₁, h₂⟩) =
    coextendEval slice_before_le c.right.diagram (isMet_before_iff.2 h₁) ≫
      c.right.diagram.map (Prod.mkHom (homOfLE (slice_lastPlace_le h₂)).op (𝟙 r)) :=
  (homEquiv_coextendAdjunction_eval slice_toPlace slice_place_le _ _).trans
    (congrArg (coextendEval slice_before_le _ (isMet_before_iff.2 h₁) ≫ ·)
      ((c.right.diagram.map_comp _ _).symm.trans (congrArg c.right.diagram.map
        (Prod.ext (Subsingleton.elim _ _) (Category.comp_id _)))))

theorem legAfter_eval : (legAfter c).app (op x, r) ≫
      coextendEval slice_place_le c.place (isMet_place_iff.2 ⟨h₁, h₂⟩) =
    coextendEval slice_after_le c.left.diagram (isMet_after_iff.2 h₂) ≫
      c.left.diagram.map (Prod.mkHom (homOfLE (slice_firstPlace_le h₁)).op (𝟙 r)) ≫
        c.hom.1.app ((reindexing R (slice i k (SimplexCategory.const _ _ 0))).obj (op x, r)) :=
  homEquiv_whiskerRight_eval slice_toPlace slice_place_le slice_toAfter slice_after_le _ _
    (eqToIso_inv_app_snd _ _) (isMet_place_iff.2 ⟨h₁, h₂⟩) (isMet_after_iff.2 h₂)
    (slice_firstPlace_le h₁)

include h₁ h₂

theorem isWeakEquivalence_legBefore (h : IsWeakEquivalence (c.right.diagram.map
    (Prod.mkHom (homOfLE (slice_lastPlace_le h₂)).op (𝟙 r)))) :
    IsWeakEquivalence ((legBefore c).app (op x, r)) :=
  (isWeakEquivalence_of_isIso (coextendEval slice_place_le c.place
    (isMet_place_iff.2 ⟨h₁, h₂⟩))).of_comp_right
      ((congrArg IsWeakEquivalence (legBefore_eval c r h₁ h₂)).mpr ((isWeakEquivalence_of_isIso
        (coextendEval slice_before_le c.right.diagram (isMet_before_iff.2 h₁))).comp h))

theorem isWeakEquivalence_legAfter (h : IsWeakEquivalence (c.left.diagram.map
    (Prod.mkHom (homOfLE (slice_firstPlace_le h₁)).op (𝟙 r)))) :
    IsWeakEquivalence ((legAfter c).app (op x, r)) :=
  (isWeakEquivalence_of_isIso (coextendEval slice_place_le c.place
    (isMet_place_iff.2 ⟨h₁, h₂⟩))).of_comp_right
      ((congrArg IsWeakEquivalence (legAfter_eval c r h₁ h₂)).mpr ((isWeakEquivalence_of_isIso
        (coextendEval slice_after_le c.left.diagram (isMet_after_iff.2 h₂))).comp
          (h.comp (c.hom.2 _))))

end

/-- The map of the second part is an equivalence at the first steps. -/
theorem isWeakEquivalence_legAfter_before (x : SliceShape m i k a) (r : R) :
    IsWeakEquivalence ((legAfter c).app (op (slice i k (stepsBefore a b) x), r)) := by
  have h₁ := slice_before_le_iff.1 (slice_before_le (b := b) x _ le_rfl)
  by_cases h₂ : IsMet (slice i k (stepsAfter a b)) (slice i k (toAfter a b))
    (op (slice i k (stepsBefore a b) x), r)
  · exact isWeakEquivalence_legAfter c r h₁ (isMet_after_iff.1 h₂) (isWeakEquivalence_map_of_le
      (Prod.sectL _ r ⋙ c.left.diagram) (slice_firstPlace_le h₁) (slice_before_toAfter_le x))
  · exact .of_isTerminal (isTerminalCoextend slice_after_le c.left.diagram h₂)
      (isTerminalCoextend slice_place_le c.place fun h =>
        h₂ (isMet_after_iff.2 (isMet_place_iff.1 h).2)) _

/-- The map of the first part is an equivalence at the last steps. -/
theorem isWeakEquivalence_legBefore_after (x : SliceShape m i k b) (r : R) :
    IsWeakEquivalence ((legBefore c).app (op (slice i k (stepsAfter a b) x), r)) := by
  have h₂ := slice_after_le_iff.1 (slice_after_le (a := a) x _ le_rfl)
  by_cases h₁ : IsMet (slice i k (stepsBefore a b)) (slice i k (toBefore a b))
    (op (slice i k (stepsAfter a b) x), r)
  · exact isWeakEquivalence_legBefore c r (isMet_before_iff.1 h₁) h₂ (isWeakEquivalence_map_of_le
      (Prod.sectL _ r ⋙ c.right.diagram) (slice_lastPlace_le h₂) (slice_after_toBefore_le x))
  · exact .of_isTerminal (isTerminalCoextend slice_before_le c.right.diagram h₁)
      (isTerminalCoextend slice_place_le c.place fun h =>
        h₁ (isMet_before_iff.2 (isMet_place_iff.1 h).1)) _

/-- **Gluing of grids of iterated spans.** Two grids with an equivalence at their common place are
glued to a grid of iterated spans. -/
theorem isSpanDiagram_glue : IsSpanDiagram S m ((sliceFunctor i k).obj ⦋a + b⦌)
    ((glue (extendBefore S m i k a b) (extendAfter S m i k a b) (extendPlace S m i k a b)
      (placeIso R m i k a b)).obj c) := by
  have hA := c.right.property
  have hB := c.left.property
  refine ⟨fun r => ?_, fun r hr x => ?_⟩
  · refine isSpanFamily_hoPullbackFunctor (i := i) (a := a)
      (φ₁ := fun x => IsMet (slice i k (stepsBefore a b)) (slice i k (toBefore a b)) (x, r))
      (φ₂ := fun x => IsMet (slice i k (stepsAfter a b)) (slice i k (toAfter a b)) (x, r))
      (φ₀ := fun x => IsMet (SpanShape.map (𝟙 m)
        ((sliceFunctor i k).map (lastPlace a) ≫ (sliceFunctor i k).map (stepsBefore a b)))
          (slice i k (SimplexCategory.const _ _ 0)) (x, r))
      (h₁ := fun _ _ f => IsMet.of_hom slice_before_le (Prod.mkHom f (𝟙 r)))
      (h₂ := fun _ _ f => IsMet.of_hom slice_after_le (Prod.mkHom f (𝟙 r)))
      (h₀ := fun _ _ f => IsMet.of_hom slice_place_le (Prod.mkHom f (𝟙 r)))
      (F₁ := Prod.sectL _ r ⋙ reindexing R (slice i k (toBefore a b)) ⋙ c.right.diagram)
      (F₂ := Prod.sectL _ r ⋙ reindexing R (slice i k (toAfter a b)) ⋙ c.left.diagram)
      (F₀ := Prod.sectL _ r ⋙ reindexing R (slice i k (SimplexCategory.const _ _ 0)) ⋙ c.place)
      (Functor.whiskerLeft (Prod.sectL _ r) (legBefore c))
      (Functor.whiskerLeft (Prod.sectL _ r) (legAfter c))
      ((hA.1 r).comp (𝟙 m) ((sliceFunctor i k).map _))
      ((hB.1 r).comp (𝟙 m) ((sliceFunctor i k).map _))
      ((hA.1 r).comp (𝟙 m) ((sliceFunctor i k).map _ ≫ (sliceFunctor i k).map _))
      (fun _ => isMet_before_iff) (fun _ => isMet_after_iff)
      (fun _ => isMet_place_iff.trans (and_congr isMet_before_iff isMet_after_iff).symm)
      (fun x y h ho hl e ha => ?_) (fun x y h ho hl e ha => ?_) (fun x y h ho hl => ?_)
      (fun x hx j hj e => ?_) (fun x hx j hj e => ?_)
    · have h' : a ≤ ((y.box i).snd : ℕ) := isMet_after_iff.1 ha
      exact isWeakEquivalence_map_of_le (Prod.sectL _ r ⋙ c.right.diagram)
        ((slice i k (toBefore a b)).monotone h) ((slice_le_slice (φ := fun u => min u a)
          (ψ := fun u => min u a) (fun _ => rfl) (fun _ => rfl) (fun j hj => (ho j hj).symm)
            hl.symm).2 ⟨by rw [e], by omega⟩)
    · have h' : ((y.box i).fst : ℕ) ≤ a := isMet_before_iff.1 ha
      exact isWeakEquivalence_map_of_le (Prod.sectL _ r ⋙ c.left.diagram)
        ((slice i k (toAfter a b)).monotone h) ((slice_le_slice (φ := fun u => u - a)
          (ψ := fun u => u - a) (fun _ => rfl) (fun _ => rfl) (fun j hj => (ho j hj).symm)
            hl.symm).2 ⟨by omega, by rw [e]⟩)
    · exact isWeakEquivalence_map_of_le (Prod.sectL _ r ⋙ c.place)
        ((slice i k (SimplexCategory.const _ _ 0)).monotone h) ((slice_le_slice (φ := fun _ => 0)
          (ψ := fun _ => 0) (fun _ => rfl) (fun _ => rfl) (fun j hj => (ho j hj).symm)
            hl.symm).2 ⟨le_rfl, le_rfl⟩)
    · obtain ⟨h₁, h₂⟩ := isMet_place_iff.1 hx
      refine isWeakEquivalence_legBefore c r h₁ h₂ ((hA.1 r).isWeakEquivalence (i := j)
        (slice_lastPlace_le h₂) (congrArg ((sliceFunctor i k).map _ j).toOrderHom e)
        (fun j' h => ?_) rfl)
      rw [← slice_comp]
      exact slice_box_of_ne (h.trans hj).ne _ _ x
    · obtain ⟨h₁, h₂⟩ := isMet_place_iff.1 hx
      refine isWeakEquivalence_legAfter c r h₁ h₂ ((hB.1 r).isWeakEquivalence (i := j)
        (slice_firstPlace_le h₁) (congrArg ((sliceFunctor i k).map _ j).toOrderHom e)
        (fun j' h => ?_) rfl)
      rw [← slice_comp]
      exact slice_box_of_ne (h.trans hj).ne _ _ x
  · have h₁ := isWeakEquivalence_toUnit_coextend (d := (x, r))
      (slice_before_le (m := m) (i := i) (k := k) (a := a) (b := b)) (hA.2 r hr _)
    have h₂ := isWeakEquivalence_toUnit_coextend (d := (x, r))
      (slice_after_le (m := m) (i := i) (k := k) (a := a) (b := b)) (hB.2 r hr _)
    have h₀ := isWeakEquivalence_toUnit_coextend (d := (x, r)) (G := c.place) (e := SpanShape.map
      (𝟙 m) ((sliceFunctor i k).map (lastPlace a) ≫ (sliceFunctor i k).map (stepsBefore a b)))
      (ν := slice i k (SimplexCategory.const _ _ 0)) slice_place_le (hA.2 r hr _)
    have h : IsWeakEquivalence ((legAfter c).app (x, r)) :=
      h₀.of_comp_right ((congrArg IsWeakEquivalence (comp_toUnit _)).mpr h₂)
    exact comp_toUnit (hoPullback.fst ((legBefore c).app (x, r)) _) ▸
      (@isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ _ _ _ _ h
        ((extendBefore S m i k a b).kanComplex_functor hA _)
        ((extendAfter S m i k a b).kanComplex_functor hB _)
        ((extendPlace S m i k a b).kanComplex_functor (hA.reindexing_comp _) _)).comp h₁

/-- A grid of iterated spans is glued from its two parts. -/
theorem isWeakEquivalence_toGlue
    (F : EquivalenceCategory (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋a + b⦌)))
    (x : SliceShape m i k (a + b)) (r : R) :
    IsWeakEquivalence ((toGlue (extendBefore S m i k a b) (extendAfter S m i k a b)
      (extendPlace S m i k a b) (placeIso R m i k a b) (fun _ hX => hX.reindexing_comp _)
      (fun _ hX => hX.reindexing_comp _) F).app (op x, r)) := by
  let c : GridPair S m i k a b := (parts (extendBefore S m i k a b) (extendAfter S m i k a b)
    (placeIso R m i k a b) (fun _ hX => hX.reindexing_comp _)
    (fun _ hX => hX.reindexing_comp _)).obj F
  have w := congrArg (fun t => t.app (op x, r)) (unit_comp_legs (extendBefore S m i k a b)
    (extendAfter S m i k a b) (extendPlace S m i k a b) (placeIso R m i k a b)
    (hs := fun _ hX => hX.reindexing_comp _) (ht := fun _ hX => hX.reindexing_comp _) F)
  refine @IsHomotopyPullback.isWeakEquivalence_lift _ _ _ _ _ _ _ _
    ((extendBefore S m i k a b).kanComplex_functor c.right.property _)
    ((extendAfter S m i k a b).kanComplex_functor c.left.property _)
    ((extendPlace S m i k a b).kanComplex_functor (c.right.property.reindexing_comp _) _)
    (?_ : IsHomotopyPullback _ _ _ _)
  by_cases h₁ : IsMet (slice i k (stepsBefore a b)) (slice i k (toBefore a b)) (op x, r)
  · by_cases h₂ : IsMet (slice i k (stepsAfter a b)) (slice i k (toAfter a b)) (op x, r)
    · have d₁ := isMet_before_iff.1 h₁
      have d₂ := isMet_after_iff.1 h₂
      have h := isCut_steps d₁ d₂
      have H := (F.property.1 r).isHomotopyPullback h h.le.1 h.le.2.1 h.le.2.2.1 h.le.2.2.2
      refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
        (isWeakEquivalence_of_isIso (coextendEval slice_before_le c.right.diagram h₁))
        (isWeakEquivalence_of_isIso (coextendEval slice_after_le c.left.diagram h₂))
        (isWeakEquivalence_of_isIso (coextendEval slice_place_le c.place
          (isMet_place_iff.2 ⟨d₁, d₂⟩))) (Category.id_comp _).symm (Category.id_comp _).symm
        (legBefore_eval c r d₁ d₂) ((legAfter_eval c r d₁ d₂).trans
          (congrArg (coextendEval slice_after_le c.left.diagram h₂ ≫ ·) ?_)) w H.w).2 H
      exact (F.diagram.map_comp _ _).symm.trans (congrArg F.diagram.map
        (Prod.ext (Subsingleton.elim _ _) ((Category.id_comp _).trans
          (eqToIso_inv_app_snd (reindexing_const_comp R m i k a b).symm _))))
    · exact (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ (.of_isTerminal
        (isTerminalCoextend slice_after_le c.left.diagram h₂) (isTerminalCoextend slice_place_le
          c.place fun h => h₂ (isMet_after_iff.2 (isMet_place_iff.1 h).2)) _)).2
        ⟨w, isWeakEquivalence_coextendAdjunction_unit slice_toBefore slice_before_le h₁
          (le_slice_before (not_le.1 fun h => h₂ (isMet_after_iff.2 h)).le)⟩
  · have h₂ : a < ((x.box i).fst : ℕ) := not_le.1 fun h => h₁ (isMet_before_iff.2 h)
    exact (isHomotopyPullback_flip_iff _ _ _ _).2
      ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _ (.of_isTerminal
        (isTerminalCoextend slice_before_le c.right.diagram h₁) (isTerminalCoextend slice_place_le
          c.place fun h => h₁ (isMet_before_iff.2 (isMet_place_iff.1 h).1)) _)).2
        ⟨w.symm, isWeakEquivalence_coextendAdjunction_unit slice_toAfter slice_after_le
          (isMet_after_iff.2 (h₂.le.trans (x.box i).fst_le_snd)) (le_slice_after h₂.le)⟩)

end

/-- The grids of iterated spans with `a + b` steps are the pairs of grids with `a` and with `b`
steps and an equivalence at their common place. -/
theorem isWeakEquivalence_nerveMap_parts_stepsBefore :
    IsWeakEquivalence (nerveMap (parts (extendBefore S m i k a b) (extendAfter S m i k a b)
      (placeIso R m i k a b) (fun _ hX => hX.reindexing_comp _)
      (fun _ hX => hX.reindexing_comp _))) := by
  refine isWeakEquivalence_nerveMap_parts _ _ (extendPlace S m i k a b) _ (fun X hX => ?_)
    isSpanDiagram_glue (fun c x => ?_) (fun c x => ?_)
    (fun F x => isWeakEquivalence_toGlue F x.1.unop x.2)
  · have hK (d) : SSet.KanComplex (X.obj d) := (hX.1 d.2).kanComplex d.1
    exact (isSpanDiagram_iff (F := X ⋙ ihom Δ[1]) (G := X)
      { app d := pathSpace.ev (X.obj d) 0
        naturality _ _ f := pathSpace.map_ev (X.map f) 0 }
      (fun d => isWeakEquivalence_pathSpace_ev (X.obj d) 0)
      (fun d => inferInstanceAs (SSet.KanComplex ((ihom Δ[1]).obj (X.obj d)))) hK).2 hX
  · exact @isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _ _ _ _ _
      (isWeakEquivalence_legAfter_before c x.1.unop x.2)
      ((extendBefore S m i k a b).kanComplex_functor c.right.property _)
      ((extendAfter S m i k a b).kanComplex_functor c.left.property _)
      ((extendPlace S m i k a b).kanComplex_functor (c.right.property.reindexing_comp _) _)
  · exact @isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence _ _ _ _
      (isWeakEquivalence_legBefore_after c x.1.unop x.2) _
      ((extendBefore S m i k a b).kanComplex_functor c.right.property _)
      ((extendAfter S m i k a b).kanComplex_functor c.left.property _)
      ((extendPlace S m i k a b).kanComplex_functor (c.right.property.reindexing_comp _) _)

/-- **The Segal condition of iterated spans.** In each direction the spaces of grids of iterated
spans form a Segal space. -/
theorem isSegalSpace_slice_spans : IsSegalSpace (((spans n S).obj m).slice i k) := by
  refine ⟨fun _ => kanComplex_kanReplacement_obj _, fun a b => ?_⟩
  have w : spanReindex S (𝟙 m) ((sliceFunctor i k).map (stepsBefore a b)) ⋙
      spanReindex S (𝟙 m) ((sliceFunctor i k).map (lastPlace a)) =
        spanReindex S (𝟙 m) ((sliceFunctor i k).map (stepsAfter a b)) ⋙
          spanReindex S (𝟙 m) ((sliceFunctor i k).map (SimplexCategory.const _ _ 0)) :=
    congrArg (spanReindex S (𝟙 m)) (sliceFunctor_map_const_comp i k a b).symm
  have h := isHomotopyPullback_nerveMap_of_comma
    (fun _ _ f => isWeakEquivalence_nerveMap_map_place S 0 f) w
    (exchange_eqToIso _ _ _ _ (reindexing_const_comp R m i k a b) w)
    (isWeakEquivalence_nerveMap_parts_stepsBefore S m i k a b)
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_kanReplacementUnit_app _)
    (isWeakEquivalence_kanReplacementUnit_app _) (isWeakEquivalence_kanReplacementUnit_app _)
    (isWeakEquivalence_kanReplacementUnit_app _) (kanReplacementUnit.naturality _)
    (kanReplacementUnit.naturality _) (kanReplacementUnit.naturality _)
    (kanReplacementUnit.naturality _) h.w ?_).1 h
  exact (kanReplacement.map_comp _ _).symm.trans
    ((congrArg kanReplacement.map h.w).trans (kanReplacement.map_comp _ _))

end HigherCat
