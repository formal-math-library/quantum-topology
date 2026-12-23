import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutExistence
import Canon.Lemmas.FurtherTheory.SphereLinkValue.PairExchange
import Canon.Lemmas.Tangle.Ribbon.WordTops

/-!
# Moves of words of slabs

Two words of slabs with the same class of framed tangles are related by moves that replace a part
of a word by another one with the same class, which has no closed component.

## Main definitions and results

* `FurtherTheory.WordMove`: the moves.
* `FurtherTheory.eqvGen_wordMove_of_wordClass_eq`: words with the same class are related by them.
-/

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous.WordCat

namespace FurtherTheory

/-- A part of a word is replaced by another one with the same class, which has no closed
component. -/
inductive WordMove {X Y : RibbonCat.Diag} : Word X Y → Word X Y → Prop
  | mk {A B : RibbonCat.Diag} (p : Word X A) (u u' : Word A B) (q : Word B Y)
      (h : FramedHom.stacking.wordClass u.slabs u.isPath =
        FramedHom.stacking.wordClass u'.slabs u'.isPath)
      (hc : (FramedHom.stacking.wordClass u.slabs u.isPath).NoCircles) :
      WordMove (p.comp (u.comp q)) (p.comp (u'.comp q))

theorem word_ext {X Y : RibbonCat.Diag} {f g : Word X Y} (h : f.slabs = g.slabs) : f = g := by
  cases f; cases g; cases h; rfl

theorem WordMove.of_slabs {X Y A B : RibbonCat.Diag} {f g : Word X Y} (p : Word X A)
    (u u' : Word A B) (q : Word B Y) (hf : f.slabs = p.slabs ++ (u.slabs ++ q.slabs))
    (hg : g.slabs = p.slabs ++ (u'.slabs ++ q.slabs))
    (h : FramedHom.stacking.wordClass u.slabs u.isPath =
      FramedHom.stacking.wordClass u'.slabs u'.isPath)
    (hc : (FramedHom.stacking.wordClass u.slabs u.isPath).NoCircles) : WordMove f g := by
  obtain rfl : f = p.comp (u.comp q) := word_ext hf
  obtain rfl : g = p.comp (u'.comp q) := word_ext hg
  exact .mk p u u' q h hc

theorem WordMove.comp_left {X Y Z : RibbonCat.Diag} (f : Word X Y) {g g' : Word Y Z}
    (h : WordMove g g') : WordMove (f.comp g) (f.comp g') := by
  obtain ⟨p, u, u', q, h, hc⟩ := h
  exact .of_slabs (f.comp p) u u' q (by simp [Word.comp]) (by simp [Word.comp]) h hc

theorem WordMove.comp_right {X Y Z : RibbonCat.Diag} (g : Word Y Z) {f f' : Word X Y}
    (h : WordMove f f') : WordMove (f.comp g) (f'.comp g) := by
  obtain ⟨p, u, u', q, h, hc⟩ := h
  exact .of_slabs p u u' (q.comp g) (by simp [Word.comp]) (by simp [Word.comp]) h hc

/-- The class of a word with passive strands on its left. -/
theorem wordClass_whiskerLeft (Z : RibbonCat.Diag) {X Y : RibbonCat.Diag} (f : Word X Y) :
    FramedHom.stacking.wordClass (f.whiskerLeft Z).slabs (f.whiskerLeft Z).isPath =
      FramedHom.stacking.tensor (FramedHom.strands Z.as)
        (FramedHom.stacking.wordClass f.slabs f.isPath) :=
  FramedHom.stacking.model.path_addLeft Z.as f.isPath _

/-- The class of a word with passive strands on its right. -/
theorem wordClass_whiskerRight {X Y : RibbonCat.Diag} (f : Word X Y) (Z : RibbonCat.Diag) :
    FramedHom.stacking.wordClass (f.whiskerRight Z).slabs (f.whiskerRight Z).isPath =
      FramedHom.stacking.tensor (FramedHom.stacking.wordClass f.slabs f.isPath)
        (FramedHom.strands Z.as) :=
  FramedHom.stacking.model.path_addRight Z.as f.isPath _

theorem WordMove.whiskerLeft (Z : RibbonCat.Diag) {X Y : RibbonCat.Diag} {f g : Word X Y}
    (h : WordMove f g) : WordMove (f.whiskerLeft Z) (g.whiskerLeft Z) := by
  obtain ⟨p, u, u', q, h, hc⟩ := h
  refine .of_slabs (p.whiskerLeft Z) (u.whiskerLeft Z) (u'.whiskerLeft Z) (q.whiskerLeft Z)
    (by simp [Word.comp, Word.whiskerLeft]) (by simp [Word.comp, Word.whiskerLeft]) ?_ ?_
  · rw [wordClass_whiskerLeft, wordClass_whiskerLeft, h]
  · rw [wordClass_whiskerLeft]
    exact noCircles_tensor (noCircles_strands _) hc

theorem WordMove.whiskerRight {X Y : RibbonCat.Diag} {f g : Word X Y} (h : WordMove f g)
    (Z : RibbonCat.Diag) : WordMove (f.whiskerRight Z) (g.whiskerRight Z) := by
  obtain ⟨p, u, u', q, h, hc⟩ := h
  refine .of_slabs (p.whiskerRight Z) (u.whiskerRight Z) (u'.whiskerRight Z) (q.whiskerRight Z)
    (by simp [Word.comp, Word.whiskerRight]) (by simp [Word.comp, Word.whiskerRight]) ?_ ?_
  · rw [wordClass_whiskerRight, wordClass_whiskerRight, h]
  · rw [wordClass_whiskerRight]
    exact noCircles_tensor hc (noCircles_strands _)

/-! ### The relations of the presented category -/

theorem noCircles_slabClass (s : Slab RibbonCat.sig) :
    (FramedHom.stacking.slabClass s).NoCircles := by
  refine noCircles_tensor (noCircles_strands _) (noCircles_tensor ?_ (noCircles_strands _))
  rcases s with ⟨l, g | x | x, r⟩
  · exact noCircles_crossing _ _ _
  · exact ⟨_, FramedTangleB.cup x, FramedHom.isClassOf_mk _ _⟩
  · exact ⟨_, FramedTangleB.cap x, FramedHom.isClassOf_mk _ _⟩

/-- The class of a slab on top of a class without closed components has none when the colours
between them are determined by the others. -/
theorem noCircles_comp_slab {a b c : List Bool} {f : FramedHom a b} (hf : f.NoCircles)
    (s : Slab RibbonCat.sig) (h : IsPath b [s] c)
    (hmid : ∀ α γ β β' : List Bool, f.Admits α β → (FramedHom.stacking.slabClass s).Admits β γ →
      f.Admits α β' → (FramedHom.stacking.slabClass s).Admits β' γ → β = β') :
    (FramedHom.stacking.comp f (FramedHom.stacking.wordClass [s] h)).NoCircles := by
  obtain ⟨rfl, rfl⟩ := h
  have e : FramedHom.stacking.wordClass [s] ⟨rfl, rfl⟩ = FramedHom.stacking.slabClass s :=
    FramedHom.stacking.comp_strands _
  rw [e]
  exact FramedHom.stacking.noCircles_comp_of_mid_unique hf (noCircles_slabClass s) hmid

/-- The class of one side of a basic relation between words has no closed component. -/
theorem noCircles_of_basic {u u' : List (Slab RibbonCat.sig)} (hb : Basic u u') {a b : List Bool}
    (h : IsPath a u b) : (FramedHom.stacking.wordClass u h).NoCircles := by
  have key : ∀ {a b : List Bool} {u : List (Slab RibbonCat.sig)}, Basic u [] →
      ∀ h : IsPath a u b, (FramedHom.stacking.wordClass u h).NoCircles := by
    intro a b u hb h
    obtain rfl : a = b := hb.isPath h
    exact (congrArg FramedHom.NoCircles (FramedHom.stacking.model.path_basic hb h rfl)).mpr
      (noCircles_strands a)
  cases hb with
  | interchange l m r g g' =>
    obtain ⟨rfl, h'⟩ := h
    refine noCircles_comp_slab (noCircles_slabClass _) _ h' ?_
    intro α γ β β' h₁ h₂ h₃ h₄
    rw [RibbonCat.admits_slabClass_iff] at h₁ h₂ h₃ h₄
    obtain ⟨l₁, m₁, n₁, r₁, rfl, rfl, hl₁, hr₁, hg₁⟩ := h₁
    obtain ⟨l₂, m₂, n₂, r₂, e₂, rfl, hl₂, hr₂, hg₂⟩ := h₂
    obtain ⟨l₃, m₃, n₃, r₃, e₃, rfl, hl₃, hr₃, hg₃⟩ := h₃
    obtain ⟨l₄, m₄, n₄, r₄, e₄, e₅, hl₄, hr₄, hg₄⟩ := h₄
    obtain ⟨rfl, e₆⟩ := List.append_inj e₃ (hl₁.trans hl₃.symm)
    obtain ⟨rfl, rfl⟩ := List.append_inj' e₆ (hr₁.trans hr₃.symm)
    obtain ⟨rfl, -⟩ := List.append_inj e₅ (hl₂.trans hl₄.symm)
    have hn : ∀ {m n : List Bool}, RibbonCat.GenAdmits g m n → n.length = g.cod.length := by
      intro m n h
      rcases g with g | x | x <;> obtain ⟨_, h⟩ := h
      · obtain ⟨_, -, rfl⟩ := h
        rfl
      · rw [h.2]
        rfl
      · rw [h.2]
        rfl
    have e : ∀ {n t : List Bool}, n.length = g.cod.length → l₁ ++ (n ++ r₁) = l₂ ++ t →
        l₁ ++ n = l₂.take (l₁.length + g.cod.length) := by
      intro n t h h'
      have h₁ : (l₁ ++ (n ++ r₁)).take (l₁.length + g.cod.length) = l₁ ++ n := by
        rw [← List.append_assoc, List.take_left' (by rw [List.length_append, h])]
      have h₂ : l₁.length + g.cod.length ≤ l₂.length := by
        rw [hl₁, hl₂]
        simp
      rw [← h₁, h', List.take_append_of_le_length h₂]
    rw [← List.append_assoc, ← List.append_assoc, e (hn hg₁) e₂, e (hn hg₃) e₄]
  | zig l r x => exact key (.zig l r x) h
  | zag l r x => exact key (.zag l r x) h

theorem isDet_cap (s : Bool) : IsDet (FramedHom.cap s) := by
  intro α β β' h h'
  obtain ⟨_, -, rfl⟩ := (RibbonCat.admits_genClass_iff (.cap s)).1 h
  obtain ⟨_, -, rfl⟩ := (RibbonCat.admits_genClass_iff (.cap s)).1 h'
  rfl

/-- The class of a diagram has no closed component and its lower colours determine the upper
ones. -/
def IsSimple {A B : RibbonCat.Diag} (f : A ⟶ B) : Prop :=
  (FramedHom.stacking.eval f).NoCircles ∧ IsDet (FramedHom.stacking.eval f)

theorem IsSimple.noCircles_comp {A B C : RibbonCat.Diag} {f : A ⟶ B} (hf : IsSimple f)
    {g : B ⟶ C} (hg : (FramedHom.stacking.eval g).NoCircles) :
    (FramedHom.stacking.eval (f ≫ g)).NoCircles := by
  rw [FramedHom.stacking.eval_comp]
  exact hf.2.noCircles_comp hf.1 hg

theorem IsSimple.comp {A B C : RibbonCat.Diag} {f : A ⟶ B} (hf : IsSimple f) {g : B ⟶ C}
    (hg : IsSimple g) : IsSimple (f ≫ g) :=
  ⟨hf.noCircles_comp hg.1, by rw [FramedHom.stacking.eval_comp]; exact hf.2.comp hg.2⟩

theorem IsSimple.whiskerLeft (Z : RibbonCat.Diag) {A B : RibbonCat.Diag} {f : A ⟶ B}
    (hf : IsSimple f) : IsSimple (Z ◁ f) := by
  unfold IsSimple
  rw [FramedHom.stacking.eval_whiskerLeft]
  exact ⟨noCircles_tensor (noCircles_strands _) hf.1, (isDet_strands _).tensor hf.2⟩

theorem IsSimple.whiskerRight {A B : RibbonCat.Diag} {f : A ⟶ B} (hf : IsSimple f)
    (Z : RibbonCat.Diag) : IsSimple (f ▷ Z) := by
  unfold IsSimple
  rw [FramedHom.stacking.eval_whiskerRight]
  exact ⟨noCircles_tensor hf.1 (noCircles_strands _), hf.2.tensor (isDet_strands _)⟩

/-- The class of an empty word. -/
theorem isSimple_ofEq {A B : RibbonCat.Diag} (h : A.as = B.as) :
    IsSimple (homMk (Word.ofEq h) : A ⟶ B) := by
  obtain rfl : A = B := h
  exact ⟨noCircles_strands _, isDet_strands _⟩

theorem isSimple_cross (p s t : Bool) : IsSimple (RibbonCat.Diag.cross p s t) := by
  unfold IsSimple
  rw [FramedHom.stacking.eval_cross]
  exact ⟨noCircles_crossing p s t, isDet_crossing p s t⟩

theorem isSimple_cap (s : Bool) : IsSimple (RibbonCat.Diag.cap s) := by
  unfold IsSimple
  rw [FramedHom.stacking.eval_cap]
  exact ⟨⟨_, FramedTangleB.cap s, FramedHom.isClassOf_mk _ _⟩, isDet_cap s⟩

theorem noCircles_eval_cup (s : Bool) :
    (FramedHom.stacking.eval (RibbonCat.Diag.cup s)).NoCircles := by
  rw [FramedHom.stacking.eval_cup]
  exact ⟨_, FramedTangleB.cup s, FramedHom.isClassOf_mk _ _⟩

/-- The class of one side of a relation between diagrams has no closed component. -/
theorem noCircles_eval_of_rel {A B : RibbonCat.Diag} {f g : A ⟶ B} (h : RibbonCat.Rel f g) :
    (FramedHom.stacking.eval f).NoCircles := by
  have hid : ∀ A : RibbonCat.Diag, (FramedHom.stacking.eval (𝟙 A)).NoCircles := fun A => by
    rw [FramedHom.stacking.eval_id]
    exact noCircles_strands _
  have hcurl : ∀ p s : Bool, (FramedHom.stacking.eval (RibbonCat.Diag.curlR p s)).NoCircles := by
    intro p s
    have h₁ : (FramedHom.stacking.eval
        (RibbonCat.Diag.curlR p s ≫ RibbonCat.Diag.curlR (!p) s)).NoCircles := by
      cases p
      · exact FramedHom.stacking.eval_eq_of_rel (.curlR_neg_pos s) ▸ hid _
      · exact FramedHom.stacking.eval_eq_of_rel (.curlR_pos_neg s) ▸ hid _
    rw [FramedHom.stacking.eval_comp] at h₁
    exact (FramedHom.stacking.noCircles_comp h₁).1
  have e := FramedHom.stacking.eval_eq_of_rel h
  cases h with
  | inv p s t => exact e ▸ hid _
  | yangBaxter s t u =>
    exact ((isSimple_ofEq _).comp <| ((isSimple_cross _ _ _).whiskerRight _).comp <|
      (isSimple_ofEq _).comp <| ((isSimple_cross _ _ _).whiskerLeft _).comp <|
      (isSimple_ofEq _).comp <| ((isSimple_cross _ _ _).whiskerRight _).comp (isSimple_ofEq _)).1
  | cupRight s t =>
    rw [e]
    refine (isSimple_ofEq _).noCircles_comp ((isSimple_ofEq _).noCircles_comp ?_)
    rw [FramedHom.stacking.eval_whiskerRight]
    exact noCircles_tensor (noCircles_eval_cup s) (noCircles_strands _)
  | cupLeft s t =>
    rw [e]
    refine (isSimple_ofEq _).noCircles_comp ((isSimple_ofEq _).noCircles_comp ?_)
    rw [FramedHom.stacking.eval_whiskerLeft]
    exact noCircles_tensor (noCircles_strands _) (noCircles_eval_cup s)
  | capRight s t =>
    rw [e]
    exact (((isSimple_cap s).whiskerLeft _).comp ((isSimple_ofEq _).comp (isSimple_ofEq _))).1
  | capLeft s t =>
    rw [e]
    exact (((isSimple_cap s).whiskerRight _).comp ((isSimple_ofEq _).comp (isSimple_ofEq _))).1
  | curlL_pos s => exact e ▸ hcurl true s
  | curlL_neg s => exact e ▸ hcurl false s
  | curlR_pos_neg s => exact e ▸ hid _
  | curlR_neg_pos s => exact e ▸ hid _

open Relation in
theorem eqvGen_wordMove_of_homMk_eq {X Y : RibbonCat.Diag} {f g : Word X Y}
    (h : homMk f = homMk g) : EqvGen WordMove f g := by
  refine (Quot.eqvGen_exact h).mono fun f g h => ?_
  obtain ⟨W, hf⟩ := f
  obtain ⟨W', hg⟩ := g
  obtain ⟨p, q, hb⟩ : Step W W' := h
  obtain ⟨A, h₁, h₂⟩ := isPath_append_iff.1 hf
  obtain ⟨B, h₃, h₄⟩ := isPath_append_iff.1 h₂
  exact .of_slabs (A := .mk A) (B := .mk B) ⟨p, h₁⟩ ⟨_, h₃⟩ ⟨_, hb.isPath h₃⟩ ⟨q, h₄⟩ rfl rfl
    (FramedHom.stacking.model.path_basic hb h₃ _) (noCircles_of_basic hb h₃)

open Relation in
theorem eqvGen_map {α β : Type*} {r : α → α → Prop} {s : β → β → Prop} {φ : α → β}
    (hφ : ∀ a b, r a b → s (φ a) (φ b)) {a b : α} (h : EqvGen r a b) : EqvGen s (φ a) (φ b) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (hφ _ _ h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

open Relation in
theorem eqvGen_wordMove_of_closure {X Y : RibbonCat.Diag} {f g : X ⟶ Y}
    (h : MonoidalQuotient.Closure RibbonCat.Rel f g) :
    ∀ w w' : Word X Y, homMk w = f → homMk w' = g → EqvGen WordMove w w' := by
  induction h with
  | of h =>
    rintro w w' rfl rfl
    exact .rel _ _ (.of_slabs (Word.ofEq rfl) w w' (Word.ofEq rfl) (List.append_nil _).symm
      (List.append_nil _).symm (FramedHom.stacking.eval_eq_of_rel h) (noCircles_eval_of_rel h))
  | @whiskerLeft Z a b f g h ih =>
    intro w w' hw hw'
    induction f using Autonomous.WordCat.hom_induction with | _ f =>
    induction g using Autonomous.WordCat.hom_induction with | _ g =>
    exact (eqvGen_wordMove_of_homMk_eq (g := f.whiskerLeft Z) hw).trans _ _ _
      ((eqvGen_map (fun _ _ h => h.whiskerLeft Z) (ih f g rfl rfl)).trans _ _ _
        (eqvGen_wordMove_of_homMk_eq (f := g.whiskerLeft Z) hw'.symm))
  | @whiskerRight a b f g Z h ih =>
    intro w w' hw hw'
    induction f using Autonomous.WordCat.hom_induction with | _ f =>
    induction g using Autonomous.WordCat.hom_induction with | _ g =>
    exact (eqvGen_wordMove_of_homMk_eq (g := f.whiskerRight Z) hw).trans _ _ _
      ((eqvGen_map (fun _ _ h => h.whiskerRight Z) (ih f g rfl rfl)).trans _ _ _
        (eqvGen_wordMove_of_homMk_eq (f := g.whiskerRight Z) hw'.symm))
  | @comp_left a b c f g g' h ih =>
    intro w w' hw hw'
    induction f using Autonomous.WordCat.hom_induction with | _ f =>
    induction g using Autonomous.WordCat.hom_induction with | _ g =>
    induction g' using Autonomous.WordCat.hom_induction with | _ g' =>
    exact (eqvGen_wordMove_of_homMk_eq (g := f.comp g) hw).trans _ _ _
      ((eqvGen_map (fun _ _ h => h.comp_left f) (ih g g' rfl rfl)).trans _ _ _
        (eqvGen_wordMove_of_homMk_eq (f := f.comp g') hw'.symm))
  | @comp_right a b c f f' g h ih =>
    intro w w' hw hw'
    induction f using Autonomous.WordCat.hom_induction with | _ f =>
    induction f' using Autonomous.WordCat.hom_induction with | _ f' =>
    induction g using Autonomous.WordCat.hom_induction with | _ g =>
    exact (eqvGen_wordMove_of_homMk_eq (g := f.comp g) hw).trans _ _ _
      ((eqvGen_map (fun _ _ h => h.comp_right g) (ih f f' rfl rfl)).trans _ _ _
        (eqvGen_wordMove_of_homMk_eq (f := f'.comp g) hw'.symm))

open Relation in
/-- **Words with the same class are related by moves.** -/
theorem eqvGen_wordMove_of_wordClass_eq {v w : List Bool} {W W' : List (Slab RibbonCat.sig)}
    (h : IsPath v W w) (h' : IsPath v W' w)
    (e : FramedHom.stacking.wordClass W h = FramedHom.stacking.wordClass W' h') :
    EqvGen WordMove (⟨W, h⟩ : Word (.mk v : RibbonCat.Diag) (.mk w)) ⟨W', h'⟩ := by
  have key : ∀ {X Y : RibbonCat.Diag} {f g : X ⟶ Y},
      EqvGen (@MonoidalQuotient.Closure _ _ _ RibbonCat.Rel X Y) f g →
      ∀ w w' : Word X Y, homMk w = f → homMk w' = g → EqvGen WordMove w w' := by
    intro X Y f g h
    induction h with
    | rel _ _ h => exact eqvGen_wordMove_of_closure h
    | refl f => exact fun w w' hw hw' => eqvGen_wordMove_of_homMk_eq (hw.trans hw'.symm)
    | symm _ _ _ ih => exact fun w w' hw hw' => (ih w' w hw' hw).symm
    | trans f g k _ _ ih ih' =>
      intro w w' hw hw'
      induction g using Autonomous.WordCat.hom_induction with | _ g =>
      exact (ih w g hw rfl).trans _ _ _ (ih' g w' rfl hw')
  exact key (Quot.eqvGen_exact (FramedHom.stacking.ofWord_eq_of_wordClass_eq W W' h h' e)) _ _
    rfl rfl

end FurtherTheory
