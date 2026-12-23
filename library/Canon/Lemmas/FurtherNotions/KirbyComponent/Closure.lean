/-
Closures of monotone strands as diagrams with a marked component.
-/
import Canon.Lemmas.FurtherNotions.KirbyComponent.Recolour

/-!
# Closures of monotone strands

The components which cancel and are slid over in `Kirby.KirbyDiagram.TwoDeformation` are closures of
monotone strands with curls.  They are marked components of coloured diagrams.  A marked strand
which reaches the top of a diagram is determined by its colour there; this shows that the closures
are connected.

## Main definitions

* `FurtherNotions.KirbyComponent.Coloured.ofDiagram`: a diagram without marked components.
* `FurtherNotions.KirbyComponent.Coloured.ofMarkedStrand`: a diagram with a marked monotone strand.
* `FurtherNotions.KirbyComponent.Coloured.closureCup`, `FurtherNotions.KirbyComponent.Coloured.closureCap`:
  the two halves of the closure of the strand; `slideCup` and `slideCap` have a plain strand on the
  right.

## Main results

* `FurtherNotions.KirbyComponent.Coloured.isConnected_closure`,
  `FurtherNotions.KirbyComponent.Coloured.isConnected_slide`.
-/

namespace FurtherNotions.KirbyComponent

open Kirby KirbyDiagram Ends

namespace Coloured

/-- Every marked strand has an end at the top. -/
def Rises {u v : Ends} (D : Coloured u v) : Prop :=
  ∀ ⦃u' v' : Ends⦄ (E : Coloured u' v'), E.Le D →
    (v'.marks = 0 → E.marks = 0) ∧ (v'.marks = v.marks → E.marks = D.marks)

section

variable {u v w u' v' : Ends} {D : Coloured u v}

/-- In a diagram without marked ends every marked strand ends at the top. -/
theorem rises_of_marks (hD : D.marks = 0) : D.Rises := by
  intro u' v' E hE
  have := hE.marks_le
  omega

/-- Parallel strands end at the top. -/
theorem rises_strands (h : u.colours = v.colours) : (strands h).Rises := by
  intro _ _ C hC
  cases hC with
  | strands e _ =>
    have := marks_eq_of_colours h
    have := marks_eq_of_colours e
    simp only [marks]
    omega

/-- A minimum has its two ends at the top. -/
theorem rises_cup (c : Bool) : (cup c).Rises := by
  intro _ _ C hC
  cases hC
  simp only [marks, Ends.marks]
  omega

/-- Strands through a dotted unknot end at the top. -/
theorem rises_ring (u : Ends) : (ring u).Rises := by
  intro _ _ C hC
  cases hC
  simp only [marks]
  omega

/-- The marked strands of a stack of two diagrams end at the top if they do so in both. -/
theorem Rises.comp {E : Coloured v w} (hD : D.Rises) (hE : E.Rises) : (D.comp E).Rises := by
  intro u' w' C hC
  cases hC with
  | comp h₁ h₂ =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h := (hE _ h₂).1 h
      have := marks_bottom_le _ |>.trans h.le
      simp only [marks, h, (hD _ h₁).1 (by omega)]
    · have h := (hE _ h₂).2 h
      obtain ⟨rfl, -, -⟩ := h₂.eq_of_marks h.ge
      simp only [marks, h, (hD _ h₁).2 rfl]

/-- The marked strands of two diagrams side by side end at the top if they do so in both. -/
theorem Rises.tensor {E : Coloured u' v'} (hD : D.Rises) (hE : E.Rises) : (D.tensor E).Rises := by
  intro _ _ C hC
  cases hC with
  | tensor h₁ h₂ =>
    have := h₁.top.marks_le
    have := h₂.top.marks_le
    simp only [Ends.marks, marks]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [(hD _ h₁).1 (by omega), (hE _ h₂).1 (by omega)]
    · rw [(hD _ h₁).2 (by omega), (hE _ h₂).2 (by omega)]

/-- On top of a diagram whose marked strands end at its top, connectedness is decided above it. -/
theorem IsConnected.comp {E : Coloured v w} (hD : D.Rises) (hE : E.IsConnected) :
    (D.comp E).IsConnected := by
  intro u' w' C hC
  cases hC with
  | comp h₁ h₂ =>
    obtain h | h := hE _ h₂
    · have := marks_bottom_le _ |>.trans h.le
      exact .inl (by simp only [marks, h, (hD _ h₁).1 (by omega)])
    · obtain ⟨rfl, -, -⟩ := h₂.eq_of_marks h.ge
      exact .inr (by simp only [marks, h, (hD _ h₁).2 rfl])

/-- A maximum has at most one marked strand. -/
theorem isConnected_cap (c : Bool) : (cap c).IsConnected := by
  intro _ _ C hC
  cases hC with
  | @cap d _ h =>
    cases d
    · exact .inl rfl
    · exact .inr (by rw [Bool.eq_true_of_true_le h])

/-- A connected diagram stays connected below a diagram without marked ends. -/
theorem IsConnected.comp_plain {E : Coloured v w} (hD : D.IsConnected) (hE : E.marks = 0) :
    (D.comp E).IsConnected := by
  intro _ _ C hC
  cases hC with
  | comp h₁ h₂ =>
    have := hD _ h₁
    have := h₂.marks_le
    simp only [marks]
    omega

/-- A connected diagram stays connected beside a diagram without marked ends on its right. -/
theorem IsConnected.tensor_plain {E : Coloured u' v'} (hD : D.IsConnected) (hE : E.marks = 0) :
    (D.tensor E).IsConnected := by
  intro _ _ C hC
  cases hC with
  | tensor h₁ h₂ =>
    have := hD _ h₁
    have := h₂.marks_le
    simp only [marks]
    omega

/-- A connected diagram stays connected beside a diagram without marked ends on its left. -/
theorem IsConnected.plain_tensor {E : Coloured u' v'} (hD : D.marks = 0) (hE : E.IsConnected) :
    (D.tensor E).IsConnected := by
  intro _ _ C hC
  cases hC with
  | tensor h₁ h₂ =>
    have := hE _ h₂
    have := h₁.marks_le
    simp only [marks]
    omega

end

/-- Plain ends side by side are plain ends. -/
theorem colours_plain_add (a b : ℕ) :
    (plain (a + b)).colours = ((plain a).append (plain b)).colours :=
  List.replicate_append_replicate.symm

/-- A diagram all strands of which are plain. -/
def ofDiagram : {a b : ℕ} → KirbyDiagram a b → Coloured (plain a) (plain b)
  | _, _, .id _ => strands rfl
  | _, _, .comp f g => (ofDiagram f).comp (ofDiagram g)
  | _, _, .tensor f g => (strands (colours_plain_add _ _)).comp
      (((ofDiagram f).tensor (ofDiagram g)).comp (strands (colours_plain_add _ _).symm))
  | _, _, .crossing a b => (strands (colours_plain_add _ _)).comp
      ((crossing (.plain a) (.plain b)).comp (strands (colours_plain_add _ _).symm))
  | _, _, .crossingInv a b => (strands (colours_plain_add _ _)).comp
      ((crossingInv (.plain a) (.plain b)).comp (strands (colours_plain_add _ _).symm))
  | _, _, .cup => (cup false).comp (strands rfl)
  | _, _, .cap =>
    (strands (u := .plain 2) (v := .append (.single false) (.single false)) rfl).comp (cap false)
  | _, _, .ring n => ring (.plain n)

/-- A diagram all strands of which are plain has no marked ends. -/
theorem marks_ofDiagram {a b : ℕ} (f : KirbyDiagram a b) : (ofDiagram f).marks = 0 := by
  induction f <;> simp_all [ofDiagram, marks, Ends.marks]

/-- The ends `u` pass over or under the ends `v` on their right. -/
def bundleCrossing (isOver : Bool) (u v : Ends) : Coloured (u.append v) (v.append u) :=
  if isOver then crossing u v else crossingInv v u

/-- The strands of a crossing of two rows end at the top. -/
theorem rises_bundleCrossing (o : Bool) (u v : Ends) : (bundleCrossing o u v).Rises := by
  cases o <;> intro _ _ C hC <;> cases hC <;>
    simp only [bundleCrossing, marks, Ends.marks, if_true, Bool.false_eq_true, if_false] <;> omega

/-- A crossing of two rows with fewer marked strands is a crossing of rows with fewer marked ends.
-/
theorem exists_bundleCrossing_of_le {o : Bool} {u v p q : Ends} {C : Coloured p q}
    (h : C.Le (bundleCrossing o u v)) :
    ∃ (u' v' : Ends) (_ : p = u'.append v') (_ : q = v'.append u'), u'.Le u ∧ v'.Le v ∧
      HEq C (bundleCrossing o u' v') := by
  cases o with
  | false =>
    cases h with
    | crossingInv hv hu => exact ⟨_, _, rfl, rfl, hu, hv, HEq.rfl⟩
  | true =>
    cases h with
    | crossing hu hv => exact ⟨_, _, rfl, rfl, hu, hv, HEq.rfl⟩

/-- Parallel strands, their ends being bracketed differently. -/
def assoc (u v w : Ends) : Coloured ((u.append v).append w) (u.append (v.append w)) :=
  strands (List.append_assoc _ _ _)

/-- Parallel strands, their ends being bracketed differently. -/
def assocInv (u v w : Ends) : Coloured (u.append (v.append w)) ((u.append v).append w) :=
  strands (List.append_assoc _ _ _).symm

/-- A curl on the right of a marked strand. -/
def kink (positive : Bool) : Coloured (single true) (single true) :=
  (((strands (u := .single true) (v := .append (.single true) (.plain 0)) rfl).comp
    ((strands rfl).tensor (cup true))).comp (assocInv _ _ _)).comp
      (((bundleCrossing positive (.single true) (.single true)).tensor (strands rfl)).comp
        ((assoc _ _ _).comp (((strands rfl).tensor (cap true)).comp
          (strands (u := .append (.single true) (.plain 0)) (v := .single true) rfl))))

/-- A curl ends at the top. -/
theorem rises_kink (positive : Bool) : (kink positive).Rises := by
  intro u v C hC
  cases hC with
  | comp h₁ h₂ =>
  cases h₁ with
  | comp h₁ h₃ =>
  cases h₁ with
  | comp h₀ h₁ =>
  cases h₀ with
  | strands e₀ _ hu =>
  cases h₁ with
  | tensor h₁ hcup =>
  cases h₁ with
  | strands e₁ _ hx hx' =>
  cases hcup with
  | @cup c =>
  cases h₂ with
  | comp h₂ h₄ =>
  cases h₄ with
  | comp h₄ h₅ =>
  cases h₅ with
  | comp h₅ h₆ =>
  cases h₅ with
  | tensor h₅ hcap =>
  cases h₅ with
  | strands e₅ _ hy hy' =>
  cases hcap with
  | @cap d =>
  cases h₂ with
  | tensor h₂ hz =>
  cases hz with
  | strands e₂ _ hz hz' =>
  cases h₃ with
  | strands e₃ =>
  cases h₄ with
  | strands e₄ =>
  cases h₆ with
  | strands e₆ _ _ hv =>
    obtain ⟨_, _, e, e', hp, hq, h⟩ := exists_bundleCrossing_of_le h₂
    cases e
    cases e'
    cases h
    cases hu
    cases hx
    cases hx'
    cases hy
    cases hy'
    cases hz
    cases hz'
    cases hv
    cases hp
    cases hq
    simp [colours] at e₀ e₁ e₂ e₃ e₄ e₅ e₆
    obtain ⟨rfl, rfl, rfl⟩ := e₃
    obtain ⟨rfl, rfl, rfl⟩ := e₄
    subst_vars
    cases positive <;> simp only [marks, kink, assoc, assocInv, bundleCrossing, if_true,
      Bool.false_eq_true, if_false, Ends.marks, Bool.toNat_true] <;> omega

/-- A diagram with one monotone strand, this strand being marked. -/
def ofMarkedStrand : {l r l' r' : ℕ} → MarkedStrand l r l' r' →
    Coloured (((plain l).append (single true)).append (plain r))
      (((plain l').append (single true)).append (plain r'))
  | _, _, _, _, .side f g => ((ofDiagram f).tensor (strands rfl)).tensor (ofDiagram g)
  | _, _, _, _, .comp S T => (ofMarkedStrand S).comp (ofMarkedStrand T)
  | _, _, _, _, .passRight l r o =>
    ((strands (by simp [colours, List.replicate_succ])).comp
      (((strands (u := .plain l) rfl).tensor
        (bundleCrossing o (.single true) (.single false))).tensor
          (strands (u := .plain r) rfl))).comp (strands (by simp [colours, List.replicate_succ']))
  | _, _, _, _, .passLeft l r o =>
    ((strands (by simp [colours, List.replicate_succ'])).comp
      (((strands (u := .plain l) rfl).tensor
        (bundleCrossing (!o) (.single false) (.single true))).tensor
          (strands (u := .plain r) rfl))).comp (strands (by simp [colours, List.replicate_succ]))
  | _, _, _, _, .kink _ _ positive => ((strands rfl).tensor (kink positive)).tensor (strands rfl)
  | _, _, _, _, .ring l i j r =>
    ((strands (by simp only [colours, ← List.replicate_append_replicate, List.append_assoc])).comp
      (((strands (u := .plain l) rfl).tensor
        (ring (((plain i).append (single true)).append (plain j)))).tensor
          (strands (u := .plain r) rfl))).comp
            (strands (by simp only [colours, ← List.replicate_append_replicate, List.append_assoc]))

/-- The marked strand of a monotone strand ends at the top. -/
theorem rises_ofMarkedStrand {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    (ofMarkedStrand T).Rises := by
  induction T with
  | side f g =>
    exact ((rises_of_marks (marks_ofDiagram f)).tensor (rises_strands rfl)).tensor
      (rises_of_marks (marks_ofDiagram g))
  | comp S T hS hT => exact hS.comp hT
  | kink l r positive => exact ((rises_strands _).tensor (rises_kink _)).tensor (rises_strands _)
  | ring l i j r =>
    exact ((rises_strands _).comp (((rises_strands _).tensor (rises_ring _)).tensor
      (rises_strands _))).comp (rises_strands _)
  | _ =>
    exact ((rises_strands _).comp (((rises_strands _).tensor (rises_bundleCrossing _ _ _)).tensor
      (rises_strands _))).comp (rises_strands _)

/-- The minimum which begins the closure of a marked strand. -/
def closureCup (l : ℕ) : Coloured (plain l)
    ((((plain l).append (single true)).append (single true)).append (plain 0)) :=
  (strands (v := .append (.plain l) (.plain 0)) (by simp [colours])).comp
    (((strands rfl).tensor (cup true)).comp (strands (by simp [colours])))

/-- A marked strand with the maximum which ends its closure. -/
def closureCap {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    Coloured ((((plain l).append (single true)).append (single true)).append (plain 0))
      (plain l') :=
  (strands (by simp [colours])).comp
    (((ofMarkedStrand T).tensor (strands (u := .single true) rfl)).comp
      ((strands (by simp [colours])).comp (((strands (u := .plain l') rfl).tensor (cap true)).comp
        (strands (by simp [colours])))))

/-- The closure of a monotone strand is one marked component. -/
theorem isConnected_closure {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    ((closureCup l).comp (closureCap T)).IsConnected :=
  IsConnected.comp ((rises_strands _).comp (((rises_strands _).tensor (rises_cup _)).comp
    (rises_strands _))) (IsConnected.comp (rises_strands _) (IsConnected.comp
      ((rises_ofMarkedStrand T).tensor (rises_strands _)) (IsConnected.comp (rises_strands _)
        (IsConnected.comp_plain (IsConnected.plain_tensor rfl (isConnected_cap true)) rfl))))

/-- The minimum which begins the closure of a marked strand, with a plain strand on the right. -/
def slideCup (l : ℕ) : Coloured (plain (l + 1))
    ((((plain l).append (single true)).append ((single true).append (single false))).append
      (plain 0)) :=
  (strands (v := .append (.append (.plain l) (.plain 0)) (.single false))
    (by simp [colours, List.replicate_succ'])).comp
      ((((strands rfl).tensor (cup true)).tensor (strands (u := .single false) rfl)).comp
        (strands (by simp [colours])))

/-- A marked strand with the maximum which ends its closure and a plain strand on the right. -/
def slideCap {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    Coloured ((((plain l).append (single true)).append ((single true).append (single false))).append
      (plain 0)) (plain (l' + 1)) :=
  (strands (by simp [colours])).comp (((ofMarkedStrand T).tensor
    (strands (u := .append (.single true) (.single false)) rfl)).comp
      ((strands (by simp [colours])).comp ((((strands (u := .plain l') rfl).tensor
        (cap true)).tensor (strands (u := .single false) rfl)).comp
          (strands (by simp [colours, List.replicate_succ'])))))

/-- The closure of a monotone strand beside a plain strand is one marked component. -/
theorem isConnected_slide {l l' : ℕ} (T : MarkedStrand l 0 l' 0) :
    ((slideCup l).comp (slideCap T)).IsConnected :=
  IsConnected.comp ((rises_strands _).comp ((((rises_strands _).tensor (rises_cup _)).tensor
    (rises_strands _)).comp (rises_strands _))) (IsConnected.comp (rises_strands _)
      (IsConnected.comp ((rises_ofMarkedStrand T).tensor (rises_strands _)) (IsConnected.comp
        (rises_strands _) (IsConnected.comp_plain (IsConnected.tensor_plain
          (IsConnected.plain_tensor rfl (isConnected_cap true)) rfl) rfl))))

end Coloured

end FurtherNotions.KirbyComponent
