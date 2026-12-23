/-
Cups, caps and braids between vertical strands.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersRun
import Canon.Lemmas.Tangle.Ribbon.FTRibbon

/-!
# Moves of framed tangles between vertical strands

Composites of framed tangles between vertical strands are compared for any way to write the words
between them.

## Main results

* `FurtherTheorems.SLnInjective.put_comm`: tangles on different strands commute.
* `FurtherTheorems.SLnInjective.put_slide_right`, `FurtherTheorems.SLnInjective.put_slide_left`,
  `FurtherTheorems.SLnInjective.put_slide_cap`: strands that pass in front of a tangle, a tangle that
  passes in front of strands, and caps that slide along strands.
* `FurtherTheorems.SLnInjective.put_front_right_append`,
  `FurtherTheorems.SLnInjective.put_front_left_append`: strands pass one after the other.
* `FurtherTheorems.SLnInjective.put_cupOf_capOf`, `FurtherTheorems.SLnInjective.put_cupOf_capOf'`: bent
  strands are straightened.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a a' a₁ b b' b₁ c c' d d' e m r s t u v v' : List Bool}

/-- Composites whose factors agree up to the word between them. -/
theorem comp_eq_comp (f : FT.of s ⟶ FT.of t) (g : FT.of t ⟶ FT.of r) (f' : FT.of s ⟶ FT.of m)
    (g' : FT.of m ⟶ FT.of r) (h : t = m) (hf : HEq f f') (hg : HEq g g') : f ≫ g = f' ≫ g' := by
  subst h
  rw [eq_of_heq hf, eq_of_heq hg]

/-- The words of a framed tangle between strands. -/
theorem heq_put_put (f : FT.of c ⟶ FT.of d) (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b)
    (hs' : r = a' ++ c ++ b') (ht' : m = a' ++ d ++ b') (ha : a = a') (hb : b = b') :
    HEq (put f a b hs ht) (put f a' b' hs' ht') := by
  subst ha hb
  exact (heq_put ..).trans (heq_put ..).symm

/-- Framed tangles on different strands commute. -/
theorem put_comm (f : FT.of c ⟶ FT.of d) (g : FT.of c' ⟶ FT.of d') (w : List Bool)
    {hs : s = a ++ c ++ b} {ht : t = a ++ d ++ b} {ht' : t = a' ++ c' ++ b'}
    {hr : r = a' ++ d' ++ b'} {hs' : s = a₁ ++ c' ++ b'} {he : e = a₁ ++ d' ++ b'}
    {he' : e = a ++ c ++ b₁} {hr' : r = a ++ d ++ b₁} (hb : b = w ++ c' ++ b')
    (ha : a' = a ++ d ++ w) (ha₁ : a₁ = a ++ c ++ w) (hb₁ : b₁ = w ++ d' ++ b') :
    put f a b hs ht ≫ put g a' b' ht' hr = put g a₁ b' hs' he ≫ put f a b₁ he' hr' :=
  (put_swap f g w hs ht ht' hr hb ha).trans
    (comp_eq_comp _ _ _ _ (by simp [he, ha₁]) (heq_put_put _ _ _ _ _ ha₁.symm rfl)
      (heq_put_put _ _ _ _ _ rfl hb₁.symm))

/-- A framed tangle behind strands. -/
theorem put_slide_right (g : FT.of v ⟶ FT.of v') (d : List Bool) {h₁ : s = a' ++ v ++ b}
    {h₂ : t = a' ++ v' ++ b} {h₃ : t = a ++ (d ++ v') ++ b} {h₄ : r = a ++ (v' ++ d) ++ b}
    {h₅ : s = a ++ (d ++ v) ++ b} {h₆ : m = a ++ (v ++ d) ++ b} {h₇ : m = a ++ v ++ b'}
    {h₈ : r = a ++ v' ++ b'} (ha : a' = a ++ d) (hb : b' = d ++ b) :
    put g a' b h₁ h₂ ≫ put (front d v') a b h₃ h₄ =
      put (front d v) a b h₅ h₆ ≫ put g a b' h₇ h₈ :=
  (put_front_right g d h₁ h₂ h₃ h₄ ha).trans
    (comp_eq_comp _ _ _ _ h₆.symm (heq_put_put _ _ _ _ _ rfl rfl)
      (heq_put_put _ _ _ _ _ rfl hb.symm))

/-- A framed tangle in front of strands. -/
theorem put_slide_left (g : FT.of d ⟶ FT.of d') (v : List Bool) {h₁ : s = a ++ d ++ b'}
    {h₂ : t = a ++ d' ++ b'} {h₃ : t = a ++ (d' ++ v) ++ b} {h₄ : r = a ++ (v ++ d') ++ b}
    {h₅ : s = a ++ (d ++ v) ++ b} {h₆ : m = a ++ (v ++ d) ++ b} {h₇ : m = a' ++ d ++ b}
    {h₈ : r = a' ++ d' ++ b} (hb : b' = v ++ b) (ha : a' = a ++ v) :
    put g a b' h₁ h₂ ≫ put (front d' v) a b h₃ h₄ =
      put (front d v) a b h₅ h₆ ≫ put g a' b h₇ h₈ :=
  (put_front_left g v h₁ h₂ h₃ h₄ hb).trans
    (comp_eq_comp _ _ _ _ h₆.symm (heq_put_put _ _ _ _ _ rfl rfl)
      (heq_put_put _ _ _ _ _ ha.symm rfl))

/-- Strands pass in front of one word and then of another. -/
theorem put_front_right_append (d v w : List Bool) {hs : s = a ++ (d ++ u) ++ b}
    {ht : t = a ++ (u ++ d) ++ b} {hs' : s = a ++ (d ++ v) ++ b'} {hm : m = a ++ (v ++ d) ++ b'}
    {hm' : m = a' ++ (d ++ w) ++ b} {ht' : t = a' ++ (w ++ d) ++ b} (hu : u = v ++ w)
    (hb : b' = w ++ b) (ha : a' = a ++ v) :
    put (front d u) a b hs ht = put (front d v) a b' hs' hm ≫ put (front d w) a' b hm' ht' :=
  (put_front_append d v w a b hu hs ht).trans
    (comp_eq_comp _ _ _ _ (by simp [hm, hb]) (heq_put_put _ _ _ _ _ rfl hb.symm)
      (heq_put_put _ _ _ _ _ ha.symm rfl))

/-- One word and then another passes in front of strands. -/
theorem put_front_left_append (d e v : List Bool) {hs : s = a ++ (u ++ v) ++ b}
    {ht : t = a ++ (v ++ u) ++ b} {hs' : s = a' ++ (e ++ v) ++ b} {hm : m = a' ++ (v ++ e) ++ b}
    {hm' : m = a ++ (d ++ v) ++ b'} {ht' : t = a ++ (v ++ d) ++ b'} (hu : u = d ++ e)
    (ha : a' = a ++ d) (hb : b' = e ++ b) :
    put (front u v) a b hs ht = put (front e v) a' b hs' hm ≫ put (front d v) a b' hm' ht' :=
  (put_append_front d e v a b hu hs ht).trans
    (comp_eq_comp _ _ _ _ (by simp [hm, ha]) (heq_put_put _ _ _ _ _ ha.symm rfl)
      (heq_put_put _ _ _ _ _ rfl hb.symm))

/-- An identity between strands. -/
theorem put_of_eq (h : c = d) (a b : List Bool) (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b) :
    put (eqToHom (congrArg FT.of h)) a b hs ht =
      eqToHom (congrArg FT.of (hs.trans (by rw [ht, h]))) := by
  subst h
  exact put_id a b hs ht

/-- A cap slides along strands: its left end passes in front of them to the right, or its right end
passes in front of them to the left. -/
theorem put_slide_cap (f : FT.of (d ++ e) ⟶ FT.of []) (v : List Bool)
    {hs : s = a ++ (d ++ v) ++ b'} {ht : t = a ++ (v ++ d) ++ b'}
    {ht' : t = a' ++ (d ++ e) ++ b} {hr : r = a' ++ [] ++ b} {hs' : s = a₁ ++ (v ++ e) ++ b}
    {hm : m = a₁ ++ (e ++ v) ++ b} {hm' : m = a ++ (d ++ e) ++ b₁} {hr' : r = a ++ [] ++ b₁}
    (ha : a' = a ++ v) (hb : b' = e ++ b) (ha₁ : a₁ = a ++ d) (hb₁ : b₁ = v ++ b) :
    put (front d v) a b' hs ht ≫ put f a' b ht' hr =
      put (back e v) a₁ b hs' hm ≫ put f a b₁ hm' hr' := by
  have h₀ : r = a ++ ([] ++ v) ++ b := by simp [hr, ha]
  have h₁ : r = a ++ (v ++ []) ++ b := by simp [hr, ha]
  have hu : t = a ++ (v ++ (d ++ e)) ++ b := by simp [ht, hb]
  have h := put_slide_left f v (h₁ := hm') (h₂ := hr') (h₃ := h₀) (h₄ := h₁) (h₆ := hu) (h₇ := ht')
    (h₈ := hr) (h₅ := by simp [hm', hb₁]) hb₁ ha
  rw [nil_front v (by simp), put_of_eq (by simp), eqToHom_refl, Category.comp_id,
    put_front_left_append d e v (hs' := hm) (hm := hs') (hm' := hs) (ht' := ht) rfl ha₁ hb] at h
  rw [h, Category.assoc, ← Category.assoc (put (back e v) a₁ b hs' hm), put_back_front,
    eqToHom_refl, Category.id_comp]

/-- The cup of a strand and its dual. -/
abbrev cupOf (x : Bool) : FT.of [] ⟶ FT.of [x, !x] := FramedHom.cup x

/-- The cap of a strand and its dual. -/
abbrev capOf (x : Bool) : FT.of [x, !x] ⟶ FT.of [] := FramedHom.cap' x

/-- A bent strand alone. -/
theorem cupOf_comp_capOf (x : Bool) (h : [x, !x, x] = [x] ++ [!x, !!x] ++ []) :
    put (cupOf x) [] [x] rfl (rfl : [x, !x, x] = _) ≫ put (capOf (!x)) [x] [] h rfl =
      𝟙 (FT.of [x]) := by
  have h₁ : put (cupOf x) [] [x] rfl (rfl : [x, !x, x] = _) = putRight (cupOf x) [x] :=
    put_nil_left ..
  cases x
  · exact (congrArg₂ (· ≫ ·) h₁ (put_nil_right (capOf true) [false] rfl rfl)).trans
      (FramedHom.stacking.zig false)
  · exact (congrArg₂ (· ≫ ·) h₁ (put_nil_right (capOf false) [true] rfl rfl)).trans
      (FramedHom.stacking.zig true)

/-- A strand alone that is bent the other way. -/
theorem cupOf_comp_capOf' (x : Bool) (h : [x, !x, x] = [x] ++ [!x, !!x] ++ []) :
    put (cupOf (!x)) [x] [] rfl h ≫ put (capOf x) [] [x] (rfl : [x, !x, x] = _) rfl =
      𝟙 (FT.of [x]) := by
  have h₁ : put (capOf x) [] [x] (rfl : [x, !x, x] = _) rfl = putRight (capOf x) [x] :=
    put_nil_left ..
  cases x
  · exact (congrArg₂ (· ≫ ·) (put_nil_right (cupOf true) [false] rfl rfl) h₁).trans
      (FramedHom.stacking.zag true)
  · exact (congrArg₂ (· ≫ ·) (put_nil_right (cupOf false) [true] rfl rfl) h₁).trans
      (FramedHom.stacking.zag false)

/-- A bent strand is straightened. -/
theorem put_cupOf_capOf (x : Bool) {hs : s = a ++ [] ++ b'} {ht : t = a ++ [x, !x] ++ b'}
    {ht' : t = a' ++ [!x, !!x] ++ b} {hr : r = a' ++ [] ++ b} (ha : a' = a ++ [x])
    (hb : b' = x :: b) :
    put (cupOf x) a b' hs ht ≫ put (capOf (!x)) a' b ht' hr =
      eqToHom (congrArg FT.of (by simp [hs, hr, ha, hb])) := by
  subst ha hb
  have h := congrArg (fun f => put f a b (s := s) (t := r) (by simp [hs]) (by simp [hr]))
    (cupOf_comp_capOf x (by simp))
  rw [put_comp', put_put, put_put] at h
  refine (Eq.trans ?_ h).trans (put_id a b _ _)
  exact comp_eq_comp _ _ _ _ (by simp [ht]) (heq_put_put _ _ _ _ _ (by simp) rfl)
    (heq_put_put _ _ _ _ _ rfl (by simp))

/-- A strand that is bent the other way is straightened. -/
theorem put_cupOf_capOf' (x : Bool) {hs : s = a' ++ [] ++ b} {ht : t = a' ++ [!x, !!x] ++ b}
    {ht' : t = a ++ [x, !x] ++ b'} {hr : r = a ++ [] ++ b'} (ha : a' = a ++ [x])
    (hb : b' = x :: b) :
    put (cupOf (!x)) a' b hs ht ≫ put (capOf x) a b' ht' hr =
      eqToHom (congrArg FT.of (by simp [hs, hr, ha, hb])) := by
  subst ha hb
  have h := congrArg (fun f => put f a b (s := s) (t := r) (by simp [hs]) (by simp [hr]))
    (cupOf_comp_capOf' x (by simp))
  rw [put_comp', put_put, put_put] at h
  refine (Eq.trans ?_ h).trans (put_id a b _ _)
  exact comp_eq_comp _ _ _ _ (by simp [ht]) (heq_put_put _ _ _ _ _ rfl (by simp))
    (heq_put_put _ _ _ _ _ (by simp) rfl)

end FurtherTheorems.SLnInjective
