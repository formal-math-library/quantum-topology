/-
Equality of morphisms, as a relation between words of slabs.
-/
import Canon.Lemmas.Tangle.Ribbon.CuspRelations
import Canon.Lemmas.Tangle.Ribbon.TwistBlock

/-!
# Words of slabs with the same morphism

`Kontsevich.Plat.WordEq X Y W W'` says that `W` and `W'` are typed words from `X` to `Y` with
the same morphism in the presented ribbon category.  It is an equivalence relation compatible
with concatenation and with passive strands; words on separate strands commute.  The moves by
which a pair slides over one strand are put in this form.
-/

open CategoryTheory Autonomous.WordCat TangleB TangleB.RibbonCat

namespace Kontsevich

namespace Plat

/-- Two words of slabs from `X` to `Y` have the same morphism. -/
def WordEq (X Y : List Bool) (W W' : List (Slab RibbonCat.sig)) : Prop :=
  ∃ (h : IsPath X W Y) (h' : IsPath X W' Y), ofWord W h = ofWord W' h'

variable {X Y Z : List Bool} {W W' V V' U : List (Slab RibbonCat.sig)}

namespace WordEq

/-- A typed word has the morphism of itself. -/
theorem refl (h : IsPath X W Y) : WordEq X Y W W := ⟨h, h, rfl⟩

/-- The relation is symmetric. -/
theorem symm (e : WordEq X Y W W') : WordEq X Y W' W := by
  obtain ⟨h, h', e⟩ := e
  exact ⟨h', h, e.symm⟩

/-- The relation is transitive. -/
theorem trans (e : WordEq X Y W W') (e' : WordEq X Y W' U) : WordEq X Y W U := by
  obtain ⟨h, h', e⟩ := e
  obtain ⟨_, h'', e'⟩ := e'
  exact ⟨h, h'', e.trans e'⟩

/-- Composites of equal words are equal. -/
theorem append (e : WordEq X Y W W') (e' : WordEq Y Z V V') :
    WordEq X Z (W ++ V) (W' ++ V') := by
  obtain ⟨h, h', e⟩ := e
  obtain ⟨g, g', e'⟩ := e'
  exact ⟨h.append g, h'.append g', by rw [ofWord_append h g, ofWord_append h' g', e, e']⟩

/-- The first word is typed. -/
theorem isPath_left (e : WordEq X Y W W') : IsPath X W Y := e.1

/-- Replacing a final part of a word. -/
theorem append_left (h : IsPath X W Y) (e : WordEq Y Z V V') :
    WordEq X Z (W ++ V) (W ++ V') :=
  (refl h).append e

/-- Replacing an initial part of a word. -/
theorem append_right (e : WordEq X Y W W') (h : IsPath Y V Z) :
    WordEq X Z (W ++ V) (W' ++ V) :=
  e.append (refl h)

/-- Passive strands on the left keep the relation. -/
theorem addLeft (L : List Bool) (e : WordEq X Y W W') :
    WordEq (L ++ X) (L ++ Y) (W.map (Slab.addLeft L)) (W'.map (Slab.addLeft L)) := by
  obtain ⟨h, h', e⟩ := e
  exact ⟨h.addLeft L, h'.addLeft L, by
    rw [ofWord_map_addLeft L h, ofWord_map_addLeft L h', e]⟩

/-- Passive strands on the right keep the relation. -/
theorem addRight (R : List Bool) (e : WordEq X Y W W') :
    WordEq (X ++ R) (Y ++ R) (W.map (Slab.addRight R)) (W'.map (Slab.addRight R)) := by
  obtain ⟨h, h', e⟩ := e
  exact ⟨h.addRight R, h'.addRight R, by
    rw [ofWord_map_addRight R h, ofWord_map_addRight R h', e]⟩

/-- Words on separate strands commute. -/
theorem exchange {X' Y' : List Bool} (h : IsPath X W Y) (h' : IsPath X' V Y') :
    WordEq (X ++ X') (Y ++ Y') (W.map (Slab.addRight X') ++ V.map (Slab.addLeft Y))
      (V.map (Slab.addLeft X) ++ W.map (Slab.addRight Y')) :=
  ⟨(h.addRight X').append (h'.addLeft Y), (h'.addLeft X).append (h.addRight Y'),
    congrArg proj.map (homMk_eq_of_steps (exchange_words h h') _ _)⟩

/-- An equation of morphisms that holds for all typings gives the relation, when both words are
typed. -/
theorem of_forall (h : IsPath X W Y) (h' : IsPath X W' Y)
    (e : ∀ {v w : List Bool} (h : IsPath v W w) (h' : IsPath v W' w),
      ofWord W h = ofWord W' h') : WordEq X Y W W' :=
  ⟨h, h', e h h'⟩

end WordEq

/-- The curls of one block and of another on the same strand add up. -/
theorem wordEq_twist_add (n n' : ℤ) (s : Bool) (L R : List Bool) :
    WordEq (L ++ s :: R) (L ++ s :: R) (twistSlabs n s L R ++ twistSlabs n' s L R)
      (twistSlabs (n + n') s L R) :=
  .of_forall ((isPath_twistSlabs n s L R).append (isPath_twistSlabs n' s L R))
    (isPath_twistSlabs _ s L R) fun h h' => ofWord_twist_add n n' s L R h h'

/-- A strand to the right of a cap with curls on its left leg passes under the pair to the left
of it. -/
theorem wordEq_slide_twist_cap (c : ℤ) (s t : Bool) :
    WordEq [!s, s, t] [t]
      ([⟨[!s], .box (true, s, t), []⟩, ⟨[], .box (true, !s, t), [s]⟩] ++
        (twistSlabs c (!s) [t] [s] ++ [⟨[t], .cap s, []⟩]))
      (twistSlabs c (!s) [] [s, t] ++ [⟨[], .cap s, [t]⟩]) := by
  have hc1 : IsPath (S := sig) [t, !s, s] [⟨[t], .cap s, []⟩] [t] := ⟨rfl, rfl⟩
  have hx : IsPath (S := sig) [!s, s, t] [⟨[!s], .box (true, s, t), []⟩] [!s, t, s] :=
    ⟨rfl, rfl⟩
  have hy : IsPath (S := sig) [!s, t, s] [⟨[], .box (true, !s, t), [s]⟩] [t, !s, s] :=
    ⟨rfl, rfl⟩
  have hT := isPath_twistSlabs c (!s) [] [t, s]
  have hT' := isPath_twistSlabs c (!s) [] [s, t]
  -- curls below the second crossing
  have e1 : WordEq [!s, t, s] [t, !s, s]
      ([⟨[], .box (true, !s, t), [s]⟩] ++ twistSlabs c (!s) [t] [s])
      (twistSlabs c (!s) [] [t, s] ++ [⟨[], .box (true, !s, t), [s]⟩]) :=
    .of_forall (hy.append (isPath_twistSlabs c (!s) [t] [s])) (hT.append hy)
      fun h h' => (ofWord_twist_cross_fst c true (!s) t [] [s] h' h).symm
  -- curls below the first crossing
  have e2 : WordEq [!s, s, t] [!s, t, s]
      ([⟨[!s], .box (true, s, t), []⟩] ++ twistSlabs c (!s) [] [t, s])
      (twistSlabs c (!s) [] [s, t] ++ [⟨[!s], .box (true, s, t), []⟩]) :=
    .of_forall (hx.append hT) (hT'.append hx)
      fun h h' => (ofWord_twist_left c (!s) [] [] [] (.box (true, s, t)) h' h).symm
  -- the cap passes
  have e3 : WordEq [!s, s, t] [t]
      ([⟨[!s], .box (true, s, t), []⟩] ++
        ([⟨[], .box (true, !s, t), [s]⟩] ++ [⟨[t], .cap s, []⟩]))
      [⟨[], .cap s, [t]⟩] :=
    .of_forall (hx.append (hy.append hc1)) ⟨rfl, rfl⟩ fun h h' => by
      obtain ⟨rfl, rfl⟩ := h'
      exact MonoidalQuotient.functor_map_eq (Rel.capLeft s t)
  have s1 := WordEq.append_left hx (WordEq.append_right e1 hc1)
  have s2 := WordEq.append_right e2 (hy.append hc1)
  have s3 := WordEq.append_left hT' e3
  simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3 ⊢
  exact s1.trans (s2.trans s3)

/-- A strand to the right of a cup with curls on its left leg passes under the pair to the left
of it. -/
theorem wordEq_twist_cup_slide (c : ℤ) (s t : Bool) :
    WordEq [t] [t, s, !s]
      (⟨[], .cup s, [t]⟩ :: twistSlabs c s [] [!s, t] ++
        [⟨[s], .box (true, !s, t), []⟩, ⟨[], .box (true, s, t), [!s]⟩])
      (⟨[t], .cup s, []⟩ :: twistSlabs c s [t] [!s]) := by
  have hc : IsPath (S := sig) [t] [⟨[], .cup s, [t]⟩] [s, !s, t] := ⟨rfl, rfl⟩
  have hx : IsPath (S := sig) [s, !s, t] [⟨[s], .box (true, !s, t), []⟩] [s, t, !s] :=
    ⟨rfl, rfl⟩
  have hy : IsPath (S := sig) [s, t, !s] [⟨[], .box (true, s, t), [!s]⟩] [t, s, !s] :=
    ⟨rfl, rfl⟩
  have hT := isPath_twistSlabs c s [] [t, !s]
  have hT' := isPath_twistSlabs c s [] [!s, t]
  have hT'' := isPath_twistSlabs c s [t] [!s]
  have e1 : WordEq [s, !s, t] [s, t, !s]
      (twistSlabs c s [] [!s, t] ++ [⟨[s], .box (true, !s, t), []⟩])
      ([⟨[s], .box (true, !s, t), []⟩] ++ twistSlabs c s [] [t, !s]) :=
    .of_forall (hT'.append hx) (hx.append hT)
      fun h h' => ofWord_twist_left c s [] [] [] (.box (true, !s, t)) h h'
  have e2 : WordEq [s, t, !s] [t, s, !s]
      (twistSlabs c s [] [t, !s] ++ [⟨[], .box (true, s, t), [!s]⟩])
      ([⟨[], .box (true, s, t), [!s]⟩] ++ twistSlabs c s [t] [!s]) :=
    .of_forall (hT.append hy) (hy.append hT'')
      fun h h' => ofWord_twist_cross_fst c true s t [] [!s] h h'
  have e3 : WordEq [t] [t, s, !s]
      ([⟨[], .cup s, [t]⟩] ++
        ([⟨[s], .box (true, !s, t), []⟩] ++ [⟨[], .box (true, s, t), [!s]⟩]))
      [⟨[t], .cup s, []⟩] :=
    .of_forall (hc.append (hx.append hy)) ⟨rfl, rfl⟩ fun h h' => by
      obtain ⟨rfl, rfl⟩ := h'
      exact MonoidalQuotient.functor_map_eq (Rel.cupLeft s t)
  have s1 := WordEq.append_left hc (WordEq.append_right e1 hy)
  have s2 := WordEq.append_left (hc.append hx) e2
  have s3 := WordEq.append_right e3 hT''
  simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3 ⊢
  exact s1.trans (s2.trans s3)

/-- A maximum with crossed legs and curls: a maximum passed from left to right above a crossing of
its legs, with `m` curls on its left leg, is the maximum passed from right to left with one curl
fewer. -/
theorem wordEq_cross_twist_cap (m : ℤ) :
    WordEq [true, false] []
      (⟨[], .box (true, true, false), []⟩ :: (twistSlabs m false [] [true] ++ [⟨[], .cap true, []⟩]))
      (twistSlabs (m - 1) true [] [false] ++ [⟨[], .cap false, []⟩]) := by
  have hX : IsPath (S := sig) [true, false] [⟨[], .box (true, true, false), []⟩] [false, true] :=
    ⟨rfl, rfl⟩
  have hC : IsPath (S := sig) [false, true] [⟨[], .cap true, []⟩] [] := ⟨rfl, rfl⟩
  have hC' : IsPath (S := sig) [true, false] [⟨[], .cap false, []⟩] [] := ⟨rfl, rfl⟩
  have hA := isPath_twistSlabs m true [] [false]
  have hB := isPath_twistSlabs m false [true] []
  have hD := isPath_twistSlabs (-1) true [] [false]
  have hF := isPath_twistSlabs m false [] [true]
  have e1 : WordEq [true, false] [false, true]
      ([⟨[], .box (true, true, false), []⟩] ++ twistSlabs m false [] [true])
      (twistSlabs m false [true] [] ++ [⟨[], .box (true, true, false), []⟩]) :=
    .of_forall (hX.append hF) (hB.append hX)
      fun h h' => (ofWord_twist_cross_snd m true true false [] [] h' h).symm
  have e2 : WordEq [true, false] []
      ([⟨[], .box (true, true, false), []⟩] ++ [⟨[], .cap true, []⟩])
      (twistSlabs (-1) true [] [false] ++ [⟨[], .cap false, []⟩]) :=
    .of_forall (hX.append hC) (hD.append hC') fun h h' => ofWord_cross_cap_self true false h h'
  have e3 : WordEq [true, false] [true, false]
      (twistSlabs m false [true] [] ++ twistSlabs (-1) true [] [false])
      (twistSlabs (-1) true [] [false] ++ twistSlabs m false [true] []) :=
    .of_forall (hB.append hD) (hD.append hB)
      fun h h' => (ofWord_twist_twist (-1) m true false [] [] [] h' h).symm
  have e4 : WordEq [true, false] []
      (twistSlabs m false [true] [] ++ [⟨[], .cap false, []⟩])
      (twistSlabs m true [] [false] ++ [⟨[], .cap false, []⟩]) :=
    .of_forall (hB.append hC') (hA.append hC')
      fun h h' => (ofWord_twist_cap m false [] [] h' h).symm
  have e5 := wordEq_twist_add (-1) m true [] [false]
  rw [show -1 + m = m - 1 by ring] at e5
  have s1 := WordEq.append_right e1 hC
  have s2 := WordEq.append_left hB e2
  have s3 := WordEq.append_right e3 hC'
  have s4 := WordEq.append_left hD e4
  have s5 := WordEq.append_right e5 hC'
  simp only [List.append_assoc, List.cons_append, List.nil_append] at s1 s2 s3 s4 s5 ⊢
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

/-- A minimum with crossed legs: a minimum passed from right to left below a crossing of its legs
is the minimum passed from left to right with a negative curl on its left leg. -/
theorem wordEq_cup_cross :
    WordEq [] [true, false]
      [⟨[], .cup false, []⟩, ⟨[], .box (true, false, true), []⟩]
      (⟨[], .cup true, []⟩ :: twistSlabs (-1) true [] [false]) :=
  .of_forall ⟨rfl, rfl, rfl⟩ ⟨rfl, isPath_twistSlabs (-1) true [] [false]⟩
    fun h h' => ofWord_cup_cross_self true true h h'

end Plat

end Kontsevich
