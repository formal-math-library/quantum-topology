/-
The lift of a web to a word.
-/
import Canon.Lemmas.FoamCategories.BulletClosed.VertexLift
import Canon.Lemmas.FoamCategories.FoamCalculus.Sheets

/-!
# The lift of a web

A web on labels that fit is lifted vertex by vertex.

* `FoamCat.Lifting`: a word with the two foams between its ladder and a web.
* `FoamCat.stepLift`, `FoamCat.webLift`: the lifts of a vertex and of a web.
* `FoamCat.isWordLift_webLift`: they are lifts.
* `FoamCat.webLift_append`: the lift of a composite web.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

/-- A word with the two foams between its ladder and a web. -/
structure Lifting (k : Type u) [CommRing k] (m : ℕ) : Type u where
  /-- The word. -/
  word : List (Letter (Fin (m - 1)))
  /-- From the web to the ladder. -/
  incl : FoamCell k
  /-- From the ladder to the web. -/
  proj : FoamCell k

variable (k : Type u) [CommRing k] (n m : ℕ)

/-- The lift of a vertex in a sequence. -/
def stepLift : WebStep → List ℕ → Lifting k m
  | .merge p, s =>
    ⟨mergeTravel m (s.take p) (s.getD p 0) (s.getD (p + 1) 0),
      mergeIncl k (s.take p) (s.getD p 0) (s.getD (p + 1) 0) (s.drop (p + 2)),
      mergeProj k (s.take p) (s.getD p 0) (s.getD (p + 1) 0) (s.drop (p + 2))⟩
  | .split p a, s =>
    ⟨reverseWord (mergeTravel m (s.take p) a (s.getD p 0 - a)),
      (splitLift k n m (s.take p) a (s.getD p 0 - a) (s.drop (p + 1))).1,
      (splitLift k n m (s.take p) a (s.getD p 0 - a) (s.drop (p + 1))).2⟩

/-- The lift of a web. -/
def webLift : List WebStep → List ℕ → Lifting k m
  | [], _ => ⟨[], 1, 1⟩
  | l :: w, s =>
    ⟨(stepLift k n m l (stateAfter n w s)).word ++ (webLift w s).word,
      PresentedBicategory.whisk k [] w (stepLift k n m l (stateAfter n w s)).incl *
        PresentedBicategory.whisk k (rungWord n (stepLift k n m l (stateAfter n w s)).word
          (spreadWeight m (stateAfter n w s))) [] (webLift w s).incl,
      PresentedBicategory.whisk k (rungWord n (stepLift k n m l (stateAfter n w s)).word
          (spreadWeight m (stateAfter n w s))) [] (webLift w s).proj *
        PresentedBicategory.whisk k [] w (stepLift k n m l (stateAfter n w s)).proj⟩

variable {k n m} {s t r : List ℕ} {l : WebStep} {w z : List WebStep}

/-- The labels before a merge or a split that keeps them bounded. -/
theorem FitLabels.of_split {A B : List ℕ} {a b : ℕ} (h : FitLabels n m (A ++ [a + b] ++ B))
    (ha : 0 < a) (hb : 0 < b) : FitLabels n m (A ++ [a, b] ++ B) := by
  have hab := (h.1 (a + b) (by simp)).2
  refine ⟨fun x hx => ?_, by have := h.2; simp at this ⊢; omega⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.mem_append,
    List.mem_cons] at hx
  rcases hx with hx | rfl | rfl | hx
  · exact h.1 x (by simp [hx])
  · omega
  · omega
  · exact h.1 x (by simp [hx])

/-- The left part of labels that fit is not erased. -/
theorem FitLabels.eraseZeros_left {A B : List ℕ} (h : FitLabels n m (A ++ B)) : eraseZeros A = A :=
  List.filter_eq_self.2 fun a ha => by simpa using (h.1 a (by simp [ha])).1.ne'

/-- **The lift of a vertex that fits is a lift.** -/
theorem isWordLift_stepLift (h : FitLabels n m s) (hl : webAct n l (some s) = some t) :
    FitLabels n m t ∧ IsWordLift k n (spreadWeight m s) (spreadWeight m t)
      (stepLift k n m l s).word [l] (stepLift k n m l s).incl (stepLift k n m l s).proj := by
  obtain ⟨A, v, B, hv, rfl, rfl, rfl⟩ := WebStep.exists_vertex_of_apply hl
  cases v with
  | merge a b =>
    obtain ⟨ha, hb, hab⟩ := hv
    simp only [Vertex.input, Vertex.output, Vertex.step] at h ⊢
    refine ⟨h.merge hab, ?_⟩
    have e := isWordLift_merge (k := k) h hab
    have hA : eraseZeros A = A := FitLabels.eraseZeros_left (n := n) (m := m) (B := [a, b] ++ B) (by simpa using h)
    simpa [mergeWord, ha.ne', hb.ne', hA, stepLift, List.drop_append, List.drop_eq_nil_of_le] using e
  | split a b =>
    obtain ⟨ha, hb⟩ := hv
    simp only [Vertex.input, Vertex.output, Vertex.step] at h ⊢
    have h' := h.of_split ha hb
    refine ⟨h', ?_⟩
    have e := (isSplitLift_splitLift (k := k) h' (h.1 (a + b) (by simp)).2).1
    have hA : eraseZeros A = A := FitLabels.eraseZeros_left (n := n) (m := m) (B := [a, b] ++ B) (by simpa using h')
    simpa [splitWord, ha.ne', hb.ne', hA, stepLift, List.drop_append, List.drop_eq_nil_of_le] using e

/-- **The lift of a web that fits is a lift.** -/
theorem isWordLift_webLift : ∀ {w : List WebStep} {s t : List ℕ}, FitLabels n m s →
    wordAct (webAct n) w (some s) = some t →
    FitLabels n m t ∧ IsWordLift k n (spreadWeight m s) (spreadWeight m t)
      (webLift k n m w s).word w (webLift k n m w s).incl (webLift k n m w s).proj
  | [], s, t, h, hw => by
    obtain rfl : s = t := Option.some.inj hw
    exact ⟨h, .nil h.isBounded⟩
  | l :: w, s, t, h, hw => by
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons hw
    obtain ⟨h', e⟩ := isWordLift_webLift h hr
    obtain ⟨h'', e'⟩ := isWordLift_stepLift (k := k) h' hl
    refine ⟨h'', ?_⟩
    have := e.comp e'
    simpa [webLift, stateAfter_eq hr] using this

/-- The lift of one vertex. -/
theorem webLift_single (l : WebStep) (s : List ℕ) :
    webLift k n m [l] s = stepLift k n m l s := by
  simp [webLift, stateAfter]

/-- **The lift of a composite web.** -/
theorem webLift_append : ∀ {z : List WebStep} {t : List ℕ}, FitLabels n m s →
    wordAct (webAct n) w (some s) = some r → wordAct (webAct n) z (some r) = some t →
    (webLift k n m (z ++ w) s).word = (webLift k n m z r).word ++ (webLift k n m w s).word ∧
    (webLift k n m (z ++ w) s).incl =
      PresentedBicategory.whisk k [] w (webLift k n m z r).incl *
        PresentedBicategory.whisk k
          (rungWord n (webLift k n m z r).word (spreadWeight m r)) [] (webLift k n m w s).incl ∧
    (webLift k n m (z ++ w) s).proj =
      PresentedBicategory.whisk k
          (rungWord n (webLift k n m z r).word (spreadWeight m r)) [] (webLift k n m w s).proj *
        PresentedBicategory.whisk k [] w (webLift k n m z r).proj
  | [], _, _, hw, _ => by simp [webLift, rungWord]
  | l :: z, _, h, hw, hz => by
    obtain ⟨q, hq, hl⟩ := exists_of_wordAct_cons hz
    obtain ⟨e₁, e₂, e₃⟩ := webLift_append (z := z) (t := q) h hw hq
    have hq' : stateAfter n (z ++ w) s = q := stateAfter_eq (by rw [wordAct_append, hw, hq])
    obtain ⟨-, hL⟩ := isWordLift_webLift (k := k) (isWordLift_webLift (k := k) h hw).1 hq
    simp only [List.cons_append, webLift, hq', stateAfter_eq hq, e₁, e₂, e₃,
      rungWord_append_of_eq n hL.act, map_mul, whisk_whisk, List.append_assoc, List.nil_append,
      List.append_nil, mul_assoc, and_self]

end FoamCat
