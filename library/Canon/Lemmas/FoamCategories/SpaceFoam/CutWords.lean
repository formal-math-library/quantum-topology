/-
The cuts of webs beside and behind each other.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.SlideVertex
import Canon.Lemmas.FoamCategories.SpaceFoam.Labels

/-!
# The cuts of webs

* `FoamCat.SpaceFoam.cutWord_append`: the cuts of a web behind another one.
* `FoamCat.SpaceFoam.cutWord_beside`: the cuts of a web beside further labels.
* `FoamCat.SpaceFoam.cutWord_dom`, `FoamCat.SpaceFoam.cutWord_cod`: the cuts of the webs below and
  above a generating foam.
-/

open PresentedBicategory

namespace FoamCat.SpaceFoam

variable {n i : ℕ} {u v : Vertex} {s t l A B A' B' : List ℕ} {w : List WebStep}

theorem vertexCut_add (i b : ℕ) (v : Vertex) : vertexCut (i + b) v = i + vertexCut b v := by
  cases v <;> exact Nat.add_assoc i b _

theorem sum_output (v : Vertex) : v.output.sum = v.input.sum := by
  cases v <;> simp [Vertex.input, Vertex.output]

theorem cutOf_step (v : Vertex) (A B : List ℕ) :
    cutOf (A ++ v.input ++ B) (v.step A.length) = vertexCut A.sum v := by
  cases v <;> simp [Vertex.step, cutOf, Vertex.input, vertexCut, List.take_append,
    List.take_of_length_le]

theorem stateAfter_of_nil (w : List WebStep) : stateAfter n w [] = [] := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    cases h : wordAct (webAct n) w (some []) with
    | none => simp [stateAfter, h, webAct]
    | some t =>
      obtain rfl : t = [] := (stateAfter_eq h).symm.trans ih
      obtain ⟨p⟩ | ⟨p, a⟩ := s <;> cases p <;> simp [stateAfter, h] <;> rfl

/-- The labels after a web that stands behind another one. -/
theorem stateAfter_append_eq (u w : List WebStep) (l : List ℕ) :
    stateAfter n (u ++ w) l = stateAfter n u (stateAfter n w l) := by
  cases h : wordAct (webAct n) w (some l) with
  | none =>
    have h' : ∀ u : List WebStep, wordAct (webAct n) u none = none := fun u => by
      induction u with
      | nil => rfl
      | cons s u ih => rw [wordAct_cons, ih]; rfl
    rw [show stateAfter n w l = [] by simp [stateAfter, h], stateAfter_of_nil]
    simp [stateAfter, wordAct_append, h, h']
  | some t => rw [stateAfter_append h, stateAfter_eq h]

/-- The cuts of a web behind another one. -/
theorem cutWord_append (u w : List WebStep) (l : List ℕ) :
    cutWord n l (u ++ w) = cutWord n (stateAfter n w l) u ++ cutWord n l w := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [cutWord, ih, stateAfter_append_eq]

/-- The cuts of a web beside further labels. -/
theorem cutWord_beside (h : wordAct (webAct n) w (some s) = some t) (A B : List ℕ) :
    cutWord n (A ++ s ++ B) (w.map (WebStep.shift A.length)) = (cutWord n s w).map (A.sum + ·) := by
  induction w generalizing t with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨r, hr, hl⟩ := exists_of_wordAct_cons h
    obtain ⟨C, v, D, -, rfl, rfl, -⟩ := WebStep.exists_vertex_of_apply hl
    have h₁ : stateAfter n (w.map (WebStep.shift A.length)) (A ++ s ++ B) =
        (A ++ C) ++ v.input ++ (D ++ B) := by
      rw [stateAfter_eq (wordAct_beside hr A B rfl)]
      simp
    rw [List.map_cons, cutWord, cutWord, ih hr, List.map_cons, h₁, Vertex.shift_step,
      ← List.length_append, cutOf_step, stateAfter_eq hr, cutOf_step, List.sum_append, vertexCut_add]

theorem cutWord_singleton (v : Vertex) (A B : List ℕ) :
    cutWord n (A ++ v.input ++ B) [v.step A.length] = [vertexCut A.sum v] :=
  congrArg (fun c => [c]) (cutOf_step v A B)

/-- The cuts of two vertices. -/
theorem cutWord_pair (hl : l = A ++ v.input ++ B)
    (h : wordAct (webAct n) [u.step A'.length, v.step A.length] (some l) = some t)
    (e : A ++ v.output ++ B = A' ++ u.input ++ B') :
    cutWord n l [u.step A'.length, v.step A.length] = [vertexCut A'.sum u, vertexCut A.sum v] := by
  subst hl
  obtain ⟨hv, -⟩ := Vertex.fits_of_acts h
  rw [cutWord, cutWord_singleton, stateAfter_eq (t := A ++ v.output ++ B) (by simpa using hv.act A B),
    e, cutOf_step]

/-- The cuts of the web below a piece. -/
theorem cutWord_bottom (π : FoamPiece) (h : wordAct (webAct n) π.bottom (some π.source) = some t) :
    cutWord n π.source π.bottom = (nodeOf ⟨[], π, []⟩).dom := by
  cases π with
  | dot a j => rfl
  | cup a b => rfl
  | zip a b => rfl
  | cap a b =>
    exact cutWord_pair (u := .merge a b) (v := .split a b) (A := []) (B := []) (A' := []) (B' := [])
      rfl h rfl
  | unzip a b =>
    exact cutWord_pair (u := .split a b) (v := .merge a b) (A := []) (B := []) (A' := []) (B' := [])
      rfl h rfl
  | assoc a b c =>
    exact (cutWord_pair (u := .split a b) (v := .split (a + b) c) (A := []) (B := []) (A' := [])
      (B' := [c]) rfl h rfl).trans (by simp [vertexCut, nodeOf, Node.dom])
  | coassoc a b c =>
    exact (cutWord_pair (u := .split b c) (v := .split a (b + c)) (A := []) (B := []) (A' := [a])
      (B' := []) (by simp [Vertex.input, FoamPiece.source, Nat.add_assoc]) h rfl).trans
        (by simp [vertexCut, nodeOf, Node.dom])
  | interchange u M v =>
    have h' := cutWord_pair (n := n) (u := u) (v := v) (A := u.input ++ M) (B := []) (A' := [])
      (B' := M ++ v.output) (t := t) (l := u.input ++ M ++ v.input) (by simp)
      (by simpa [FoamPiece.bottom, FoamPiece.source] using h) (by simp)
    simpa [nodeOf, Node.dom, FoamPiece.source, FoamPiece.bottom] using h'
  | interchangeInv u M v =>
    have h' := cutWord_pair (n := n) (u := v) (v := u) (A := []) (B := M ++ v.input)
      (A' := u.output ++ M) (B' := []) (t := t) (l := u.input ++ M ++ v.input) (by simp)
      (by simpa [FoamPiece.bottom, FoamPiece.source] using h) (by simp)
    simpa [nodeOf, Node.dom, FoamPiece.source, FoamPiece.bottom, sum_output] using h'

/-- The cuts of the web above a piece. -/
theorem cutWord_top (π : FoamPiece) (h : wordAct (webAct n) π.top (some π.source) = some t) :
    cutWord n π.source π.top = (nodeOf ⟨[], π, []⟩).cod := by
  cases π with
  | dot a j => rfl
  | cup a b => exact cutWord_bottom (.cap a b) h
  | cap a b => rfl
  | zip a b => exact cutWord_bottom (.unzip a b) h
  | unzip a b => rfl
  | assoc a b c => exact cutWord_bottom (.coassoc a b c) h
  | coassoc a b c => exact cutWord_bottom (.assoc a b c) h
  | interchange u M v => exact cutWord_bottom (.interchangeInv u M v) h
  | interchangeInv u M v => exact cutWord_bottom (.interchange u M v) h

theorem nodeOf_left (L R : List ℕ) (π : FoamPiece) :
    (nodeOf ⟨L, π, R⟩).dom = (nodeOf ⟨[], π, []⟩).dom.map (L.sum + ·) ∧
      (nodeOf ⟨L, π, R⟩).cod = (nodeOf ⟨[], π, []⟩).cod.map (L.sum + ·) := by
  cases π <;> simp [nodeOf, Node.dom, Node.cod, ← vertexCut_add, Nat.add_assoc]

/-- The cuts of the web below a generating foam. -/
theorem cutWord_dom (L R : List ℕ) (π : FoamPiece)
    (h : wordAct (webAct n) (FoamGen.dom ⟨L, π, R⟩) (some (L ++ π.source ++ R)) = some t) :
    cutWord n (L ++ π.source ++ R) (FoamGen.dom ⟨L, π, R⟩) = (nodeOf ⟨L, π, R⟩).dom := by
  obtain ⟨p, hp, -⟩ := π.exists_local h
  rw [(nodeOf_left L R π).1, ← cutWord_bottom π hp]
  exact cutWord_beside hp L R

/-- The cuts of the web above a generating foam. -/
theorem cutWord_cod (L R : List ℕ) (π : FoamPiece)
    (h : wordAct (webAct n) (FoamGen.cod ⟨L, π, R⟩) (some (L ++ π.source ++ R)) = some t) :
    cutWord n (L ++ π.source ++ R) (FoamGen.cod ⟨L, π, R⟩) = (nodeOf ⟨L, π, R⟩).cod := by
  obtain ⟨p, hp, -⟩ := π.exists_local_top h
  rw [(nodeOf_left L R π).2, ← cutWord_top π hp]
  exact cutWord_beside hp L R

end FoamCat.SpaceFoam
