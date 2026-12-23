/-
The cost of the splits of a web.
-/
import Canon.FoamCategories.Foam.Generators
import Canon.Lemmas.FoamCategories.FoamCalculus.Words

/-!
# The cost of the splits of a web

A split into `a` and `b` costs `a b`: the shift of the factorization of a web is minus the cost
of its splits.  Below the cost of both webs of a generating foam is computed.

* `FoamCat.SymModel.splitCost`: the cost.
* `FoamCat.SymModel.stepCost_vertex`: the cost of one vertex in a context.
* `FoamCat.SymModel.costGain`: the cost above a piece minus that below it.
* `FoamCat.SymModel.splitCost_cod_sub_dom`: this is the difference for a generating foam that
  joins non-zero webs.
-/

namespace FoamCat.SymModel

open PresentedBicategory

variable {n : ℕ}

/-- The cost of a step on a sequence of labels: `a b` for a split into `a` and `b`. -/
def stepCost : WebStep → List ℕ → ℤ
  | .merge _, _ => 0
  | .split p a, L => a * ((L.getD p 0 : ℤ) - a)

/-- The cost of the splits of a word on an object. -/
def splitCost (n : ℕ) : List WebStep → Option (List ℕ) → ℤ
  | [], _ => 0
  | s :: w, o => stepCost s ((wordAct (webAct n) w o).getD []) + splitCost n w o

/-- The cost of a concatenation. -/
theorem splitCost_append (u v : List WebStep) (o : Option (List ℕ)) :
    splitCost n (u ++ v) o = splitCost n u (wordAct (webAct n) v o) + splitCost n v o := by
  induction u with
  | nil => simp [splitCost]
  | cons s u ih => simp [splitCost, ih, wordAct_append, add_assoc]

/-- The cost of a vertex. -/
def vertexCost : Vertex → ℤ
  | .merge _ _ => 0
  | .split a b => a * b

/-- A vertex in a context costs its own cost. -/
theorem stepCost_vertex (x : Vertex) (P R : List ℕ) :
    stepCost (x.step P.length) (P ++ x.input ++ R) = vertexCost x := by
  cases x <;> simp [stepCost, Vertex.step, vertexCost, Vertex.input, List.getD_eq_getElem?_getD]

/-- A vertex that fits a context writes its outgoing labels there. -/
theorem apply_vertex {x : Vertex} {P R L : List ℕ}
    (h : (x.step P.length).apply n (P ++ x.input ++ R) = some L) :
    L = P ++ x.output ++ R := by
  have e : x.step P.length = (x.step 0).shift P.length := by
    cases x <;> simp [Vertex.step, WebStep.shift]
  rw [e, List.append_assoc, WebStep.apply_shift, Option.map_eq_some_iff] at h
  obtain ⟨L', hL, rfl⟩ := h
  cases x with
  | merge a b =>
    simp only [Vertex.step, WebStep.apply, Vertex.input, List.cons_append, List.nil_append,
      WebStep.mergeLabels] at hL
    split_ifs at hL
    cases hL
    simp [Vertex.output]
  | split a b =>
    simp only [Vertex.step, WebStep.apply, Vertex.input, List.cons_append, List.nil_append,
      WebStep.splitLabels] at hL
    split_ifs at hL
    cases hL
    simp [Vertex.output]

/-- A vertex followed by another one, each in its context, costs the sum of the two. -/
theorem splitCost_pair {x y : Vertex} {P R P' R' : List ℕ} {L : List ℕ}
    (e : P' ++ y.input ++ R' = P ++ x.output ++ R)
    (h : wordAct (webAct n) [y.step P'.length, x.step P.length]
      (some (P ++ x.input ++ R)) = some L) :
    splitCost n [y.step P'.length, x.step P.length] (some (P ++ x.input ++ R)) =
      vertexCost y + vertexCost x := by
  have h₁ : wordAct (webAct n) [x.step P.length] (some (P ++ x.input ++ R)) =
      (x.step P.length).apply n (P ++ x.input ++ R) := rfl
  cases hx : (x.step P.length).apply n (P ++ x.input ++ R) with
  | none =>
    rw [show wordAct (webAct n) [y.step P'.length, x.step P.length] (some (P ++ x.input ++ R)) =
      webAct n (y.step P'.length) ((x.step P.length).apply n (P ++ x.input ++ R)) from rfl,
      hx] at h
    cases h
  | some mid =>
    obtain rfl := apply_vertex hx
    simp only [splitCost, h₁, hx, Option.getD_some, ← e, stepCost_vertex]
    simp [wordAct, - List.append_assoc, stepCost_vertex]

/-- A vertex moved to the right. -/
theorem shift_vertexStep (x : Vertex) (q p : ℕ) : WebStep.shift q (x.step p) = x.step (q + p) := by
  cases x <;> rfl

/-- The costs of two distant vertices in either order. -/
theorem splitCost_exchange {u v : Vertex} {M P R Ld Lc : List ℕ}
    (hd : wordAct (webAct n) [u.step P.length, v.step (P.length + (u.input.length + M.length))]
      (some (P ++ (u.input ++ M ++ v.input) ++ R)) = some Ld)
    (hc : wordAct (webAct n) [v.step (P.length + (u.output.length + M.length)), u.step P.length]
      (some (P ++ (u.input ++ M ++ v.input) ++ R)) = some Lc) :
    splitCost n [v.step (P.length + (u.output.length + M.length)), u.step P.length]
        (some (P ++ (u.input ++ M ++ v.input) ++ R)) = vertexCost v + vertexCost u ∧
      splitCost n [u.step P.length, v.step (P.length + (u.input.length + M.length))]
        (some (P ++ (u.input ++ M ++ v.input) ++ R)) = vertexCost u + vertexCost v := by
  have e₁ : P ++ (u.input ++ M ++ v.input) ++ R = P ++ u.input ++ (M ++ v.input ++ R) := by simp
  have e₂ : P ++ (u.input ++ M ++ v.input) ++ R = (P ++ u.input ++ M) ++ v.input ++ R := by simp
  have l₁ : P.length + (u.output.length + M.length) = (P ++ u.output ++ M).length := by simp
  have l₂ : P.length + (u.input.length + M.length) = (P ++ u.input ++ M).length := by simp
  constructor
  · rw [e₁, l₁] at hc ⊢
    exact splitCost_pair (R' := R) (by simp) hc
  · rw [e₂, l₂] at hd ⊢
    exact splitCost_pair (R' := M ++ v.output ++ R) (by simp) hd

/-- The cost above a piece minus the cost below it. -/
def costGain : FoamPiece → ℤ
  | .cup a b | .zip a b => a * b
  | .cap a b | .unzip a b => -(a * b)
  | _ => 0

/-- **The gain of a generating foam.** -/
theorem splitCost_cod_sub_dom (g : FoamGen) {Ld Lc : List ℕ}
    (hd : wordAct (webAct n) g.dom g.reg = some Ld)
    (hc : wordAct (webAct n) g.cod g.reg = some Lc) :
    splitCost n g.cod g.reg - splitCost n g.dom g.reg = costGain g.piece := by
  obtain ⟨P, π, R⟩ := g
  cases π with
  | dot a j => simp [FoamGen.dom, FoamGen.cod, FoamPiece.top, FoamPiece.bottom, splitCost,
      costGain]
  | cup a b =>
    have h₂ := splitCost_pair (x := .split a b) (y := .merge a b) (P := P) (P' := P) (R := R)
      (R' := R) rfl (L := Lc) (by
        simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input] using hc)
    simp only [FoamGen.cod, FoamGen.dom, FoamGen.reg, FoamPiece.top, FoamPiece.bottom,
      FoamPiece.source, List.map_cons, List.map_nil, WebStep.shift, Nat.add_zero]
    simp only [Vertex.step, Vertex.input] at h₂
    rw [h₂]
    simp [splitCost, vertexCost, costGain]
  | cap a b =>
    have h₂ := splitCost_pair (x := .split a b) (y := .merge a b) (P := P) (P' := P) (R := R)
      (R' := R) rfl (L := Ld) (by
        simpa [FoamGen.dom, FoamGen.reg, FoamPiece.bottom, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input] using hd)
    simp only [FoamGen.cod, FoamGen.dom, FoamGen.reg, FoamPiece.top, FoamPiece.bottom,
      FoamPiece.source, List.map_cons, List.map_nil, WebStep.shift, Nat.add_zero]
    simp only [Vertex.step, Vertex.input] at h₂
    rw [h₂]
    simp [splitCost, vertexCost, costGain]
  | zip a b =>
    have h₂ := splitCost_pair (x := .merge a b) (y := .split a b) (P := P) (P' := P) (R := R)
      (R' := R) rfl (L := Lc) (by
        simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input] using hc)
    simp only [FoamGen.cod, FoamGen.dom, FoamGen.reg, FoamPiece.top, FoamPiece.bottom,
      FoamPiece.source, List.map_cons, List.map_nil, WebStep.shift, Nat.add_zero]
    simp only [Vertex.step, Vertex.input] at h₂
    rw [h₂]
    simp [splitCost, vertexCost, costGain]
  | unzip a b =>
    have h₂ := splitCost_pair (x := .merge a b) (y := .split a b) (P := P) (P' := P) (R := R)
      (R' := R) rfl (L := Ld) (by
        simpa [FoamGen.dom, FoamGen.reg, FoamPiece.bottom, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input] using hd)
    simp only [FoamGen.cod, FoamGen.dom, FoamGen.reg, FoamPiece.top, FoamPiece.bottom,
      FoamPiece.source, List.map_cons, List.map_nil, WebStep.shift, Nat.add_zero]
    simp only [Vertex.step, Vertex.input] at h₂
    rw [h₂]
    simp [splitCost, vertexCost, costGain]
  | assoc a b c =>
    have h₂ := splitCost_pair (x := .split (a + b) c) (y := .split a b) (P := P) (P' := P)
      (R := R) (R' := c :: R) (by simp [Vertex.input, Vertex.output]) (L := Ld) (by
        simpa [FoamGen.dom, FoamGen.reg, FoamPiece.bottom, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input] using hd)
    have h₃ := splitCost_pair (x := .split a (b + c)) (y := .split b c) (P := P)
      (P' := P ++ [a]) (R := R) (R' := R) (by simp [Vertex.input, Vertex.output]) (L := Lc) (by
        simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input, ← add_assoc] using hc)
    simp only [FoamGen.cod, FoamGen.dom, FoamGen.reg, FoamPiece.top, FoamPiece.bottom,
      FoamPiece.source, List.map_cons, List.map_nil, WebStep.shift, Nat.add_zero]
    simp only [Vertex.step, Vertex.input, List.length_append, List.length_cons, List.length_nil,
      ← add_assoc, Nat.zero_add] at h₂ h₃
    rw [h₂, h₃]
    simp only [vertexCost, costGain]
    push_cast
    ring
  | coassoc a b c =>
    have h₂ := splitCost_pair (x := .split (a + b) c) (y := .split a b) (P := P) (P' := P)
      (R := R) (R' := c :: R) (by simp [Vertex.input, Vertex.output]) (L := Lc) (by
        simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input] using hc)
    have h₃ := splitCost_pair (x := .split a (b + c)) (y := .split b c) (P := P)
      (P' := P ++ [a]) (R := R) (R' := R) (by simp [Vertex.input, Vertex.output]) (L := Ld) (by
        simpa [FoamGen.dom, FoamGen.reg, FoamPiece.bottom, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input, ← add_assoc] using hd)
    simp only [FoamGen.cod, FoamGen.dom, FoamGen.reg, FoamPiece.top, FoamPiece.bottom,
      FoamPiece.source, List.map_cons, List.map_nil, WebStep.shift, Nat.add_zero]
    simp only [Vertex.step, Vertex.input, List.length_append, List.length_cons, List.length_nil,
      ← add_assoc, Nat.zero_add] at h₂ h₃
    rw [h₂, h₃]
    simp only [vertexCost, costGain]
    push_cast
    ring
  | interchange u M v =>
    obtain ⟨h₂, h₃⟩ := splitCost_exchange (n := n) (u := u) (M := M) (v := v) (P := P) (R := R)
      (Ld := Ld) (Lc := Lc) (by
        simpa [FoamGen.dom, FoamGen.reg, FoamPiece.bottom, FoamPiece.source, shift_vertexStep] using hd)
      (by simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, shift_vertexStep] using hc)
    simp only [FoamGen.cod, FoamGen.dom, FoamGen.reg, FoamPiece.top, FoamPiece.bottom,
      FoamPiece.source, List.map_cons, List.map_nil, shift_vertexStep, Nat.add_zero]
    rw [h₂, h₃]
    simp [costGain, add_comm]
  | interchangeInv u M v =>
    obtain ⟨h₂, h₃⟩ := splitCost_exchange (n := n) (u := u) (M := M) (v := v) (P := P) (R := R)
      (Ld := Lc) (Lc := Ld) (by
        simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, shift_vertexStep] using hc)
      (by simpa [FoamGen.dom, FoamGen.reg, FoamPiece.bottom, FoamPiece.source, shift_vertexStep] using hd)
    simp only [FoamGen.cod, FoamGen.dom, FoamGen.reg, FoamPiece.top, FoamPiece.bottom,
      FoamPiece.source, List.map_cons, List.map_nil, shift_vertexStep, Nat.add_zero]
    rw [h₂, h₃]
    simp [costGain, add_comm]

end FoamCat.SymModel
