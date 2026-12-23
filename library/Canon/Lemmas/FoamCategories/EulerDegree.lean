/-
The degree of sl_n foams as a weighted Euler characteristic.
-/
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.SymModel.SplitCost
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# The degree of foams is a weighted Euler characteristic

Queffelec and Rose (pp. 96-98) decompose webs and foams into cells, give every cell a weight that
depends on the labels around it, and let `χ_n` be the alternating sum of the weights. The degree of
a foam `F` from a web `W` to a web `W'` is then `-χ_n(F) + (χ_n(W) + χ_n(W')) / 2` plus the degrees
of its decorations. This is the degree by generators, by which the 2-categories of foams are graded.

* `FoamCat.CWCell`: the cells of webs and foams, with the labels that meet there.
* `FoamCat.CWCell.weightedEuler`: the alternating sum of the weights.
* `FoamCat.CWCell.web`, `FoamCat.CWCell.foam`: the cells of a web and of a foam.
* `FoamCat.NFoamDiagrams.mem_deg_iff_weightedEuler`,
  `FoamCat.NFoamBulletDiagrams.mem_bulletDeg_iff_weightedEuler`: the 2-morphisms of degree `s` are
  the combinations of the foams of degree `s` in the sense of Queffelec and Rose.
-/

universe u

open CategoryTheory PresentedBicategory

namespace FoamCat

/-- A cell of a web or foam: its dimension and the labels that meet there. These are `a` inside an
edge or a facet `a` and on its outer boundary; `a` and `b` where these meet `a + b`, at a vertex of
a web or on a seam; and `a`, `b` and `c` where seams cross and the facets `a`, `b`, `c`, `a + b`,
`b + c` and `a + b + c` meet. -/
structure CWCell where
  /-- The dimension. -/
  dim : ℕ
  /-- The labels that meet at the cell. -/
  labels : List ℕ

/-- The labels above a piece. -/
def FoamPiece.target : FoamPiece → List ℕ
  | .dot a _ => [a]
  | .cup a b | .cap a b => [a + b]
  | .zip a b | .unzip a b => [a, b]
  | .assoc a b c | .coassoc a b c => [a, b, c]
  | .interchange x M y | .interchangeInv x M y => x.output ++ M ++ y.output

/-- The degree of the decoration of a generating foam.

See more: queffelec-rose-athfraksl-n-foam p.98 -/
def FoamGen.dotDegree (g : FoamGen) : ℤ :=
  match g.piece with
  | .dot _ j => 2 * ((j : ℕ) + 1)
  | _ => 0

namespace CWCell

/-- The weight of a cell, with `s` the sum of the labels that meet there: `s (n - s)` plus the sum
of the products of two of them.

See more: queffelec-rose-athfraksl-n-foam p.96
See more: queffelec-rose-athfraksl-n-foam p.97 -/
def weight (n : ℕ) (c : CWCell) : ℤ :=
  c.labels.sum * (n - c.labels.sum) + (c.labels : Multiset ℕ).esymm 2

/-- The weighted Euler characteristic `χ_n`. It does not change when a cell is cut in two
(`weightedEuler_cut`).

See more: queffelec-rose-athfraksl-n-foam p.97 -/
def weightedEuler (n : ℕ) (C : List CWCell) : ℤ := (C.map fun c => (-1) ^ c.dim * c.weight n).sum

/-- The products of open cells with an open interval. -/
def thicken (C : List CWCell) : List CWCell := C.map fun c => ⟨c.dim + 1, c.labels⟩

/-- One cell of dimension `d` in each of the sheets with the labels `l`. -/
def sheets (d : ℕ) (l : List ℕ) : List CWCell := l.map fun a => ⟨d, [a]⟩

/-- The open cells of a web between the points before and after a vertex, for the labels `l` before
it: the vertex, its three edges and the edges beside it. -/
def vertex (s : WebStep) (l : List ℕ) : List CWCell :=
  ⟨0, (s.vertex l).labels⟩ :: sheets 1 (l.take s.pos ++ (s.vertex l).input ++
    (s.vertex l).output ++ l.drop (s.pos + (s.vertex l).input.length))

/-- The cells of the part of a web from the points `o` on: these points, and for every vertex its
open cells and the points after it. -/
def webFrom (n : ℕ) (o : Option (List ℕ)) : List WebStep → List CWCell
  | [] => sheets 0 (o.getD [])
  | s :: w => webFrom n o w ++ vertex s ((wordAct (webAct n) w o).getD []) ++
      sheets 0 ((wordAct (webAct n) (s :: w) o).getD [])

/-- The cells of a web from `o`: its end points there, an edge from each of them to a point before
the first vertex, and the part of the web from these points on. -/
def web (n : ℕ) (o : Option (List ℕ)) (w : List WebStep) : List CWCell :=
  sheets 0 (o.getD []) ++ sheets 1 (o.getD []) ++ webFrom n o w

/-- The open cells inside a piece: its seams, the point where they cross, and its facets. -/
def piece : FoamPiece → List CWCell
  | .dot a _ => sheets 2 [a]
  | .cup a b | .cap a b | .zip a b | .unzip a b => ⟨1, [a, b]⟩ :: sheets 2 [a, b, a + b]
  | .assoc a b c | .coassoc a b c =>
      [⟨0, [a, b, c]⟩, ⟨1, [a, b]⟩, ⟨1, [a + b, c]⟩, ⟨1, [b, c]⟩, ⟨1, [a, b + c]⟩] ++
        sheets 2 [a, b, c, a + b, b + c, a + b + c]
  | .interchange x M y | .interchangeInv x M y =>
      [⟨1, x.labels⟩, ⟨1, y.labels⟩] ++ sheets 2 (x.input ++ x.output ++ M ++ y.input ++ y.output)

/-- The open cells of a layer `(u, g, v)` between its two webs: the products of the web `v` before
the piece and of the web `u` after it with an open interval and, between these, the facets beside
the piece and the cells of the piece. -/
def layer (n : ℕ) (o : Option (List ℕ)) (e : Layer WebStep FoamGen) : List CWCell :=
  thicken (web n o e.2.2) ++ sheets 2 (e.2.1.left ++ e.2.1.right) ++ piece e.2.1.piece ++
    thicken (webFrom n (wordAct (webAct n) e.2.1.cod e.2.1.reg) e.1)

/-- The cells of the foam of a list of layers on the web `x`: the cells of the webs between the
layers and the open cells of the layers, and on top the product of the last web with an interval. -/
def foam (n : ℕ) (o : Option (List ℕ)) (x : List WebStep) :
    List (Layer WebStep FoamGen) → List CWCell
  | [] => web n o x ++ thicken (web n o x) ++ web n o x
  | e :: d => web n o x ++ layer n o e ++ foam n o (e.1 ++ e.2.1.cod ++ e.2.2) d

section

variable (n : ℕ)

/-- The weight of a cell in a sheet. -/
@[simp]
theorem weight_one (d a : ℕ) : weight n ⟨d, [a]⟩ = a * (n - a) := by
  simp [weight, Multiset.esymm]

/-- The weight of a cell on a seam or at a vertex. -/
@[simp]
theorem weight_two (d a b : ℕ) : weight n ⟨d, [a, b]⟩ = (a + b) * (n - a - b) + a * b := by
  have h : (([a, b] : List ℕ) : Multiset ℕ).esymm 2 = a * b := by
    change ({a, b} : Multiset ℕ).esymm 2 = _
    simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one]
  simp only [weight, h, List.sum_cons, List.sum_nil]
  push_cast
  ring

/-- The weight of a point where seams cross. -/
@[simp]
theorem weight_three (d a b c : ℕ) : weight n ⟨d, [a, b, c]⟩ =
    (a + b + c) * (n - a - b - c) + a * b + a * c + b * c := by
  have h : (([a, b, c] : List ℕ) : Multiset ℕ).esymm 2 = a * b + a * c + b * c := by
    change ({a, b, c} : Multiset ℕ).esymm 2 = _
    simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.powersetCard_one]
    ring
  simp only [weight, h, List.sum_cons, List.sum_nil]
  push_cast
  ring

@[simp]
theorem weightedEuler_nil : weightedEuler n [] = 0 := rfl

@[simp]
theorem weightedEuler_cons (c : CWCell) (C : List CWCell) :
    weightedEuler n (c :: C) = (-1) ^ c.dim * c.weight n + weightedEuler n C := by
  simp [weightedEuler]

@[simp]
theorem weightedEuler_append (C D : List CWCell) :
    weightedEuler n (C ++ D) = weightedEuler n C + weightedEuler n D := by
  simp [weightedEuler]

/-- The weighted Euler characteristic does not change when a cell is cut in two. -/
theorem weightedEuler_cut (d : ℕ) (L : List ℕ) (C : List CWCell) :
    weightedEuler n (⟨d + 1, L⟩ :: ⟨d, L⟩ :: ⟨d + 1, L⟩ :: C) =
      weightedEuler n (⟨d + 1, L⟩ :: C) := by
  simp only [weightedEuler_cons, weight, pow_succ]
  ring

@[simp]
theorem weightedEuler_thicken (C : List CWCell) :
    weightedEuler n (thicken C) = -weightedEuler n C := by
  induction C with
  | nil => rfl
  | cons c C ih =>
    rw [thicken, List.map_cons, ← thicken, weightedEuler_cons, weightedEuler_cons, ih]
    simp only [weight, pow_succ]
    ring

/-- The sum of the weights of a sequence of labels. -/
def labelWeight (l : List ℕ) : ℤ := (l.map fun a : ℕ => (a : ℤ) * (n - a)).sum

@[simp]
theorem weightedEuler_sheets (d : ℕ) (l : List ℕ) :
    weightedEuler n (sheets d l) = (-1) ^ d * labelWeight n l := by
  simp [weightedEuler, sheets, labelWeight, Function.comp_def, List.sum_map_mul_left]

@[simp]
theorem labelWeight_append (l m : List ℕ) :
    labelWeight n (l ++ m) = labelWeight n l + labelWeight n m := by
  simp [labelWeight]

@[simp]
theorem labelWeight_cons (a : ℕ) (l : List ℕ) :
    labelWeight n (a :: l) = a * (n - a) + labelWeight n l := by
  simp [labelWeight]

@[simp]
theorem labelWeight_nil : labelWeight n [] = 0 := rfl

/-- Twice the weight of a vertex is the sum of the weights of its edges. -/
theorem two_mul_weight_labels (d : ℕ) (x : Vertex) :
    2 * weight n ⟨d, x.labels⟩ = labelWeight n x.input + labelWeight n x.output := by
  cases x <;> simp [Vertex.labels, Vertex.input, Vertex.output] <;> ring

end

variable {n : ℕ}

/-- A step that acts on a sequence is a vertex between other edges. -/
theorem exists_context {s : WebStep} {l l' : List ℕ} (h : s.apply n l = some l') :
    ∃ P R, s.pos = P.length ∧ l = P ++ (s.vertex l).input ++ R ∧
      l' = P ++ (s.vertex l).output ++ R := by
  cases s with
  | merge p =>
    induction p generalizing l l' with
    | zero =>
      match l, h with
      | a :: b :: r, h =>
        simp only [WebStep.apply, WebStep.mergeLabels] at h
        split_ifs at h
        cases h
        exact ⟨[], r, by simp [WebStep.pos, WebStep.vertex, Vertex.input, Vertex.output]⟩
      | [_], h => simp [WebStep.apply, WebStep.mergeLabels] at h
      | [], h => simp [WebStep.apply, WebStep.mergeLabels] at h
    | succ p ih =>
      match l, h with
      | a :: r, h =>
        simp only [WebStep.apply, WebStep.mergeLabels, Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        obtain ⟨P, R, hP, h₁, h₂⟩ := ih ht
        exact ⟨a :: P, R, by simpa [WebStep.pos] using hP, by simpa [WebStep.vertex] using h₁,
          by simpa [WebStep.vertex] using h₂⟩
      | [], h => simp [WebStep.apply, WebStep.mergeLabels] at h
  | split p a =>
    induction p generalizing l l' with
    | zero =>
      match l, h with
      | c :: r, h =>
        simp only [WebStep.apply, WebStep.splitLabels] at h
        split_ifs at h with hc
        cases h
        refine ⟨[], r, ?_⟩
        simp [WebStep.pos, WebStep.vertex, Vertex.input, Vertex.output]
        omega
      | [], h => simp [WebStep.apply, WebStep.splitLabels] at h
    | succ p ih =>
      match l, h with
      | c :: r, h =>
        simp only [WebStep.apply, WebStep.splitLabels, Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        obtain ⟨P, R, hP, h₁, h₂⟩ := ih ht
        exact ⟨c :: P, R, by simpa [WebStep.pos] using hP, by simpa [WebStep.vertex] using h₁,
          by simpa [WebStep.vertex] using h₂⟩
      | [], h => simp [WebStep.apply, WebStep.splitLabels] at h

/-- The open cells at a vertex. -/
theorem two_mul_weightedEuler_vertex {s : WebStep} {l l' : List ℕ} (h : s.apply n l = some l') :
    2 * weightedEuler n (vertex s l) = -(labelWeight n l + labelWeight n l') := by
  obtain ⟨P, R, hP, h₁, h₂⟩ := exists_context h
  have ht : l.take s.pos = P := by rw [h₁, hP]; simp
  have key : ∀ x : Vertex, l = P ++ x.input ++ R → l.drop (P.length + x.input.length) = R := by
    rintro x rfl
    simp
  have hk := two_mul_weight_labels n 0 (s.vertex l)
  have h₁' := congrArg (labelWeight n) h₁
  have h₂' := congrArg (labelWeight n) h₂
  simp only [labelWeight_append] at h₁' h₂'
  rw [vertex, ht, hP, key _ h₁]
  simp only [weightedEuler_cons, weightedEuler_sheets, labelWeight_append, pow_zero, pow_one]
  linarith

/-- Twice the weighted Euler characteristic of a part of a web is the weight of its end points. -/
theorem two_mul_weightedEuler_webFrom {w : List WebStep} {l l' : List ℕ}
    (h : wordAct (webAct n) w (some l) = some l') :
    2 * weightedEuler n (webFrom n (some l) w) = labelWeight n l + labelWeight n l' := by
  induction w generalizing l' with
  | nil =>
    cases h
    simp [webFrom, two_mul]
  | cons s w ih =>
    rw [wordAct_cons] at h
    cases hw : wordAct (webAct n) w (some l) with
    | none => simp [hw] at h
    | some m =>
      rw [hw] at h
      have h₁ := ih hw
      have h₂ := two_mul_weightedEuler_vertex (show s.apply n m = some l' from h)
      rw [webFrom, wordAct_cons, hw, h]
      simp only [Option.getD_some, weightedEuler_append, weightedEuler_sheets, pow_zero]
      linarith

/-- Twice the weighted Euler characteristic of a web is the weight of its end points. -/
theorem two_mul_weightedEuler_web {w : List WebStep} {l l' : List ℕ}
    (h : wordAct (webAct n) w (some l) = some l') :
    2 * weightedEuler n (web n (some l) w) = labelWeight n l + labelWeight n l' := by
  simpa [web] using two_mul_weightedEuler_webFrom h

/-- The open cells inside a piece. -/
theorem two_mul_weightedEuler_piece (n : ℕ) (g : FoamGen) :
    2 * weightedEuler n (piece g.piece) = labelWeight n g.piece.source +
      labelWeight n g.piece.target - 2 * (g.degree - g.dotDegree) := by
  obtain ⟨P, π, R⟩ := g
  cases π with
  | interchange x M y | interchangeInv x M y =>
    have hx := two_mul_weight_labels n 1 x
    have hy := two_mul_weight_labels n 1 y
    simp only [piece, FoamPiece.source, FoamPiece.target, FoamGen.degree, FoamGen.dotDegree,
      weightedEuler_append, weightedEuler_cons, weightedEuler_nil, weightedEuler_sheets,
      labelWeight_append]
    linarith
  | _ =>
    simp [piece, FoamPiece.source, FoamPiece.target, FoamGen.degree, FoamGen.dotDegree]
    try ring

/-- The labels after two vertices, each between other edges. -/
theorem wordAct_pair {x y : Vertex} {P R P' R' L : List ℕ}
    (e : P' ++ y.input ++ R' = P ++ x.output ++ R)
    (h : wordAct (webAct n) [y.step P'.length, x.step P.length] (some (P ++ x.input ++ R)) =
      some L) : L = P' ++ y.output ++ R' := by
  change webAct n (y.step P'.length) ((x.step P.length).apply n (P ++ x.input ++ R)) = some L at h
  cases hx : (x.step P.length).apply n (P ++ x.input ++ R) with
  | none =>
    rw [hx] at h
    cases h
  | some mid =>
    obtain rfl := SymModel.apply_vertex hx
    rw [hx, ← e] at h
    exact SymModel.apply_vertex h

/-- The labels above a generating foam between non-zero webs. -/
theorem eq_target {g : FoamGen} {L : List ℕ} (h : wordAct (webAct n) g.cod g.reg = some L) :
    L = g.left ++ g.piece.target ++ g.right := by
  obtain ⟨P, π, R⟩ := g
  cases π with
  | dot a j | cap a b | unzip a b => exact (Option.some.inj h).symm
  | cup a b =>
    exact wordAct_pair (x := .split a b) (y := .merge a b) (P := P) (P' := P) rfl (by
      simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, WebStep.shift,
        Vertex.step, Vertex.input] using h)
  | zip a b =>
    exact wordAct_pair (x := .merge a b) (y := .split a b) (P := P) (P' := P) rfl (by
      simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, WebStep.shift,
        Vertex.step, Vertex.input] using h)
  | assoc a b c =>
    simpa [FoamPiece.target, Vertex.output] using wordAct_pair (n := n) (x := .split a (b + c))
      (y := .split b c) (P := P) (P' := P ++ [a]) (R := R) (R' := R) (L := L)
      (by simp [Vertex.input, Vertex.output]) (by
        simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input, ← add_assoc] using h)
  | coassoc a b c =>
    simpa [FoamPiece.target, Vertex.output] using wordAct_pair (n := n) (x := .split (a + b) c)
      (y := .split a b) (P := P) (P' := P) (R := R) (R' := c :: R) (L := L)
      (by simp [Vertex.input, Vertex.output]) (by
        simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source, WebStep.shift,
          Vertex.step, Vertex.input] using h)
  | interchange x M y =>
    simpa [FoamPiece.target] using wordAct_pair (n := n) (x := x) (y := y) (P := P)
      (P' := P ++ x.output ++ M) (R := M ++ y.input ++ R) (R' := R) (L := L) (by simp) (by
        simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source,
          SymModel.shift_vertexStep] using h)
  | interchangeInv x M y =>
    simpa [FoamPiece.target] using wordAct_pair (n := n) (x := y) (y := x)
      (P := P ++ x.input ++ M) (P' := P) (R := R) (R' := M ++ y.output ++ R) (L := L) (by simp) (by
        simpa [FoamGen.cod, FoamGen.reg, FoamPiece.top, FoamPiece.source,
          SymModel.shift_vertexStep] using h)

/-- The open cells of a layer between non-zero webs. -/
theorem two_mul_weightedEuler_layer {l m : List ℕ} {e : Layer WebStep FoamGen}
    (hr : e.2.1.reg = wordAct (webAct n) e.2.2 (some l))
    (h : wordAct (webAct n) (e.1 ++ e.2.1.cod ++ e.2.2) (some l) = some m) :
    2 * weightedEuler n (layer n (some l) e) =
      -(labelWeight n l + labelWeight n m) - 2 * (e.2.1.degree - e.2.1.dotDegree) := by
  rw [wordAct_append, wordAct_append, ← hr] at h
  cases hc : wordAct (webAct n) e.2.1.cod e.2.1.reg with
  | none => simp [hc] at h
  | some L =>
    rw [hc] at h
    have h₁ := two_mul_weightedEuler_web hr.symm
    have h₂ := two_mul_weightedEuler_webFrom h
    have h₃ := two_mul_weightedEuler_piece n e.2.1
    rw [eq_target hc] at h₂ hc
    simp only [layer, hc, weightedEuler_append, weightedEuler_thicken, weightedEuler_sheets,
      labelWeight_append] at h₁ h₂ ⊢
    linarith

/-- The degree of a foam by generators is minus its weighted Euler characteristic plus the mean of
those of its two webs plus the degrees of its decorations. -/
theorem two_mul_layersDeg {l m : List ℕ} {x y : List WebStep} {d : List (Layer WebStep FoamGen)}
    (hd : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) x y d)
    (hx : wordAct (webAct n) x (some l) = some m) :
    2 * layersDeg FoamGen.degree d = -2 * weightedEuler n (foam n (some l) x d) +
      (weightedEuler n (web n (some l) x) + weightedEuler n (web n (some l) y)) +
      2 * layersDeg FoamGen.dotDegree d := by
  induction d generalizing x with
  | nil =>
    rw [isDiag_nil_iff] at hd
    subst hd
    simp only [foam, weightedEuler_append, weightedEuler_thicken, layersDeg_nil]
    ring
  | cons e d ih =>
    have hxy := hd.wordAct_eq
    obtain ⟨h₁, h₂, rfl, h₄⟩ := hd
    have hy : wordAct (webAct n) (e.1 ++ e.2.1.cod ++ e.2.2) (some l) = some m := by
      rw [h₄.wordAct_eq, ← hxy, hx]
    have h₅ := ih h₄ hy
    have h₆ := two_mul_weightedEuler_layer h₁ hy
    have h₇ := two_mul_weightedEuler_web hx
    have h₈ := two_mul_weightedEuler_web hy
    simp only [foam, layersDeg_cons, weightedEuler_append]
    linarith

end CWCell

namespace FoamTwoCategory

variable {k : Type u} [CommRing k] {n : ℕ} {v : Bool} {a b : FoamTwoCategory k n v}

/-- The foams from a web to a web: the lists of generating foams, each placed in the web where the
one before ended. -/
abbrev Diagram (f g : a ⟶ b) : Type :=
  {d : List (Layer WebStep FoamGen) // IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
    (eraseObject (label a)) (word f) (word g) d}

/-- The cells of a web. -/
def webCells (f : a ⟶ b) : List CWCell := CWCell.web n (eraseObject (label a)) (word f)

variable {f g : a ⟶ b}

namespace Diagram

/-- The 2-morphism of a foam. -/
noncomputable def hom (F : Diagram f g) : f ⟶ g := foam f g (F.1.map (FreeAlgebra.ι k)).prod

/-- The cells of a foam. -/
def cells (F : Diagram f g) : List CWCell :=
  CWCell.foam n (eraseObject (label a)) (word f) F.1

/-- The sum of the degrees of the decorations of a foam. -/
def dotDegree (F : Diagram f g) : ℤ := layersDeg FoamGen.dotDegree F.1

/-- **The degree of a foam by generators is that of Queffelec and Rose.** -/
theorem layersDeg_eq (F : Diagram f g)
    (hf : wordAct (webAct n) (word f) (eraseObject (label a)) ≠ none) :
    (layersDeg FoamGen.degree F.1 : ℚ) = -CWCell.weightedEuler n F.cells +
      (CWCell.weightedEuler n (webCells f) + CWCell.weightedEuler n (webCells g)) / 2 +
      F.dotDegree := by
  obtain ⟨l, hl⟩ : ∃ l, eraseObject (label a) = some l :=
    Option.ne_none_iff_exists'.1 fun h => hf (by rw [h]; exact wordAct_webAct_none _)
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 hf
  have hd : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some l) (word f) (word g)
      F.1 := by
    rw [← hl]
    exact F.2
  rw [hl] at hm
  have h := congrArg (Int.cast : ℤ → ℚ) (CWCell.two_mul_layersDeg hd hm)
  simp only [cells, webCells, dotDegree, hl]
  push_cast at h
  linarith

end Diagram

/-- The 2-morphisms of degree `s` are the combinations of the foams of degree `s`, where a foam `F`
has the degree `-χ_n(F) + (χ_n(f) + χ_n(g)) / 2` plus the degrees of its decorations. -/
theorem mem_gradingOf_iff {η : f ⟶ g} {s : ℤ} {χ : List CWCell → ℤ}
    (hχ : ∀ C, χ C = (C.map fun c => (-1 : ℤ) ^ c.dim *
      (c.labels.sum * (n - c.labels.sum) + (c.labels : Multiset ℕ).esymm 2)).sum) :
    η ∈ (gradingOf k n v).deg f g s ↔ η ∈ Submodule.span k {Diagram.hom F | (F : Diagram f g)
      (_ : (s : ℚ) = -χ F.cells + (χ (webCells f) + χ (webCells g)) / 2 + F.dotDegree)} := by
  obtain rfl : χ = CWCell.weightedEuler n := funext hχ
  by_cases hf : wordAct (webAct n) (word f) (eraseObject (label a)) = none
  · simp [(isZero_of_wordAct hf).eq_of_src η 0, zero_mem]
  simp_rw [← Diagram.layersDeg_eq _ hf, Int.cast_inj]
  constructor
  · intro h
    obtain ⟨ρ, hρ, hs, rfl⟩ := Hom₂.mem_degree_iff.1 h
    have key : ∀ ρ ∈ cellsBetween f g, foam f g (proj k FoamGen.degree s ρ) ∈
        Submodule.span k {Diagram.hom F | (F : Diagram f g)
          (_ : s = layersDeg FoamGen.degree F.1)} := by
      intro ρ hρ
      induction hρ using Submodule.span_induction with
      | mem ρ h =>
        obtain ⟨d, hd, rfl⟩ := h
        rw [proj_of_mem (prod_mem_homogeneousPart d)]
        split_ifs with hs
        · exact Submodule.subset_span ⟨⟨d, hd⟩, hs, rfl⟩
        · rw [foam_zero]
          exact zero_mem _
      | zero =>
        rw [map_zero, foam_zero]
        exact zero_mem _
      | add x y hx hy hx' hy' =>
        rw [map_add, foam_add (proj_mem_cells _ hx _) (proj_mem_cells _ hy _)]
        exact add_mem hx' hy'
      | smul r x hx hx' =>
        rw [map_smul, foam_smul r (proj_mem_cells _ hx _)]
        exact Submodule.smul_mem _ r hx'
    have h' := key ρ hρ
    rwa [proj_of_mem hs, if_pos rfl, foam_eq_mk hρ] at h'
  · intro h
    induction h using Submodule.span_induction with
    | mem η h =>
      obtain ⟨F, rfl, rfl⟩ := h
      rw [Diagram.hom, foam_eq_mk (prod_mem_cells F.2)]
      exact Hom₂.mk_mem_degree _ (prod_mem_homogeneousPart F.1)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx => exact Submodule.smul_mem (Hom₂.degree (k := k) _ _ _ _ _ _) r hx

end FoamTwoCategory

open FoamTwoCategory

variable {k : Type u} [CommRing k] {n : ℕ} {s : ℤ} {χ : List CWCell → ℤ}

section

variable {a b : NFoamDiagrams k n} {f g : a ⟶ b} {η : f ⟶ g}

/-- **The grading of `NFoamDiagrams` is by the degree of Queffelec and Rose.** Let `χ` be the
alternating sum of the weights of cells. The 2-morphisms of degree `s` are the combinations of the
foams `F` for which `-χ(F) + (χ(f) + χ(g)) / 2` plus the degrees of the decorations is `s`. -/
theorem NFoamDiagrams.mem_deg_iff_weightedEuler
    (hχ : ∀ C, χ C = (C.map fun c => (-1 : ℤ) ^ c.dim *
      (c.labels.sum * (n - c.labels.sum) + (c.labels : Multiset ℕ).esymm 2)).sum) :
    η ∈ (NFoamDiagrams.grading k n).deg f g s ↔
      η ∈ Submodule.span k {Diagram.hom F | (F : Diagram f g)
        (_ : (s : ℚ) = -χ F.cells + (χ (webCells f) + χ (webCells g)) / 2 + F.dotDegree)} :=
  mem_gradingOf_iff hχ

end

section

variable {a b : NFoamBulletDiagrams k n} {f g : a ⟶ b} {η : f ⟶ g}

/-- **The grading of `NFoamBulletDiagrams` is by the degree of Queffelec and Rose.** Let `χ` be the
alternating sum of the weights of cells. The 2-morphisms of degree `s` are the combinations of the
foams `F` for which `-χ(F) + (χ(f) + χ(g)) / 2` plus the degrees of the decorations is `s`. -/
theorem NFoamBulletDiagrams.mem_bulletDeg_iff_weightedEuler
    (hχ : ∀ C, χ C = (C.map fun c => (-1 : ℤ) ^ c.dim *
      (c.labels.sum * (n - c.labels.sum) + (c.labels : Multiset ℕ).esymm 2)).sum) :
    η ∈ (NFoamBulletDiagrams.grading k n).deg f g s ↔
      η ∈ Submodule.span k {Diagram.hom F | (F : Diagram f g)
        (_ : (s : ℚ) = -χ F.cells + (χ (webCells f) + χ (webCells g)) / 2 + F.dotDegree)} :=
  mem_gradingOf_iff hχ

end

end FoamCat
