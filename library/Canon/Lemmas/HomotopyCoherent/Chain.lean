/-
Chains: the points of the pieces of a homotopy colimit, as a starting point followed by
morphisms with their parameters.
-/
import Canon.Lemmas.HomotopyCoherent.Hocolim
import Canon.Lemmas.HomotopyCoherent.Reduce

/-!
# Chains of morphisms with parameters

A point `(fₙ, …, f₁; t₁, …, tₙ; a)` of a piece of the homotopy colimit of a homotopy coherent
diagram is kept here as a *chain*: the point `a`, followed by the morphisms `f₁, …, fₙ`, each
with its parameter. Chains are an inductive type, so that functions on the pieces can be
defined by recursion on the last morphism, and two chains are equal exactly when they have
the same point, the same morphisms and the same parameters.

## Main definitions

* `HomotopyCoherentDiagram.Chain X x y`: the chains from `x` to `y`.
* `HomotopyCoherentDiagram.Chain.ofCell p t a`: the chain of the point `(p; t; a)`.
* `HomotopyCoherentDiagram.Chain.path`, `Chain.par`, `Chain.point`: the sequence of morphisms,
  the parameters and the point of a chain.
* `HomotopyCoherentDiagram.Chain.append c q t`: the chain `c` followed by the morphisms of
  `q` with the parameters `t`.
* `HomotopyCoherentDiagram.Chain.toPoint F c`: the point of the homotopy colimit of `F`.
* `HomotopyCoherentDiagram.glue n t τ`: the sequence of parameters that starts with the first
  `n` terms of `t` and continues with `τ`.
* `HomotopyCoherentDiagram.push s τ`: the sequence `τ` with the term `s` put in front.

## Main results

* `HomotopyCoherentDiagram.Chain.ofCell_comp`: the chain of a concatenation.
* `HomotopyCoherentDiagram.Chain.toPoint_ofCell`: the point of the chain of a cell.
* `HomotopyCoherentDiagram.map_congr_of_eq`, `Hocolim.mk_congr`: the maps of a diagram and
  the points of a homotopy colimit depend only on the parameters that are used.
-/

universe v u w

open CategoryTheory

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C]

/-- The sequence of parameters that starts with the terms of index less than `n` of `t` and
continues with the sequence `τ`. -/
def glue (n : ℕ) (t τ : ℕ → unitInterval) (j : ℕ) : unitInterval :=
  if j < n then t j else τ (j - n)

/-- The sequence of parameters `τ` with one more term `s` in front. -/
def push (s : unitInterval) (τ : ℕ → unitInterval) : ℕ → unitInterval
  | 0 => s
  | j + 1 => τ j

/-- Before the index `n` the glued sequence is the first sequence. -/
theorem glue_of_lt {n j : ℕ} (t τ : ℕ → unitInterval) (h : j < n) : glue n t τ j = t j :=
  if_pos h

/-- From the index `n` on the glued sequence is the second sequence, shifted by `n`. -/
theorem glue_of_le {n j : ℕ} (t τ : ℕ → unitInterval) (h : n ≤ j) :
    glue n t τ j = τ (j - n) :=
  if_neg (not_lt.2 h)

/-- The term of index `n + j` of the glued sequence is the term of index `j` of the second
sequence. -/
theorem glue_add (n j : ℕ) (t τ : ℕ → unitInterval) : glue n t τ (n + j) = τ j := by
  rw [glue_of_le t τ (Nat.le_add_right n j), Nat.add_sub_cancel_left]

/-- The term of index `n` of the glued sequence is the first term of the second sequence. -/
theorem glue_self (n : ℕ) (t τ : ℕ → unitInterval) : glue n t τ n = τ 0 := by
  rw [glue_of_le t τ le_rfl, Nat.sub_self]

/-- Putting a term in front of the second sequence is the same as adding it to the first. -/
theorem glue_push (n : ℕ) (t τ : ℕ → unitInterval) (s : unitInterval) (j : ℕ) :
    glue n t (push s τ) j = glue (n + 1) (Function.update t n s) τ j := by
  rcases lt_trichotomy j n with h | h | h
  · rw [glue_of_lt _ _ h, glue_of_lt _ _ (Nat.lt_succ_of_lt h),
      Function.update_of_ne (Nat.ne_of_lt h)]
  · subst h
    rw [glue_self, glue_of_lt _ _ (Nat.lt_succ_self j), Function.update_self]
    rfl
  · obtain ⟨i, rfl⟩ : ∃ i, j = n + 1 + i := ⟨j - (n + 1), by omega⟩
    rw [glue_add, show n + 1 + i = n + (i + 1) by omega, glue_add]
    rfl

section Congr

variable {X : C → Type w} [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c}

/-- The map of a sequence of morphisms depends only on the parameters between its
morphisms. -/
theorem map_congr_of_eq (F : HomotopyCoherentDiagram X pt) {x y : C} {p p' : Quiver.Path x y}
    {t t' : ℕ → unitInterval} {a a' : X x} (hp : p = p')
    (ht : ∀ j, j + 1 < p.length → t j = t' j) (ha : a = a') :
    F.map p (fun j => t j, a) = F.map p' (fun j => t' j, a') := by
  subst hp ha
  exact congrArg (fun s : Fin (p.length - 1) → unitInterval => F.map p (s, a))
    (funext fun j => ht j (by have := j.2; omega))

/-- The point of a piece of the homotopy colimit depends only on the parameters of the
morphisms of the piece. -/
theorem Hocolim.mk_congr (F : HomotopyCoherentDiagram X pt) {x y : C} {p p' : Quiver.Path x y}
    {t t' : ℕ → unitInterval} {a a' : X x} (hp : p = p') (ht : ∀ j, j < p.length → t j = t' j)
    (ha : a = a') :
    Hocolim.mk F p (fun j => t j) a = Hocolim.mk F p' (fun j => t' j) a' := by
  subst hp ha
  exact congrArg (fun s : Fin p.length → unitInterval => Hocolim.mk F p s a)
    (funext fun j => ht j j.2)

/-- The point of the space of an object in the homotopy colimit has no parameters. -/
theorem Hocolim.mk_nil_eq (F : HomotopyCoherentDiagram X pt) {x : C}
    (s s' : Fin (Quiver.Path.nil : Quiver.Path x x).length → unitInterval) (a : X x) :
    Hocolim.mk F Quiver.Path.nil s a = Hocolim.mk F Quiver.Path.nil s' a :=
  congrArg (fun r => Hocolim.mk F Quiver.Path.nil r a) (funext fun j => Fin.elim0 j)

end Congr

/-- A chain from `x` to `y`: a point of the space at `x`, followed by a sequence of composable
morphisms from `x` to `y`, each with a parameter. The chain `a, (f₁, t₁), …, (fₙ, tₙ)` stands
for the point `(fₙ, …, f₁; t₁, …, tₙ; a)` of a piece of a homotopy colimit. -/
inductive Chain (X : C → Type w) : C → C → Type (max u v w)
  | nil {x : C} (a : X x) : Chain X x x
  | cons {x y z : C} (c : Chain X x y) (f : y ⟶ z) (s : unitInterval) : Chain X x z

namespace Chain

variable {X : C → Type w}

/-- The point at which a chain starts. -/
def point {x : C} : ∀ {y : C}, Chain X x y → X x
  | _, nil a => a
  | _, cons c _ _ => point c

/-- The sequence of the morphisms of a chain. -/
def path {x : C} : ∀ {y : C}, Chain X x y → Quiver.Path x y
  | _, nil _ => Quiver.Path.nil
  | _, cons c f _ => (path c).cons f

/-- The parameters of a chain: the term of index `i` is the parameter of the morphism number
`i`, counted from `0`; the terms from the length of the chain on are `0`. -/
def par {x : C} : ∀ {y : C}, Chain X x y → ℕ → unitInterval
  | _, nil _ => fun _ => 0
  | _, cons c _ s => Function.update (par c) (path c).length s

/-- The chain of the point `(p; t; a)` of a piece: the point `a`, followed by the morphisms of
`p`, the morphism number `i` with the parameter `t i`. -/
def ofCell {x : C} : ∀ {y : C}, Quiver.Path x y → (ℕ → unitInterval) → X x → Chain X x y
  | _, .nil, _, a => nil a
  | _, .cons p f, t, a => cons (ofCell p t a) f (t p.length)

/-- The chain `c` followed by the morphisms of the sequence `q`, the morphism number `i` of
`q` with the parameter `t i`. -/
def append {x y : C} (c : Chain X x y) :
    ∀ {z : C}, Quiver.Path y z → (ℕ → unitInterval) → Chain X x z
  | _, .nil, _ => c
  | _, .cons q f, t => cons (append c q t) f (t q.length)

/-- The chain `c` with its last parameter multiplied by `s`; a chain without morphisms is not
changed. -/
def scaleLast (s : unitInterval) {x : C} : ∀ {y : C}, Chain X x y → Chain X x y
  | _, nil a => nil a
  | _, cons c f s' => cons c f (s' * s)

/-- The parameters of a chain with one more morphism: those of the chain, with the new parameter at
the index of the new morphism. -/
theorem par_cons {x y z : C} (c : Chain X x y) (f : y ⟶ z) (s : unitInterval) :
    (cons c f s).par = Function.update c.par c.path.length s :=
  rfl

/-- The parameter of the last morphism of a chain. -/
theorem par_cons_self {x y z : C} (c : Chain X x y) (f : y ⟶ z) (s : unitInterval) :
    (cons c f s).par c.path.length = s :=
  Function.update_self _ _ _

/-- The parameters of the earlier morphisms of a chain. -/
theorem par_cons_of_lt {x y z : C} (c : Chain X x y) (f : y ⟶ z) (s : unitInterval) {j : ℕ}
    (h : j < c.path.length) : (cons c f s).par j = c.par j :=
  Function.update_of_ne (Nat.ne_of_lt h) _ _

/-- The morphisms of the chain of a cell are those of the cell. -/
theorem path_ofCell {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    (ofCell p t a).path = p := by
  induction p with
  | nil => rfl
  | cons p f ih => exact congrArg (fun q => Quiver.Path.cons q f) ih

/-- The point of the chain of a cell is the point of the cell. -/
theorem point_ofCell {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    (ofCell p t a).point = a := by
  induction p with
  | nil => rfl
  | cons p f ih => exact ih

/-- The parameters of the chain of a cell are those of the cell, at the indices of its morphisms. -/
theorem par_ofCell {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) {j : ℕ}
    (h : j < p.length) : (ofCell p t a).par j = t j := by
  induction p with
  | nil => exact absurd h (Nat.not_lt_zero j)
  | cons p f ih =>
    change Function.update (ofCell p t a).par (ofCell p t a).path.length (t p.length) j = t j
    rw [path_ofCell]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · rw [Function.update_of_ne (Nat.ne_of_lt h'), ih h']
    · rw [h', Function.update_self]

/-- The chain of a cell depends only on the parameters of the morphisms of the cell. -/
theorem ofCell_congr {x y : C} (p : Quiver.Path x y) {t t' : ℕ → unitInterval} (a : X x)
    (h : ∀ j, j < p.length → t j = t' j) : ofCell p t a = ofCell p t' a := by
  induction p with
  | nil => rfl
  | cons p f ih =>
    change cons (ofCell p t a) f (t p.length) = cons (ofCell p t' a) f (t' p.length)
    rw [ih fun j hj => h j (Nat.lt_succ_of_lt hj), h p.length (Nat.lt_succ_self _)]

/-- A chain is the chain of the cell of its morphisms, parameters and point. -/
theorem ofCell_path_par_point {x y : C} (c : Chain X x y) : ofCell c.path c.par c.point = c := by
  induction c with
  | nil a => rfl
  | cons c f s ih =>
    change cons (ofCell c.path (cons c f s).par c.point) f ((cons c f s).par c.path.length) = _
    rw [par_cons_self, ofCell_congr c.path c.point fun j hj => par_cons_of_lt c f s hj, ih]

/-- Appending a sequence with one more morphism: append the sequence, then the last morphism with
its parameter. -/
theorem append_cons {x y z w : C} (c : Chain X x y) (q : Quiver.Path y z) (f : z ⟶ w)
    (t : ℕ → unitInterval) : c.append (q.cons f) t = cons (c.append q t) f (t q.length) :=
  rfl

/-- The chain of a cell is the chain of its point followed by its morphisms. -/
theorem ofCell_eq_append {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    ofCell p t a = (nil a : Chain X x x).append p t := by
  induction p with
  | nil => rfl
  | cons p f ih => exact congrArg (fun c => cons c f (t p.length)) ih

/-- The chain followed by a sequence of morphisms depends only on the parameters of these
morphisms. -/
theorem append_congr {x y z : C} (c : Chain X x y) (q : Quiver.Path y z)
    {t t' : ℕ → unitInterval} (h : ∀ j, j < q.length → t j = t' j) :
    c.append q t = c.append q t' := by
  induction q with
  | nil => rfl
  | cons q f ih =>
    rw [append_cons, append_cons, ih fun j hj => h j (Nat.lt_succ_of_lt hj),
      h q.length (Nat.lt_succ_self _)]

/-- Appending a concatenation is appending its two parts one after the other. -/
theorem append_comp {x y z w : C} (c : Chain X x y) (q : Quiver.Path y z) (r : Quiver.Path z w)
    (t : ℕ → unitInterval) :
    c.append (q.comp r) t = (c.append q t).append r fun j => t (q.length + j) := by
  induction r with
  | nil => rfl
  | cons r f ih =>
    rw [Quiver.Path.comp_cons, append_cons, append_cons, ih, Quiver.Path.length_comp]

/-- The chain of a concatenation of two sequences of morphisms: the chain of the first
sequence, followed by the second sequence with the later parameters. -/
theorem ofCell_comp {x y z : C} (p : Quiver.Path x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) (a : X x) :
    ofCell (p.comp q) t a = (ofCell p t a).append q fun j => t (p.length + j) := by
  rw [ofCell_eq_append, append_comp, ← ofCell_eq_append]

/-- The morphisms of a chain followed by a sequence of morphisms: those of the chain, then those of
the sequence. -/
theorem path_append {x y z : C} (c : Chain X x y) (q : Quiver.Path y z) (t : ℕ → unitInterval) :
    (c.append q t).path = c.path.comp q := by
  induction q with
  | nil => rfl
  | cons q f ih => exact congrArg (fun r => Quiver.Path.cons r f) ih

/-- Appending morphisms to a chain does not change its point. -/
theorem point_append {x y z : C} (c : Chain X x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) : (c.append q t).point = c.point := by
  induction q with
  | nil => rfl
  | cons q f ih => exact ih

/-- The parameters of a chain followed by a sequence of morphisms: those of the chain, then
those of the sequence. -/
theorem par_append {x y z : C} (c : Chain X x y) (q : Quiver.Path y z) (t : ℕ → unitInterval)
    {j : ℕ} (h : j < c.path.length + q.length) :
    (c.append q t).par j = glue c.path.length c.par t j := by
  induction q with
  | nil => exact (glue_of_lt _ _ h).symm
  | cons q f ih =>
    rw [append_cons, par_cons, path_append, Quiver.Path.length_comp]
    have h₀ : j < c.path.length + q.length ∨ j = c.path.length + q.length :=
      Nat.lt_succ_iff_lt_or_eq.1 h
    rcases h₀ with h' | h'
    · rw [Function.update_of_ne (Nat.ne_of_lt h'), ih h']
    · rw [h', Function.update_self, glue_add]

section ToPoint

variable [∀ c, TopologicalSpace (X c)] {pt : ∀ c, X c} (F : HomotopyCoherentDiagram X pt)

/-- The point of the homotopy colimit of `F` that a chain stands for. -/
def toPoint {x y : C} (c : Chain X x y) : (Hocolim F).right :=
  Hocolim.mk F c.path (fun j => c.par j) c.point

/-- The point of the chain of a cell is the point of the cell. -/
theorem toPoint_ofCell {x y : C} (p : Quiver.Path x y) (t : ℕ → unitInterval) (a : X x) :
    (ofCell p t a).toPoint F = Hocolim.mk F p (fun j => t j) a :=
  Hocolim.mk_congr F (path_ofCell p t a)
    (fun j hj => par_ofCell p t a (by rw [path_ofCell] at hj; exact hj)) (point_ofCell p t a)

/-- The point of a chain followed by a sequence of morphisms. -/
theorem toPoint_append {x y z : C} (c : Chain X x y) (q : Quiver.Path y z)
    (t : ℕ → unitInterval) :
    (c.append q t).toPoint F =
      Hocolim.mk F (c.path.comp q) (fun j => glue c.path.length c.par t j) c.point :=
  Hocolim.mk_congr F (path_append c q t)
    (fun j hj => par_append c q t (by
      rw [path_append, Quiver.Path.length_comp] at hj
      exact hj)) (point_append c q t)

end ToPoint

end Chain

end HomotopyCoherentDiagram
