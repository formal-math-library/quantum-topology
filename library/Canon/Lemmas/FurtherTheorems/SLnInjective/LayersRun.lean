/-
Layered A2 webs act on linear categories with framed tangles and trivalent vertices.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersPut
import Canon.Lemmas.Skein.Spider.A2.Features
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Layered webs in a linear category with framed tangles and vertices

A functor from framed tangles to a linear category may have, besides, for every word a morphism
that creates a vertex with three further strands at the right end of the word. Then every layered
web with arcs and trivalent vertices has a morphism from the word above it to the word below it: a
vertex takes three neighbouring strands, which pass in front of the strands to their right.

## Main definitions

* `FurtherTheorems.SLnInjective.WebFunctor`: the functors, with the relations for `n = 3`.
* `FurtherTheorems.SLnInjective.WebFunctor.lay`: the morphism of an arc or a vertex between strands.
* `FurtherTheorems.SLnInjective.WebFunctor.run`: the morphism of a list of layers.

## Main results

* `FurtherTheorems.SLnInjective.WebFunctor.append_run`: the morphism of a composite.
-/

open CategoryTheory MonoidalCategory TangleB Skein.A2Layers

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {a b m s t : List Bool}

/-- Three nested caps. -/
def threeCaps (x : Bool) : FT.of ([x, x, x] ++ [!x, !x, !x]) ⟶ FT.of [] :=
  put (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) [x, x] [!x, !x] rfl rfl ≫
    put (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) [x] [!x] rfl rfl ≫
      (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of [])

/-- Three nested cups. -/
def threeCups (x : Bool) : FT.of [] ⟶ FT.of ([x, x, x] ++ [!x, !x, !x]) :=
  (FramedHom.cup x : FT.of [] ⟶ FT.of [x, !x]) ≫
    put (FramedHom.cup x : FT.of [] ⟶ FT.of [x, !x]) [x] [!x] rfl rfl ≫
      put (FramedHom.cup x : FT.of [] ⟶ FT.of [x, !x]) [x, x] [!x, !x] rfl rfl

/-- A crossing of two parallel strands, closed on its left. -/
def curl (x : Bool) : FT.of [x] ⟶ FT.of [x] :=
  put (FramedHom.cup (!x) : FT.of [] ⟶ FT.of [!x, !!x]) [] [x] rfl (by simp) ≫
    put (front [x] [x]) [!x] [] (rfl : [!x, x, x] = _) (rfl : [!x, x, x] = _) ≫
      put (FramedHom.cap' (!x) : FT.of [!x, !!x] ⟶ FT.of []) [] [x] (by simp) rfl

/-- A functor from framed tangles to a linear category with vertices. -/
structure WebFunctor {R : Type*} [CommRing R] (p : Rˣ) (A : Type*) [Category A] [Preadditive A]
    [Linear R A] where
  /-- The object of a word. -/
  obj : List Bool → A
  /-- The morphism of a framed tangle. -/
  map {s t : List Bool} : (FT.of s ⟶ FT.of t) → (obj s ⟶ obj t)
  /-- The morphism of a vertex with three strands to the right. -/
  create {s t : List Bool} (x : Bool) (h : t = s ++ [x, x, x]) : obj s ⟶ obj t
  /-- Vertical strands. -/
  map_id (s : List Bool) : map (𝟙 (FT.of s)) = 𝟙 (obj s)
  /-- Composites. -/
  map_comp {s t r : List Bool} (f : FT.of s ⟶ FT.of t) (g : FT.of t ⟶ FT.of r) :
    map (f ≫ g) = map f ≫ map g
  /-- A tangle beside a new vertex. -/
  create_natural {s s' t t' : List Bool} (x : Bool) (h : t = s ++ [x, x, x])
    (h' : t' = s' ++ [x, x, x]) (g : FT.of s ⟶ FT.of s') :
    map g ≫ create x h' = create x h ≫ map (put g [] [x, x, x] h h')
  /-- The crossing relation. -/
  crossing {s a b : List Bool} (x : Bool) (h : s = a ++ [x, x] ++ b) :
    (p : R) • map (put (front [x] [x]) a b h h) -
      ((p⁻¹ : Rˣ) : R) • map (put (back [x] [x]) a b h h) =
        (((p ^ 3 : Rˣ) : R) - (((p ^ 3)⁻¹ : Rˣ) : R)) • 𝟙 (obj s)
  /-- The value of a kink. -/
  kink {s a b : List Bool} (x : Bool) (h : s = a ++ [x] ++ b) :
    map (put (curl x) a b h h) = ((p ^ 8 : Rˣ) : R) • 𝟙 (obj s)
  /-- The value of a circle. -/
  circle {s a b : List Bool} (x : Bool) (h : s = a ++ [] ++ b) :
    map (put ((FramedHom.cup x : FT.of [] ⟶ FT.of [x, !x]) ≫
      (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of [])) a b h h) =
        (((p ^ 6 : Rˣ) : R) + 1 + (((p ^ 6)⁻¹ : Rˣ) : R)) • 𝟙 (obj s)
  /-- A crossing of the first two strands of a vertex. -/
  create_crossing_left {s t : List Bool} (x : Bool) (h : t = s ++ [x, x, x]) :
    create x h ≫ map (put (front [x] [x]) s [x] (by simp [h]) (by simp [h])) =
      (-(((p ^ 4)⁻¹ : Rˣ) : R)) • create x h
  /-- A crossing of the last two strands of a vertex. -/
  create_crossing_right {s t : List Bool} (x : Bool) (h : t = s ++ [x, x, x]) :
    create x h ≫ map (put (front [x] [x]) (s ++ [x]) [] (by simp [h]) (by simp [h])) =
      (-(((p ^ 4)⁻¹ : Rˣ) : R)) • create x h
  /-- Two neighbouring vertices change places. -/
  create_create {s t r e m : List Bool} (x y : Bool) (h : t = s ++ [x, x, x])
    (h₁ : e = t ++ [y, y, y]) (h' : r = s ++ [y, y, y]) (h₂ : m = r ++ [x, x, x]) :
    create x h ≫ create y h₁ ≫
      map (put (front [x, x, x] [y, y, y]) s [] (by simp [h, h₁]) (by simp [h₂, h'])) =
        create y h' ≫ create x h₂
  /-- A sink next to a source. -/
  create_create_not {s t r : List Bool} (x : Bool) (h : t = s ++ [x, x, x])
    (h' : r = t ++ [!x, !x, !x]) (h₁ : r = s ++ [x, x] ++ [x, !x, !x, !x])
    (h₂ : r = s ++ [x] ++ [x, x] ++ [!x, !x, !x]) :
    create x h ≫ create (!x) h' = (-((p ^ 9 : Rˣ) : R)) •
      (map (put (threeCups x) s [] (by simp) (by simp [h₁]) : FT.of s ⟶ FT.of r) ≫
        (𝟙 (obj r) + (-(((p ^ 2)⁻¹ : Rˣ) : R)) • map (put (front [x] [x]) s _ h₁ h₁)) ≫
        (𝟙 (obj r) + (-(((p ^ 2)⁻¹ : Rˣ) : R)) • map (put (front [x] [x]) (s ++ [x]) _ h₂ h₂) +
          (((p ^ 4)⁻¹ : Rˣ) : R) • (map (put (front [x] [x]) (s ++ [x]) _ h₂ h₂) ≫
            map (put (front [x] [x]) s _ h₁ h₁))))

namespace WebFunctor

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- A vertex takes the last three strands. -/
def absorb (x : Bool) (h : s = t ++ [x, x, x]) : F.obj s ⟶ F.obj t :=
  F.create (!x) (rfl : s ++ [!x, !x, !x] = _) ≫
    F.map (put (threeCaps x) t [] (by simp [h]) (by simp))

/-- A vertex takes three neighbouring strands, in front of the strands to their right. -/
def vert (x : Bool) (a b : List Bool) (hs : s = a ++ [x, x, x] ++ b) (ht : t = a ++ b) :
    F.obj s ⟶ F.obj t :=
  F.map (put (front [x, x, x] b) a [] (by simp [hs]) (rfl : a ++ (b ++ [x, x, x]) ++ [] = _)) ≫
    F.absorb x (by simp [ht])

/-- The morphism of a layer with the strands `a` to its left and `b` to its right. -/
def lay (k : Kind) (a b : List Bool) (hs : s = a ++ k.cod ++ b) (ht : t = a ++ k.dom ++ b) :
    F.obj s ⟶ F.obj t :=
  match k with
  | .cup x => F.map (put (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) a b hs ht)
  | .cap x => F.map (put (FramedHom.cup x : FT.of [] ⟶ FT.of [x, !x]) a b hs ht)
  | .vert x => F.vert x a b hs (ht.trans (by simp [Kind.dom]))

open Classical in
/-- The morphism of a layer, from the word above it to the word below it. -/
def layer (l : Layer) (s t : List Bool) : F.obj s ⟶ F.obj t :=
  if h : ∃ a b, a.length = l.1 ∧ s = a ++ l.2.cod ++ b ∧ t = a ++ l.2.dom ++ b then
    F.lay l.2 h.choose h.choose_spec.choose h.choose_spec.choose_spec.2.1
      h.choose_spec.choose_spec.2.2
  else 0

/-- The morphism of a list of layers, from the word above it to the word below it. -/
def run : List Layer → (t s : List Bool) → (F.obj s ⟶ F.obj t)
  | [], t, s => if h : s = t then eqToHom (congrArg F.obj h) else 0
  | k :: l, t, s => match act t k with
    | none => 0
    | some m => run l m s ≫ F.layer k m t

/-- The morphism of a layer at its place. -/
theorem layer_eq (k : Kind) (a b : List Bool) (hs : s = a ++ k.cod ++ b)
    (ht : t = a ++ k.dom ++ b) : F.layer (a.length, k) s t = F.lay k a b hs ht := by
  have h : ∃ a' b', a'.length = a.length ∧ s = a' ++ k.cod ++ b' ∧ t = a' ++ k.dom ++ b' :=
    ⟨a, b, rfl, hs, ht⟩
  have h₁ : ∀ a' b' (_ : a'.length = a.length) (hs' : s = a' ++ k.cod ++ b')
      (ht' : t = a' ++ k.dom ++ b'), F.lay k a' b' hs' ht' = F.lay k a b hs ht := by
    intro a' b' ha hs' ht'
    obtain ⟨rfl, hb⟩ := List.append_inj (s₁ := a') (s₂ := a) (t₁ := k.cod ++ b')
      (t₂ := k.cod ++ b) (by simpa only [List.append_assoc] using hs'.symm.trans hs) ha
    obtain rfl := List.append_cancel_left hb
    rfl
  rw [layer, dif_pos h]
  exact h₁ _ _ h.choose_spec.choose_spec.1 _ _

/-- No layers. -/
theorem nil_run (s : List Bool) : F.run [] s s = 𝟙 (F.obj s) := by
  simp [run]

/-- The first layer is the lowest one. -/
theorem cons_run {k : Layer} {l : List Layer} (h : act t k = some m) :
    F.run (k :: l) t s = F.run l m s ≫ F.layer k m t := by
  rw [run, h]

/-- Layers on top of others. -/
theorem append_run {l l' : List Layer} (h : exec t l = some m) :
    F.run (l ++ l') t s = F.run l' m s ≫ F.run l t m := by
  induction l generalizing t with
  | nil =>
    obtain rfl : t = m := Option.some.inj h
    simp [nil_run]
  | cons k l ih =>
    obtain ⟨r, hr, hl⟩ := Option.bind_eq_some_iff.1 h
    rw [List.cons_append, cons_run F hr, cons_run F hr, ih hl, Category.assoc]

end WebFunctor

end FurtherTheorems.SLnInjective
