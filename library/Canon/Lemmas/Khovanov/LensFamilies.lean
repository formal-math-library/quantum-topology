/-
The cancelling families of generators over a lens with a strand through it.
-/
import Canon.Lemmas.Diagram.LensCircles
import Canon.Lemmas.Khovanov.BurnsideEdgePair

/-!
# The cancelling families of a lens

Let four crossings of a diagram code `D` form a lens with a strand through it
(`Diagram.PD.IsLensAt`), and let `F` be a functor from the cube of `D` to the Burnside category
with the values of a Khovanov functor on the vertices and on the edges.  The sixteen ways of
smoothing the four crossings divide the vertices of the cube into sixteen classes.  In four of
them a small circle appears inside the lens, and each of these four classes is divided in two
by the label of its small circle.

This file lists eight families of generators, each made of a class without a choice of label
and a class with a small circle carrying a fixed label, the two classes differing at one
crossing of the lens.  Along that crossing the small circle is created or absorbed, so the
correspondences of `F` pair the two halves of the family bijectively; and each family is closed
in what the earlier families leave, forwards or backwards.  The eight families leave exactly the
generators over the four classes in which the two crossings of the lens between its two strands
are smoothed along the braid.  Cancelling the families one after the other therefore shows that
the realisation of a refinement of `F` is stably equivalent to the realisation of its part over
that face of the cube, which is how the Khovanov stable homotopy type is shown to be invariant
under the third Reidemeister move.

## Main definitions and results

* `KhovanovB.Lens.cancels mirror k g lL lR`: whether the class with the smoothing `g` of the
  lens and the labels `lL`, `lR` of the small circles belongs to the `k`-th family.
* `KhovanovB.Lens.family mirror a e k`, `KhovanovB.Lens.rest mirror a e k`: the `k`-th family of
  generators, and the generators left by the families before it.
* `KhovanovB.Lens.closed`: the `k`-th family is closed in what is left, under the edges of the
  cube, forwards or backwards.
* `KhovanovB.Lens.existsUnique`: along its crossing, the correspondences of the edges pair the
  `k`-th family with itself bijectively.
* `KhovanovB.Lens.mem_rest_eight_iff`: what the eight families leave.
-/

open CategoryTheory

namespace KhovanovB

namespace Lens

open Diagram PD Function

/-! ### The table of the eight families -/

/-- The smoothing of the four crossings of the lens in which the small circle of the `k`-th
family is there. -/
def smallVertex (k : Fin 8) : Fin 4 → Bool :=
  ![![false, true, false, true], ![true, false, true, false], ![true, true, false, true],
    ![true, false, true, true], ![true, true, false, true], ![true, false, true, false],
    ![true, false, true, true], ![false, true, false, true]] k

/-- The crossing of the lens along which the `k`-th family is paired. -/
def direction (k : Fin 8) : Fin 4 :=
  ![1, 1, 1, 1, 3, 2, 0, 2] k

/-- Whether the small circle of the `k`-th family is the one on the right. -/
def side (k : Fin 8) : Bool :=
  ![true, false, true, false, true, false, false, true] k

/-- The position, at the crossing along which the `k`-th family is paired, of a dart of its
small circle. -/
def position (k : Fin 8) : ZMod 4 :=
  ![2, 0, 2, 0, 0, 0, 2, 2] k

/-- Whether the lower left dart of the crossing `i` of a lens lies on the overcrossing strand:
at the crossings `0`, `1`, `2` it does and at the crossing `3` it does not, and the other way
round for the mirror image. -/
def over (mirror : Bool) (i : Fin 4) : Bool :=
  decide (i.val < 3) != mirror

/-- A smoothing of the four crossings with the smoothing of one crossing changed, or
unchanged. -/
def flip (g : Fin 4 → Bool) : Option (Fin 4) → Fin 4 → Bool
  | none => g
  | some i => update g i (!g i)

/-- The class of generators with the smoothing `g` of the four crossings and the labels `lL`
and `lR` on the small circles on the left and on the right belongs to the `k`-th family: `g` is
the smoothing of the family without a small circle, or it is the smoothing with the small circle
and the label of that circle is `x` when the crossing of the family has the `1`-smoothing in
`g`, and `1` when it has the `0`-smoothing. -/
def cancels (mirror : Bool) (k : Fin 8) (g : Fin 4 → Bool) (lL lR : Bool) : Bool :=
  decide (g = flip (smallVertex k) (some (direction k))) ||
    (decide (g = smallVertex k) &&
      ((if side k then lR else lL) == (g (direction k) == over mirror (direction k))))

/-- Whether the `k`-th family is closed forwards, along the arrows of the cube, in what the
earlier families leave; otherwise it is closed backwards. -/
def isForward (mirror : Bool) (k : Fin 8) : Bool :=
  decide (k = 0 ∨ k = 2 ∨ k = 6 ∨ k = 7) != mirror

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 100000 in
/-- **The families are closed, on classes.**  Let two classes be joined by an edge of the cube:
their smoothings of the lens agree or differ at one crossing, which then has the `0`-smoothing
in the second, and the labels of a small circle that is there in both agree.  If the `k`-th
family is closed forwards and contains the first class, it contains the second unless an
earlier family does; if it is closed backwards and contains the second, it contains the first
unless an earlier family does. -/
theorem cancels_closed : ∀ (mirror : Bool) (k : Fin 8) (g : Fin 4 → Bool) (j : Option (Fin 4))
    (lL' lR' lL lR : Bool), (∀ i, j = some i → g i = !over mirror i) →
    (lensPresent true g = true → lensPresent true (flip g j) = true → lR' = lR) →
    (lensPresent false g = true → lensPresent false (flip g j) = true → lL' = lL) →
    (isForward mirror k = true → cancels mirror k (flip g j) lL' lR' = true →
      (∀ k' : Fin 8, k'.val < k.val → cancels mirror k' g lL lR = false) →
        cancels mirror k g lL lR = true) ∧
    (isForward mirror k = false → cancels mirror k g lL lR = true →
      (∀ k' : Fin 8, k'.val < k.val → cancels mirror k' (flip g j) lL' lR' = false) →
        cancels mirror k (flip g j) lL' lR' = true) := by
  decide

/-- A class belongs to at most one family. -/
theorem cancels_unique : ∀ (mirror : Bool) (k k' : Fin 8) (g : Fin 4 → Bool) (lL lR : Bool),
    cancels mirror k g lL lR = true → cancels mirror k' g lL lR = true → k = k' := by
  decide

/-- The classes that belong to no family are those in which the crossings `0` and `3` of the
lens are smoothed along the braid. -/
theorem forall_cancels_eq_false_iff : ∀ (mirror : Bool) (g : Fin 4 → Bool) (lL lR : Bool),
    (∀ k : Fin 8, cancels mirror k g lL lR = false) ↔ (g 0 = false ∧ g 3 = false) := by
  decide

/-- The small circle of a family is there in the smoothing of the family that has it, one of
its darts lies at the crossing of the family at the recorded position, and the opposite dart
does not lie on it. -/
theorem lensPresent_smallVertex : ∀ k : Fin 8, lensPresent (side k) (smallVertex k) = true ∧
    lensCircle (side k) (direction k, position k) = true ∧
    lensCircle (side k) (direction k, position k + 2) = false := by
  decide

/-- A small circle that is there before and after the smoothing of a crossing is changed does
not pass through that crossing. -/
theorem ne_of_lensPresent : ∀ (side : Bool) (g : Fin 4 → Bool) (i : Fin 4),
    lensPresent side g = true → lensPresent side (update g i (!g i)) = true →
    ∀ x : Fin 4 × ZMod 4, lensCircle side x = true → x.1 ≠ i := by
  decide

/-- The dart at which the label of a small circle is read lies on it. -/
theorem lensCircle_base : ∀ side : Bool,
    lensCircle side (if side then (1, 2) else (0, 2)) = true := by
  decide

/-- Changing the smoothing of a crossing twice gives the smoothing back. -/
theorem flip_flip : ∀ (g : Fin 4 → Bool) (i : Fin 4), flip (flip g (some i)) (some i) = g := by
  decide

/-- A class of the `k`-th family has one of the two smoothings of the family. -/
theorem eq_of_cancels : ∀ (mirror : Bool) (k : Fin 8) (g : Fin 4 → Bool) (lL lR : Bool),
    cancels mirror k g lL lR = true →
      g = smallVertex k ∨ g = flip (smallVertex k) (some (direction k)) := by
  decide

/-- The classes with the smoothing of the `k`-th family that has no small circle all belong to
the family. -/
theorem cancels_flip : ∀ (mirror : Bool) (k : Fin 8) (lL lR : Bool),
    cancels mirror k (flip (smallVertex k) (some (direction k))) lL lR = true := by
  decide

/-- The classes with the smoothing of the `k`-th family that has the small circle belong to
the family when the circle carries the label `1`, if the crossing of the family has the
`0`-smoothing there, and when it carries the label `x`, if it has the `1`-smoothing. -/
theorem cancels_smallVertex : ∀ (mirror : Bool) (k : Fin 8) (lL lR : Bool),
    (over mirror (direction k) = !smallVertex k (direction k) →
      (cancels mirror k (smallVertex k) lL lR = true ↔ (if side k then lR else lL) = false)) ∧
    (over mirror (direction k) = smallVertex k (direction k) →
      (cancels mirror k (smallVertex k) lL lR = true ↔ (if side k then lR else lL) = true)) := by
  decide

/-- The `0`-smoothing and the `1`-smoothing along the braid at the crossings `0` and `3`. -/
theorem beq_over_eq_false_iff : ∀ mirror b : Bool,
    ((b == over mirror 0) = false ↔ b = mirror) ∧ ((b == over mirror 3) = false ↔ b = !mirror) := by
  decide

/-! ### Smoothings of the lens along an edge of the cube -/

variable {D : PD} {mirror : Bool} {a : Fin 4 → D.Dart}

/-- The label of the lower left dart of a crossing of a lens. -/
theorem isOver_eq_over (h : D.IsLensAt mirror a) (i : Fin 4) : D.isOver (a i) = over mirror i :=
  h.2.2.2.2.2.2 i

/-- Changing a state at a crossing outside the lens does not change the smoothing of the
lens. -/
theorem lensVertex_update_of_ne (s : D.State) {c : D.Crossing} (hc : ∀ i, (a i).1 ≠ c)
    (b : Bool) : D.lensVertex a (update s c b) = D.lensVertex a s := by
  funext i
  unfold lensVertex
  rw [update_of_ne (hc i)]

/-- Giving the crossing `i` of the lens the `1`-smoothing, when it had the `0`-smoothing,
changes the smoothing of the lens at `i`. -/
theorem lensVertex_update (h : D.IsLensAt mirror a) (s : D.State) (i : Fin 4)
    (hs : s (a i).1 = false) :
    D.lensVertex a (update s (a i).1 true) = flip (D.lensVertex a s) (some i) ∧
      D.lensVertex a s i = !over mirror i := by
  have hi : D.lensVertex a s i = !over mirror i := by
    unfold lensVertex
    rw [hs, isOver_eq_over h]
    cases over mirror i <;> rfl
  refine ⟨?_, hi⟩
  funext j
  change D.lensVertex a (update s (a i).1 true) j = update (D.lensVertex a s) i
    (!D.lensVertex a s i) j
  by_cases hj : j = i
  · subst hj
    rw [update_self, hi]
    unfold lensVertex
    rw [update_self, isOver_eq_over h]
    cases over mirror j <;> rfl
  · rw [update_of_ne hj]
    unfold lensVertex
    rw [update_of_ne fun hc => hj (h.1 hc)]

/-- Along an edge of the cube the smoothing of the lens is unchanged, or changes at one
crossing, which has the `0`-smoothing at the lower end of the edge. -/
theorem exists_lensVertex_update (h : D.IsLensAt mirror a) (s : D.State) (c : D.Crossing)
    (hc : s c = false) :
    ∃ j : Option (Fin 4), D.lensVertex a (update s c true) = flip (D.lensVertex a s) j ∧
      (∀ i, (a i).1 = c → j = some i) ∧ ∀ i, j = some i → D.lensVertex a s i = !over mirror i := by
  by_cases hex : ∃ i, (a i).1 = c
  · obtain ⟨i, rfl⟩ := hex
    exact ⟨some i, (lensVertex_update h s i hc).1, fun i' hi' => by rw [h.1 hi'],
      fun i' hi' => by rw [← Option.some.inj hi']; exact (lensVertex_update h s i hc).2⟩
  · exact ⟨none, lensVertex_update_of_ne s (fun i hi => hex ⟨i, hi⟩) true,
      fun i hi => absurd ⟨i, hi⟩ hex, fun i hi => absurd hi (Option.some_ne_none i).symm⟩


/-! ### The families -/

variable {P : ∀ s : D.State, (D.Circle s → Bool) → Prop}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
    Burnside.FiniteSet.{0}}

/-- The label that a generator gives to the circle through the dart at which the small circle
on the right of the lens (`side = true`), or on the left, is read: the upper right dart of the
crossing `1`, respectively `0`. -/
def label (a : Fin 4 → D.Dart)
    (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}) (side : Bool)
    (v : Burnside.Cube D.numCrossings) (x : (F.obj ⟨v⟩).carrier) : Bool :=
  (e v.vertex x).1 (D.dartCircle v.vertex (D.lensDart a (if side then (1, 2) else (0, 2))))

/-- The `k`-th cancelling family of a lens: the generators whose class, given by the smoothing
of the lens at their vertex and their labels of the small circles, belongs to the `k`-th
family of classes. -/
def family (mirror : Bool) (a : Fin 4 → D.Dart)
    (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}) (k : Fin 8)
    (v : Burnside.Cube D.numCrossings) : Set (F.obj ⟨v⟩).carrier :=
  {x | cancels mirror k (D.lensVertex a v.vertex) (label a e false v x) (label a e true v x) =
    true}

/-- The generators that the first `k` cancelling families of a lens leave. -/
def rest (mirror : Bool) (a : Fin 4 → D.Dart)
    (e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}) (k : ℕ)
    (v : Burnside.Cube D.numCrossings) : Set (F.obj ⟨v⟩).carrier :=
  {x | ∀ k' : Fin 8, k'.val < k →
    cancels mirror k' (D.lensVertex a v.vertex) (label a e false v x) (label a e true v x) =
      false}

variable {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃ {l : D.Circle s → Bool // P s l}}

/-- Before the first family everything is left. -/
theorem rest_zero (mirror : Bool) (a : Fin 4 → D.Dart) :
    rest mirror a e 0 = fun _ => Set.univ := by
  funext v
  exact Set.eq_univ_of_forall fun x k' hk' => absurd hk' (Nat.not_lt_zero _)

/-- What the first `k + 1` families leave is what the first `k` leave, without the family
`k`. -/
theorem rest_succ (mirror : Bool) (a : Fin 4 → D.Dart) (k : Fin 8) :
    rest mirror a e (k.val + 1) = fun v => rest mirror a e k.val v \ family mirror a e k v := by
  funext v
  ext x
  constructor
  · intro hx
    refine ⟨fun k' hk' => hx k' (Nat.lt_succ_of_lt hk'), fun hfam => ?_⟩
    have h1 := hx k (Nat.lt_succ_self _)
    have h2 : cancels mirror k (D.lensVertex a v.vertex) (label a e false v x)
      (label a e true v x) = true := hfam
    rw [h2] at h1
    exact Bool.noConfusion h1
  · rintro ⟨h1, h2⟩ k' hk'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hlt | heq
    · exact h1 k' hlt
    · obtain rfl : k' = k := Fin.ext heq
      exact Bool.eq_false_iff.2 h2

/-- The `k`-th family lies in what the earlier families leave. -/
theorem family_subset_rest (mirror : Bool) (a : Fin 4 → D.Dart) (k : Fin 8)
    (v : Burnside.Cube D.numCrossings) : family mirror a e k v ⊆ rest mirror a e k.val v := by
  intro x hx k' hk'
  by_contra hne
  have h' := cancels_unique mirror k k' _ _ _ hx (Bool.eq_true_of_not_eq_false hne)
  rw [h'] at hk'
  exact lt_irrefl _ hk'

/-- **What the eight families leave.**  The generators that belong to none of the eight
families are those over the vertices at which the crossing `0` of the lens has the smoothing
`mirror` and the crossing `3` the other one: the two crossings of the two strands that bound
the lens are smoothed along the braid. -/
theorem mem_rest_eight_iff (h : D.IsLensAt mirror a) (v : Burnside.Cube D.numCrossings)
    (x : (F.obj ⟨v⟩).carrier) :
    x ∈ rest mirror a e 8 v ↔ v.vertex (a 0).1 = mirror ∧ v.vertex (a 3).1 = !mirror := by
  have h1 : x ∈ rest mirror a e 8 v ↔ ∀ k' : Fin 8,
      cancels mirror k' (D.lensVertex a v.vertex) (label a e false v x) (label a e true v x) =
        false :=
    ⟨fun hx k' => hx k' k'.isLt, fun hx k' _ => hx k'⟩
  rw [h1, forall_cancels_eq_false_iff]
  unfold lensVertex
  rw [isOver_eq_over h, isOver_eq_over h, (beq_over_eq_false_iff mirror _).1,
    (beq_over_eq_false_iff mirror _).2]

section Edges

variable
  (hedge : ∀ (s : D.State) (c : D.Crossing), s c = false →
    ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
        ⟨⟨s⟩⟩)
      (x : (F.obj ⟨⟨Function.update s c true⟩⟩).carrier) (y : (F.obj ⟨⟨s⟩⟩).carrier),
      Nat.card {t : (F.map f).carrier // (F.map f).source t = x ∧ (F.map f).target t = y} =
        if incidence D ⟨s, (e s y).1⟩ ⟨Function.update s c true, (e _ x).1⟩ = 0 then 0
        else 1)

include hedge

/-- An element of the correspondence of an edge of the cube does not change the label of a
small circle of the lens that is there at the lower end of the edge and does not pass through
the crossing of the edge. -/
theorem label_source_eq (h : D.IsLensAt mirror a) {s : D.State} {c : D.Crossing}
    (hc : s c = false)
    (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
      ⟨⟨s⟩⟩)
    (t : (F.map f).carrier) (side : Bool) (hs : lensPresent side (D.lensVertex a s) = true)
    (hside : ∀ x : Fin 4 × ZMod 4, lensCircle side x = true → (a x.1).1 ≠ c) :
    label a e side ⟨Function.update s c true⟩ ((F.map f).source t) =
      label a e side ⟨s⟩ ((F.map f).target t) := by
  have hd : ∀ k : ZMod 4, (c, k) ∉ D.lensDart a '' {y | lensCircle side y = true} := by
    rintro k ⟨x, hx, hxe⟩
    exact hside x hx (congrArg Prod.fst hxe)
  exact BurnsideEdgePair.label_eq_of_mem hedge hc f t _
    (h.dartCircle_ne_of_lensCircle side hs (lensCircle_base side) (hd 0))
    (h.dartCircle_ne_of_lensCircle side hs (lensCircle_base side) (hd 2))

/-- **The families are closed.**  The `k`-th cancelling family of a lens is closed, in what
the earlier families leave, under the correspondences of the edges of the cube: forwards, from
sources to targets, or backwards. -/
theorem closed (h : D.IsLensAt mirror a) (k : Fin 8) :
    (∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩) (t : (F.map f).carrier),
        (F.map f).source t ∈ family mirror a e k ⟨Function.update s c true⟩ →
          (F.map f).target t ∈ rest mirror a e k.val ⟨s⟩ →
            (F.map f).target t ∈ family mirror a e k ⟨s⟩) ∨
    (∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩) (t : (F.map f).carrier),
        (F.map f).target t ∈ family mirror a e k ⟨s⟩ →
          (F.map f).source t ∈ rest mirror a e k.val ⟨Function.update s c true⟩ →
            (F.map f).source t ∈ family mirror a e k ⟨Function.update s c true⟩) := by
  have key : ∀ (s : D.State) (c : D.Crossing), s c = false →
      ∀ (f : (⟨⟨Function.update s c true⟩⟩ : LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶
          ⟨⟨s⟩⟩) (t : (F.map f).carrier),
      (isForward mirror k = true →
        (F.map f).source t ∈ family mirror a e k ⟨Function.update s c true⟩ →
          (F.map f).target t ∈ rest mirror a e k.val ⟨s⟩ →
            (F.map f).target t ∈ family mirror a e k ⟨s⟩) ∧
      (isForward mirror k = false →
        (F.map f).target t ∈ family mirror a e k ⟨s⟩ →
          (F.map f).source t ∈ rest mirror a e k.val ⟨Function.update s c true⟩ →
            (F.map f).source t ∈ family mirror a e k ⟨Function.update s c true⟩) := by
    intro s c hc f t
    obtain ⟨j, hj, hjc, hji⟩ := exists_lensVertex_update h s c hc
    have hpers : ∀ side : Bool, lensPresent side (D.lensVertex a s) = true →
        lensPresent side (flip (D.lensVertex a s) j) = true →
        label a e side ⟨Function.update s c true⟩ ((F.map f).source t) =
          label a e side ⟨s⟩ ((F.map f).target t) := by
      intro side h1 h2
      refine label_source_eq hedge h hc f t side h1 fun x hx hxc => ?_
      rw [hjc x.1 hxc] at h2
      exact ne_of_lensPresent side _ x.1 h1 h2 x hx rfl
    have hcl := cancels_closed mirror k (D.lensVertex a s) j
      (label a e false ⟨Function.update s c true⟩ ((F.map f).source t))
      (label a e true ⟨Function.update s c true⟩ ((F.map f).source t))
      (label a e false ⟨s⟩ ((F.map f).target t)) (label a e true ⟨s⟩ ((F.map f).target t))
      hji (hpers true) (hpers false)
    rw [← hj] at hcl
    exact hcl
  by_cases hfw : isForward mirror k = true
  · exact Or.inl fun s c hc f t => (key s c hc f t).1 hfw
  · exact Or.inr fun s c hc f t => (key s c hc f t).2 (Bool.eq_false_iff.2 hfw)

variable
  (hP : ∀ (s : D.State) (c : D.Crossing) (l : D.Circle s → Bool)
    (l' : D.Circle (Function.update s c true) → Bool), s c = false →
    incidence D ⟨s, l⟩ ⟨Function.update s c true, l'⟩ ≠ 0 →
      (P s l ↔ P (Function.update s c true) l'))

include hP

/-- **The families are paired.**  Along the crossing of the `k`-th cancelling family of a
lens, the correspondence of every edge of the cube restricts to a bijection of the family:
every element of the family over the upper vertex is the source of exactly one element with
target in the family, and every element of the family over the lower vertex is the target of
exactly one element with source in the family. -/
theorem existsUnique (h : D.IsLensAt mirror a) (k : Fin 8) (s : D.State)
    (hs : s (a (direction k)).1 = false)
    (f : (⟨⟨Function.update s (a (direction k)).1 true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩) :
    (∀ x ∈ family mirror a e k ⟨Function.update s (a (direction k)).1 true⟩,
      ∃! t : (F.map f).carrier, (F.map f).source t = x ∧
        (F.map f).target t ∈ family mirror a e k ⟨s⟩) ∧
    ∀ y ∈ family mirror a e k ⟨s⟩,
      ∃! t : (F.map f).carrier, (F.map f).target t = y ∧
        (F.map f).source t ∈ family mirror a e k ⟨Function.update s (a (direction k)).1 true⟩ := by
  obtain ⟨hup, hgi⟩ := lensVertex_update h s (direction k) hs
  obtain ⟨hpres, hz, hz'⟩ := lensPresent_smallVertex k
  have hlab : ∀ (v : Burnside.Cube D.numCrossings) (x : (F.obj ⟨v⟩).carrier),
      lensPresent (side k) (D.lensVertex a v.vertex) = true →
      (if side k then label a e true v x else label a e false v x) =
        (e v.vertex x).1 (D.dartCircle v.vertex
          ((a (direction k)).1, (a (direction k)).2 + position k)) := by
    intro v x hv
    have h1 : (if side k then label a e true v x else label a e false v x) =
        label a e (side k) v x := by
      cases side k <;> rfl
    rw [h1]
    unfold label
    rw [h.dartCircle_eq_of_lensCircle (side k) hv (lensCircle_base (side k)) hz]
    rfl
  have hne : ∀ t : D.State, lensPresent (side k) (D.lensVertex a t) = true →
      D.dartCircle t ((a (direction k)).1, (a (direction k)).2 + position k) ≠
        D.dartCircle t ((a (direction k)).1, (a (direction k)).2 + position k + 2) := by
    intro t ht
    rw [← D.lensDart_add_two]
    refine h.dartCircle_ne_of_lensCircle (side k) ht hz ?_
    rw [h.mem_image_lensCircle_iff, hz']
    exact Bool.noConfusion
  by_cases h1 : D.lensVertex a s = smallVertex k
  · -- the small circle is at the lower vertex and the edge merges it into another circle
    refine BurnsideEdgePair.existsUnique_mem_of_merge hedge hs f hP _
      (hne s (h1 ▸ hpres)) (fun y => ?_) (fun x => ?_)
    · rw [← hlab ⟨s⟩ y (h1 ▸ hpres)]
      change cancels mirror k (D.lensVertex a s) _ _ = true ↔ _
      rw [h1]
      refine (cancels_smallVertex mirror k _ _).1 ?_
      rw [← h1, hgi, Bool.not_not]
    · change cancels mirror k (D.lensVertex a (Function.update s (a (direction k)).1 true)) _ _ =
        true
      rw [hup, h1]
      exact cancels_flip mirror k _ _
  · by_cases h2 : D.lensVertex a (Function.update s (a (direction k)).1 true) = smallVertex k
    · -- the small circle is at the upper vertex and the edge splits it off
      have h3 : D.lensVertex a s = flip (smallVertex k) (some (direction k)) := by
        rw [← h2, hup, flip_flip]
      refine BurnsideEdgePair.existsUnique_mem_of_split hedge hs f hP _
        (hne _ (h2 ▸ hpres)) (fun y => ?_) (fun x => ?_)
      · change cancels mirror k (D.lensVertex a s) _ _ = true
        rw [h3]
        exact cancels_flip mirror k _ _
      · rw [← hlab ⟨Function.update s (a (direction k)).1 true⟩ x (h2 ▸ hpres)]
        change cancels mirror k (D.lensVertex a (Function.update s (a (direction k)).1 true)) _ _ =
          true ↔ _
        rw [h2]
        refine (cancels_smallVertex mirror k _ _).2 ?_
        have h4 : smallVertex k (direction k) = !D.lensVertex a s (direction k) := by
          rw [← h2, hup]
          exact update_self _ _ _
        rw [h4, hgi, Bool.not_not]
    · -- the family has no element over either vertex
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · exfalso
        rcases eq_of_cancels mirror k _ _ _ hx with h3 | h3
        · exact h2 h3
        · apply h1
          have h4 := congrArg (fun g => flip g (some (direction k))) h3
          dsimp only at h4
          rwa [hup, flip_flip, flip_flip] at h4
      · exfalso
        rcases eq_of_cancels mirror k _ _ _ hy with h3 | h3
        · exact h1 h3
        · apply h2
          rw [hup]
          have h4 : (⟨s⟩ : Burnside.Cube D.numCrossings).vertex = s := rfl
          rw [h4] at h3
          rw [h3, flip_flip]

end Edges

end Lens

end KhovanovB
