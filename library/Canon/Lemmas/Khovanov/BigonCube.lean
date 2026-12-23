import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Basic
import Mathlib.LinearAlgebra.Pi
import Canon.Lemmas.Khovanov.ReidemeisterII

/-!
# The second Reidemeister move on a cube of circles

A cube of circles consists of an index set `ι` (the crossings), a set `X` of points, and for
every state `s : ι → Bool` a set `Circ s` of circles with a surjection `circ s : X → Circ s`
(the circle through a point).  Its generators are the pairs of a state and a labelling of the
circles of that state by Booleans.  An incidence function on the generators is one that is
supported on the edges of the cube and is given there by structure constants `m` and `Δ` of a
product and a coproduct, according to whether the two points `p c`, `q c` at the changed
crossing lie on two circles or on one.

This file proves, for such a cube with two crossings `a`, `b` forming a bigon whose inner
points are `W`, the four structure equations that `Canon.Lemmas.Khovanov.ReidemeisterII` needs.
Only the unit law of `m` and the counit law of `Δ` are used.
-/

namespace ReidemeisterII

open Function

variable {Λ : Type*} [CommRing Λ]

variable {ι X : Type*} [DecidableEq ι] {Circ : (ι → Bool) → Type*}

/-- The generators of a cube of circles: a state together with a labelling of its circles. -/
abbrev Gen (Circ : (ι → Bool) → Type*) : Type _ := Σ s : ι → Bool, Circ s → Bool

/-- The labels of `x` and `y` agree on the circles that do not pass through `p c` or `q c`. -/
def Agree (circ : ∀ s, X → Circ s) (p q : ι → X) (x y : Gen Circ) (c : ι) : Prop :=
  ∀ z, circ x.1 z ≠ circ x.1 (p c) → circ x.1 z ≠ circ x.1 (q c) →
    y.2 (circ y.1 z) = x.2 (circ x.1 z)

/-- `inc` is the incidence function of the cube with structure constants `m`, `Δ` and signs
`sgn`. -/
structure IsCubeIncidence (circ : ∀ s, X → Circ s) (p q : ι → X) (m Δ : Bool → Bool → Bool → Λ)
    (sgn : (ι → Bool) → ι → Λ) (inc : Gen Circ → Gen Circ → Λ) : Prop where
  /-- the incidence function is supported on the edges of the cube -/
  support : ∀ x y, inc x y ≠ 0 → ∃ c, x.1 c = false ∧ y.1 = update x.1 c true
  /-- it vanishes unless the labels of the circles that are not involved agree -/
  of_not_agree : ∀ x y c, x.1 c = false → y.1 = update x.1 c true → ¬ Agree circ p q x y c →
    inc x y = 0
  /-- its value where a circle is split -/
  split : ∀ x y c, x.1 c = false → y.1 = update x.1 c true → Agree circ p q x y c →
    circ x.1 (p c) = circ x.1 (q c) →
    inc x y = sgn x.1 c * Δ (x.2 (circ x.1 (p c))) (y.2 (circ y.1 (p c))) (y.2 (circ y.1 (q c)))
  /-- its value where two circles are merged -/
  merge : ∀ x y c, x.1 c = false → y.1 = update x.1 c true → Agree circ p q x y c →
    circ x.1 (p c) ≠ circ x.1 (q c) →
    inc x y = sgn x.1 c * m (x.2 (circ x.1 (p c))) (x.2 (circ x.1 (q c))) (y.2 (circ y.1 (p c)))

/-- The crossings `a`, `b` form a bigon with inner points `W`: in the states with `a` resolved
by `1` and `b` by `0` the points of `W` form a circle of their own; resolving `b` by `1`
instead, or `a` by `0` instead, joins it to the circle through `B`, respectively `A`, and
changes nothing else. -/
structure IsBigon (circ : ∀ s, X → Circ s) (p q : ι → X) (a b : ι) (W : Set X) (A B : X) :
    Prop where
  surj : ∀ s, Surjective (circ s)
  ne : a ≠ b
  nonempty : W.Nonempty
  A_notMem : A ∉ W
  B_notMem : B ∉ W
  small : ∀ s, s a = true → s b = false → ∀ x ∈ W, ∀ y, circ s x = circ s y ↔ y ∈ W
  same_b : ∀ s, s a = true → s b = false → ∀ x, x ∉ W → ∀ y, y ∉ W →
    (circ (update s b true) x = circ (update s b true) y ↔ circ s x = circ s y)
  absorb_b : ∀ s, s a = true → s b = false → ∀ w ∈ W,
    circ (update s b true) w = circ (update s b true) B
  same_a : ∀ s, s a = true → s b = false → ∀ x, x ∉ W → ∀ y, y ∉ W →
    (circ (update s a false) x = circ (update s a false) y ↔ circ s x = circ s y)
  absorb_a : ∀ s, s a = true → s b = false → ∀ w ∈ W,
    circ (update s a false) w = circ (update s a false) A
  pq_other : ∀ c, c ≠ a → c ≠ b → p c ∉ W ∧ q c ∉ W
  pq_a : (p a ∈ W ∧ q a = A) ∨ (q a ∈ W ∧ p a = A)
  pq_b : (p b ∈ W ∧ q b = B) ∨ (q b ∈ W ∧ p b = B)

/-- The signs of the edges at `b`, at `a` and at the other crossings, as the bigon needs them. -/
structure IsBigonSign (sgn : (ι → Bool) → ι → Λ) (a b : ι) : Prop where
  sgn_b : ∀ s, s a = true → s b = false → sgn s b = 1
  sgn_a : ∀ s, s a = true → s b = false → sgn (update s a false) a = 1
  sgn_other : ∀ s c, c ≠ a → c ≠ b → s b = false → sgn (update s b true) c = -sgn s c

/-- `false` labels the unit of the product `m` and `true` is dual to the counit of `Δ`. -/
structure IsUnital (m Δ : Bool → Bool → Bool → Λ) : Prop where
  m_left : ∀ l c, m false l c = if c = l then 1 else 0
  m_right : ∀ l c, m l false c = if c = l then 1 else 0
  Δ_left : ∀ l c, Δ l true c = if c = l then 1 else 0
  Δ_right : ∀ l c, Δ l c true = if c = l then 1 else 0

/-- `S` is `T` with the small circle added and labelled by the unit: `S` lies over a state with
`a` resolved by `1` and `b` by `0`, `T` over the state with `b` resolved by `1` instead, the
small circle of `S` is labelled `false` and all other labels agree. -/
def UnitLift (circ : ∀ s, X → Circ s) (a b : ι) (W : Set X) (T S : Gen Circ) : Prop :=
  S.1 a = true ∧ S.1 b = false ∧ T.1 = update S.1 b true ∧
    (∀ w ∈ W, S.2 (circ S.1 w) = false) ∧ ∀ x, x ∉ W → S.2 (circ S.1 x) = T.2 (circ T.1 x)

/-- `S` is `T` with the small circle split off and labelled `true`: `S` lies over a state with
`a` resolved by `1` and `b` by `0`, `T` over the state with `a` resolved by `0` instead, the
small circle of `S` is labelled `true` and all other labels agree. -/
def CounitLift (circ : ∀ s, X → Circ s) (a b : ι) (W : Set X) (T S : Gen Circ) : Prop :=
  S.1 a = true ∧ S.1 b = false ∧ T.1 = update S.1 a false ∧
    (∀ w ∈ W, S.2 (circ S.1 w) = true) ∧ ∀ x, x ∉ W → S.2 (circ S.1 x) = T.2 (circ T.1 x)

section Basic

variable {circ : ∀ s, X → Circ s}

omit [DecidableEq ι] in
/-- Two generators over the same state whose labels agree at every point are equal. -/
theorem gen_ext (hsurj : ∀ s, Surjective (circ s)) {x y : Gen Circ} (h1 : x.1 = y.1)
    (h2 : ∀ z, x.2 (circ x.1 z) = y.2 (circ y.1 z)) : x = y := by
  obtain ⟨s, l⟩ := x
  obtain ⟨s', l'⟩ := y
  dsimp only at h1
  subst h1
  congr
  funext C
  obtain ⟨z, rfl⟩ := hsurj s C
  exact h2 z

omit [DecidableEq ι] in
/-- A function on points that is constant on circles comes from a labelling of the circles. -/
theorem exists_label (hsurj : ∀ s, Surjective (circ s)) (s : ι → Bool) (g : X → Bool)
    (hg : ∀ x y, circ s x = circ s y → g x = g y) : ∃ l : Circ s → Bool, ∀ z, l (circ s z) = g z :=
  ⟨fun C => g (surjInv (hsurj s) C), fun z => hg _ _ (surjInv_eq (hsurj s) (circ s z))⟩

omit [DecidableEq ι] in
/-- A generator over a state equal to `s` can be written with first component `s`. -/
theorem exists_eq_mk (x : Gen Circ) {s : ι → Bool} (h : x.1 = s) :
    ∃ l : Circ s → Bool, x = ⟨s, l⟩ := by
  obtain ⟨s', l⟩ := x
  dsimp only at h
  subst h
  exact ⟨l, rfl⟩

/-- Two states that agree at `b` and after being updated at `b` are equal. -/
theorem eq_of_update_eq {s s' : ι → Bool} {b : ι} {v : Bool}
    (h : update s b v = update s' b v) (hb : s b = s' b) : s = s' := by
  funext c
  by_cases hc : c = b
  · rw [hc, hb]
  · have := congrFun h c
    rwa [update_of_ne hc, update_of_ne hc] at this

end Basic

section Lift

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {a b : ι} {W : Set X} {A B : X}

/-- A generator is the unit lift of at most one generator. -/
theorem UnitLift.unique_left (hB : IsBigon circ p q a b W A B) {T T' S : Gen Circ}
    (h : UnitLift circ a b W T S) (h' : UnitLift circ a b W T' S) : T = T' := by
  obtain ⟨s, lS⟩ := S
  obtain ⟨sT, lT⟩ := T
  obtain ⟨sT', lT'⟩ := T'
  obtain ⟨ha, hb, hT, -, hN⟩ := h
  obtain ⟨-, -, hT', -, hN'⟩ := h'
  dsimp only at ha hb hT hT' hN hN'
  subst hT
  subst hT'
  refine gen_ext hB.surj rfl fun z => ?_
  dsimp only
  by_cases hz : z ∈ W
  · rw [hB.absorb_b s ha hb z hz, ← hN B hB.B_notMem, ← hN' B hB.B_notMem]
  · rw [← hN z hz, ← hN' z hz]

/-- A generator has at most one unit lift. -/
theorem UnitLift.unique_right (hB : IsBigon circ p q a b W A B) {T S S' : Gen Circ}
    (h : UnitLift circ a b W T S) (h' : UnitLift circ a b W T S') : S = S' := by
  obtain ⟨ha, hb, hT, hW, hN⟩ := h
  obtain ⟨-, hb', hT', hW', hN'⟩ := h'
  have hs : S.1 = S'.1 := eq_of_update_eq (hT.symm.trans hT') (hb.trans hb'.symm)
  refine gen_ext hB.surj hs fun z => ?_
  by_cases hz : z ∈ W
  · rw [hW z hz, hW' z hz]
  · rw [hN z hz, hN' z hz]

/-- A generator that has a unit lift lies over a state with `a` resolved by `1`. -/
theorem UnitLift.left_a (hB : IsBigon circ p q a b W A B) {T S : Gen Circ}
    (h : UnitLift circ a b W T S) : T.1 a = true := by
  obtain ⟨ha, -, hT, -, -⟩ := h
  rw [hT, update_of_ne hB.ne, ha]

/-- A generator that has a unit lift lies over a state with `b` resolved by `1`. -/
theorem UnitLift.left_b {T S : Gen Circ} (h : UnitLift circ a b W T S) : T.1 b = true := by
  obtain ⟨-, -, hT, -, -⟩ := h
  rw [hT, update_self]

/-- A generator over a state with `a` resolved by `1` and `b` by `0` whose small circle is
labelled by the unit is a unit lift. -/
theorem exists_unitLift_left (hB : IsBigon circ p q a b W A B) {S : Gen Circ}
    (ha : S.1 a = true) (hb : S.1 b = false) (hW : ∀ w ∈ W, S.2 (circ S.1 w) = false) :
    ∃ T, UnitLift circ a b W T S := by
  classical
  obtain ⟨s, lS⟩ := S
  dsimp only at ha hb hW
  obtain ⟨l, hl⟩ := exists_label hB.surj (update s b true)
    (fun x => if x ∈ W then lS (circ s B) else lS (circ s x)) (by
      intro x y hxy
      by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
      · simp [hx, hy]
      · simp only [hx, hy, if_true, if_false]
        rw [hB.absorb_b s ha hb x hx] at hxy
        exact congrArg lS ((hB.same_b s ha hb B hB.B_notMem y hy).1 hxy)
      · simp only [hx, hy, if_true, if_false]
        rw [hB.absorb_b s ha hb y hy] at hxy
        exact congrArg lS ((hB.same_b s ha hb x hx B hB.B_notMem).1 hxy)
      · simp only [hx, hy, if_false]
        exact congrArg lS ((hB.same_b s ha hb x hx y hy).1 hxy))
  refine ⟨⟨update s b true, l⟩, ha, hb, rfl, hW, fun x hx => ?_⟩
  dsimp only
  rw [hl, if_neg hx]

/-- Every generator over a state with `a` and `b` resolved by `1` has a unit lift. -/
theorem exists_unitLift_right (hB : IsBigon circ p q a b W A B) {T : Gen Circ}
    (ha : T.1 a = true) (hb : T.1 b = true) : ∃ S, UnitLift circ a b W T S := by
  classical
  obtain ⟨s, hsa, hsb, hT⟩ :
      ∃ s : ι → Bool, s a = true ∧ s b = false ∧ T.1 = update s b true :=
    ⟨update T.1 b false, by rw [update_of_ne hB.ne, ha], update_self ..,
      by rw [update_idem, update_eq_self_iff.2 hb.symm]⟩
  obtain ⟨lT, rfl⟩ := exists_eq_mk T hT
  obtain ⟨l, hl⟩ := exists_label hB.surj s
    (fun x => if x ∈ W then false else lT (circ (update s b true) x)) (by
      intro x y hxy
      by_cases hx : x ∈ W
      · have hy : y ∈ W := (hB.small s hsa hsb x hx y).1 hxy
        simp [hx, hy]
      · have hy : y ∉ W := fun hy => hx ((hB.small s hsa hsb y hy x).1 hxy.symm)
        simp only [hx, hy, if_false]
        exact congrArg lT ((hB.same_b s hsa hsb x hx y hy).2 hxy))
  refine ⟨⟨s, l⟩, hsa, hsb, rfl, fun w hw => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [hl, if_pos hw]
  · dsimp only
    rw [hl, if_neg hx]

/-- A generator is the counit lift of at most one generator. -/
theorem CounitLift.unique_left (hB : IsBigon circ p q a b W A B) {T T' S : Gen Circ}
    (h : CounitLift circ a b W T S) (h' : CounitLift circ a b W T' S) : T = T' := by
  obtain ⟨s, lS⟩ := S
  obtain ⟨sT, lT⟩ := T
  obtain ⟨sT', lT'⟩ := T'
  obtain ⟨ha, hb, hT, -, hN⟩ := h
  obtain ⟨-, -, hT', -, hN'⟩ := h'
  dsimp only at ha hb hT hT' hN hN'
  subst hT
  subst hT'
  refine gen_ext hB.surj rfl fun z => ?_
  dsimp only
  by_cases hz : z ∈ W
  · rw [hB.absorb_a s ha hb z hz, ← hN A hB.A_notMem, ← hN' A hB.A_notMem]
  · rw [← hN z hz, ← hN' z hz]

/-- A generator has at most one counit lift. -/
theorem CounitLift.unique_right (hB : IsBigon circ p q a b W A B) {T S S' : Gen Circ}
    (h : CounitLift circ a b W T S) (h' : CounitLift circ a b W T S') : S = S' := by
  obtain ⟨ha, hb, hT, hW, hN⟩ := h
  obtain ⟨ha', -, hT', hW', hN'⟩ := h'
  have hs : S.1 = S'.1 := eq_of_update_eq (hT.symm.trans hT') (ha.trans ha'.symm)
  refine gen_ext hB.surj hs fun z => ?_
  by_cases hz : z ∈ W
  · rw [hW z hz, hW' z hz]
  · rw [hN z hz, hN' z hz]

/-- A generator that has a counit lift lies over a state with `a` resolved by `0`. -/
theorem CounitLift.left_a {T S : Gen Circ} (h : CounitLift circ a b W T S) : T.1 a = false := by
  obtain ⟨-, -, hT, -, -⟩ := h
  rw [hT, update_self]

/-- A generator that has a counit lift lies over a state with `b` resolved by `0`. -/
theorem CounitLift.left_b (hB : IsBigon circ p q a b W A B) {T S : Gen Circ}
    (h : CounitLift circ a b W T S) : T.1 b = false := by
  obtain ⟨-, hb, hT, -, -⟩ := h
  rw [hT, update_of_ne hB.ne.symm, hb]

/-- A generator over a state with `a` resolved by `1` and `b` by `0` whose small circle is
labelled `true` is a counit lift. -/
theorem exists_counitLift_left (hB : IsBigon circ p q a b W A B) {S : Gen Circ}
    (ha : S.1 a = true) (hb : S.1 b = false) (hW : ∀ w ∈ W, S.2 (circ S.1 w) = true) :
    ∃ T, CounitLift circ a b W T S := by
  classical
  obtain ⟨s, lS⟩ := S
  dsimp only at ha hb hW
  obtain ⟨l, hl⟩ := exists_label hB.surj (update s a false)
    (fun x => if x ∈ W then lS (circ s A) else lS (circ s x)) (by
      intro x y hxy
      by_cases hx : x ∈ W <;> by_cases hy : y ∈ W
      · simp [hx, hy]
      · simp only [hx, hy, if_true, if_false]
        rw [hB.absorb_a s ha hb x hx] at hxy
        exact congrArg lS ((hB.same_a s ha hb A hB.A_notMem y hy).1 hxy)
      · simp only [hx, hy, if_true, if_false]
        rw [hB.absorb_a s ha hb y hy] at hxy
        exact congrArg lS ((hB.same_a s ha hb x hx A hB.A_notMem).1 hxy)
      · simp only [hx, hy, if_false]
        exact congrArg lS ((hB.same_a s ha hb x hx y hy).1 hxy))
  refine ⟨⟨update s a false, l⟩, ha, hb, rfl, hW, fun x hx => ?_⟩
  dsimp only
  rw [hl, if_neg hx]

/-- Every generator over a state with `a` and `b` resolved by `0` has a counit lift. -/
theorem exists_counitLift_right (hB : IsBigon circ p q a b W A B) {T : Gen Circ}
    (ha : T.1 a = false) (hb : T.1 b = false) : ∃ S, CounitLift circ a b W T S := by
  classical
  obtain ⟨s, hsa, hsb, hT⟩ :
      ∃ s : ι → Bool, s a = true ∧ s b = false ∧ T.1 = update s a false :=
    ⟨update T.1 a true, update_self .., by rw [update_of_ne hB.ne.symm, hb],
      by rw [update_idem, update_eq_self_iff.2 ha.symm]⟩
  obtain ⟨lT, rfl⟩ := exists_eq_mk T hT
  obtain ⟨l, hl⟩ := exists_label hB.surj s
    (fun x => if x ∈ W then true else lT (circ (update s a false) x)) (by
      intro x y hxy
      by_cases hx : x ∈ W
      · have hy : y ∈ W := (hB.small s hsa hsb x hx y).1 hxy
        simp [hx, hy]
      · have hy : y ∉ W := fun hy => hx ((hB.small s hsa hsb y hy x).1 hxy.symm)
        simp only [hx, hy, if_false]
        exact congrArg lT ((hB.same_a s hsa hsb x hx y hy).2 hxy))
  refine ⟨⟨s, l⟩, hsa, hsb, rfl, fun w hw => ?_, fun x hx => ?_⟩
  · dsimp only
    rw [hl, if_pos hw]
  · dsimp only
    rw [hl, if_neg hx]

end Lift

section Incidence

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {a b : ι} {W : Set X} {A B : X}
  {m Δ : Bool → Bool → Bool → Λ} {sgn : (ι → Bool) → ι → Λ} {inc : Gen Circ → Gen Circ → Λ}

omit [DecidableEq ι] in
/-- Two generators over the same state are equal iff their labellings are. -/
theorem mk_eq_mk_iff {s : ι → Bool} {l l' : Circ s → Bool} :
    ((⟨s, l⟩ : Gen Circ) = ⟨s, l'⟩) ↔ l = l' := by
  constructor
  · intro h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro rfl
    rfl

/-- Merging the small circle labelled by the unit: the edge at `b` out of a unit lift of `T`
goes to `T` with coefficient one and nowhere else. -/
theorem inc_unitLift_of_b [DecidableEq (Gen Circ)] (hB : IsBigon circ p q a b W A B)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hS : IsBigonSign sgn a b) (hU : IsUnital m Δ)
    {T S : Gen Circ} (h : UnitLift circ a b W T S) (y : Gen Circ) (hyb : y.1 b = true) :
    inc S y = if y = T then 1 else 0 := by
  classical
  obtain ⟨s, lS⟩ := S
  obtain ⟨sT, lT⟩ := T
  obtain ⟨ha, hb, hT, hW, hN⟩ := h
  dsimp only at ha hb hT hW hN
  subst hT
  by_cases hy : y.1 = update s b true
  · obtain ⟨ly, rfl⟩ := exists_eq_mk y hy
    -- the shape of the edge at `b`
    obtain ⟨hne, hm, hpB⟩ : circ s (p b) ≠ circ s (q b) ∧
        (∀ c, m (lS (circ s (p b))) (lS (circ s (q b))) c =
          if c = lT (circ (update s b true) B) then 1 else 0) ∧
        circ (update s b true) (p b) = circ (update s b true) B := by
      rcases hB.pq_b with ⟨hpW, hqB⟩ | ⟨hqW, hpB⟩
      · refine ⟨fun e => hB.B_notMem (hqB ▸ (hB.small s ha hb _ hpW _).1 e), fun c => ?_,
          hB.absorb_b s ha hb _ hpW⟩
        rw [hW _ hpW, hqB, hN B hB.B_notMem, hU.m_left]
      · refine ⟨fun e => hB.B_notMem (hpB ▸ (hB.small s ha hb _ hqW _).1 e.symm), fun c => ?_,
          by rw [hpB]⟩
        rw [hW _ hqW, hpB, hN B hB.B_notMem, hU.m_right]
    -- a point off the two circles at `b` is not in `W`
    have hoff : ∀ z, circ s z ≠ circ s (p b) → circ s z ≠ circ s (q b) → z ∉ W := by
      intro z h1 h2 hz
      rcases hB.pq_b with ⟨hpW, -⟩ | ⟨hqW, -⟩
      · exact h1 ((hB.small s ha hb z hz _).2 hpW)
      · exact h2 ((hB.small s ha hb z hz _).2 hqW)
    have hkey : (Agree circ p q ⟨s, lS⟩ ⟨update s b true, ly⟩ b ∧
        ly (circ (update s b true) B) = lT (circ (update s b true) B)) ↔
        (⟨update s b true, ly⟩ : Gen Circ) = ⟨update s b true, lT⟩ := by
      rw [mk_eq_mk_iff]
      constructor
      · rintro ⟨hag, hBl⟩
        funext C
        obtain ⟨z, rfl⟩ := hB.surj _ C
        by_cases hz : z ∈ W
        · rw [hB.absorb_b s ha hb z hz, hBl]
        · by_cases hzB : circ s z = circ s B
          · rw [(hB.same_b s ha hb z hz B hB.B_notMem).2 hzB, hBl]
          · have h1 : circ s z ≠ circ s (p b) ∧ circ s z ≠ circ s (q b) := by
              rcases hB.pq_b with ⟨hpW, hqB⟩ | ⟨hqW, hpB⟩
              · exact ⟨fun e => hz ((hB.small s ha hb _ hpW z).1 e.symm), hqB ▸ hzB⟩
              · exact ⟨hpB ▸ hzB, fun e => hz ((hB.small s ha hb _ hqW z).1 e.symm)⟩
            have := hag z h1.1 h1.2
            dsimp only at this
            rw [this, hN z hz]
      · rintro rfl
        refine ⟨fun z h1 h2 => ?_, rfl⟩
        dsimp only
        rw [hN z (hoff z h1 h2)]
    by_cases hag : Agree circ p q ⟨s, lS⟩ ⟨update s b true, ly⟩ b
    · rw [hI.merge _ _ b hb rfl hag hne]
      dsimp only
      rw [hS.sgn_b s ha hb, hm, hpB, one_mul]
      by_cases hBl : ly (circ (update s b true) B) = lT (circ (update s b true) B)
      · rw [if_pos hBl, if_pos (hkey.1 ⟨hag, hBl⟩)]
      · rw [if_neg hBl, if_neg fun e => hBl (hkey.2 e).2]
    · rw [hI.of_not_agree _ _ b hb rfl hag, if_neg fun e => hag (hkey.2 e).1]
  · have h0 : inc ⟨s, lS⟩ y = 0 := by
      by_contra h0
      obtain ⟨c, hc, hyc⟩ := hI.support _ _ h0
      dsimp only at hc hyc
      have hcb : c = b := by
        by_contra hcb
        have := congrFun hyc b
        rw [update_of_ne (Ne.symm hcb), hb, hyb] at this
        exact Bool.noConfusion this
      subst hcb
      exact hy hyc
    rw [h0, if_neg]
    rintro rfl
    exact hy rfl

/-- Splitting off the small circle: the only edge into a counit lift of `T` from a generator
with `a` resolved by `0` comes from `T`, with coefficient one. -/
theorem inc_counitLift_of_a [DecidableEq (Gen Circ)] (hB : IsBigon circ p q a b W A B)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hS : IsBigonSign sgn a b) (hU : IsUnital m Δ)
    {T S : Gen Circ} (h : CounitLift circ a b W T S) (x : Gen Circ) (hxa : x.1 a = false) :
    inc x S = if x = T then 1 else 0 := by
  classical
  obtain ⟨s, lS⟩ := S
  obtain ⟨sT, lT⟩ := T
  obtain ⟨ha, hb, hT, hW, hN⟩ := h
  dsimp only at ha hb hT hW hN
  subst hT
  by_cases hx : x.1 = update s a false
  · obtain ⟨lx, rfl⟩ := exists_eq_mk x hx
    have hedge : s = update (update s a false) a true := by
      rw [update_idem, update_eq_self_iff.2 ha.symm]
    have hxa' : update s a false a = false := update_self ..
    -- the shape of the edge at `a`
    obtain ⟨heq, hΔ, hpA⟩ : circ (update s a false) (p a) = circ (update s a false) (q a) ∧
        (∀ l, Δ l (lS (circ s (p a))) (lS (circ s (q a))) =
          if lT (circ (update s a false) A) = l then 1 else 0) ∧
        circ (update s a false) (p a) = circ (update s a false) A := by
      rcases hB.pq_a with ⟨hpW, hqA⟩ | ⟨hqW, hpA⟩
      · refine ⟨by rw [hqA]; exact hB.absorb_a s ha hb _ hpW, fun l => ?_,
          hB.absorb_a s ha hb _ hpW⟩
        rw [hW _ hpW, hqA, hN A hB.A_notMem, hU.Δ_left]
      · refine ⟨by rw [hpA]; exact (hB.absorb_a s ha hb _ hqW).symm, fun l => ?_, by rw [hpA]⟩
        rw [hW _ hqW, hpA, hN A hB.A_notMem, hU.Δ_right]
    have hkey : (Agree circ p q ⟨update s a false, lx⟩ ⟨s, lS⟩ a ∧
        lT (circ (update s a false) A) = lx (circ (update s a false) A)) ↔
        (⟨update s a false, lx⟩ : Gen Circ) = ⟨update s a false, lT⟩ := by
      rw [mk_eq_mk_iff]
      constructor
      · rintro ⟨hag, hAl⟩
        funext C
        obtain ⟨z, rfl⟩ := hB.surj _ C
        by_cases hz : z ∈ W
        · rw [hB.absorb_a s ha hb z hz, hAl]
        · by_cases hzA : circ (update s a false) z = circ (update s a false) A
          · rw [hzA, hAl]
          · have := hag z (hpA ▸ hzA) (heq ▸ hpA ▸ hzA)
            dsimp only at this
            rw [← this, hN z hz]
      · rintro rfl
        refine ⟨fun z h1 _ => ?_, rfl⟩
        dsimp only
        refine hN z fun hz => h1 ?_
        rw [hpA]
        exact hB.absorb_a s ha hb z hz
    by_cases hag : Agree circ p q ⟨update s a false, lx⟩ ⟨s, lS⟩ a
    · rw [hI.split _ _ a hxa' hedge hag heq]
      dsimp only
      rw [hS.sgn_a s ha hb, hΔ, hpA, one_mul]
      by_cases hAl : lT (circ (update s a false) A) = lx (circ (update s a false) A)
      · rw [if_pos hAl, if_pos (hkey.1 ⟨hag, hAl⟩)]
      · rw [if_neg hAl, if_neg fun e => hAl (hkey.2 e).2]
    · rw [hI.of_not_agree _ _ a hxa' hedge hag, if_neg fun e => hag (hkey.2 e).1]
  · have h0 : inc x ⟨s, lS⟩ = 0 := by
      by_contra h0
      obtain ⟨c, hc, hyc⟩ := hI.support _ _ h0
      dsimp only at hyc
      have hca : c = a := by
        by_contra hca
        have := congrFun hyc a
        rw [update_of_ne (Ne.symm hca), ha, hxa] at this
        exact Bool.noConfusion this
      subst hca
      apply hx
      rw [hyc, update_idem, update_eq_self_iff.2 hxa.symm]
    rw [h0, if_neg]
    rintro rfl
    exact hx rfl

/-- No edge leads from a unit lift to a generator over a state with `a` resolved by `1` and
`b` by `0` whose small circle is not labelled by the unit. -/
theorem inc_unitLift_eq_zero (hB : IsBigon circ p q a b W A B)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) {T S : Gen Circ}
    (h : UnitLift circ a b W T S) (S' : Gen Circ) (hb' : S'.1 b = false)
    (hx : ∃ w ∈ W, S'.2 (circ S'.1 w) = true) : inc S S' = 0 := by
  obtain ⟨ha, hb, -, hW, -⟩ := h
  by_contra h0
  obtain ⟨c, hc, hyc⟩ := hI.support _ _ h0
  have hca : c ≠ a := by
    rintro rfl
    rw [ha] at hc
    exact Bool.noConfusion hc
  have hcb : c ≠ b := by
    rintro rfl
    rw [hyc, update_self] at hb'
    exact Bool.noConfusion hb'
  obtain ⟨w, hw, hwx⟩ := hx
  have hag : Agree circ p q S S' c := by
    by_contra hag
    exact h0 (hI.of_not_agree _ _ c hc hyc hag)
  have h1 := hag w
    (fun e => (hB.pq_other c hca hcb).1 ((hB.small S.1 ha hb w hw _).1 e))
    (fun e => (hB.pq_other c hca hcb).2 ((hB.small S.1 ha hb w hw _).1 e))
  rw [hwx, hW w hw] at h1
  exact Bool.noConfusion h1

/-- The edges between unit lifts are those between the generators they lift, with the opposite
sign. -/
theorem inc_unitLift_unitLift (hB : IsBigon circ p q a b W A B)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hS : IsBigonSign sgn a b) {T S T' S' : Gen Circ}
    (h : UnitLift circ a b W T S) (h' : UnitLift circ a b W T' S') : inc S S' = -inc T T' := by
  obtain ⟨s, lS⟩ := S
  obtain ⟨sT, lT⟩ := T
  obtain ⟨s', lS'⟩ := S'
  obtain ⟨sT', lT'⟩ := T'
  obtain ⟨ha, hb, hT, hW, hN⟩ := h
  obtain ⟨ha', hb', hT', hW', hN'⟩ := h'
  dsimp only at ha hb hT hW hN ha' hb' hT' hW' hN'
  subst hT
  subst hT'
  by_cases hedge : ∃ c, s c = false ∧ s' = update s c true
  · obtain ⟨c, hc, rfl⟩ := hedge
    have hca : c ≠ a := by
      rintro rfl
      rw [ha] at hc
      exact Bool.noConfusion hc
    have hcb : c ≠ b := by
      rintro rfl
      rw [update_self] at hb'
      exact Bool.noConfusion hb'
    have hcT : update s b true c = false := by rw [update_of_ne hcb, hc]
    have hTT' : update (update s c true) b true = update (update s b true) c true :=
      update_comm hcb _ _ _
    have hp := (hB.pq_other c hca hcb).1
    have hq := (hB.pq_other c hca hcb).2
    -- points outside `W` see the same circles in both states
    have hoff : ∀ z, z ∉ W →
        ((circ s z ≠ circ s (p c) ∧ circ s z ≠ circ s (q c)) ↔
          (circ (update s b true) z ≠ circ (update s b true) (p c) ∧
            circ (update s b true) z ≠ circ (update s b true) (q c))) := by
      intro z hz
      rw [Ne, Ne, Ne, Ne, hB.same_b s ha hb z hz _ hp, hB.same_b s ha hb z hz _ hq]
    have hagree : Agree circ p q ⟨s, lS⟩ ⟨update s c true, lS'⟩ c ↔
        Agree circ p q ⟨update s b true, lT⟩ ⟨update (update s c true) b true, lT'⟩ c := by
      constructor
      · intro hag z h1 h2
        dsimp only at h1 h2 ⊢
        by_cases hz : z ∈ W
        · rw [hB.absorb_b s ha hb z hz] at h1 h2 ⊢
          rw [hB.absorb_b _ ha' hb' z hz]
          have := hag B ((hoff B hB.B_notMem).2 ⟨h1, h2⟩).1 ((hoff B hB.B_notMem).2 ⟨h1, h2⟩).2
          dsimp only at this
          rw [← hN' B hB.B_notMem, ← hN B hB.B_notMem, this]
        · have := hag z ((hoff z hz).2 ⟨h1, h2⟩).1 ((hoff z hz).2 ⟨h1, h2⟩).2
          dsimp only at this
          rw [← hN' z hz, ← hN z hz, this]
      · intro hag z h1 h2
        dsimp only at h1 h2 ⊢
        by_cases hz : z ∈ W
        · rw [hW z hz, hW' z hz]
        · have := hag z ((hoff z hz).1 ⟨h1, h2⟩).1 ((hoff z hz).1 ⟨h1, h2⟩).2
          dsimp only at this
          rw [hN' z hz, hN z hz, this]
    by_cases hag : Agree circ p q ⟨s, lS⟩ ⟨update s c true, lS'⟩ c
    · by_cases hsplit : circ s (p c) = circ s (q c)
      · rw [hI.split _ _ c hc rfl hag hsplit,
          hI.split _ _ c hcT hTT' (hagree.1 hag) ((hB.same_b s ha hb _ hp _ hq).2 hsplit)]
        dsimp only
        rw [hS.sgn_other s c hca hcb hb, hN _ hp, hN' _ hp, hN' _ hq, neg_mul, neg_neg]
      · rw [hI.merge _ _ c hc rfl hag hsplit,
          hI.merge _ _ c hcT hTT' (hagree.1 hag)
            (fun e => hsplit ((hB.same_b s ha hb _ hp _ hq).1 e))]
        dsimp only
        rw [hS.sgn_other s c hca hcb hb, hN _ hp, hN _ hq, hN' _ hp, neg_mul, neg_neg]
    · rw [hI.of_not_agree _ _ c hc rfl hag,
        hI.of_not_agree _ _ c hcT hTT' (fun e => hag (hagree.2 e)), neg_zero]
  · have h0 : inc ⟨s, lS⟩ ⟨s', lS'⟩ = 0 := by
      by_contra h0
      exact hedge (hI.support _ _ h0)
    have h1 : inc ⟨update s b true, lT⟩ ⟨update s' b true, lT'⟩ = 0 := by
      by_contra h1
      obtain ⟨c, hc, hyc⟩ := hI.support _ _ h1
      dsimp only at hc hyc
      have hcb : c ≠ b := by
        rintro rfl
        rw [update_self] at hc
        exact Bool.noConfusion hc
      rw [update_of_ne hcb] at hc
      rw [update_comm hcb.symm] at hyc
      refine hedge ⟨c, hc, eq_of_update_eq hyc ?_⟩
      rw [hb', update_of_ne hcb.symm, hb]
    rw [h0, h1, neg_zero]

end Incidence

section Linear

variable (R : Type*) [CommRing R] [Fintype (Gen Circ)]

/-- The projection of the chains onto the span of the generators whose state takes the values
`ε` at `a` and `δ` at `b`. -/
def part (a b : ι) (ε δ : Bool) : (Gen Circ → R) →ₗ[R] (Gen Circ → R) where
  toFun f x := if x.1 a = ε ∧ x.1 b = δ then f x else 0
  map_add' f g := by
    funext x
    by_cases h : x.1 a = ε ∧ x.1 b = δ <;> simp [h]
  map_smul' r f := by
    funext x
    by_cases h : x.1 a = ε ∧ x.1 b = δ <;> simp [h]

open Classical in
/-- The chain map "put the unit on the small circle": the coefficient of a generator `S` in the
image of `f` is the coefficient in `f` of the generator that `S` is a unit lift of. -/
noncomputable def unitMap (circ : ∀ s, X → Circ s) (a b : ι) (W : Set X) :
    (Gen Circ → R) →ₗ[R] (Gen Circ → R) where
  toFun f S := ∑ T, if UnitLift circ a b W T S then f T else 0
  map_add' f g := by
    funext S
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> simp
  map_smul' r f := by
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> simp

open Classical in
/-- The coefficient of the generator `T` in the image of `f` is the coefficient in `f` of the
counit lift of `T`. -/
noncomputable def counitMap (circ : ∀ s, X → Circ s) (a b : ι) (W : Set X) :
    (Gen Circ → R) →ₗ[R] (Gen Circ → R) where
  toFun f T := ∑ S, if CounitLift circ a b W T S then f S else 0
  map_add' f g := by
    funext S
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> simp
  map_smul' r f := by
    funext S
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    split_ifs <;> simp

variable {R}

omit [DecidableEq ι] [Fintype (Gen Circ)] in
/-- The value of the projection `part` on a generator. -/
theorem part_apply (a b : ι) (ε δ : Bool) (f : Gen Circ → R) (x : Gen Circ) :
    part R a b ε δ f x = if x.1 a = ε ∧ x.1 b = δ then f x else 0 := rfl

open Classical in
/-- The value of `unitMap` on a generator, as a sum over the generators it may lift. -/
theorem unitMap_apply (circ : ∀ s, X → Circ s) (a b : ι) (W : Set X) (f : Gen Circ → R)
    (S : Gen Circ) :
    unitMap R circ a b W f S = ∑ T, if UnitLift circ a b W T S then f T else 0 := rfl

open Classical in
/-- The value of `counitMap` on a generator, as a sum over its possible counit lifts. -/
theorem counitMap_apply (circ : ∀ s, X → Circ s) (a b : ι) (W : Set X) (f : Gen Circ → R)
    (T : Gen Circ) :
    counitMap R circ a b W f T = ∑ S, if CounitLift circ a b W T S then f S else 0 := rfl

omit [DecidableEq ι] [Fintype (Gen Circ)] in
/-- The four projections `part` are complementary. -/
theorem isParts_part (a b : ι) : IsParts (part (Circ := Circ) R a b) where
  idem ε δ f := by
    funext x
    simp only [part_apply]
    split_ifs <;> rfl
  orth ε δ ε' δ' f h := by
    funext x
    simp only [part_apply, Pi.zero_apply]
    split_ifs with h1 h2
    · exact absurd (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)) h
    · rfl
    · rfl
  sum f := by
    funext x
    simp only [Pi.add_apply, part_apply]
    cases x.1 a <;> cases x.1 b <;> simp

/-- A sum of `if P a then f a else 0` in which `P` holds for exactly one index. -/
theorem sum_ite_eq_of_unique {α M : Type*} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (f : α → M) {a₀ : α} (h₀ : P a₀) (h : ∀ a, P a → a = a₀) :
    (∑ a, if P a then f a else 0) = f a₀ := by
  rw [Finset.sum_eq_single a₀]
  · rw [if_pos h₀]
  · intro a _ ha
    rw [if_neg fun hP => ha (h a hP)]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- A sum of `if P a then f a else 0` in which `P` never holds. -/
theorem sum_ite_eq_zero_of_forall_not {α M : Type*} [Fintype α] [AddCommMonoid M] (P : α → Prop)
    [DecidablePred P] (f : α → M) (h : ∀ a, ¬ P a) : (∑ a, if P a then f a else 0) = 0 :=
  Finset.sum_eq_zero fun a _ => if_neg (h a)

variable {circ : ∀ s, X → Circ s} {p q : ι → X} {a b : ι} {W : Set X} {A B : X}
  {m Δ : Bool → Bool → Bool → ℤ} {sgn : (ι → Bool) → ι → ℤ} {inc : Gen Circ → Gen Circ → ℤ}
  {d : (Gen Circ → R) →ₗ[R] (Gen Circ → R)}

/-- A differential with an incidence function supported on the edges of the cube never lowers a
coordinate. -/
theorem isCubeDifferential_part (hI : IsCubeIncidence circ p q m Δ sgn inc)
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R)) (hsq : ∀ f, d (d f) = 0) :
    IsCubeDifferential d (part R a b) where
  sq := hsq
  mono ε δ ε' δ' f h := by
    funext y
    rw [part_apply, Pi.zero_apply]
    split_ifs with hy
    · rw [hd]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [part_apply]
      split_ifs with hx
      · by_cases h0 : inc x y = 0
        · rw [h0, Int.cast_zero, mul_zero]
        · exfalso
          obtain ⟨c, -, hyc⟩ := hI.support x y h0
          have hmono : ∀ e, x.1 e = true → y.1 e = true := by
            intro e he
            rw [hyc]
            by_cases hec : e = c
            · rw [hec, update_self]
            · rw [update_of_ne hec, he]
          rcases h with h | h
          · rw [Bool.lt_iff] at h
            have := hmono a (hx.1.trans h.2)
            rw [hy.1, h.1] at this
            exact Bool.noConfusion this
          · rw [Bool.lt_iff] at h
            have := hmono b (hx.2.trans h.2)
            rw [hy.2, h.1] at this
            exact Bool.noConfusion this
      · rw [zero_mul]
    · rfl

/-- The coefficient of a unit lift of `T` in `unitMap f` is the coefficient of `T` in `f`. -/
theorem unitMap_apply_of_unitLift (hB : IsBigon circ p q a b W A B) {T S : Gen Circ}
    (h : UnitLift circ a b W T S) (f : Gen Circ → R) : unitMap R circ a b W f S = f T := by
  classical
  rw [unitMap_apply]
  exact sum_ite_eq_of_unique (fun T' => UnitLift circ a b W T' S) _ h
    fun T' h' => UnitLift.unique_left hB h' h

/-- The coefficient in `unitMap f` of a generator that is not a unit lift vanishes. -/
theorem unitMap_apply_of_not {S : Gen Circ} (h : ∀ T, ¬ UnitLift circ a b W T S)
    (f : Gen Circ → R) : unitMap R circ a b W f S = 0 := by
  classical
  rw [unitMap_apply]
  exact sum_ite_eq_zero_of_forall_not _ _ h

/-- The coefficient of `T` in `counitMap f` is the coefficient in `f` of the counit lift of `T`. -/
theorem counitMap_apply_of_counitLift (hB : IsBigon circ p q a b W A B) {T S : Gen Circ}
    (h : CounitLift circ a b W T S) (f : Gen Circ → R) : counitMap R circ a b W f T = f S := by
  classical
  rw [counitMap_apply]
  exact sum_ite_eq_of_unique (fun S' => CounitLift circ a b W T S') _ h
    fun S' h' => CounitLift.unique_right hB h' h

/-- The coefficient in `counitMap f` of a generator without a counit lift vanishes. -/
theorem counitMap_apply_of_not {T : Gen Circ} (h : ∀ S, ¬ CounitLift circ a b W T S)
    (f : Gen Circ → R) : counitMap R circ a b W f T = 0 := by
  classical
  rw [counitMap_apply]
  exact sum_ite_eq_zero_of_forall_not _ _ h

open Classical in
/-- The entry form of `d t + t d = 1`: the edges out of the unit lift `x₀` of `T`. -/
theorem inc_unitLift_eq (hB : IsBigon circ p q a b W A B)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hS : IsBigonSign sgn a b) (hU : IsUnital m Δ)
    {T x₀ : Gen Circ} (h : UnitLift circ a b W T x₀) (S : Gen Circ) :
    inc x₀ S = (if S = T then 1 else 0) -
      ∑ T', if UnitLift circ a b W T' S then inc T T' else 0 := by
  by_cases hSb : S.1 b = true
  · rw [inc_unitLift_of_b hB hI hS hU h S hSb, sum_ite_eq_zero_of_forall_not, sub_zero]
    intro T' hT'
    rw [hT'.2.1] at hSb
    exact Bool.noConfusion hSb
  · have hSb' : S.1 b = false := by simpa using hSb
    have hST : S ≠ T := by
      rintro rfl
      rw [h.left_b] at hSb'
      exact Bool.noConfusion hSb'
    rw [if_neg hST, zero_sub]
    by_cases hlift : ∃ T', UnitLift circ a b W T' S
    · obtain ⟨T', hT'⟩ := hlift
      rw [sum_ite_eq_of_unique (fun T'' => UnitLift circ a b W T'' S) _ hT'
          (fun T'' h'' => UnitLift.unique_left hB h'' hT'),
        inc_unitLift_unitLift hB hI hS h hT']
    · rw [sum_ite_eq_zero_of_forall_not _ _ (fun T' hT' => hlift ⟨T', hT'⟩), neg_zero]
      by_cases hSa : S.1 a = true
      · apply inc_unitLift_eq_zero hB hI h S hSb'
        by_contra hno
        refine hlift (exists_unitLift_left hB hSa hSb' fun w hw => ?_)
        by_contra hw'
        exact hno ⟨w, hw, by simpa using hw'⟩
      · by_contra h0
        obtain ⟨c, -, hyc⟩ := hI.support _ _ h0
        apply hSa
        rw [hyc]
        by_cases hca : a = c
        · rw [hca, update_self]
        · rw [update_of_ne hca, h.1]

/-- "Put the unit on the small circle" is a contracting homotopy on the `(1,1)`-part. -/
theorem isUnitMap_unitMap (hB : IsBigon circ p q a b W A B)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hS : IsBigonSign sgn a b) (hU : IsUnital m Δ)
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R)) :
    IsUnitMap d (part R a b) (unitMap R circ a b W) where
  mem y := by
    funext S
    rw [part_apply]
    split_ifs with hS'
    · rfl
    · exact (unitMap_apply_of_not (fun T hT => hS' ⟨hT.1, hT.2.1⟩) _).symm
  d_t y := by
    classical
    funext S
    have hg0 : ∀ T, ¬ (T.1 a = true ∧ T.1 b = true) → part R a b true true y T = 0 :=
      fun T hT => by rw [part_apply, if_neg hT]
    generalize part R a b true true y = g at hg0
    have hL : ∑ x, unitMap R circ a b W g x * (inc x S : R) =
        ∑ T, g T * ((if S = T then 1 else 0) -
          ∑ T', if UnitLift circ a b W T' S then (inc T T' : R) else 0) := by
      simp_rw [unitMap_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      by_cases hT : T.1 a = true ∧ T.1 b = true
      · obtain ⟨x₀, hx₀⟩ := exists_unitLift_right hB hT.1 hT.2
        have h1 := inc_unitLift_eq hB hI hS hU hx₀ S
        simp_rw [ite_mul, zero_mul]
        rw [sum_ite_eq_of_unique (fun x => UnitLift circ a b W T x) _ hx₀
          (fun x hx => UnitLift.unique_right hB hx hx₀), h1]
        push_cast
        rfl
      · rw [hg0 T hT, zero_mul]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs <;> simp
    rw [Pi.sub_apply, hd, hL, unitMap_apply]
    simp_rw [hd, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    congr 1
    · rw [Finset.sum_ite_eq]
      simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T' _ => ?_
      split_ifs <;> simp

/-- "Read off the coefficient of the small circle labelled `true`" inverts the differential on
the `(0,0)`-part and has the image of the unit map as its kernel. -/
theorem isCoefficientMap_counitMap (hB : IsBigon circ p q a b W A B)
    (hI : IsCubeIncidence circ p q m Δ sgn inc) (hS : IsBigonSign sgn a b) (hU : IsUnital m Δ)
    (hd : ∀ f y, d f y = ∑ x, f x * (inc x y : R)) :
    IsCoefficientMap d (part R a b) (unitMap R circ a b W) (counitMap R circ a b W) where
  mem c := by
    funext T
    rw [part_apply]
    split_ifs with hT
    · rfl
    · exact (counitMap_apply_of_not (fun S hS' => hT ⟨hS'.left_a, hS'.left_b hB⟩) _).symm
  eq_p c := by
    funext T
    rw [counitMap_apply, counitMap_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hS'
    · rw [part_apply, if_pos ⟨hS'.1, hS'.2.1⟩]
    · rfl
  u_d y := by
    classical
    funext T
    rw [part_apply]
    split_ifs with hT
    · obtain ⟨S₀, hS₀⟩ := exists_counitLift_right hB hT.1 hT.2
      rw [counitMap_apply_of_counitLift hB hS₀, hd, Finset.sum_eq_single T]
      · rw [part_apply, if_pos hT, inc_counitLift_of_a hB hI hS hU hS₀ T hT.1, if_pos rfl,
          Int.cast_one, mul_one]
      · intro x _ hx
        rw [part_apply]
        split_ifs with hx'
        · rw [inc_counitLift_of_a hB hI hS hU hS₀ x hx'.1, if_neg hx, Int.cast_zero, mul_zero]
        · rw [zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · exact counitMap_apply_of_not (fun S hS' => hT ⟨hS'.left_a, hS'.left_b hB⟩) _
  u_t y := by
    funext T
    rw [counitMap_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun S _ => ?_
    split_ifs with hS'
    · refine unitMap_apply_of_not (fun T' hT' => ?_) _
      obtain ⟨w, hw⟩ := hB.nonempty
      have h1 := hS'.2.2.2.1 w hw
      rw [hT'.2.2.2.1 w hw] at h1
      exact Bool.noConfusion h1
    · rfl
  ker c hc := by
    classical
    refine ⟨fun T => ∑ S, if UnitLift circ a b W T S then part R a b true false c S else 0, ?_⟩
    funext S
    by_cases hlift : ∃ T₀, UnitLift circ a b W T₀ S
    · obtain ⟨T₀, hT₀⟩ := hlift
      rw [unitMap_apply_of_unitLift hB hT₀, part_apply (ε := true) (δ := true),
        if_pos ⟨hT₀.left_a hB, hT₀.left_b⟩,
        sum_ite_eq_of_unique (fun S' => UnitLift circ a b W T₀ S') _ hT₀
          (fun S' hS' => UnitLift.unique_right hB hS' hT₀)]
    · rw [unitMap_apply_of_not (fun T hT => hlift ⟨T, hT⟩)]
      by_cases hS10 : S.1 a = true ∧ S.1 b = false
      · obtain ⟨w, hw⟩ := hB.nonempty
        have hall : ∀ w' ∈ W, S.2 (circ S.1 w') = S.2 (circ S.1 w) := fun w' hw' => by
          rw [(hB.small S.1 hS10.1 hS10.2 w hw w').2 hw']
        cases hl : S.2 (circ S.1 w) with
        | false =>
          exact absurd (exists_unitLift_left hB hS10.1 hS10.2
            fun w' hw' => (hall w' hw').trans hl) hlift
        | true =>
          obtain ⟨T, hT⟩ := exists_counitLift_left hB hS10.1 hS10.2
            fun w' hw' => (hall w' hw').trans hl
          have h1 := congrFun hc T
          rwa [counitMap_apply_of_counitLift hB hT] at h1
      · rw [part_apply, if_neg hS10]

end Linear

end ReidemeisterII
