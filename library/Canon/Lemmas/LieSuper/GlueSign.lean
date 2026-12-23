import Canon.Lemmas.LieSuper.StateSum

/-!
# The sign and the weight of a matching glued from two matchings

Two matchings of points in a row, one of three points followed by the points of `X` and one of the
points of `Y` followed by three points, are glued along the three points: the three points are
removed and the two edges at each of them are joined, the points of `Y` being placed before those
of `X`. The sign of the crossings of odd edges of the glued matching is the product of the signs
of the two matchings and of the Koszul sign of reversing the order of the three points, and the
weight of a labelling of the glued matching factors accordingly.

## Main results

* `Jacobi.Diagram.crossSign_glue`: the sign of the glued matching.
* `Jacobi.Diagram.edgeWeight_glue`: the weight of a labelling of the glued matching.
* `Jacobi.Diagram.edgeWeight_rowE`: the weight of a labelling of a matching of `Y` and three
  points, in which the labels of the three points enter through the coefficients of their edges.
-/

namespace Jacobi

namespace Diagram

open Function

section GlueSign

variable {R : Type*} [CommRing R] {X Y : Type*}

/-- The matching glued from a matching of three points and `X` and a matching of `Y` and three
points: the three points are removed and the two edges at each of them are joined. -/
def glueFun (πD : Fin 3 ⊕ X → Fin 3 ⊕ X) (πE : Y ⊕ Fin 3 → Y ⊕ Fin 3) (x : Fin 3 → X)
    (y : Fin 3 → Y) : Y ⊕ X → Y ⊕ X
  | Sum.inl a =>
    match πE (Sum.inl a) with
    | Sum.inl a' => Sum.inl a'
    | Sum.inr i => Sum.inr (x i)
  | Sum.inr b =>
    match πD (Sum.inr b) with
    | Sum.inr b' => Sum.inr b'
    | Sum.inl i => Sum.inl (y i)

/-- The row with the three points first and the points of `X` after them. -/
def rowD (rX : X → ℕ) : Fin 3 ⊕ X → ℕ := Sum.elim (fun i => (i : ℕ)) (fun b => 3 + rX b)

/-- The row with the points of `Y` first and the three points after them. -/
def rowE (rY : Y → ℕ) (N : ℕ) : Y ⊕ Fin 3 → ℕ := Sum.elim rY (fun i => N + (i : ℕ))

/-- The row with the points of `Y` first and the points of `X` after them. -/
def rowG (rY : Y → ℕ) (rX : X → ℕ) (N : ℕ) : Y ⊕ X → ℕ := Sum.elim rY (fun b => N + rX b)

/-- Two edges of a matching cross, the ends lying in the order `a`, `b`, `π a`, `π b`. -/
def Crossing {H : Type*} (r : H → ℕ) (π : H → H) (a b : H) : Prop :=
  r a < r b ∧ r b < r (π a) ∧ r (π a) < r (π b)

instance {H : Type*} (r : H → ℕ) (π : H → H) (a b : H) : Decidable (Crossing r π a b) := by
  unfold Crossing
  infer_instance

/-- The factor of two points in the sign of a matching. -/
def crossFactor (R : Type*) [CommRing R] {H : Type*} (r : H → ℕ) (π : H → H) (q : H → ZMod 2)
    (a b : H) : R :=
  if Crossing r π a b ∧ q a = 1 ∧ q b = 1 then -1 else 1

theorem crossSign_eq_prod_crossFactor {H : Type*} [Fintype H] (r : H → ℕ) (π : H → H)
    (q : H → ZMod 2) : crossSign R r π q = ∏ a, ∏ b, crossFactor R r π q a b := by
  unfold crossSign crossFactor Crossing
  simp only [and_assoc]

theorem crossFactor_mul_self {H : Type*} (r : H → ℕ) (π : H → H) (q : H → ZMod 2) (a b : H) :
    crossFactor R r π q a b * crossFactor R r π q a b = 1 := by
  unfold crossFactor
  split_ifs <;> simp

theorem crossFactor_congr {H H' : Type*} {r : H → ℕ} {π : H → H} {q : H → ZMod 2} {a b : H}
    {r' : H' → ℕ} {π' : H' → H'} {q' : H' → ZMod 2} {a' b' : H'}
    (h : Crossing r π a b ↔ Crossing r' π' a' b') (ha : q a = q' a') (hb : q b = q' b') :
    crossFactor R r π q a b = crossFactor R r' π' q' a' b' := by
  unfold crossFactor
  rw [ha, hb]
  exact if_congr (and_congr_left' h) rfl rfl

theorem crossFactor_eq_one {H : Type*} {r : H → ℕ} {π : H → H} (q : H → ZMod 2) {a b : H}
    (h : ¬Crossing r π a b) : crossFactor R r π q a b = 1 := by
  unfold crossFactor
  rw [if_neg fun h' => h h'.1]

variable (rX : X → ℕ) (rY : Y → ℕ) (N : ℕ) (hN : ∀ a, rY a < N)
  (x : Fin 3 → X) (y : Fin 3 → Y)
  (πD : Fin 3 ⊕ X → Fin 3 ⊕ X) (πE : Y ⊕ Fin 3 → Y ⊕ Fin 3)
  (hD : ∀ i, πD (Sum.inl i) = Sum.inr (x i)) (hE : ∀ i, πE (Sum.inr i) = Sum.inl (y i))
  (qX : X → ZMod 2) (qY : Y → ZMod 2) (hq : ∀ i, qX (x i) = qY (y i))

include hN in
/-- Two points of `X`: the same factor as before the gluing. -/
theorem crossFactor_glue_inr_inr (a b : X) :
    crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inr a) (Sum.inr b) =
      crossFactor R (rowD rX) πD (Sum.elim (qX ∘ x) qX) (Sum.inr a) (Sum.inr b) := by
  refine crossFactor_congr ?_ rfl rfl
  unfold Crossing
  rcases ha : πD (Sum.inr a) with i | a' <;> rcases hb : πD (Sum.inr b) with j | b' <;>
    simp only [glueFun, rowG, rowD, ha, hb, Sum.elim_inr, Sum.elim_inl]
  · have h1 := hN (y i)
    omega
  · have h1 := hN (y i)
    omega
  · have h1 := hN (y j)
    omega
  · omega

include hN in
/-- A point of `X` and a point of `Y`: no factor. -/
theorem crossFactor_glue_inr_inl (a : X) (b : Y) :
    crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inr a) (Sum.inl b) =
      1 := by
  refine crossFactor_eq_one _ ?_
  unfold Crossing
  have h1 := hN b
  simp only [rowG, Sum.elim_inr, Sum.elim_inl]
  omega

/-- Before the gluing, a point of `X` and one of the three points: no factor. -/
theorem crossFactor_rowD_inr_inl (a : X) (j : Fin 3) :
    crossFactor R (rowD rX) πD (Sum.elim (qX ∘ x) qX) (Sum.inr a) (Sum.inl j) = 1 := by
  refine crossFactor_eq_one _ ?_
  unfold Crossing
  simp only [rowD, Sum.elim_inr, Sum.elim_inl]
  omega

include hN in
/-- Before the gluing, one of the three points and a point of `Y`: no factor. -/
theorem crossFactor_rowE_inr_inl (i : Fin 3) (b : Y) :
    crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inr i) (Sum.inl b) = 1 := by
  refine crossFactor_eq_one _ ?_
  unfold Crossing
  have h1 := hN b
  simp only [rowE, Sum.elim_inr, Sum.elim_inl]
  omega

include hN hE in
/-- Before the gluing, two of the three points after `Y`: no factor. -/
theorem crossFactor_rowE_inr_inr (i j : Fin 3) :
    crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inr i) (Sum.inr j) = 1 := by
  refine crossFactor_eq_one _ ?_
  unfold Crossing
  have h1 := hN (y i)
  simp only [rowE, Sum.elim_inr, Sum.elim_inl, hE]
  omega

include hN hE in
/-- Before the gluing, a point of `Y` and one of the three points after `Y`: no factor. -/
theorem crossFactor_rowE_inl_inr (a : Y) (j : Fin 3) :
    crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inl a) (Sum.inr j) = 1 := by
  refine crossFactor_eq_one _ ?_
  unfold Crossing
  have h1 := hN (y j)
  rcases ha : πE (Sum.inl a) with a' | i
  · have h2 := hN a'
    simp only [rowE, Sum.elim_inr, Sum.elim_inl, hE]
    omega
  · simp only [rowE, Sum.elim_inr, Sum.elim_inl, hE]
    omega

include hN in
/-- A point of `Y` whose edge stays in `Y` and a point of `X`: no factor. -/
theorem crossFactor_glue_inl_inr_of_inl (a : Y) (b : X) {a' : Y}
    (ha : πE (Sum.inl a) = Sum.inl a') :
    crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inl a) (Sum.inr b) =
      1 := by
  refine crossFactor_eq_one _ ?_
  unfold Crossing
  have h1 := hN a'
  simp only [glueFun, rowG, Sum.elim_inr, Sum.elim_inl, ha]
  omega

include hN hD hq in
/-- The end in `Y` of a glued edge and a point of `X`: the factor of the corresponding one of
the three points before the gluing. -/
theorem crossFactor_glue_inl_inr_of_inr (i : Fin 3) (b : X)
    (hyi : πE (Sum.inl (y i)) = Sum.inr i) :
    crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inl (y i))
        (Sum.inr b) =
      crossFactor R (rowD rX) πD (Sum.elim (qX ∘ x) qX) (Sum.inl i) (Sum.inr b) := by
  refine crossFactor_congr ?_ (hq i).symm rfl
  unfold Crossing
  have h1 := hN (y i)
  rcases hb : πD (Sum.inr b) with j | b'
  · have h4 := hN (y j)
    simp only [glueFun, rowG, rowD, Sum.elim_inr, Sum.elim_inl, hyi, hb, hD]
    omega
  · simp only [glueFun, rowG, rowD, Sum.elim_inr, Sum.elim_inl, hyi, hb, hD]
    omega

include hN in
/-- Two points of `Y`, one of them on an edge that stays in `Y`: the same factor as before the
gluing. -/
theorem crossFactor_glue_inl_inl (a b : Y)
    (hab : (∃ a', πE (Sum.inl a) = Sum.inl a') ∨ ∃ b', πE (Sum.inl b) = Sum.inl b') :
    crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inl a) (Sum.inl b) =
      crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inl a) (Sum.inl b) := by
  refine crossFactor_congr ?_ rfl rfl
  unfold Crossing
  rcases ha : πE (Sum.inl a) with a' | i <;> rcases hb : πE (Sum.inl b) with b' | j
  · simp only [glueFun, rowG, rowE, Sum.elim_inl, ha, hb]
  · have h1 := hN a'
    simp only [glueFun, rowG, rowE, Sum.elim_inr, Sum.elim_inl, ha, hb]
    omega
  · have h1 := hN b'
    simp only [glueFun, rowG, rowE, Sum.elim_inr, Sum.elim_inl, ha, hb]
    omega
  · exfalso
    rcases hab with ⟨a', h⟩ | ⟨b', h⟩
    · rw [ha] at h
      cases h
    · rw [hb] at h
      cases h

variable (hE2 : ∀ i, πE (Sum.inl (y i)) = Sum.inr i)

include hN hE2 in
theorem crossing_glue_iff (i j : Fin 3) :
    Crossing (rowG rY rX N) (glueFun πD πE x y) (Sum.inl (y i)) (Sum.inl (y j)) ↔
      rY (y i) < rY (y j) ∧ rX (x i) < rX (x j) := by
  unfold Crossing
  have h1 := hN (y j)
  simp only [glueFun, rowG, Sum.elim_inr, Sum.elim_inl, hE2]
  omega

include hN hE2 in
theorem crossing_rowE_iff (i j : Fin 3) :
    Crossing (rowE rY N) πE (Sum.inl (y i)) (Sum.inl (y j)) ↔
      rY (y i) < rY (y j) ∧ (i : ℕ) < (j : ℕ) := by
  unfold Crossing
  have h1 := hN (y j)
  simp only [rowE, Sum.elim_inr, Sum.elim_inl, hE2]
  omega

include hD in
theorem crossing_rowD_iff (i j : Fin 3) :
    Crossing (rowD rX) πD (Sum.inl i) (Sum.inl j) ↔
      (i : ℕ) < (j : ℕ) ∧ rX (x i) < rX (x j) := by
  unfold Crossing
  have h1 := j.is_lt
  simp only [rowD, Sum.elim_inr, Sum.elim_inl, hD]
  omega

/-- The three factors of two of the glued edges: in the glued matching and in the two matchings
before the gluing. -/
def glueFactor (R : Type*) [CommRing R] (rX : X → ℕ) (rY : Y → ℕ) (N : ℕ) (x : Fin 3 → X)
    (y : Fin 3 → Y) (πD : Fin 3 ⊕ X → Fin 3 ⊕ X) (πE : Y ⊕ Fin 3 → Y ⊕ Fin 3) (qX : X → ZMod 2)
    (qY : Y → ZMod 2) (i j : Fin 3) : R :=
  crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inl (y i))
      (Sum.inl (y j)) *
    crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inl (y i)) (Sum.inl (y j)) *
    crossFactor R (rowD rX) πD (Sum.elim (qX ∘ x) qX) (Sum.inl i) (Sum.inl j)

include hN hD hE2 hq in
theorem glueFactor_eq (i j : Fin 3) :
    glueFactor R rX rY N x y πD πE qX qY i j =
      (if (rY (y i) < rY (y j) ∧ rX (x i) < rX (x j)) ∧ qY (y i) = 1 ∧ qY (y j) = 1
        then -1 else 1) *
      (if (rY (y i) < rY (y j) ∧ (i : ℕ) < (j : ℕ)) ∧ qY (y i) = 1 ∧ qY (y j) = 1
        then -1 else 1) *
      (if ((i : ℕ) < (j : ℕ) ∧ rX (x i) < rX (x j)) ∧ qY (y i) = 1 ∧ qY (y j) = 1
        then -1 else 1) := by
  unfold glueFactor crossFactor
  simp only [crossing_glue_iff rX rY N hN x y πD πE hE2, crossing_rowE_iff rY N hN y πE hE2,
    crossing_rowD_iff rX x πD hD, Sum.elim_inl, Function.comp_apply, hq]

include hN hD hE2 hq in
theorem glueFactor_self (i : Fin 3) : glueFactor R rX rY N x y πD πE qX qY i i = 1 := by
  rw [glueFactor_eq rX rY N hN x y πD πE hD qX qY hq hE2]
  simp

include hN hD hE2 hq in
/-- Two of the glued edges with ends of odd degree: they cross in the glued matching exactly when
they cross in both or in none of the two matchings before the gluing. -/
theorem glueFactor_mul_swap {i j : Fin 3} (hij : (i : ℕ) < (j : ℕ))
    (hy : rY (y i) ≠ rY (y j)) (hx : rX (x i) ≠ rX (x j)) :
    glueFactor R rX rY N x y πD πE qX qY i j * glueFactor R rX rY N x y πD πE qX qY j i =
      ksgn R (qY (y i)) (qY (y j)) := by
  rw [glueFactor_eq rX rY N hN x y πD πE hD qX qY hq hE2,
    glueFactor_eq rX rY N hN x y πD πE hD qX qY hq hE2]
  unfold ksgn
  by_cases hq2 : qY (y i) = 1 ∧ qY (y j) = 1
  · rcases lt_or_gt_of_ne hy with h1 | h1 <;> rcases lt_or_gt_of_ne hx with h2 | h2 <;>
      simp [h1, h2, hij, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr hij.le, hq2]
  · have hq3 : ¬(qY (y j) = 1 ∧ qY (y i) = 1) := fun h => hq2 ⟨h.2, h.1⟩
    simp [hq2, hq3]

include hN hD hE2 hq in
/-- The factors of the three glued edges. -/
theorem prod_glueFactor (hy : ∀ i j, i ≠ j → rY (y i) ≠ rY (y j))
    (hx : ∀ i j, i ≠ j → rX (x i) ≠ rX (x j)) :
    ∏ i : Fin 3, ∏ j : Fin 3, glueFactor R rX rY N x y πD πE qX qY i j =
      ksgn R (qY (y 0)) (qY (y 1)) * ksgn R (qY (y 0)) (qY (y 2)) *
        ksgn R (qY (y 1)) (qY (y 2)) := by
  have h01 := glueFactor_mul_swap (R := R) rX rY N hN x y πD πE hD qX qY hq hE2
    (i := 0) (j := 1) (by decide) (hy 0 1 (by decide)) (hx 0 1 (by decide))
  have h02 := glueFactor_mul_swap (R := R) rX rY N hN x y πD πE hD qX qY hq hE2
    (i := 0) (j := 2) (by decide) (hy 0 2 (by decide)) (hx 0 2 (by decide))
  have h12 := glueFactor_mul_swap (R := R) rX rY N hN x y πD πE hD qX qY hq hE2
    (i := 1) (j := 2) (by decide) (hy 1 2 (by decide)) (hx 1 2 (by decide))
  simp only [Fin.prod_univ_three, glueFactor_self rX rY N hN x y πD πE hD qX qY hq hE2]
  rw [← h01, ← h02, ← h12]
  ring

include hN hD hE hq hE2 in
/-- **The sign of a glued matching.** The sign of the crossings of odd edges in the matching glued
from two matchings is the product of the signs of the two matchings and the Koszul sign of
reversing the order of the three points at which they are glued. -/
theorem crossSign_glue [Fintype X] [Fintype Y]
    (hE' : ∀ a i, πE (Sum.inl a) = Sum.inr i → a = y i)
    (hy : ∀ i j, i ≠ j → rY (y i) ≠ rY (y j)) (hx : ∀ i j, i ≠ j → rX (x i) ≠ rX (x j)) :
    crossSign R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) =
      crossSign R (rowD rX) πD (Sum.elim (qX ∘ x) qX) *
        crossSign R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) *
        (ksgn R (qY (y 0)) (qY (y 1)) * ksgn R (qY (y 0)) (qY (y 2)) *
          ksgn R (qY (y 1)) (qY (y 2))) := by
  have hyinj : Function.Injective y := fun i j h => by
    have h1 := hE2 i
    rw [h, hE2 j] at h1
    exact (Sum.inr_injective h1).symm
  have hrange : ∀ a : Y, a ∉ Set.range y → ∃ a', πE (Sum.inl a) = Sum.inl a' := by
    intro a ha
    rcases hπ : πE (Sum.inl a) with a' | i
    · exact ⟨a', rfl⟩
    · exact absurd ⟨i, (hE' a i hπ).symm⟩ ha
  -- the blocks of the glued matching
  have hXY : ∏ a : X, ∏ b : Y, crossFactor R (rowG rY rX N) (glueFun πD πE x y)
      (Sum.elim qY qX) (Sum.inr a) (Sum.inl b) = 1 :=
    Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ =>
      crossFactor_glue_inr_inl rX rY N hN x y πD πE qX qY a b
  have hXX : ∏ a : X, ∏ b : X, crossFactor R (rowG rY rX N) (glueFun πD πE x y)
      (Sum.elim qY qX) (Sum.inr a) (Sum.inr b) =
      ∏ a : X, ∏ b : X, crossFactor R (rowD rX) πD (Sum.elim (qX ∘ x) qX) (Sum.inr a)
        (Sum.inr b) :=
    Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ =>
      crossFactor_glue_inr_inr rX rY N hN x y πD πE qX qY a b
  have hYX : ∏ a : Y, ∏ b : X, crossFactor R (rowG rY rX N) (glueFun πD πE x y)
      (Sum.elim qY qX) (Sum.inl a) (Sum.inr b) =
      ∏ i : Fin 3, ∏ b : X, crossFactor R (rowD rX) πD (Sum.elim (qX ∘ x) qX) (Sum.inl i)
        (Sum.inr b) := by
    symm
    refine Fintype.prod_of_injective y hyinj _ _ ?_ ?_
    · intro a ha
      obtain ⟨a', ha'⟩ := hrange a ha
      exact Finset.prod_eq_one fun b _ =>
        crossFactor_glue_inl_inr_of_inl rX rY N hN x y πD πE qX qY a b ha'
    · intro i
      exact Finset.prod_congr rfl fun b _ =>
        (crossFactor_glue_inl_inr_of_inr rX rY N hN x y πD πE hD qX qY hq i b (hE2 i)).symm
  have hYY : ∏ a : Y, ∏ b : Y, crossFactor R (rowG rY rX N) (glueFun πD πE x y)
      (Sum.elim qY qX) (Sum.inl a) (Sum.inl b) =
      (∏ a : Y, ∏ b : Y, crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inl a)
        (Sum.inl b)) *
      ∏ i : Fin 3, ∏ j : Fin 3,
        (crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inl (y i))
            (Sum.inl (y j)) *
          crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inl (y i))
            (Sum.inl (y j))) := by
    have h1 : ∏ i : Fin 3, ∏ j : Fin 3,
        (crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inl (y i))
            (Sum.inl (y j)) *
          crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inl (y i))
            (Sum.inl (y j))) =
        ∏ a : Y, ∏ b : Y,
          (crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inl a)
              (Sum.inl b) *
            crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inl a) (Sum.inl b)) := by
      refine Fintype.prod_of_injective y hyinj _ _ ?_ ?_
      · intro a ha
        refine Finset.prod_eq_one fun b _ => ?_
        rw [crossFactor_glue_inl_inl rX rY N hN x y πD πE qX qY a b (Or.inl (hrange a ha)),
          crossFactor_mul_self]
      · intro i
        refine Fintype.prod_of_injective y hyinj _ _ ?_ (fun j => rfl)
        intro b hb
        rw [crossFactor_glue_inl_inl rX rY N hN x y πD πE qX qY (y i) b
          (Or.inr (hrange b hb)), crossFactor_mul_self]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [mul_comm (crossFactor R (rowG rY rX N) _ _ _ _), ← mul_assoc, crossFactor_mul_self,
      one_mul]
  -- the blocks of the two matchings before the gluing
  have hDXi : ∏ a : X, ∏ j : Fin 3, crossFactor R (rowD rX) πD (Sum.elim (qX ∘ x) qX)
      (Sum.inr a) (Sum.inl j) = 1 :=
    Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun j _ =>
      crossFactor_rowD_inr_inl rX x πD qX a j
  have hEiY : ∏ i : Fin 3, ∏ b : Y, crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y))
      (Sum.inr i) (Sum.inl b) = 1 :=
    Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun b _ =>
      crossFactor_rowE_inr_inl rY N hN y πE qY i b
  have hEii : ∏ i : Fin 3, ∏ j : Fin 3, crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y))
      (Sum.inr i) (Sum.inr j) = 1 :=
    Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
      crossFactor_rowE_inr_inr rY N hN y πE hE qY i j
  have hEYi : ∏ a : Y, ∏ j : Fin 3, crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y))
      (Sum.inl a) (Sum.inr j) = 1 :=
    Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun j _ =>
      crossFactor_rowE_inl_inr rY N hN y πE hE qY a j
  -- the three glued edges
  have hκ := prod_glueFactor (R := R) rX rY N hN x y πD πE hD qX qY hq hE2 hy hx
  have hGE : ∏ i : Fin 3, ∏ j : Fin 3,
      (crossFactor R (rowG rY rX N) (glueFun πD πE x y) (Sum.elim qY qX) (Sum.inl (y i))
          (Sum.inl (y j)) *
        crossFactor R (rowE rY N) πE (Sum.elim qY (qY ∘ y)) (Sum.inl (y i))
          (Sum.inl (y j))) =
      (∏ i : Fin 3, ∏ j : Fin 3, crossFactor R (rowD rX) πD (Sum.elim (qX ∘ x) qX) (Sum.inl i)
        (Sum.inl j)) *
      (ksgn R (qY (y 0)) (qY (y 1)) * ksgn R (qY (y 0)) (qY (y 2)) *
        ksgn R (qY (y 1)) (qY (y 2))) := by
    rw [← hκ, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold glueFactor
    rw [mul_comm (crossFactor R (rowD rX) _ _ _ _), mul_assoc, crossFactor_mul_self, mul_one]
  rw [crossSign_eq_prod_crossFactor, crossSign_eq_prod_crossFactor,
    crossSign_eq_prod_crossFactor]
  simp only [Fintype.prod_sum_type, Finset.prod_mul_distrib]
  rw [hXY, hXX, hYX, hYY, hGE, hDXi, hEiY, hEii, hEYi]
  ring

end GlueSign

section GlueWeight

variable {R : Type*} [CommRing R] {ι : Type*} {X Y : Type*}
  (p : ι → ZMod 2) (Ω : ι → ι → R)
  (rX : X → ℕ) (rY : Y → ℕ) (N : ℕ) (x : Fin 3 → X) (y : Fin 3 → Y)
  (πD : Equiv.Perm (Fin 3 ⊕ X)) (πE : Equiv.Perm (Y ⊕ Fin 3)) (πG : Equiv.Perm (Y ⊕ X))

/-- The weight of the edges of a matching of `Y` and three points that do not end at one of the
three points, with the sign of the crossings of all its odd edges; the three points carry the
degrees of the points of `Y` they are matched with. -/
def innerWeight [Fintype Y] (lY : Y → ι) : R :=
  crossSign R (rowE rY N) πE (Sum.elim (fun a => p (lY a)) (fun i => p (lY (y i)))) *
    ∏ a : Y, match πE (Sum.inl a) with
      | Sum.inl a' => if rY a < rY a' then Ω (lY a) (lY a') else 1
      | Sum.inr _ => 1

variable (hN : ∀ a, rY a < N) (hrX : Function.Injective rX) (hrY : Function.Injective rY)
  (hD : ∀ i, πD (Sum.inl i) = Sum.inr (x i)) (hE : ∀ i, πE (Sum.inr i) = Sum.inl (y i))
  (hπD : ∀ z, πD (πD z) = z) (hπD' : ∀ z, πD z ≠ z)
  (hπE : ∀ z, πE (πE z) = z) (hπE' : ∀ z, πE z ≠ z)
  (hπG : ∀ z, πG (πG z) = z) (hπG' : ∀ z, πG z ≠ z)
  (hG : ∀ z, πG z = glueFun πD πE x y z)
  (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0)

include hrX in
theorem rowD_injective : Function.Injective (rowD rX) := by
  rintro (i | a) (j | b) h <;> simp only [rowD, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := i.is_lt
    omega
  · have := j.is_lt
    omega
  · exact congrArg Sum.inr (hrX (by omega))

include hN hrY in
theorem rowE_injective : Function.Injective (rowE rY N) := by
  rintro (a | i) (b | j) h <;> simp only [rowE, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (hrY h)
  · have := hN a
    omega
  · have := hN b
    omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

include hN hrX hrY in
theorem rowG_injective : Function.Injective (rowG rY rX N) := by
  rintro (a | a) (b | b) h <;> simp only [rowG, Sum.elim_inl, Sum.elim_inr] at h
  · exact congrArg Sum.inl (hrY h)
  · have := hN a
    omega
  · have := hN b
    omega
  · exact congrArg Sum.inr (hrX (by omega))

include hE hπE in
theorem pair_inl_y (i : Fin 3) : πE (Sum.inl (y i)) = Sum.inr i := by
  rw [← hE i, hπE]

include hE hπE in
theorem eq_y_of_pair (a : Y) (i : Fin 3) (h : πE (Sum.inl a) = Sum.inr i) : a = y i := by
  have h1 := hπE (Sum.inl a)
  rw [h, hE i] at h1
  exact (Sum.inl_injective h1).symm

include hE hπE in
theorem y_injective : Function.Injective y := fun i j h => by
  have h1 := pair_inl_y y πE hE hπE i
  rw [h, pair_inl_y y πE hE hπE j] at h1
  exact (Sum.inr_injective h1).symm

include hD in
theorem x_injective : Function.Injective x := fun i j h => by
  have h1 := hD i
  rw [h, ← hD j] at h1
  exact Sum.inl_injective (πD.injective h1)

include hN hE hπE hG in
/-- The product of the coefficients over the edges of the glued matching. -/
theorem prod_glue [Fintype X] [Fintype Y] (lX : X → ι) (lY : Y → ι) :
    (∏ z : Y ⊕ X, if rowG rY rX N z < rowG rY rX N (πG z) then
        Ω (Sum.elim lY lX z) (Sum.elim lY lX (πG z)) else 1) =
      (∏ a : Y, match πE (Sum.inl a) with
        | Sum.inl a' => if rY a < rY a' then Ω (lY a) (lY a') else 1
        | Sum.inr _ => 1) *
      (∏ i : Fin 3, Ω (lY (y i)) (lX (x i))) *
      ∏ b : X, match πD (Sum.inr b) with
        | Sum.inr b' => if rX b < rX b' then Ω (lX b) (lX b') else 1
        | Sum.inl _ => 1 := by
  rw [Fintype.prod_sum_type]
  congr 1
  · have h1 : ∏ i : Fin 3, Ω (lY (y i)) (lX (x i)) =
        ∏ a : Y, match πE (Sum.inl a) with
          | Sum.inl _ => 1
          | Sum.inr i => Ω (lY a) (lX (x i)) := by
      refine Fintype.prod_of_injective y (y_injective y πE hE hπE) _ _ ?_ ?_
      · intro a ha
        rcases hπ : πE (Sum.inl a) with a' | i
        · rfl
        · exact absurd ⟨i, (eq_y_of_pair y πE hE hπE a i hπ).symm⟩ ha
      · intro i
        simp only [pair_inl_y y πE hE hπE i]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rcases hπ : πE (Sum.inl a) with a' | i
    · simp only [hG, glueFun, hπ, rowG, Sum.elim_inl, mul_one]
    · have h2 : rY a < N + rX (x i) := by
        have := hN a
        omega
      simp only [hG, glueFun, hπ, rowG, Sum.elim_inl, Sum.elim_inr, h2, if_true, one_mul]
  · refine Finset.prod_congr rfl fun b _ => ?_
    rcases hπ : πD (Sum.inr b) with i | b'
    · have h2 : ¬(N + rX b < rY (y i)) := by
        have := hN (y i)
        omega
      simp only [hG, glueFun, hπ, rowG, Sum.elim_inl, Sum.elim_inr, h2, if_false]
    · simp only [hG, glueFun, hπ, rowG, Sum.elim_inr, Nat.add_lt_add_iff_left]

include hD in
/-- The product of the coefficients over the edges of the matching of three points and `X`. -/
theorem prod_rowD [Fintype X] (lX : X → ι) (e : Fin 3 → ι) :
    (∏ z : Fin 3 ⊕ X, if rowD rX z < rowD rX (πD z) then
        Ω (Sum.elim e lX z) (Sum.elim e lX (πD z)) else 1) =
      (∏ i : Fin 3, Ω (e i) (lX (x i))) *
      ∏ b : X, match πD (Sum.inr b) with
        | Sum.inr b' => if rX b < rX b' then Ω (lX b) (lX b') else 1
        | Sum.inl _ => 1 := by
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have h2 : (i : ℕ) < 3 + rX (x i) := by
      have := i.is_lt
      omega
    simp only [hD, rowD, Sum.elim_inl, Sum.elim_inr, h2, if_true]
  · refine Finset.prod_congr rfl fun b _ => ?_
    rcases hπ : πD (Sum.inr b) with i | b'
    · have h2 : ¬(3 + rX b < (i : ℕ)) := by
        have := i.is_lt
        omega
      simp only [rowD, Sum.elim_inl, Sum.elim_inr, h2, if_false]
    · simp only [rowD, Sum.elim_inr, Nat.add_lt_add_iff_left]

include hN hE hπE in
/-- The product of the coefficients over the edges of the matching of `Y` and three points. -/
theorem prod_rowE [Fintype Y] (lY : Y → ι) (c : Fin 3 → ι) :
    (∏ z : Y ⊕ Fin 3, if rowE rY N z < rowE rY N (πE z) then
        Ω (Sum.elim lY c z) (Sum.elim lY c (πE z)) else 1) =
      (∏ a : Y, match πE (Sum.inl a) with
        | Sum.inl a' => if rY a < rY a' then Ω (lY a) (lY a') else 1
        | Sum.inr _ => 1) *
      ∏ i : Fin 3, Ω (lY (y i)) (c i) := by
  rw [Fintype.prod_sum_type]
  have h0 : ∏ i : Fin 3, (if rowE rY N (Sum.inr i) < rowE rY N (πE (Sum.inr i)) then
      Ω (Sum.elim lY c (Sum.inr i)) (Sum.elim lY c (πE (Sum.inr i))) else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have h2 : ¬(N + (i : ℕ) < rY (y i)) := by
      have := hN (y i)
      omega
    simp only [hE, rowE, Sum.elim_inl, Sum.elim_inr, h2, if_false]
  rw [h0, mul_one]
  have h1 : ∏ i : Fin 3, Ω (lY (y i)) (c i) =
      ∏ a : Y, match πE (Sum.inl a) with
        | Sum.inl _ => 1
        | Sum.inr i => Ω (lY a) (c i) := by
    refine Fintype.prod_of_injective y (y_injective y πE hE hπE) _ _ ?_ ?_
    · intro a ha
      rcases hπ : πE (Sum.inl a) with a' | i
      · rfl
      · exact absurd ⟨i, (eq_y_of_pair y πE hE hπE a i hπ).symm⟩ ha
    · intro i
      simp only [pair_inl_y y πE hE hπE i]
  rw [h1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rcases hπ : πE (Sum.inl a) with a' | i
  · simp only [rowE, Sum.elim_inl, mul_one]
    rfl
  · have h2 : rY a < N + (i : ℕ) := by
      have := hN a
      omega
    simp only [rowE, Sum.elim_inl, Sum.elim_inr, h2, if_true, one_mul]

include hN hrY hE hπE hπE' hΩ0 in
/-- The weight of a labelling of a matching of `Y` and three points: the labels of the three
points enter only through the coefficients of their edges. -/
theorem edgeWeight_rowE [Fintype Y] (lY : Y → ι) (c : Fin 3 → ι) :
    edgeWeight p Ω (rowE rY N) πE (Sum.elim lY c) =
      innerWeight p Ω rY N y πE lY * ∏ i : Fin 3, Ω (lY (y i)) (c i) := by
  rw [edgeWeight_eq_crossSign_mul (rowE_injective rY N hN hrY) πE hπE hπE' p Ω hΩ0,
    prod_rowE Ω rY N y πE hN hE hπE, innerWeight]
  by_cases hq : ∀ i, p (c i) = p (lY (y i))
  · have h1 : (fun z => p (Sum.elim lY c z)) =
        Sum.elim (fun a => p (lY a)) (fun i => p (lY (y i))) := by
      funext z
      rcases z with a | i
      · rfl
      · exact hq i
    rw [h1, mul_assoc]
  · obtain ⟨i, hi⟩ := not_forall.mp hq
    have h0 : ∏ i : Fin 3, Ω (lY (y i)) (c i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hΩ0 _ _ (Ne.symm hi))
    rw [h0, mul_zero, mul_zero, mul_zero]

include hN hrX hrY hD hE hπD hπD' hπE hπG hπG' hG hΩ0 in
/-- **The weight of a glued matching.** The weight of a labelling of the matching glued from a
matching of three points and `X` and a matching of `Y` and three points is the weight of the
labelling of the first matching in which the three points carry the labels of the points of `Y`
they are glued to, times the weight of the inner edges of the second matching, times the Koszul
sign of reversing the order of the three points. -/
theorem edgeWeight_glue [Fintype X] [Fintype Y] (lX : X → ι) (lY : Y → ι) :
    edgeWeight p Ω (rowG rY rX N) πG (Sum.elim lY lX) =
      (ksgn R (p (lY (y 0))) (p (lY (y 1))) * ksgn R (p (lY (y 0))) (p (lY (y 2))) *
          ksgn R (p (lY (y 1))) (p (lY (y 2)))) *
        edgeWeight p Ω (rowD rX) πD (Sum.elim (fun i => lY (y i)) lX) *
        innerWeight p Ω rY N y πE lY := by
  rw [edgeWeight_eq_crossSign_mul (rowG_injective rX rY N hN hrX hrY) πG hπG hπG' p Ω hΩ0,
    edgeWeight_eq_crossSign_mul (rowD_injective rX hrX) πD hπD hπD' p Ω hΩ0,
    prod_glue Ω rX rY N x y πD πE πG hN hE hπE hG, prod_rowD Ω rX x πD hD, innerWeight]
  by_cases hq : ∀ i, p (lX (x i)) = p (lY (y i))
  · have h1 : (fun z => p (Sum.elim lY lX z)) =
        Sum.elim (fun a => p (lY a)) (fun b => p (lX b)) := by
      funext z
      rcases z with a | b <;> rfl
    have h2 : (fun z => p (Sum.elim (fun i => lY (y i)) lX z)) =
        Sum.elim ((fun b => p (lX b)) ∘ x) (fun b => p (lX b)) := by
      funext z
      rcases z with i | b
      · exact (hq i).symm
      · rfl
    have h3 : (⇑πG : Y ⊕ X → Y ⊕ X) = glueFun (⇑πD) (⇑πE) x y := funext hG
    rw [h1, h2, h3, crossSign_glue rX rY N hN x y (⇑πD) (⇑πE) hD hE (fun b => p (lX b))
      (fun a => p (lY a)) hq (pair_inl_y y πE hE hπE) (eq_y_of_pair y πE hE hπE)
      (fun i j hij h => hij (y_injective y πE hE hπE (hrY h)))
      (fun i j hij h => hij (x_injective x πD hD (hrX h)))]
    have h4 : (fun a => p (lY a)) ∘ y = fun i => p (lY (y i)) := rfl
    rw [h4]
    ring
  · obtain ⟨i, hi⟩ := not_forall.mp hq
    have h0 : ∏ i : Fin 3, Ω (lY (y i)) (lX (x i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hΩ0 _ _ (Ne.symm hi))
    rw [h0]
    ring

end GlueWeight

end Diagram

end Jacobi
