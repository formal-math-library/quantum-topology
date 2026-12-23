/-
Lemmas only: a copy of the development in Detection/Balance/StarCycle
over the quick check of stars.
-/
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Star.Sound
import Canon.Lemmas.FloerLinks.Detection.Lattice.Acute
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Free vertices on closed surfaces

Let a set of cubes be closed under the steps across squares off a signed set of squares, and at
each vertex let the star be of one of the kinds checked in `Star.table_eq_true`.  Then the sides
in the set of the chosen free squares, over all vertices, are evenly many: the weights of the
stars sum to twice the mixed edges, which are evenly many as every vertex is on evenly many, and
the counts of cubes, free squares and free edges at the vertices are even.

## Main results

* `FurtherTheory.GrigsbyNi.Star.even_sum_sidesIn`
-/

open Grid.Cubical Finset

namespace FurtherTheory.GrigsbyNi.Star

open FloerLinks

/-- The octant of a number. -/
def octant (o : ℕ) : Lattice.Octant := (o.testBit 2, o.testBit 1, o.testBit 0)

/-- The plane of the numbered square. -/
def planeOf (i : ℕ) : Plane := if 8 ≤ i then .yz else if i % 2 = 0 then .xz else .xy

/-- The cube at a vertex in the numbered octant. -/
def starCube (v : Vertex) (o : ℕ) : Vertex := Lattice.octantCube v (octant o)

/-- The numbered square at a vertex. -/
def starSquare (v : Vertex) (i : ℕ) : Square :=
  Lattice.octantFace v (octant (sides.getD i (0, 0, 0)).2.1) (planeOf i)

/-- The sides of a numbered square at a vertex are its two cubes. -/
theorem cubeOn_starSquare (v : Vertex) :
    ∀ s ∈ sides, (starSquare v s.1).cubeOn false = starCube v s.2.1 ∧
      (starSquare v s.1).cubeOn true = starCube v s.2.2 := by
  intro s hs
  obtain ⟨x, y, z⟩ := v
  fin_cases hs <;>
    simp [starSquare, starCube, planeOf, octant, sides, Lattice.octantFace, Lattice.octantCube,
      Square.cubeOn, Plane.normal, Nat.testBit, Nat.shiftRight_eq_div_pow]

variable (X : Finset Square) (neg : Square → Bool) (C : Finset Vertex)

/-- The squares present at a vertex, as a mask. -/
def presentAt (v : Vertex) : ℕ := maskBelow 12 fun i => decide (starSquare v i ∈ X)

/-- The squares present at a vertex with the upper side negative, as a mask. -/
def upperAt (v : Vertex) : ℕ :=
  maskBelow 12 fun i => decide (starSquare v i ∈ X) && neg (starSquare v i)

/-- The octants at a vertex in a set of cubes, as a mask. -/
def cubesAt (v : Vertex) : ℕ := maskBelow 8 fun o => decide (starCube v o ∈ C)

variable {X neg C}

/-- A count at an octant is nonzero only next to a cube of the set. -/
theorem exists_mem_of_countIn_ne_zero {b : Bool} {v : Vertex} {o : ℕ}
    (h : countIn b (cubesAt C v) o ≠ 0) : o < 8 ∧ starCube v o ∈ C := by
  simp only [countIn, cubesAt, testBit_maskBelow, ne_eq, ite_eq_right_iff, one_ne_zero,
    Bool.and_eq_true, decide_eq_true_eq, imp_false, not_not] at h
  exact h.2

/-- Two sums equal after a translation. -/
theorem sum_translate {V : Finset Vertex} (g : Vertex → ℕ) (d : Vertex)
    (h₁ : ∀ v, g v ≠ 0 → v ∈ V) (h₂ : ∀ v, g (d.translate v) ≠ 0 → v ∈ V) :
    ∑ v ∈ V, g (d.translate v) = ∑ v ∈ V, g v := by
  refine sum_bij_ne_zero (fun v _ _ => d.translate v) (fun v _ hv => h₁ _ hv)
    (fun _ _ _ _ _ _ e => ?_) (fun w _ hw => ?_) fun _ _ _ => rfl
  · simp only [Vertex.translate, Vertex.mk.injEq] at e
    ext <;> omega
  · have e : d.translate ⟨w.x - d.x, w.y - d.y, w.z - d.z⟩ = w := by
      simp [Vertex.translate]
    exact ⟨⟨w.x - d.x, w.y - d.y, w.z - d.z⟩, h₂ _ (by rwa [e]), by rwa [e], e⟩

/-- The translation between the two edges along an axis. -/
def axisStep : ℕ → Vertex
  | 0 => ⟨1, 0, 0⟩
  | 1 => ⟨0, 1, 0⟩
  | _ => ⟨0, 0, 1⟩

/-- The edge on the lower or the upper side of a vertex along an axis. -/
def axisRound (a : ℕ) (b : Bool) : Round :=
  rounds.getD (2 * a + if b then 1 else 0) ((0, false, 0), (0, false, 0), (0, false, 0), (0, false, 0))

/-- A numbered square here is its partner at the next vertex. -/
theorem starSquare_translate (v : Vertex) :
    ∀ p ∈ [(4, 0, 0), (5, 1, 0), (6, 2, 0), (7, 3, 0), (7, 5, 1), (10, 8, 1), (3, 1, 1), (11, 9, 1),
        (11, 10, 2), (0, 2, 2), (9, 8, 2), (4, 6, 2)],
      starSquare ((axisStep p.2.2).translate v) p.2.1 = starSquare v p.1 := by
  intro p hp
  obtain ⟨x, y, z⟩ := v
  fin_cases hp <;>
    simp [starSquare, planeOf, octant, sides, axisStep, Lattice.octantFace, Vertex.translate,
      Nat.testBit, Nat.shiftRight_eq_div_pow]

/-- A numbered cube here is its partner at the next vertex. -/
theorem starCube_translate (v : Vertex) :
    ∀ p ∈ [(4, 0, 0), (5, 1, 0), (6, 2, 0), (7, 3, 0), (2, 0, 1), (3, 1, 1), (6, 4, 1), (7, 5, 1),
        (1, 0, 2), (3, 2, 2), (5, 4, 2), (7, 6, 2)],
      starCube ((axisStep p.2.2).translate v) p.2.1 = starCube v p.1 := by
  intro p hp
  obtain ⟨x, y, z⟩ := v
  fin_cases hp <;>
    simp [starCube, octant, axisStep, Lattice.octantCube, Vertex.translate, Nat.testBit,
      Nat.shiftRight_eq_div_pow]

/-- The turning of the next present square. -/
theorem turnValue_nextPresent (pres : ℕ) (u : ℕ → Bool) (a b c d : ℕ × Bool × ℕ) :
    boolOps.turnValue u (Ops.nextPresent pres a b c d) =
      if pres.testBit b.1 then boolOps.turnValue u b else if pres.testBit c.1 then
        boolOps.turnValue u c else if pres.testBit d.1 then boolOps.turnValue u d
      else boolOps.turnValue u a := by
  unfold Ops.nextPresent
  split_ifs <;> rfl

/-- The counts of the lower edge at the next vertex are those of the upper edge here. -/
theorem round_translate (v : Vertex) (a : ℕ) (ha : a < 3) :
    boolOps.cornerValues (presentAt X v) (upperAt X neg v).testBit (cubesAt C v) (axisRound a true) =
        boolOps.cornerValues (presentAt X ((axisStep a).translate v))
          (upperAt X neg ((axisStep a).translate v)).testBit (cubesAt C ((axisStep a).translate v))
          (axisRound a false) ∧
      countIn (isEmptyEdge (presentAt X v) (axisRound a true)) (cubesAt C v)
          (axisRound a true).2.2.2.2.2 =
        countIn (isEmptyEdge (presentAt X ((axisStep a).translate v)) (axisRound a false))
          (cubesAt C ((axisStep a).translate v)) (axisRound a false).2.2.2.2.2 := by
  have hs := starSquare_translate v
  have hc := starCube_translate v
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs hc
  interval_cases a <;>
    simp only [axisRound, rounds, Ops.cornerValues, Ops.cornerValue, turnValue_nextPresent,
      Nat.mul_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, Bool.false_eq_true,
      List.getD_cons_zero, List.getD_cons_succ] <;>
    simp only [Ops.turnValue, isEmptyEdge, countIn, presentAt, upperAt, cubesAt, testBit_maskBelow,
      hs, hc, ↓reduceIte, Bool.false_eq_true, Nat.reduceLT, decide_true, Bool.true_and, and_self]

/-- The counts at a vertex with their partners at a next one: cubes, then free squares. -/
theorem pairs_translate (v : Vertex) :
    (∀ o < 4, countIn true (cubesAt C v) (o + 4) =
        countIn true (cubesAt C ((axisStep 0).translate v)) o) ∧
      ∀ p ∈ [((4, 5, 7), (0, 1, 3), 0), ((6, 4, 6), (2, 0, 2), 0), ((5, 4, 5), (1, 0, 1), 0),
          ((7, 6, 7), (3, 2, 3), 0), ((10, 2, 6), (8, 0, 4), 1), ((11, 3, 7), (9, 1, 5), 1)],
        countIn (!(presentAt X v).testBit p.1.1) (cubesAt C v) p.1.2.1 =
          countIn (!(presentAt X ((axisStep p.2.2).translate v)).testBit p.2.1.1)
            (cubesAt C ((axisStep p.2.2).translate v)) p.2.1.2.1 := by
  have hs := starSquare_translate v
  have hc := starCube_translate v
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs hc
  refine ⟨fun o ho => ?_, fun p hp => ?_⟩
  · interval_cases o <;>
      simp only [countIn, cubesAt, testBit_maskBelow, hc, Nat.reduceAdd, Nat.reduceLT]
  · fin_cases hp <;>
      simp only [countIn, presentAt, cubesAt, testBit_maskBelow, hs, hc, Nat.reduceLT]

/-- The mask of a closed set of cubes is closed under the absent squares. -/
theorem isClosedUnder_cubesAt (hC : ∀ s ∉ X, (s.cubeOn true ∈ C ↔ s.cubeOn false ∈ C))
    (v : Vertex) : IsClosedUnder (presentAt X v) (cubesAt C v) := by
  intro s hs hp
  obtain ⟨h₁, h₂⟩ := cubeOn_starSquare v s hs
  have hlt : s.1 < 12 ∧ s.2.1 < 8 ∧ s.2.2 < 8 := by fin_cases hs <;> simp
  have hX : starSquare v s.1 ∉ X := by simpa [presentAt, testBit_maskBelow, hlt.1] using hp
  have e := hC _ hX
  rw [h₁, h₂] at e
  simp only [cubesAt, testBit_maskBelow, hlt.2.1, hlt.2.2, decide_true, Bool.true_and,
    decide_eq_decide]
  exact e.symm

/-- **Evenly many free vertices.**  Let every vertex have valid edges and be of one of three
kinds: without squares, on two edges of the curve with no sector shown one sign, or off the curve
with a chosen free square.  Then the sides in a closed set of cubes of the chosen squares are
evenly many. -/
theorem even_sum_sidesIn (hC : ∀ s ∉ X, (s.cubeOn true ∈ C ↔ s.cubeOn false ∈ C))
    (r : Vertex → Option (ℕ × ℕ × ℕ))
    (hval : ∀ v, hasValence (presentAt X v) = true)
    (hvalid : ∀ v, ∀ rd ∈ rounds,
      boolOps.validValue (presentAt X v) (upperAt X neg v).testBit rd = true)
    (hnone : ∀ v, r v = none → presentAt X v = 0 ∨
      (curveEdges (presentAt X v) (upperAt X neg v).testBit = 2 ∧ ∀ o < 8,
        boolOps.oneValue (presentAt X v) (upperAt X neg v).testBit (sector (presentAt X v) o) = false))
    (hsome : ∀ v s, r v = some s → curveEdges (presentAt X v) (upperAt X neg v).testBit = 0 ∧
      s ∈ sides ∧ boolOps.freeValue (presentAt X v) (upperAt X neg v).testBit s = true)
    {V : Finset Vertex} (hV : ∀ v, (∃ o < 8, starCube v o ∈ C) → v ∈ V) :
    Even (∑ v ∈ V, (r v).elim 0 (sidesIn (cubesAt C v))) := by
  let σ : Vertex → ℕ := fun v => (r v).elim 0 (sidesIn (cubesAt C v))
  let M : ℕ → Bool → Vertex → ℕ := fun a b v =>
    (boolOps.cornerValues (presentAt X v) (upperAt X neg v).testBit (cubesAt C v)
      (axisRound a b)).countP id
  let E : ℕ → Bool → Vertex → ℕ := fun a b v =>
    countIn (isEmptyEdge (presentAt X v) (axisRound a b)) (cubesAt C v) (axisRound a b).2.2.2.2.2
  let O : ℕ → Vertex → ℕ := fun o v => countIn true (cubesAt C v) o
  let F : ℕ × ℕ × ℕ → Vertex → ℕ := fun s v =>
    countIn (!(presentAt X v).testBit s.1) (cubesAt C v) s.2.1
  have hw : ∀ v, (weight (presentAt X v) (upperAt X neg v).testBit (cubesAt C v) + 2 * σ v) % 4 = 0 := by
    intro v
    obtain ⟨h₀, h₂, h₁⟩ := weight_mod_four (fun i => decide (starSquare v i ∈ X))
      (fun i => decide (starSquare v i ∈ X) && neg (starSquare v i))
      (hval v) (hvalid v) (h := fun o => decide (starCube v o ∈ C))
      (isClosedUnder_cubesAt hC v)
    cases hr : r v with
    | none =>
      simp only [σ, hr, Option.elim_none, mul_zero, add_zero]
      rcases hnone v hr with h | ⟨h, h'⟩
      exacts [h₀ h, h₂ h h']
    | some s =>
      simp only [σ, hr, Option.elim_some]
      exact h₁ (hsome v s hr).1 s (hsome v s hr).2.1 (hsome v s hr).2.2
  have hsplit : ∀ v, weight (presentAt X v) (upperAt X neg v).testBit (cubesAt C v) =
      M 0 false v + M 0 true v + M 1 false v + M 1 true v + M 2 false v + M 2 true v +
      2 * (O 0 v + O (0 + 4) v + (O 1 v + O (1 + 4) v) + (O 2 v + O (2 + 4) v) +
        (O 3 v + O (3 + 4) v) +
        (F (0, 1, 3) v + F (4, 5, 7) v + (F (2, 0, 2) v + F (6, 4, 6) v) +
          (F (1, 0, 1) v + F (5, 4, 5) v) + (F (3, 2, 3) v + F (7, 6, 7) v) +
          (F (8, 0, 4) v + F (10, 2, 6) v) + (F (9, 1, 5) v + F (11, 3, 7) v)) +
        (E 0 false v + E 0 true v + (E 1 false v + E 1 true v) + (E 2 false v + E 2 true v))) := by
    intro v
    simp [weight, fixedPart, M, E, O, F, axisRound, rounds, sides, List.range_succ, List.countP_append]
    ring
  -- each pair of partners has equal totals
  have hsupp : ∀ {b : Bool} {v : Vertex} {o : ℕ}, countIn b (cubesAt C v) o ≠ 0 → v ∈ V :=
    fun h => hV _ ⟨_, exists_mem_of_countIn_ne_zero h⟩
  have hMsupp : ∀ a b v, M a b v ≠ 0 → v ∈ V := by
    intro a b v h
    by_contra hv
    apply h
    have hz : ∀ o, (cubesAt C v).testBit o = false := fun o => by
      simp only [cubesAt, testBit_maskBelow]
      by_cases ho : o < 8
      · have hn : starCube v o ∉ C := fun hc => hv (hV v ⟨o, ho, hc⟩)
        simp [hn]
      · simp [ho]
    simp only [M]
    obtain ⟨p, q, s, t⟩ := axisRound a b
    simp [Ops.cornerValues, Ops.cornerValue, hz, Ops.bot, boolOps]
  have pair : ∀ (lo hi : Vertex → ℕ) (d : Vertex), (∀ v, lo v ≠ 0 → v ∈ V) →
      (∀ v, hi v ≠ 0 → v ∈ V) → (∀ v, hi v = lo (d.translate v)) →
        ∑ v ∈ V, hi v = ∑ v ∈ V, lo v := by
    intro lo hi d h₁ h₂ he
    rw [sum_congr rfl fun v _ => he v]
    exact sum_translate lo d h₁ fun v h => h₂ v (he v ▸ h)
  have hO : ∀ o < 4, ∑ v ∈ V, O (o + 4) v = ∑ v ∈ V, O o v := fun o ho =>
    pair _ _ (axisStep 0) (fun _ => hsupp) (fun _ => hsupp) fun v => (pairs_translate (X := X) v).1 o ho
  have hF : ∀ p ∈ [((4, 5, 7), (0, 1, 3), 0), ((6, 4, 6), (2, 0, 2), 0), ((5, 4, 5), (1, 0, 1), 0),
      ((7, 6, 7), (3, 2, 3), 0), ((10, 2, 6), (8, 0, 4), 1), ((11, 3, 7), (9, 1, 5), 1)],
      ∑ v ∈ V, F p.1 v = ∑ v ∈ V, F p.2.1 v := fun p hp =>
    pair _ _ (axisStep p.2.2) (fun _ => hsupp) (fun _ => hsupp) fun v => (pairs_translate (X := X) v).2 p hp
  have hM : ∀ a < 3, ∑ v ∈ V, M a true v = ∑ v ∈ V, M a false v := fun a ha =>
    pair _ _ (axisStep a) (hMsupp a _) (hMsupp a _) fun v =>
      congrArg (List.countP id) (round_translate (X := X) (neg := neg) (C := C) v a ha).1
  have hE : ∀ a < 3, ∑ v ∈ V, E a true v = ∑ v ∈ V, E a false v := fun a ha =>
    pair _ _ (axisStep a) (fun _ => hsupp) (fun _ => hsupp) fun v => (round_translate (X := X) (neg := neg) (C := C) v a ha).2
  set T := ∑ v ∈ V, (M 0 false v + M 1 false v + M 2 false v) with hT
  -- the mixed edges are evenly many, seen from their ends of even level
  have hTeven : Even T := by
    let W : Vertex → ℕ := fun v => if v.level % 2 = 0 then 1 else 0
    have hodd : ∀ a < 3, ∑ v ∈ V, W v * M a true v = ∑ v ∈ V, (1 - W v) * M a false v := by
      intro a ha
      refine pair _ _ (axisStep a) (fun v h => hMsupp a _ v (right_ne_zero_of_mul h))
        (fun v h => hMsupp a _ v (right_ne_zero_of_mul h)) fun v => ?_
      have e := congrArg (List.countP id) (round_translate (X := X) (neg := neg) (C := C) v a ha).1
      have hl : ((axisStep a).translate v).level = v.level + 1 := by
        interval_cases a <;> simp [axisStep, Vertex.translate, Vertex.level] <;> ring
      simp only [M, e, W, hl]
      congr 1
      split_ifs <;> omega
    have e : T = ∑ v ∈ V, W v *
        (M 0 false v + M 0 true v + M 1 false v + M 1 true v + M 2 false v + M 2 true v) := by
      have hW : ∀ a v, M a false v = W v * M a false v + (1 - W v) * M a false v := fun a v => by
        simp only [W]
        split_ifs <;> simp
      simp only [hT, mul_add, sum_add_distrib, hodd 0 (by norm_num), hodd 1 (by norm_num),
        hodd 2 (by norm_num)]
      rw [sum_congr rfl fun v _ => hW 0 v, sum_congr rfl fun v _ => hW 1 v,
        sum_congr rfl fun v _ => hW 2 v, sum_add_distrib, sum_add_distrib, sum_add_distrib]
      ring
    rw [e]
    refine even_iff_two_dvd.2 (Finset.dvd_sum fun v _ => even_iff_two_dvd.1 (Even.mul_left ?_ _))
    have h := hw v
    rw [hsplit] at h
    rw [Nat.even_iff]
    omega
  have htot : 4 ∣ ∑ v ∈ V, (weight (presentAt X v) (upperAt X neg v).testBit (cubesAt C v) + 2 * σ v) :=
    Finset.dvd_sum fun v _ => Nat.dvd_of_mod_eq_zero (hw v)
  simp only [hsplit, sum_add_distrib, ← mul_sum] at htot
  simp only [hM 0 (by norm_num), hM 1 (by norm_num), hM 2 (by norm_num), hE 0 (by norm_num),
    hE 1 (by norm_num), hE 2 (by norm_num), hO 0 (by norm_num), hO 1 (by norm_num),
    hO 2 (by norm_num), hO 3 (by norm_num), hF ((4, 5, 7), (0, 1, 3), 0) (by simp),
    hF ((6, 4, 6), (2, 0, 2), 0) (by simp), hF ((5, 4, 5), (1, 0, 1), 0) (by simp),
    hF ((7, 6, 7), (3, 2, 3), 0) (by simp), hF ((10, 2, 6), (8, 0, 4), 1) (by simp),
    hF ((11, 3, 7), (9, 1, 5), 1) (by simp)] at htot
  simp only [hT, sum_add_distrib] at hTeven
  rw [Nat.even_iff] at hTeven ⊢
  simp only [σ] at htot ⊢
  omega

end FurtherTheory.GrigsbyNi.Star
