/-
The complex of the genus one diagram of the lens spaces `L(p, q)`.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.HeegaardFloer.Codes
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The code of the lens space `L(p, q)` with `p` squares

The code `lensEdge p α`, `α` a unit modulo `p`, describes the diagram of genus one of a lens
space: a meridian of each of the two solid tori, crossing `p` times and cutting the torus into
`p` squares. The squares are numbered by `ZMod p` through `squareIndex`, and the basepoint is
taken in the square `0`. Then no domain joins two different generators and the only periodic
domain is zero, so the differential vanishes and the homology of the complex has dimension `p`.

## Main results

* `HeegaardFloer.hasBigonSquareFaces_squareBase`, `HeegaardFloer.isAdmissibleCode_squareBase`.
* `HeegaardFloer.hatDifferential_squareBase`, `HeegaardFloer.finrank_hatHomology_squareBase`.
-/

namespace HeegaardFloer

variable {p : ℕ} [NeZero p]

/-- The number modulo `p` of a crossing of the diagram. -/
def crossingIndex (k : Fin p) : ZMod p := (k.val : ZMod p)

omit [NeZero p] in
/-- Different crossings have different numbers. -/
theorem crossingIndex_injective : Function.Injective (crossingIndex (p := p)) := by
  intro a b h
  have h2 := congrArg ZMod.val h
  rw [crossingIndex, crossingIndex, ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at h2
  exact Fin.ext h2

/-- Every residue is the number of a crossing. -/
theorem crossingIndex_surjective : Function.Surjective (crossingIndex (p := p)) := fun r =>
  ⟨⟨r.val, r.val_lt⟩, ZMod.natCast_zmod_val r⟩

omit [NeZero p] in
/-- The number of a sum of crossings is the sum of the numbers. -/
theorem crossingIndex_add (a b : Fin p) :
    crossingIndex (a + b) = crossingIndex a + crossingIndex b := by
  simp [crossingIndex, Fin.val_add]

/-- The number of the crossing `0` is `0`. -/
theorem crossingIndex_zero : crossingIndex (0 : Fin p) = 0 := by simp [crossingIndex]

/-- The number of the crossing `1` is `1`. -/
theorem crossingIndex_one : crossingIndex (1 : Fin p) = 1 := by
  simp [crossingIndex]

/-- The number of the crossing `-a` is the opposite of the number of `a`. -/
theorem crossingIndex_neg (a : Fin p) : crossingIndex (-a) = -crossingIndex a := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← crossingIndex_add, neg_add_cancel, crossingIndex_zero]

/-- The number of the crossing `a - b` is the difference of the numbers. -/
theorem crossingIndex_sub (a b : Fin p) :
    crossingIndex (a - b) = crossingIndex a - crossingIndex b := by
  rw [sub_eq_add_neg, crossingIndex_add, crossingIndex_neg, sub_eq_add_neg]

/-- The square of a corner, relative to the number of its crossing, when the upper circle runs
from the crossing `k` to the crossing `k + c`. -/
def quarterShift (c : ZMod p) : ZMod 4 → ZMod p
  | 0 => 0
  | 1 => -1
  | 2 => -1 - c
  | 3 => -c

omit [NeZero p] in
/-- The shifts of opposite quarters add up to `-1 - c`. -/
theorem quarterShift_add_two (c : ZMod p) :
    ∀ j : ZMod 4, quarterShift c (j + 2) = -1 - c - quarterShift c j
  | 0 => (sub_zero _).symm
  | 1 => by change -c = -1 - c - -1; ring
  | 2 => by change (0 : ZMod p) = -1 - c - (-1 - c); ring
  | 3 => by change (-1 : ZMod p) = -1 - c - -c; ring

/-- The square that contains the corner `d` when the upper circle runs from the crossing `k` to
`k + α`: the corner `(k, 0)` lies in the square `k`, the corner `(k, 1)` in `k - 1`, the corner
`(k, 2)` in `k - 1 - α` and the corner `(k, 3)` in `k - α`. -/
def squareIndex (α : Fin p) (d : Fin p × ZMod 4) : ZMod p :=
  crossingIndex d.1 + quarterShift (crossingIndex α) d.2

/-- The corners of the square of the basepoint. -/
def squareBase (α : Fin p) : Finset (Fin p × ZMod 4) :=
  Finset.univ.filter fun d => squareIndex α d = 0

variable {α : Fin p}

omit [NeZero p] in
/-- A corner is in the square of the basepoint exactly when its square is `0`. -/
theorem mem_squareBase {d : Fin p × ZMod 4} : d ∈ squareBase α ↔ squareIndex α d = 0 := by
  simp [squareBase]

/-- An arc arrives at the end opposite to the one at which it leaves. -/
theorem lensEdge_snd (q : Fin p) (d : Fin p × ZMod 4) : (lensEdge p q d).2 = d.2 + 2 := by
  obtain ⟨k, j⟩ := d
  fin_cases j <;> rfl

/-- An arc leads to the crossing whose number differs by the change of the shift from a quarter to
the next one: by `1` for the end `0`, by `-1` for the end `2`, by `± α` for the ends `1`, `3`. -/
theorem crossingIndex_lensEdge_fst (d : Fin p × ZMod 4) :
    crossingIndex (lensEdge p α d).1 = crossingIndex d.1 +
      (quarterShift (crossingIndex α) d.2 - quarterShift (crossingIndex α) (d.2 + 1)) := by
  obtain ⟨k, j⟩ := d
  fin_cases j
  · change crossingIndex (k + 1) = crossingIndex k + (0 - -1)
    rw [crossingIndex_add, crossingIndex_one]; ring
  · change crossingIndex (k + α) = crossingIndex k + (-1 - (-1 - crossingIndex α))
    rw [crossingIndex_add]; ring
  · change crossingIndex (k - 1) = crossingIndex k + (-1 - crossingIndex α - -crossingIndex α)
    rw [crossingIndex_sub, crossingIndex_one]; ring
  · change crossingIndex (k - α) = crossingIndex k + (-crossingIndex α - 0)
    rw [crossingIndex_sub]; ring

/-- The exchange of the two ends of the arcs is an involution. -/
theorem lensEdge_lensEdge (d : Fin p × ZMod 4) :
    lensEdge p α (lensEdge p α d) = d := by
  refine Prod.ext (crossingIndex_injective ?_) ?_
  · rw [crossingIndex_lensEdge_fst, crossingIndex_lensEdge_fst, lensEdge_snd]
    rw [add_right_comm d.2 2 1, quarterShift_add_two, quarterShift_add_two]
    ring
  · rw [lensEdge_snd, lensEdge_snd, add_assoc, show (2 : ZMod 4) + 2 = 0 from by decide, add_zero]

/-- No arc returns to the end at which it leaves. -/
theorem lensEdge_ne (d : Fin p × ZMod 4) : lensEdge p α d ≠ d := fun h => by
  have h1 := congrArg Prod.snd h
  rw [lensEdge_snd] at h1
  exact (by decide : ∀ j : ZMod 4, j + 2 ≠ j) d.2 h1

/-- Going around a square turns once to the left at every corner. -/
theorem faceNext_lensEdge_snd (q : Fin p) (d : Fin p × ZMod 4) :
    (faceNext (lensEdge p q) d).2 = d.2 + 1 := by
  change (lensEdge p q d).2 - 1 = _
  rw [lensEdge_snd]
  ring

/-- The next corner lies in the same square. -/
theorem squareIndex_faceNext (d : Fin p × ZMod 4) :
    squareIndex α (faceNext (lensEdge p α) d) = squareIndex α d := by
  change crossingIndex (lensEdge p α d).1 + quarterShift (crossingIndex α)
    (faceNext (lensEdge p α) d).2 = _
  rw [crossingIndex_lensEdge_fst, faceNext_lensEdge_snd, squareIndex]
  ring

omit [NeZero p] in
/-- A corner is determined by its square and its position at its crossing. -/
theorem eq_of_squareIndex_eq {d d' : Fin p × ZMod 4} (h : squareIndex α d = squareIndex α d')
    (h2 : d.2 = d'.2) : d = d' := by
  refine Prod.ext (crossingIndex_injective ?_) h2
  rw [squareIndex, squareIndex, h2] at h
  exact add_right_cancel h

/-- The iterates of the next corner turn once at each step and stay in the square. -/
theorem iterate_faceNext_lensEdge (d : Fin p × ZMod 4) (n : ℕ) :
    ((faceNext (lensEdge p α))^[n] d).2 = d.2 + n ∧
      squareIndex α ((faceNext (lensEdge p α))^[n] d) = squareIndex α d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', faceNext_lensEdge_snd, squareIndex_faceNext, ih.1, ih.2]
    exact ⟨by push_cast; ring, rfl⟩

/-- The boundary circuit through a corner consists of the four corners of its square with the
four positions. -/
theorem mem_faceOf_lensEdge {d e : Fin p × ZMod 4} :
    e ∈ faceOf (lensEdge p α) d ↔ squareIndex α e = squareIndex α d := by
  simp only [faceOf, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, -, rfl⟩
    exact (iterate_faceNext_lensEdge d n).2
  · intro h
    refine ⟨(e.2 - d.2).val, ?_, ?_⟩
    · have := (e.2 - d.2).val_lt
      have := NeZero.pos p
      omega
    · obtain ⟨h1, h2⟩ := iterate_faceNext_lensEdge d (e.2 - d.2).val
      refine eq_of_squareIndex_eq (h2.trans h.symm) ?_
      rw [h1, ZMod.natCast_zmod_val, add_sub_cancel]

/-- Every boundary circuit has four corners. -/
theorem card_faceOf_lensEdge (d : Fin p × ZMod 4) :
    (faceOf (lensEdge p α) d).card = 4 := by
  have h : Function.Bijective fun e : faceOf (lensEdge p α) d => e.1.2 := by
    refine ⟨fun e e' he => Subtype.ext (eq_of_squareIndex_eq (α := α) ?_ he), fun j => ?_⟩
    · rw [mem_faceOf_lensEdge.1 e.2, mem_faceOf_lensEdge.1 e'.2]
    · obtain ⟨h1, h2⟩ := iterate_faceNext_lensEdge d (j - d.2).val
      refine ⟨⟨_, mem_faceOf_lensEdge.2 h2⟩, ?_⟩
      change ((faceNext (lensEdge p α))^[(j - d.2).val] d).2 = j
      rw [h1, ZMod.natCast_zmod_val, add_sub_cancel]
  simpa using Fintype.card_of_bijective h

/-- The faces away from the basepoint are squares. -/
theorem hasBigonSquareFaces_squareBase :
    HasBigonSquareFaces (lensEdge p α) (squareBase α) := fun d _ =>
  Or.inr (card_faceOf_lensEdge d)

/-- A domain has one multiplicity in each square, and at a crossing it changes as a second
difference. -/
theorem IsDomain.exists_square_multiplicity {φ : Fin p × ZMod 4 → ℤ} {x y : Finset (Fin p)}
    (h : IsDomain (lensEdge p α) (squareBase α) φ x y) :
    ∃ A : ZMod p → ℤ, (∀ d, φ d = A (squareIndex α d)) ∧ A 0 = 0 ∧
      ∀ k, A (crossingIndex k - 1) + A (crossingIndex k - crossingIndex α) - A (crossingIndex k) -
          A (crossingIndex k - 1 - crossingIndex α) =
        (if k ∈ y then 1 else 0) - (if k ∈ x then 1 else 0) := by
  obtain ⟨hface, hP, hb⟩ := h
  have key : ∀ (d : Fin p × ZMod 4) (n : ℕ), φ ((faceNext (lensEdge p α))^[n] d) = φ d := by
    intro d n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hface, ih]
  choose K hK using crossingIndex_surjective (p := p)
  have hA : ∀ d, φ d = φ (K (squareIndex α d), 0) := by
    intro d
    rw [← key d (-d.2).val]
    obtain ⟨h1, h2⟩ := iterate_faceNext_lensEdge d (-d.2).val
    congr 1
    refine eq_of_squareIndex_eq (α := α) ?_ ?_
    · rw [h2]
      simp [squareIndex, hK, quarterShift]
    · rw [h1, ZMod.natCast_zmod_val, add_neg_cancel]
  refine
    ⟨fun r => φ (K r, 0), hA, hP _ (mem_squareBase.2 (by simp [squareIndex, hK, quarterShift])),
    fun k => ?_⟩
  have h0 := hA (k, 0)
  have h1 := hA (k, 1)
  have h2 := hA (k, 2)
  have h3 := hA (k, 3)
  have e0 : squareIndex α (k, (0 : ZMod 4)) = crossingIndex k := by simp [squareIndex, quarterShift]
  have e1 : squareIndex α (k, (1 : ZMod 4)) = crossingIndex k - 1 := by
    simp [squareIndex, quarterShift, sub_eq_add_neg]
  have e2 : squareIndex α (k, (2 : ZMod 4)) = crossingIndex k - 1 - crossingIndex α := by
    simp only [squareIndex, quarterShift]; ring
  have e3 : squareIndex α (k, (3 : ZMod 4)) = crossingIndex k - crossingIndex α := by
    simp [squareIndex, quarterShift, sub_eq_add_neg]
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  have := hb k
  linarith

/-- The code is admissible: a periodic domain changes between the squares `r - 1` and `r` by an
amount that is invariant under adding `α`, so by one amount, which the cyclic order makes zero. -/
theorem isAdmissibleCode_squareBase (hα : IsUnit (crossingIndex α)) :
    IsAdmissibleCode (lensEdge p α) (squareBase α) := by
  intro φ h _ d
  obtain ⟨A, hA, h0, hb⟩ := h.exists_square_multiplicity
  have hD : ∀ (r : ZMod p) (n : ℕ),
      A (r + (n : ZMod p) * crossingIndex α) - A (r + (n : ZMod p) * crossingIndex α - 1) = A r - A
        (r - 1) := by
    intro r n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨k, hk⟩ := crossingIndex_surjective (r + ((n + 1 : ℕ) : ZMod p) * crossingIndex α)
      have h1 := hb k
      simp only [Finset.notMem_empty, if_false] at h1
      rw [hk, show r + ((n + 1 : ℕ) : ZMod p) * crossingIndex α - 1 - crossingIndex α =
          r + (n : ZMod p) * crossingIndex α - 1 by push_cast; ring,
        show r + ((n + 1 : ℕ) : ZMod p) * crossingIndex α - crossingIndex α =
          r + (n : ZMod p) * crossingIndex α by push_cast; ring] at h1
      linarith
  have hconst : ∀ r, A r - A (r - 1) = A 0 - A (0 - 1) := fun r => by
    obtain ⟨u, hu⟩ := hα
    have h1 := hD 0 (r * (↑u⁻¹ : ZMod p)).val
    rwa [ZMod.natCast_zmod_val, zero_add, mul_assoc, ← hu, Units.inv_mul, mul_one] at h1
  have hn : ∀ n : ℕ, A n = n * (A 0 - A (0 - 1)) := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h1 := hconst ((n + 1 : ℕ) : ZMod p)
      rw [show ((n + 1 : ℕ) : ZMod p) - 1 = n by push_cast; ring, ih] at h1
      push_cast at h1 ⊢
      linarith
  have hz : A 0 - A (0 - 1) = 0 := by
    have h1 := hn p
    rw [ZMod.natCast_self, h0] at h1
    rw [h0]
    have := NeZero.ne p
    simpa [this] using h1.symm
  rw [hA, ← ZMod.natCast_zmod_val (squareIndex α d), hn, hz, mul_zero]

/-- No domain that avoids the basepoint joins two different crossings: the sum of the numbers of
the crossings, weighted by the change of the domain, vanishes modulo `p`. -/
theorem eq_of_isDomain_singleton {φ : Fin p × ZMod 4 → ℤ} {a b : Fin p}
    (h : IsDomain (lensEdge p α) (squareBase α) φ {a} {b}) : a = b := by
  obtain ⟨A, -, -, hb⟩ := h.exists_square_multiplicity
  apply crossingIndex_injective
  have h1 : ∀ k, crossingIndex k * ((A (crossingIndex k - 1) : ZMod p) +
      (A (crossingIndex k - crossingIndex α) : ZMod p) - (A (crossingIndex k) : ZMod p) -
      (A (crossingIndex k - 1 - crossingIndex α) : ZMod p)) =
      (if k = b then crossingIndex k else 0) - (if k = a then crossingIndex k else 0) := by
    intro k
    have h2 := congrArg (fun n : ℤ => crossingIndex k * (n : ZMod p)) (hb k)
    simp only [Finset.mem_singleton] at h2
    push_cast at h2
    rw [h2, mul_sub, mul_ite, mul_ite, mul_one, mul_zero]
  have h2 := Finset.sum_congr rfl fun k (_ : k ∈ (Finset.univ : Finset (Fin p))) => h1 k
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq',
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)] at h2
  let e : Fin p ≃ ZMod p :=
    Equiv.ofBijective _ ⟨crossingIndex_injective, crossingIndex_surjective⟩
  let F : ZMod p → ZMod p := fun r => r * ((A (r - 1) : ZMod p) +
    (A (r - crossingIndex α) : ZMod p) - (A r : ZMod p) - (A (r - 1 - crossingIndex α) : ZMod p))
  rw [show (∑ k : Fin p, crossingIndex k * ((A (crossingIndex k - 1) : ZMod p) +
      (A (crossingIndex k - crossingIndex α) : ZMod p) - (A (crossingIndex k) : ZMod p) -
      (A (crossingIndex k - 1 - crossingIndex α) : ZMod p))) = ∑ r : ZMod p, F r from
      e.sum_comp F] at h2
  have key : ∀ c : ZMod p, (∑ r : ZMod p, r * (A (r - c) : ZMod p)) =
      ∑ r : ZMod p, (r + c) * (A r : ZMod p) := fun c => by
    rw [← Equiv.sum_comp (Equiv.addRight c) fun r => r * (A (r - c) : ZMod p)]
    simp
  have h3 : (∑ r : ZMod p, F r) = 0 := by
    simp only [F, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_sub]
    rw [key 1, key (crossingIndex α), key (1 + crossingIndex α), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun r _ => by ring
  rw [h3] at h2
  exact (sub_eq_zero.1 h2.symm).symm

omit [NeZero p] in
/-- A generator of a diagram of genus one is a single crossing. -/
theorem isGenerator_iff_exists_singleton (x : Finset (Fin p)) :
    IsGenerator (fun _ : Fin p × Bool => (0 : Fin 1)) x ↔ ∃ a, x = {a} := by
  simp [IsGenerator, Finset.card_eq_one, Fin.forall_fin_one]

/-- No empty bigon or square is counted: the differential vanishes. -/
theorem polygonCount_squareBase (hα : IsUnit (crossingIndex α)) {x y : Finset (Fin p)}
    (hx : IsGenerator (fun _ : Fin p × Bool => (0 : Fin 1)) x)
    (hy : IsGenerator (fun _ : Fin p × Bool => (0 : Fin 1)) y) :
    polygonCount (lensEdge p α) (squareBase α) x y = 0 := by
  obtain ⟨a, rfl⟩ := (isGenerator_iff_exists_singleton x).1 hx
  obtain ⟨b, rfl⟩ := (isGenerator_iff_exists_singleton y).1 hy
  have key : ∀ n S, ¬ IsEmptyPolygon (lensEdge p α) (squareBase α) n S {a} {b} := by
    rintro n S ⟨hdom, -, -, -, -, -, d, hd, -⟩
    obtain rfl := eq_of_isDomain_singleton hdom
    have h0 : IsDomain (lensEdge p α) (squareBase α)
        (fun d => if d ∈ S then 1 else 0) ∅ ∅ :=
      ⟨hdom.1, hdom.2.1, fun k => by simpa only [sub_self] using hdom.2.2 k⟩
    have h1 := isAdmissibleCode_squareBase hα _ h0 (fun e => by split <;> simp) d
    simp [hd] at h1
  rw [polygonCount, Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.2 fun F _ h => h.elim (key _ _) (key _ _)

/-- The differential of the code with `p` squares vanishes. -/
theorem hatDifferential_squareBase (hα : IsUnit (crossingIndex α)) :
    hatDifferential (lensEdge p α) (fun _ => (0 : Fin 1)) (squareBase α) = 0 := by
  rw [hatDifferential]
  have h : (Matrix.of fun y x : {x : Finset (Fin p) // IsGenerator (fun _ => (0 : Fin 1)) x} =>
      (polygonCount (lensEdge p α) (squareBase α) x.1 y.1 : ZMod 2)) = 0 := by
    ext y x
    simp [polygonCount_squareBase hα x.2 y.2]
  rw [h, Matrix.mulVecLin_zero]

/-- The homology of the complex of the code with `p` squares has dimension `p`. -/
theorem finrank_hatHomology_squareBase (hα : IsUnit (crossingIndex α)) :
    Module.finrank (ZMod 2)
      (hatHomology (lensEdge p α) (fun _ => (0 : Fin 1)) (squareBase α)) = p := by
  let G := {x : Finset (Fin p) // IsGenerator (fun _ : Fin p × Bool => (0 : Fin 1)) x}
  have hcard : Fintype.card G = p := by
    have hb : Function.Bijective fun a : Fin p =>
        (⟨{a}, (isGenerator_iff_exists_singleton _).2 ⟨a, rfl⟩⟩ : G) :=
      ⟨fun a b h => Finset.singleton_injective (congrArg Subtype.val h), fun x => by
        obtain ⟨a, ha⟩ := (isGenerator_iff_exists_singleton x.1).1 x.2
        exact ⟨a, Subtype.ext ha.symm⟩⟩
    rw [← Fintype.card_of_bijective hb, Fintype.card_fin]
  have hd := hatDifferential_squareBase hα
  let D := hatDifferential (lensEdge p α) (fun _ => (0 : Fin 1)) (squareBase α)
  have hbot : (LinearMap.range D).submoduleOf (LinearMap.ker D) = ⊥ := by
    simp [D, hd, Submodule.submoduleOf]
  change Module.finrank (ZMod 2)
    (↥(LinearMap.ker D) ⧸ (LinearMap.range D).submoduleOf (LinearMap.ker D)) = p
  rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq,
    show LinearMap.ker D = ⊤ by simp [D, hd], finrank_top, Module.finrank_fintype_fun_eq_card]
  exact hcard

end HeegaardFloer
