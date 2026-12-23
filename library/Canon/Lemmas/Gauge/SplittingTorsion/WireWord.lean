/-
The Fox derivatives of the word of a closed chain of crossings.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.Fox
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Derivatives of crossing words

A wire runs through cells and crosses walls, each wall with a source and a target cell and a
letter of a free group.  When a representation gives each letter the rotation from the source
to the target in orthogonal frames of the cells, the Fox derivatives of the word of the wire are,
wall by wall, the number of signed crossings times the rotation from the target of the wall to
the end of the wire.  For a wire around an edge of an oriented three-dimensional complex these
numbers are the incidence numbers up to the orientations.

* `Gauge.SplittingTorsion.IsWire`, `Gauge.SplittingTorsion.crossingWord`,
  `Gauge.SplittingTorsion.wireDegree`.
* `Gauge.SplittingTorsion.fox_crossingWord`, `Gauge.SplittingTorsion.fox_crossingWord_apply`: the
  derivatives.
* `Gauge.SplittingTorsion.exists_wireDegree_eq`: the degrees are incidence numbers.
-/

open Matrix

noncomputable section

namespace Gauge.SplittingTorsion

variable {W T ι n R : Type*}

/-- The list `l` of crossings, the last one first, leads from the cell `b` to the cell `a`; a
crossing `(t, true)` goes from the source of the wall `t` to its target. -/
def IsWire (src tgt : T → W) : W → List (T × Bool) → W → Prop
  | a, [], b => a = b
  | a, p :: l, b => a = (if p.2 then tgt else src) p.1 ∧
      IsWire src tgt ((if p.2 then src else tgt) p.1) l b

/-- The product of the letters of the crossings of a list, inverted for those against the
direction of the wall. -/
def crossingWord (f : T → FreeGroup ι) (l : List (T × Bool)) : FreeGroup ι :=
  (l.map fun p => if p.2 then f p.1 else (f p.1)⁻¹).prod

/-- The sign of a crossing. -/
def crossingSign [One R] [Neg R] (p : T × Bool) : R :=
  if p.2 then 1 else -1

/-- The number of signed crossings of a wall. -/
def wireDegree [DecidableEq T] (R : Type*) [Ring R] (l : List (T × Bool)) (t : T) : R :=
  (l.map fun p => if p.1 = t then crossingSign p else 0).sum

section Fox

variable [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R]
  (ρ : FreeGroup ι →* Matrix n n R) {src tgt : T → W} {f : T → FreeGroup ι}
  {Φ : W → Matrix n n R}

/-- **The derivatives of a wire word.** -/
theorem fox_crossingWord (hΦ : ∀ w, (Φ w)ᵀ * Φ w = 1) :
    ∀ (l : List (T × Bool)) {a b : W}, IsWire src tgt a l b →
      (∀ p ∈ l, ρ (f p.1) = Φ (tgt p.1) * (Φ (src p.1))ᵀ) →
      ρ (crossingWord f l) = Φ a * (Φ b)ᵀ ∧ fox ρ (crossingWord f l) =
        Φ a * (l.map fun p => crossingSign (R := R) p • ((Φ (tgt p.1))ᵀ * fox ρ (f p.1))).sum
  | [], a, b, hl, _ => by
    obtain rfl : a = b := hl
    simp [crossingWord, mul_eq_one_comm.1 (hΦ a)]
  | (t, d) :: l, a, b, hl, hρ => by
    obtain ⟨ha, hl⟩ := hl
    obtain ⟨ih1, ih2⟩ := fox_crossingWord hΦ l hl fun p hp => hρ p (List.mem_cons_of_mem _ hp)
    have ht : ρ (f t) = Φ (tgt t) * (Φ (src t))ᵀ := hρ (t, d) List.mem_cons_self
    have hword : crossingWord f ((t, d) :: l) =
        (if d then f t else (f t)⁻¹) * crossingWord f l := by simp [crossingWord]
    rw [hword, List.map_cons, List.sum_cons, _root_.map_mul, fox_mul, ih1, ih2]
    have hinv : ρ (f t)⁻¹ = Φ (src t) * (Φ (tgt t))ᵀ := by
      have h : ρ (f t)⁻¹ * ρ (f t) = 1 := by
        rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]
      calc ρ (f t)⁻¹ = ρ (f t)⁻¹ * (ρ (f t) * (Φ (src t) * (Φ (tgt t))ᵀ)) := by
            rw [ht, Matrix.mul_assoc (Φ (tgt t)), ← Matrix.mul_assoc _ (Φ (src t)), hΦ,
              Matrix.one_mul, mul_eq_one_comm.1 (hΦ (tgt t)), Matrix.mul_one]
        _ = Φ (src t) * (Φ (tgt t))ᵀ := by rw [← Matrix.mul_assoc, h, Matrix.one_mul]
    cases d
    · simp only [crossingSign, Bool.false_eq_true, if_false] at ha ih1 ih2 ⊢
      subst ha
      refine ⟨?_, ?_⟩
      · rw [hinv, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Φ (tgt t)), hΦ, Matrix.one_mul]
      · rw [fox_inv, hinv, Matrix.mul_add, neg_smul, one_smul, Matrix.mul_neg,
          Matrix.mul_assoc (Φ (src t)), Matrix.mul_assoc (Φ (src t)),
          ← Matrix.mul_assoc _ (Φ (tgt t)), hΦ, Matrix.one_mul]
    · simp only [crossingSign, if_true] at ha ih1 ih2 ⊢
      subst ha
      refine ⟨?_, ?_⟩
      · rw [ht, Matrix.mul_assoc, ← Matrix.mul_assoc _ (Φ (src t)), hΦ, Matrix.one_mul]
      · rw [ht, Matrix.mul_add, one_smul, ← Matrix.mul_assoc (Φ (tgt t)),
          mul_eq_one_comm.1 (hΦ (tgt t)), Matrix.one_mul, Matrix.mul_assoc (Φ (tgt t)),
          ← Matrix.mul_assoc _ (Φ (src t)), hΦ, Matrix.one_mul]

/-- The block of the derivatives at a generator that is the letter of the wall `t₀` alone. -/
theorem fox_crossingWord_apply [DecidableEq T] (hΦ : ∀ w, (Φ w)ᵀ * Φ w = 1)
    {l : List (T × Bool)} {a b : W} (hl : IsWire src tgt a l b)
    (hρ : ∀ p ∈ l, ρ (f p.1) = Φ (tgt p.1) * (Φ (src p.1))ᵀ) {x : ι} {t₀ : T}
    (hf : ∀ t i j, fox ρ (f t) i (x, j) = if t = t₀ then (1 : Matrix n n R) i j else 0) (i j : n) :
    fox ρ (crossingWord f l) i (x, j) = wireDegree R l t₀ * (Φ a * (Φ (tgt t₀))ᵀ) i j := by
  have key : ∀ (l : List (T × Bool)) (k : n),
      (l.map fun p => crossingSign (R := R) p • ((Φ (tgt p.1))ᵀ * fox ρ (f p.1))).sum k (x, j) =
        wireDegree R l t₀ * (Φ (tgt t₀))ᵀ k j := by
    intro l k
    induction l with
    | nil => simp [wireDegree]
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons, Matrix.add_apply, ih]
      simp only [wireDegree, List.map_cons, List.sum_cons, add_mul, Matrix.smul_apply, smul_eq_mul]
      congr 1
      rw [Matrix.mul_apply]
      by_cases hp : p.1 = t₀
      · simp [hp, hf, Matrix.one_apply]
      · simp [hp, hf]
  rw [(fox_crossingWord ρ hΦ l hl hρ).2, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [key, mul_left_comm]

end Fox

/-- A wall that is not crossed has degree zero. -/
theorem wireDegree_eq_zero [DecidableEq T] {R : Type*} [Ring R] {l : List (T × Bool)} {t : T}
    (h : t ∉ l.map Prod.fst) : wireDegree R l t = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun e => h (List.mem_map.2 ⟨p, hp, e⟩)

/-- A wall crossed once has the degree of its crossing. -/
theorem wireDegree_eq_crossingSign [DecidableEq T] {R : Type*} [Ring R] :
    ∀ {l : List (T × Bool)}, (l.map Prod.fst).Nodup → ∀ p ∈ l,
      wireDegree R l p.1 = crossingSign p
  | q :: l, hnd, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hnd
    show (_ :: _).sum = _
    rw [List.sum_cons]
    dsimp only
    rcases List.mem_cons.1 hp with rfl | hp
    · rw [if_pos rfl, ← wireDegree, wireDegree_eq_zero hnd.1, add_zero]
    · rw [if_neg fun e : q.1 = p.1 => hnd.1 (e ▸ List.mem_map.2 ⟨p, hp, rfl⟩), zero_add]
      exact wireDegree_eq_crossingSign hnd.2 p hp

/-- Along a wire on which every two walls of one cell have opposite incidences, the product of
the sign of a crossing and the incidences on its target is the same for all crossings. -/
theorem crossingSign_mul_eq_of_mem [CommRing R] {src tgt : T → W} {o : W → R} {s : W → T → R}
    {c : T → R} :
    ∀ {l : List (T × Bool)} {a b : W}, IsWire src tgt a l b → (l.map Prod.fst).Nodup →
      (∀ p ∈ l, o (src p.1) * s (src p.1) p.1 = -(o (tgt p.1) * s (tgt p.1) p.1)) →
      (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → ∀ w, (w = src p.1 ∨ w = tgt p.1) →
        (w = src q.1 ∨ w = tgt q.1) → s w p.1 * c p.1 + s w q.1 * c q.1 = 0) →
      ∀ p ∈ l, ∀ q ∈ l, crossingSign p * (o (tgt p.1) * s (tgt p.1) p.1 * c p.1) =
        crossingSign q * (o (tgt q.1) * s (tgt q.1) q.1 * c q.1)
  | [], _, _, _, _, _, _, p, hp => absurd hp List.not_mem_nil
  | [r], _, _, _, _, _, _, p, hp => fun q hq => by
    rw [List.mem_singleton.1 hp, List.mem_singleton.1 hq]
  | r :: r' :: l, a, b, hl, hnd, hsrc, hc, p, hp => fun q hq => by
    obtain ⟨-, hr', hl'⟩ := hl
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := crossingSign_mul_eq_of_mem (l := r' :: l) ⟨hr', hl'⟩ hnd.2
      (fun p hp => hsrc p (List.mem_cons_of_mem _ hp))
      fun p hp q hq => hc p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    have hne : r.1 ≠ r'.1 := fun e => hnd.1 (by simp [e])
    have hm : crossingSign r * (o (tgt r.1) * s (tgt r.1) r.1 * c r.1) =
        crossingSign r' * (o (tgt r'.1) * s (tgt r'.1) r'.1 * c r'.1) := by
      have hw := hc r List.mem_cons_self r' (List.mem_cons_of_mem _ List.mem_cons_self) hne
      have k := hsrc r List.mem_cons_self
      have k' := hsrc r' (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨u, d⟩ := r
      obtain ⟨u', d'⟩ := r'
      cases d <;> cases d' <;>
        simp only [Bool.false_eq_true, if_false, if_true, crossingSign] at hr' hw k k' ⊢
      · have h0 := hw _ (Or.inr rfl) (Or.inl hr')
        rw [← hr'] at k'
        linear_combination (-(o (tgt u))) * h0 + c u' * k'
      · have h0 := hw _ (Or.inr rfl) (Or.inr hr')
        rw [← hr']
        linear_combination (-(o (tgt u))) * h0
      · have h0 := hw _ (Or.inl rfl) (Or.inl hr')
        rw [← hr'] at k'
        linear_combination -(o (src u)) * h0 + c u * k + c u' * k'
      · have h0 := hw _ (Or.inl rfl) (Or.inr hr')
        rw [← hr']
        linear_combination -(o (src u)) * h0 + c u * k
    have hall : ∀ z ∈ r :: r' :: l, crossingSign z * (o (tgt z.1) * s (tgt z.1) z.1 * c z.1) =
        crossingSign r' * (o (tgt r'.1) * s (tgt r'.1) r'.1 * c r'.1) := fun z hz => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hm
      · exact ih z hz r' List.mem_cons_self
    rw [hall p hp, hall q hq]

/-- **The degrees of a wire around an edge.**  If the wire crosses once each wall with a non-zero
incidence `c` to the edge, the degrees are these incidences times the signs of the walls seen
from their targets and one sign of the edge. -/
theorem exists_wireDegree_eq [DecidableEq T] {src tgt : T → W} {o : W → ℝ} {s : W → T → ℝ}
    {c : T → ℝ} {l : List (T × Bool)} {a b : W} (hl : IsWire src tgt a l b)
    (hnd : (l.map Prod.fst).Nodup)
    (hsrc : ∀ p ∈ l, o (src p.1) * s (src p.1) p.1 = -(o (tgt p.1) * s (tgt p.1) p.1))
    (hc : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → ∀ w, (w = src p.1 ∨ w = tgt p.1) →
      (w = src q.1 ∨ w = tgt q.1) → s w p.1 * c p.1 + s w q.1 * c q.1 = 0)
    (hmem : ∀ t, t ∉ l.map Prod.fst → c t = 0)
    (hsq : ∀ p ∈ l, (o (tgt p.1) * s (tgt p.1) p.1) ^ 2 = 1 ∧ c p.1 ^ 2 = 1) :
    ∃ ε₀ : ℝ, ε₀ ^ 2 = 1 ∧
      ∀ t, wireDegree ℝ l t = ε₀ * (o (tgt t) * s (tgt t) t * c t) := by
  rcases eq_or_ne l [] with rfl | hne
  · exact ⟨1, one_pow 2, fun t => by
      rw [wireDegree_eq_zero (by simp), hmem t (by simp)]; ring⟩
  obtain ⟨p₀, hp₀⟩ := List.exists_mem_of_ne_nil l hne
  have hs : ∀ p : T × Bool, (crossingSign p : ℝ) ^ 2 = 1 := fun p => by
    unfold crossingSign
    split_ifs <;> norm_num
  refine ⟨crossingSign p₀ * (o (tgt p₀.1) * s (tgt p₀.1) p₀.1 * c p₀.1), ?_, fun t => ?_⟩
  · rw [mul_pow, mul_pow, hs, (hsq p₀ hp₀).1, (hsq p₀ hp₀).2, one_mul, one_mul]
  by_cases ht : t ∈ l.map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
    rw [crossingSign_mul_eq_of_mem hl hnd hsrc hc p₀ hp₀ p hp,
      wireDegree_eq_crossingSign hnd p hp]
    have h2 : (o (tgt p.1) * s (tgt p.1) p.1 * c p.1) ^ 2 = 1 := by
      rw [mul_pow, (hsq p hp).1, (hsq p hp).2, one_mul]
    linear_combination -(crossingSign p : ℝ) * h2
  · rw [wireDegree_eq_zero ht, hmem t ht]
    ring

end Gauge.SplittingTorsion
