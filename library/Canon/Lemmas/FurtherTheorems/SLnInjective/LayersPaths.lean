/-
The paths of the webs in a triangle without arcs and forks in one side.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersSpan
import Mathlib.Data.List.Chain
import Mathlib.Tactic.FinCases

/-!
# Paths in a triangle

Let each side of a triangle have some ends of one direction followed by ends of the other. The
dominant paths without loose pairs in one side are counted by the numbers of arcs between different
sides and of tripods: for each such choice there is one path.

## Main definitions

* `FurtherTheorems.SLnInjective.PieceCount p q`: numbers of arcs and of tripods in a triangle.
* `FurtherTheorems.SLnInjective.sideWord`, `FurtherTheorems.SLnInjective.triangleWord`: the words of ends.
* `FurtherTheorems.SLnInjective.piecePath`: the path of such numbers.

## Main results

* `FurtherTheorems.SLnInjective.exists_piecePath_eq`: every path without loose pairs is one of these.
* `FurtherTheorems.SLnInjective.fits_piecePath`: they are dominant and return.
-/

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein.A2Layers

/-- The numbers of the pieces of a web in a triangle whose side `i` has `p i` ends of one direction
and `q i` ends of the other: arcs between different sides, and tripods, which are all of one
kind. -/
structure PieceCount (p q : Fin 3 → ℕ) where
  /-- The number of arcs from the side `i` to the side `j`. -/
  arc : Fin 3 → Fin 3 → ℕ
  /-- The number of tripods whose ends have a given direction. -/
  tripod : Bool → ℕ
  arc_self (i : Fin 3) : arc i i = 0
  tripod_eq_zero : tripod true = 0 ∨ tripod false = 0
  sum_arc_add (i : Fin 3) : ∑ j, arc i j + tripod true = p i
  sum_arc_add' (j : Fin 3) : ∑ i, arc i j + tripod false = q j

/-- The word of a side with `a` ends `true` and `b` ends `false`, where the ends `x` come first. -/
def sideWord (x : Bool) (a b : ℕ) : List Bool :=
  List.replicate (cond x a b) x ++ List.replicate (cond x b a) (!x)

/-- The word of the ends of a triangle. -/
def triangleWord (x : Fin 3 → Bool) (p q : Fin 3 → ℕ) : List Bool :=
  sideWord (x 0) (p 0) (q 0) ++ sideWord (x 1) (p 1) (q 1) ++ sideWord (x 2) (p 2) (q 2)

/-- A step of one kind, repeated. -/
theorem fits_replicate_append {w t : ℤ × ℤ} (hw : 0 ≤ w) (n : ℕ) (e : End) (ρ : List End) :
    Fits w (List.replicate n e ++ ρ) t ↔
      0 ≤ (w.1 + n * (weight e).1, w.2 + n * (weight e).2) ∧
        Fits (w.1 + n * (weight e).1, w.2 + n * (weight e).2) ρ t := by
  induction n generalizing w with
  | zero => simp [show 0 ≤ (w.1, w.2) from hw]
  | succ n ih =>
    obtain ⟨w₁, w₂⟩ := w
    have h : ∀ a b : ℤ, (weight e).1 = a → (weight e).2 = b →
        (0 ≤ (w₁, w₂) + weight e ∧ Fits ((w₁, w₂) + weight e) (List.replicate n e ++ ρ) t ↔
          0 ≤ (w₁ + (n + 1 : ℕ) * a, w₂ + (n + 1 : ℕ) * b) ∧
            Fits (w₁ + (n + 1 : ℕ) * a, w₂ + (n + 1 : ℕ) * b) ρ t) := by
      rintro _ _ rfl rfl
      have he : ((((w₁, w₂) + weight e).1 + n * (weight e).1),
          (((w₁, w₂) + weight e).2 + n * (weight e).2)) =
            (w₁ + (n + 1 : ℕ) * (weight e).1, w₂ + (n + 1 : ℕ) * (weight e).2) := by
        ext <;> simp <;> ring
      constructor
      · rintro ⟨h₁, h₂⟩
        rwa [ih h₁, he] at h₂
      · intro h₂
        have h₁ : 0 ≤ (w₁, w₂) + weight e := by
          have h₃ := h₂.1
          obtain ⟨x, a⟩ := e
          cases x <;> fin_cases a <;>
            simp [weight, Prod.le_def] at h₃ hw ⊢ <;> omega
        rw [ih h₁, he]
        exact ⟨h₁, h₂⟩
    exact h _ _ rfl rfl

/-- A path of ends of one direction followed by ends of the other, in each part with lower ends
first: `n k` and `m k` are the numbers of ends with the state `k`. -/
def sidePath (x : Bool) (n₀ n₁ n₂ m₀ m₁ m₂ : ℕ) : List End :=
  List.replicate n₂ (x, 2) ++ (List.replicate n₁ (x, 1) ++ (List.replicate n₀ (x, 0) ++
    (List.replicate m₂ (!x, 2) ++ (List.replicate m₁ (!x, 1) ++ List.replicate m₀ (!x, 0)))))

/-- Ends of one direction without loose pairs. -/
theorem exists_replicate_of_isChain {x : Bool} {σ : List End} {a : ℕ}
    (hl : letters σ = List.replicate a x) (h : σ.IsChain fun e f => ¬ IsLoose e f) :
    ∃ n₀ n₁ n₂, n₂ + n₁ + n₀ = a ∧ σ = List.replicate n₂ (x, 2) ++ (List.replicate n₁ (x, 1) ++
      List.replicate n₀ (x, 0)) := by
  induction σ generalizing a with
  | nil =>
    obtain rfl : a = 0 := by simpa using (congrArg List.length hl).symm
    exact ⟨0, 0, 0, rfl, rfl⟩
  | cons e σ ih =>
    obtain ⟨y, k⟩ := e
    obtain _ | a := a
    · simp [letters] at hl
    · rw [List.replicate_succ, letters, List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      obtain ⟨n₀, n₁, n₂, ha, rfl⟩ := ih hl h.tail
      fin_cases k
      · obtain _ | n₂ := n₂
        · obtain _ | n₁ := n₁
          · exact ⟨n₀ + 1, 0, 0, by omega, rfl⟩
          · exact absurd (.inl ⟨rfl, show (0 : Fin 3) < 1 by decide⟩)
              (h.rel_head? (y := (y, 1)) rfl)
        · exact absurd (.inl ⟨rfl, show (0 : Fin 3) < 2 by decide⟩)
            (h.rel_head? (y := (y, 2)) rfl)
      · obtain _ | n₂ := n₂
        · exact ⟨n₀, n₁ + 1, 0, by omega, rfl⟩
        · exact absurd (.inl ⟨rfl, show (1 : Fin 3) < 2 by decide⟩)
            (h.rel_head? (y := (y, 2)) rfl)
      · exact ⟨n₀, n₁, n₂ + 1, by omega, rfl⟩

/-- The ends of one side without loose pairs. -/
theorem exists_sidePath {x : Bool} {π : List End} {a b : ℕ}
    (hl : letters π = List.replicate a x ++ List.replicate b (!x))
    (h : π.IsChain fun e f => ¬ IsLoose e f) :
    ∃ n₀ n₁ n₂ m₀ m₁ m₂, n₂ + n₁ + n₀ = a ∧ m₂ + m₁ + m₀ = b ∧ (n₀ = 0 ∨ m₂ = 0) ∧
      π = sidePath x n₀ n₁ n₂ m₀ m₁ m₂ := by
  obtain ⟨σ, τ, rfl, hσ, hτ⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨n₀, n₁, n₂, hn, rfl⟩ := exists_replicate_of_isChain hσ h.left_of_append
  obtain ⟨m₀, m₁, m₂, hm, rfl⟩ := exists_replicate_of_isChain hτ h.right_of_append
  refine ⟨n₀, n₁, n₂, m₀, m₁, m₂, hn, hm, ?_, by simp only [sidePath, List.append_assoc]⟩
  obtain _ | n₀ := n₀
  · exact .inl rfl
  · obtain _ | m₂ := m₂
    · exact .inr rfl
    · have h' := List.isChain_iff_forall_rel_of_append_cons_cons.1 h
      refine absurd (Or.inr ⟨rfl, rfl, rfl⟩ : IsLoose (x, 0) (!x, 2)) (h'
        (l₁ := List.replicate n₂ (x, 2) ++ (List.replicate n₁ (x, 1) ++
          List.replicate n₀ (x, 0))) (l₂ := List.replicate m₂ (!x, 2) ++
            (List.replicate m₁ (!x, 1) ++ List.replicate m₀ (!x, 0))) ?_)
      rw [List.replicate_succ' (n := n₀), List.replicate_succ (n := m₂)]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The points `(a, b)` and `(a', b')` before and after a side of a dominant path. -/
def IsSideStep (x : Bool) (n₀ n₁ n₂ m₀ m₁ m₂ : ℕ) (a b a' b' : ℤ) : Prop :=
  if x then
    n₂ ≤ b ∧ n₁ ≤ a ∧ (n₁ : ℤ) + m₂ ≤ a + n₀ ∧ (n₂ : ℤ) + m₁ ≤ b + n₁ ∧
      a' = a - n₁ + n₀ - m₂ + m₁ ∧ b' = b - n₂ + n₁ - m₁ + m₀
  else
    n₂ ≤ a ∧ n₁ ≤ b ∧ (n₁ : ℤ) + m₂ ≤ b + n₀ ∧ (n₂ : ℤ) + m₁ ≤ a + n₁ ∧
      b' = b - n₁ + n₀ - m₂ + m₁ ∧ a' = a - n₂ + n₁ - m₁ + m₀

/-- The path through a side. -/
theorem fits_sidePath_append {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℤ × ℤ} (x : Bool)
    (n₀ n₁ n₂ m₀ m₁ m₂ : ℕ) (ρ : List End) :
    Fits (a, b) (sidePath x n₀ n₁ n₂ m₀ m₁ m₂ ++ ρ) t ↔
      ∃ a' b', 0 ≤ a' ∧ 0 ≤ b' ∧ IsSideStep x n₀ n₁ n₂ m₀ m₁ m₂ a b a' b' ∧
        Fits (a', b') ρ t := by
  simp only [sidePath, List.append_assoc]
  have h₀ : (0 : ℤ × ℤ) ≤ (a, b) := ⟨ha, hb⟩
  constructor
  · intro h
    obtain ⟨h₁, h⟩ := (fits_replicate_append h₀ _ _ _).1 h
    obtain ⟨h₂, h⟩ := (fits_replicate_append h₁ _ _ _).1 h
    obtain ⟨h₃, h⟩ := (fits_replicate_append h₂ _ _ _).1 h
    obtain ⟨h₄, h⟩ := (fits_replicate_append h₃ _ _ _).1 h
    obtain ⟨h₅, h⟩ := (fits_replicate_append h₄ _ _ _).1 h
    obtain ⟨h₆, h⟩ := (fits_replicate_append h₅ _ _ _).1 h
    refine ⟨_, _, h₆.1, h₆.2, ?_, h⟩
    cases x <;> simp [IsSideStep, weight, Prod.le_def] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢ <;> omega
  · rintro ⟨a', b', ha', hb', hs, h⟩
    refine (fits_replicate_append h₀ _ _ _).2 ⟨?_, (fits_replicate_append ?_ _ _ _).2 ⟨?_,
      (fits_replicate_append ?_ _ _ _).2 ⟨?_, (fits_replicate_append ?_ _ _ _).2 ⟨?_,
        (fits_replicate_append ?_ _ _ _).2 ⟨?_, (fits_replicate_append ?_ _ _ _).2
          ⟨?_, ?_⟩⟩⟩⟩⟩⟩
    on_goal 12 =>
      convert h using 1
    all_goals
      cases x <;> simp [IsSideStep, weight, Prod.le_def] at hs ⊢ <;> omega

/-- The length of a side. -/
theorem length_sideWord (x : Bool) (a b : ℕ) : (sideWord x a b).length = a + b := by
  cases x <;> simp [sideWord, Nat.add_comm]

/-- The places between two sides of a triangle. -/
def corners (p q : Fin 3 → ℕ) : Set ℕ :=
  {p 0 + q 0, p 0 + q 0 + (p 1 + q 1)}

/-- The path with given numbers of arcs and tripods. On the first side all ends are highest, on the
third all are lowest. On the second side the ends of arcs to the first side are lowest, those of
arcs to the third side are highest and those of tripods are in the middle, but as many pairs as
possible of a highest and a lowest end which face each other are moved to the middle. -/
def piecePath {p q : Fin 3 → ℕ} (x : Fin 3 → Bool) (d : PieceCount p q) : List End :=
  let A := fun i j => cond (x 1) (d.arc i j) (d.arc j i)
  let μ := min (A 0 1) (A 1 2)
  sidePath (x 0) (cond (x 0) (p 0) (q 0)) 0 0 (cond (x 0) (q 0) (p 0)) 0 0 ++
    (sidePath (x 1) (A 1 2 - μ) (d.tripod (x 1) + μ) (A 1 0)
        (A 2 1) (d.tripod (!x 1) + μ) (A 0 1 - μ) ++
      sidePath (x 2) 0 0 (cond (x 2) (p 2) (q 2)) 0 0 (cond (x 2) (q 2) (p 2)))

/-- The word of a path through a side. -/
theorem letters_sidePath (x : Bool) (n₀ n₁ n₂ m₀ m₁ m₂ : ℕ) :
    letters (sidePath x n₀ n₁ n₂ m₀ m₁ m₂) =
      List.replicate (n₂ + n₁ + n₀) x ++ List.replicate (m₂ + m₁ + m₀) (!x) := by
  simp only [letters, sidePath, List.map_append, List.map_replicate, List.replicate_add,
    List.append_assoc]

/-- **The paths with given numbers of arcs and tripods are dominant and return.** -/
theorem fits_piecePath {p q : Fin 3 → ℕ} (x : Fin 3 → Bool) (d : PieceCount p q) :
    Fits 0 (piecePath x d) 0 := by
  have h₁ := d.sum_arc_add 0
  have h₂ := d.sum_arc_add 1
  have h₃ := d.sum_arc_add 2
  have h₄ := d.sum_arc_add' 0
  have h₅ := d.sum_arc_add' 1
  have h₆ := d.sum_arc_add' 2
  have h₇ := d.tripod_eq_zero
  simp only [Fin.sum_univ_three, d.arc_self] at h₁ h₂ h₃ h₄ h₅ h₆
  rw [piecePath, ← List.append_nil (sidePath (x 2) _ _ _ _ _ _)]
  refine (fits_sidePath_append le_rfl le_rfl ..).2 ⟨p 0, q 0, by omega, by omega, ?_,
    (fits_sidePath_append (by omega) (by omega) ..).2 ⟨q 2, p 2, by omega, by omega, ?_,
      (fits_sidePath_append (by omega) (by omega) ..).2 ⟨0, 0, le_rfl, le_rfl, ?_, rfl⟩⟩⟩
  · cases x 0 <;> simp [IsSideStep]
  · cases x 1 <;> simp [IsSideStep] <;> omega
  · cases x 2 <;> simp [IsSideStep]

/-- The word of such a path. -/
theorem letters_piecePath {p q : Fin 3 → ℕ} (x : Fin 3 → Bool) (d : PieceCount p q) :
    letters (piecePath x d) = triangleWord x p q := by
  have h₂ := d.sum_arc_add 1
  have h₅ := d.sum_arc_add' 1
  simp only [Fin.sum_univ_three, d.arc_self] at h₂ h₅
  have key : ∀ (y : Bool) (n₀ n₁ n₂ m₀ m₁ m₂ a b : ℕ), n₂ + n₁ + n₀ = cond y a b →
      m₂ + m₁ + m₀ = cond y b a → letters (sidePath y n₀ n₁ n₂ m₀ m₁ m₂) = sideWord y a b := by
    intro y n₀ n₁ n₂ m₀ m₁ m₂ a b hn hm
    rw [letters_sidePath, hn, hm, sideWord]
  rw [piecePath, letters, List.map_append, List.map_append, ← List.append_assoc, triangleWord]
  refine congrArg₂ _ (congrArg₂ _ (key _ _ _ _ _ _ _ _ _ ?_ ?_) (key _ _ _ _ _ _ _ _ _ ?_ ?_))
    (key _ _ _ _ _ _ _ _ _ ?_ ?_)
  · simp
  · simp
  · cases x 1 <;> simp <;> omega
  · cases x 1 <;> simp <;> omega
  · simp
  · simp

/-- Numbers of arcs and tripods from their sums. -/
theorem exists_pieceCount {p q : Fin 3 → ℕ} (a b c d e f s t : ℕ) (hst : s = 0 ∨ t = 0)
    (h₀ : a + b + s = p 0) (h₁ : c + d + s = p 1) (h₂ : e + f + s = p 2)
    (h₃ : c + e + t = q 0) (h₄ : a + f + t = q 1) (h₅ : b + d + t = q 2) :
    ∃ k : PieceCount p q, k.arc 0 1 = a ∧ k.arc 0 2 = b ∧ k.arc 1 0 = c ∧ k.arc 1 2 = d ∧
      k.arc 2 0 = e ∧ k.arc 2 1 = f ∧ k.tripod true = s ∧ k.tripod false = t := by
  refine ⟨⟨![![0, a, b], ![c, 0, d], ![e, f, 0]], fun y => cond y s t, fun i => ?_, hst,
    fun i => ?_, fun i => ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  · rw [Fin.sum_univ_three]
    match i with
    | 0 => exact (by omega : 0 + a + b + s = p 0)
    | 1 => exact (by omega : c + 0 + d + s = p 1)
    | 2 => exact (by omega : e + f + 0 + s = p 2)
  · rw [Fin.sum_univ_three]
    match i with
    | 0 => exact (by omega : 0 + c + e + t = q 0)
    | 1 => exact (by omega : a + 0 + f + t = q 1)
    | 2 => exact (by omega : b + d + 0 + t = q 2)

/-- The numbers of arcs and tripods of a path through the second side. -/
theorem exists_pieceCount_of_isSideStep {p q : Fin 3 → ℕ} {x : Bool} {n₀ n₁ n₂ m₀ m₁ m₂ : ℕ}
    (hn : n₂ + n₁ + n₀ = cond x (p 1) (q 1)) (hm : m₂ + m₁ + m₀ = cond x (q 1) (p 1))
    (hnm : n₀ = 0 ∨ m₂ = 0) (h : IsSideStep x n₀ n₁ n₂ m₀ m₁ m₂ (p 0) (q 0) (q 2) (p 2)) :
    ∃ d : PieceCount p q,
      let A := fun i j => cond x (d.arc i j) (d.arc j i)
      let μ := min (A 0 1) (A 1 2)
      n₀ = A 1 2 - μ ∧ n₁ = d.tripod x + μ ∧ n₂ = A 1 0 ∧ m₀ = A 2 1 ∧ m₁ = d.tripod (!x) + μ ∧
        m₂ = A 0 1 - μ := by
  obtain ⟨μ, s, t, rfl, rfl, hst⟩ : ∃ μ s t, n₁ = s + μ ∧ m₁ = t + μ ∧ (s = 0 ∨ t = 0) :=
    ⟨min n₁ m₁, n₁ - min n₁ m₁, m₁ - min n₁ m₁, by omega, by omega, by omega⟩
  have hμ : min (m₂ + μ) (n₀ + μ) = μ := by omega
  cases x
  · simp [IsSideStep] at h hn hm
    obtain ⟨b, hb⟩ : ∃ b, n₂ + b + t = p 0 := ⟨p 0 - n₂ - t, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, m₂ + μ + e + s = q 0 := ⟨q 0 - (m₂ + μ) - s, by omega⟩
    obtain ⟨d, h⟩ := exists_pieceCount (p := p) (q := q) n₂ b (m₂ + μ) m₀ e (n₀ + μ) t s hst.symm
      hb (by omega) (by omega) he (by omega) (by omega)
    exact ⟨d, by simp only [h, cond, Bool.not, hμ, Nat.add_sub_cancel, and_self]⟩
  · simp [IsSideStep] at h hn hm
    obtain ⟨b, hb⟩ : ∃ b, m₂ + μ + b + s = p 0 := ⟨p 0 - (m₂ + μ) - s, by omega⟩
    obtain ⟨e, he⟩ : ∃ e, n₂ + e + t = q 0 := ⟨q 0 - n₂ - t, by omega⟩
    obtain ⟨d, h⟩ := exists_pieceCount (p := p) (q := q) (m₂ + μ) b n₂ (n₀ + μ) e m₀ s t hst
      hb (by omega) (by omega) he (by omega) (by omega)
    exact ⟨d, by simp only [h, cond, Bool.not, hμ, Nat.add_sub_cancel, and_self]⟩

/-- A part of a path without loose pairs. -/
theorem isChain_of_forall {u₀ π v₀ : List End} {C : Set ℕ}
    (h : ∀ u v e f, u₀ ++ π ++ v₀ = u ++ [e, f] ++ v → u.length + 1 ∉ C → ¬ IsLoose e f)
    (hC : ∀ k, u₀.length < k → k < u₀.length + π.length → k ∉ C) :
    π.IsChain fun e f => ¬ IsLoose e f := by
  refine List.isChain_iff_forall_rel_of_append_cons_cons.2 fun a b l₁ l₂ hl => ?_
  refine h (u₀ ++ l₁) (l₂ ++ v₀) a b (by simp [hl]) (hC _ ?_ ?_) <;> simp [hl] <;> omega

/-- **Every path without loose pairs in one side is one of these.** -/
theorem exists_piecePath_eq {p q : Fin 3 → ℕ} {x : Fin 3 → Bool} {π : List End}
    (hl : letters π = triangleWord x p q) (hf : Fits 0 π 0)
    (h : ∀ u v e f, π = u ++ [e, f] ++ v → u.length + 1 ∉ corners p q → ¬ IsLoose e f) :
    ∃ d : PieceCount p q, π = piecePath x d := by
  obtain ⟨π', π₂, rfl, hl', hl₂⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨π₀, π₁, rfl, hl₀, hl₁⟩ := List.map_eq_append_iff.1 hl'
  have e₀ : π₀.length = p 0 + q 0 := by
    simpa [length_sideWord] using congrArg List.length hl₀
  have e₁ : π₁.length = p 1 + q 1 := by
    simpa [length_sideWord] using congrArg List.length hl₁
  have e₂ : π₂.length = p 2 + q 2 := by
    simpa [length_sideWord] using congrArg List.length hl₂
  obtain ⟨a₀, a₁, a₂, b₀, b₁, b₂, ha, hb, hab, rfl⟩ := exists_sidePath hl₀
    (isChain_of_forall (u₀ := []) (v₀ := π₁ ++ π₂) (by simpa using h)
      (by simp [corners, e₀]; omega))
  obtain ⟨n₀, n₁, n₂, m₀, m₁, m₂, hn, hm, hnm, rfl⟩ := exists_sidePath hl₁
    (isChain_of_forall h (by simp [corners, e₀, e₁]; omega))
  obtain ⟨c₀, c₁, c₂, d₀, d₁, d₂, hc, hd, hcd, rfl⟩ := exists_sidePath hl₂
    (isChain_of_forall (u₀ := sidePath (x 0) .. ++ sidePath (x 1) ..) (v₀ := [])
      (by simpa only [List.append_nil] using h) (by simp [corners, e₀, e₁, e₂]; omega))
  clear h hl hl' hl₀ hl₁ hl₂ e₀ e₁ e₂
  rw [List.append_assoc, ← List.append_nil (sidePath (x 2) ..)] at hf
  obtain ⟨s, t, hs, ht, h₃, hf⟩ := (fits_sidePath_append le_rfl le_rfl ..).1 hf
  obtain ⟨s', t', hs', ht', h₄, hf⟩ := (fits_sidePath_append hs ht ..).1 hf
  obtain ⟨s'', t'', -, -, h₅, hf⟩ := (fits_sidePath_append hs' ht' ..).1 hf
  obtain ⟨rfl, rfl⟩ : s'' = 0 ∧ t'' = 0 := Prod.mk.inj hf
  have k₀ : a₁ = 0 ∧ a₂ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ s = p 0 ∧ t = q 0 := by
    cases hx : x 0 <;> simp [IsSideStep, hx] at h₃ ha hb <;> omega
  have k₂ : c₀ = 0 ∧ c₁ = 0 ∧ d₀ = 0 ∧ d₁ = 0 ∧ s' = q 2 ∧ t' = p 2 := by
    cases hx : x 2 <;> simp [IsSideStep, hx] at h₅ hc hd <;> omega
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := k₀
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := k₂
  simp only [Nat.add_zero, Nat.zero_add] at ha hb hc hd
  subst ha hb hc hd
  obtain ⟨d, h₀, h₁, h₂, h₃, h₄, h₅⟩ := exists_pieceCount_of_isSideStep hn hm hnm h₄
  refine ⟨d, ?_⟩
  rw [piecePath, List.append_assoc, ← h₀, ← h₁, ← h₂, ← h₃, ← h₄, ← h₅]

end FurtherTheorems.SLnInjective
