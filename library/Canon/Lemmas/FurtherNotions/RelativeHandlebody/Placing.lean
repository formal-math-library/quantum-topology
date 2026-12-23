/-
Every normal form of Kirby tangles is realised by a relative 2-handlebody.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Realises
import Canon.Lemmas.FurtherNotions.KirbyHandles.Placed
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardLink
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Thin

/-!
# Framed tangles at the places of the legs

An undotted tangle draws a framed tangle whose ends are the ends of the legs of the standard form.
So every normal form of Kirby tangles is realised by a relative 2-handlebody.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isPlaced`: every undotted tangle draws a tangle in place.
* `FurtherNotions.KirbyHandles.NormalForm.exists_realises`: every normal form is realised.
-/

open Set

namespace FurtherNotions.RelativeHandlebody

open KirbyHandles KirbyHandles.Undotted

variable {s t m : ℕ} {k : ℕ → ℕ}

/-- The places of the legs at the height `1`. -/
theorem exists_finset_lowerLegs (s m : ℕ) (k : ℕ → ℕ) : ∃ P : Finset ℝ,
    P.card = 2 * (s + ∑ i : Fin m, k i) ∧ (∀ x ∈ P, 0 < x ∧ x < 2 * ((s : ℝ) + m)) ∧
      ∀ x, x ∈ P ↔ !₂[x, 0, 1] ∈ lowerLegs s m k 1 := by
  have hface : ∀ e : Strand s m 0 k × Bool, e.1.1.face 3 = 0 := by
    rintro ⟨⟨i | i | i, j⟩, b⟩
    exacts [rfl, rfl, i.elim0]
  have hinj : Function.Injective fun e : Strand s m 0 k × Bool => e.1.place e.2 := fun e e' h =>
    strandEnd_injective (h := 3) (by norm_num) <| by
      simp only [strandEnd, hface]
      exact congrArg (fun x => (x, 0, 0)) h
  refine ⟨Finset.univ.image fun e : Strand s m 0 k × Bool => e.1.place e.2, ?_, fun x hx => ?_,
    fun x => ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_sigma, Fintype.card_bool, mul_comm]
    simp only [Fintype.card_fin, Fintype.sum_sum_type]
    simp [Stand.count]
  · obtain ⟨⟨σ, b⟩, -, rfl⟩ := Finset.mem_image.1 hx
    have h1 := abs_lt.1 σ.abs_shift_lt
    have h2 : σ.1.number + 1 ≤ s + m := by
      obtain ⟨i | i | i, j⟩ := σ
      · exact i.2.trans_le (Nat.le_add_right s m)
      · exact Nat.add_lt_add_left i.2 s
      · exact i.elim0
    have h2 : (σ.1.number : ℝ) + 1 ≤ s + m := by exact_mod_cast h2
    have h3 : (0 : ℝ) ≤ σ.1.number := Nat.cast_nonneg _
    cases b <;> simp only [Strand.place] <;> constructor <;> linarith
  · have h1 : !₂[x, 0, 1] ∈ lowerLegs s m k 1 ↔
        boxPoint (x, 0, 0) ∈ lowerLegs s m k 1 ∪ upperLegs 0 3 1 := by
      simp [boxPoint, upperLegs]
    have h2 : (2 : ℝ) < 3 := by norm_num
    simp only [h1, mem_legs_union_iff, boxPoint_mem_strandLeg_iff h2 (Or.inl rfl), ← Prod.exists',
      strandEnd, hface, Prod.mk.injEq, and_true, Finset.mem_image, Finset.mem_univ, true_and]

/-- **Every undotted tangle draws a framed tangle in place**, in a box of any height and of any
sufficiently large width. -/
theorem exists_isPlaced {A : Undotted} (T : A ⟶ bundle (2 * t))
    (hA : A.rank = 2 * (s + ∑ i : Fin m, k i)) {w h : ℝ} (hw : 0 < w) (hsm : 2 * ((s : ℝ) + m) ≤ w)
    (ht : 2 * (t : ℝ) ≤ w) (hh : 0 < h) :
    ∃ (a c : ℕ) (S : FramedTangleB a c),
      Draws T S ∧ IsPlaced s t m k S ∧ S.width = w ∧ S.height = h := by
  obtain ⟨P, hPc, hPw, hP⟩ := exists_finset_lowerLegs s m k
  obtain ⟨Q, hQc, hQw, hQ⟩ := exists_finset_lowerLegs t 0 k
  obtain ⟨a, c, S, hS, rfl, rfl, hv, hb, hSP, hSQ⟩ := exists_draws_places T hw hh
    (fun z hz => ⟨(hPw z hz).1, (hPw z hz).2.trans_le hsm⟩)
    (fun z hz => ⟨(hQw z hz).1, (hQw z hz).2.trans_le (by simpa using ht)⟩)
    (hPc.trans hA.symm) (by simpa using hQc)
  refine ⟨a, c, S, hS, ⟨hv, hb, fun x => (hSP x).trans (hP x), fun x => ?_⟩, rfl, rfl⟩
  rw [hSQ, hQ]
  simp [lowerLegs, upperLegs, add_assoc, one_add_one_eq_two, show (2 : ℝ) - 1 = 1 by norm_num]

end FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyHandles.NormalForm

open RelativeHandlebody

variable {s t : ℕ}

/-- The tangle of a normal form starts from the lower ends and the feet of the 1-handles. -/
theorem rank_withStates (a : ℕ) (l : List ℕ) :
    (AdjoinedStates.withStates legs (Undotted.bundle a) l).rank = a + 2 * l.sum := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    have e : (AdjoinedStates.withStates legs (Undotted.bundle a) (n :: l)).rank =
        (AdjoinedStates.withStates legs (Undotted.bundle a) l).rank + (n + n) := rfl
    rw [e, ih, List.sum_cons]
    ring

/-- The numbers of strands of the standing handles. -/
theorem sum_legNumber {a b : ℕ} (x : NormalForm a b) :
    ∑ i : Fin x.states.length, x.legNumber i = x.states.sum := by
  rw [← List.sum_reverse, ← Fin.sum_univ_getElem, Fin.sum_univ_eq_sum_range x.legNumber,
    ← List.length_reverse, ← Fin.sum_univ_eq_sum_range x.legNumber]
  exact Finset.sum_congr rfl fun i _ => List.getD_eq_getElem _ _ i.2

/-- The undotted tangle of a normal form draws a framed tangle in place, in a wide box. -/
theorem exists_isPlaced (x : NormalForm (2 * s) (2 * t)) : ∃ (a c : ℕ) (S : FramedTangleB a c),
    Undotted.Draws x.hom S ∧ IsPlaced s t x.states.length x.legNumber S ∧
      2 * ((s : ℝ) + x.states.length) ≤ S.width := by
  have hs : (0 : ℝ) ≤ s := s.cast_nonneg
  have ht : (0 : ℝ) ≤ t := t.cast_nonneg
  have hm : (0 : ℝ) ≤ x.states.length := Nat.cast_nonneg _
  obtain ⟨a, c, S, hx, hS, hw, -⟩ := RelativeHandlebody.exists_isPlaced (s := s) (k := x.legNumber)
    (w := 2 * (s + x.states.length + t) + 1) x.hom
    (by rw [rank_withStates, sum_legNumber, mul_add]) (by linarith) (by linarith) (by linarith)
    one_pos
  exact ⟨a, c, S, hx, hS, by linarith⟩

/-- **Every normal form is realised by a relative 2-handlebody.** -/
theorem exists_realises (x : NormalForm (2 * s) (2 * t)) : ∃ W : Handlebody s t, x.Realises W := by
  obtain ⟨a, c, S, hx, hS, -⟩ := x.exists_isPlaced
  obtain ⟨ε₀, hε₀, hε⟩ := exists_isThin hS.hasBlackboardEnds
  obtain ⟨W, hW, -⟩ := hS.exists_isBuiltFrom (hε ε₀ hε₀ le_rfl)
  exact ⟨W, a, c, S, hx, hW⟩

end FurtherNotions.KirbyHandles.NormalForm
