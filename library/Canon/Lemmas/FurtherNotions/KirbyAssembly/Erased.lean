/-
A standing 1-handle with a cap between its innermost legs is deleted.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.FromBuilt
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Pushed
import Canon.Lemmas.FurtherNotions.KirbyErase.CapCups
import Canon.Lemmas.FurtherNotions.KirbyErase.LoopDeleted
import Canon.Lemmas.FurtherNotions.KirbyErase.PageSlides
import Canon.Lemmas.FurtherNotions.KirbyErase.PageTrace
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.TransportMoves

/-!
# Deleting a standing handle

When the innermost legs on the two feet of the last standing 1-handle are joined by a cap, this cap
and the legs form a component that runs once through the handle.  The other strands slide off the
handle over this component and become nested minima, and then the handle and the component cancel.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_erased`: the relative 2-handlebodies built from the two
  drawings are 2-equivalent.
* `FurtherNotions.KirbyHandles.NormalForm.alike_erase`: the step between normal forms.
-/

open CategoryTheory MonoidalCategory Set
open FurtherNotions.AdjoinedStates FurtherNotions.KirbySteps FurtherNotions.RelativeHandlebody

namespace FurtherNotions.RelativeHandlebody

open KirbyHandles KirbyHandles.Undotted KirbyErase

variable {s t m n : ℕ} {k : ℕ → ℕ} {x : ℝ}

/-- The places of the legs on the two feet of a standing handle with `n + 1` strands. -/
theorem exists_leg_iff {i : ℕ} :
    ((∃ j < n + 1, x = (2 * i : ℕ) + 1 / 2 + offset (n + 1) j) ∨
      ∃ j < n + 1, x = (2 * i + 1 : ℕ) + 1 / 2 + offset (n + 1) j) ↔
      ∃ j < n + 1, |x - (2 * i + 1)| = half n j := by
  have e (j : ℕ) : half n j = 1 / 2 - offset (n + 1) j := rfl
  push_cast
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · have := (half_mem (Nat.le_of_lt_succ hj)).1
      refine ⟨j, hj, ?_⟩
      rw [abs_of_neg] <;> linarith [e j]
    · obtain ⟨l, hl, h⟩ := exists_eq_neg_offset ⟨j, hj, rfl⟩
      have := (half_mem (Nat.le_of_lt_succ hl)).1
      refine ⟨l, hl, ?_⟩
      rw [abs_of_pos] <;> linarith [e l]
  · rintro ⟨j, hj, h⟩
    obtain h | h := (abs_eq (by linarith [(half_mem (Nat.le_of_lt_succ hj)).1])).1 h
    · obtain ⟨l, hl, h'⟩ := exists_eq_neg_offset ⟨j, hj, rfl⟩
      exact .inr ⟨l, hl, by linarith [e j]⟩
    · exact .inl ⟨j, hj, by linarith [e j]⟩

/-- The lower ends of the part of a framed tangle below the height `7`. -/
theorem mem_carrier_zero_iff {a c : ℕ} {S : FramedTangleB a c} {C : Set (ℝ × ℝ)}
    {G : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} (h : S.framing = upright C ∪ G)
    (hG : ∀ q ∈ G, 7 ≤ q.1.2.2) : (x, 0, 0) ∈ S.carrier ↔ (x, 0) ∈ C := by
  rw [mem_carrier_iff_exists_framing, h]
  constructor
  · rintro ⟨ν, ⟨⟨x', z'⟩, hp, e⟩ | hq⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj (congrArg Prod.fst e)
      obtain rfl : x = x' := e1
      obtain rfl : 0 = z' := congrArg Prod.snd e2
      exact hp
    · exact absurd (hG _ hq) (by norm_num)
  · exact fun hp => ⟨_, .inl ⟨_, hp, rfl⟩⟩

/-- **The last standing handle is deleted** together with the component that runs once through
it. -/
theorem exists_erased {A : Undotted} (hk : k m = n + 1)
    (hA : A.rank = 2 * (s + ∑ i : Fin m, k i)) (T : A ⊗ KirbyHandles.legs n ⟶ bundle (2 * t)) :
    ∃ (a c a' c' : ℕ) (S : FramedTangleB a c) (S' : FramedTangleB a' c') (W W' : Handlebody s t),
      Draws (A ◁ innerCap n ≫ T) S ∧ Draws ((ρ_ A).inv ≫ A ◁ minima n ≫ T) S' ∧
        W.IsBuiltFrom (m + 1) k S ∧ W'.IsBuiltFrom m k S' ∧ W.TwoEquivalent W' := by
  obtain ⟨P, hPc, hPw, hP⟩ := exists_finset_lowerLegs s m k
  obtain ⟨Q, hQc, hQw, hQ⟩ := exists_finset_lowerLegs t 0 k
  have ht0 : (0 : ℝ) ≤ t := t.cast_nonneg
  have hsm : (0 : ℝ) ≤ (s + m : ℕ) := Nat.cast_nonneg _
  have hP' : ∀ x ∈ P, 0 < x ∧ x < 2 * (s + m : ℕ) := fun x hx => by
    rw [Nat.cast_add]
    exact hPw x hx
  obtain ⟨a, c, a', c', S, S', G, hS, hS', ⟨-, hSh, hSv, hSb⟩, ⟨-, hSh', hSv', hSb'⟩, hG, hG', hG7,
    hSQ, hSQ'⟩ := exists_capCups (x₀ := 2 * (s + m : ℕ) + 1) (w := 2 * (s + m : ℕ) + 2 + 2 * t)
    (h := 8) T (hPc.trans hA.symm) (hQc.trans (by simp)) (by linarith)
    (fun x hx => ⟨(hP' x hx).1, by linarith [(hP' x hx).2]⟩) (by linarith)
    (fun x hx => ⟨(hQw x hx).1, (hQw x hx).2.trans_le (by
      rw [Nat.cast_zero, add_zero]
      linarith)⟩) (by norm_num)
  have hG0 : ∀ q ∈ G, 7 ≤ q.1.2.2 := fun q hq => by simpa using hG7.self_of_nhds q hq
  -- the framed tangles are in place
  have hpl : IsPlaced s t (m + 1) k S := by
    refine ⟨hSv, hSb, fun x => ?_, fun x => ?_⟩
    · have e : (∃ j < n + 1, |x - (2 * (s + m : ℕ) + 1)| = half n j) ↔
          (∃ j < n, |x - (2 * (s + m : ℕ) + 1)| = half n j) ∨
            |x - (2 * (s + m : ℕ) + 1)| = half n n := by
        simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, exists_eq_left]
      rw [mem_carrier_zero_iff hG hG0, mem_lowerLegs_succ, ← hP, hk, exists_leg_iff, e, ← or_assoc]
      exact or_congr (or_congr (and_iff_left (by norm_num)) (and_iff_left (by norm_num)))
        ((mem_cap_iff_of_le zero_le_one).trans (and_iff_right le_rfl))
    · rw [hSh, hSQ, hQ]
      simp [lowerLegs, upperLegs, add_assoc, one_add_one_eq_two, show (2 : ℝ) - 1 = 1 by norm_num]
  have hpl' : IsPlaced s t m k S' := by
    refine ⟨hSv', hSb', fun x => ?_, fun x => ?_⟩
    · rw [mem_carrier_zero_iff hG' hG0, ← hP]
      exact ⟨fun h => (h.resolve_right fun h => absurd (le_of_mem_cups h).1 (by norm_num)).1,
        fun h => .inl ⟨h, by norm_num⟩⟩
    · rw [hSh', hSQ', hQ]
      simp [lowerLegs, upperLegs, add_assoc, one_add_one_eq_two, show (2 : ℝ) - 1 = 1 by norm_num]
  obtain ⟨ε, hε, hεS, hεS', hεG⟩ : ∃ ε, 0 < ε ∧ IsThin ε S ∧ IsThin ε S' ∧
      ∀ q ∈ G, ∀ r, |r| ≤ ε → 7 ≤ (q.1 + r • q.2).2.2 := by
    obtain ⟨ε₁, h1, h1'⟩ := exists_isThin hSb
    obtain ⟨ε₂, h2, h2'⟩ := exists_isThin hSb'
    obtain ⟨ε₃, h3, h3'⟩ := Metric.eventually_nhds_iff.1 hG7
    have hε : 0 < min (min ε₁ ε₂) (ε₃ / 2) := lt_min (lt_min h1 h2) (half_pos h3)
    refine ⟨_, hε, h1' _ hε ((min_le_left _ _).trans (min_le_left _ _)),
      h2' _ hε ((min_le_left _ _).trans (min_le_right _ _)), fun q hq r hr => h3' ?_ q hq⟩
    rw [Real.dist_eq, sub_zero]
    exact (hr.trans (min_le_right _ _)).trans_lt (half_lt_self h3)
  obtain ⟨W, hW, hWt⟩ := hpl.exists_isBuiltFrom hεS
  have hWh : 9 ≤ W.height := by
    rw [hW.height_eq, hSh]
    norm_num
  have hpage := isPage_standing hWh hW.handles_eq
  obtain ⟨x₀⟩ : Nonempty W.region.Front := by
    have h2 : pageHeight (1 / 16) (page (1 / 16) 0 2) = 2 := by
      rw [pageHeight_page (by norm_num), abs_two]
    refine ⟨W.region.toFront ⟨_, hpage.flatPoint_mem_outside (η := 1 / 16)
      (p := (page (1 / 16) 0 2, 0)) (by norm_num) ?_⟩⟩
    refine ⟨?_, ?_, ?_⟩ <;> rw [h2] <;> norm_num [page]
  obtain ⟨L, hL, hL1, hL2⟩ := exists_pageSlides hpage x₀ hε fun z hz y =>
    pageChart_mem_iff (by rw [hSh]; norm_num) (fun x hx => (hP' x hx).2) hk hG hεG hW.height_eq
      hW.handles_eq hWt x₀ hz y
  have hLt := trace_slid (by rw [hSh]; norm_num) (hSh'.trans hSh.symm) (fun x hx => (hP' x hx).2)
    hG hG' hεG hW.height_eq hW.handles_eq hWt hL1 hL2
  obtain ⟨W', hW', hWW⟩ := exists_isCancellingPair_capLoop hpl' hεS' (by rw [hSh']; norm_num) hG'
    (fun q hq r hr => by linarith [hεG q hq r hr]) (W := W.withLink L)
    (hW.height_eq.trans (by rw [hSh, hSh'])) hW.handles_eq hLt
  exact ⟨a, c, a', c', S, S', W, W', hS, hS', hW, hW',
    (IsLinkEquivalent.twoEquivalent hL).trans _ _ _ (.symm _ _ (.rel _ _ (.inr (.inl hWW))))⟩

end FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyHandles.NormalForm

open Undotted

variable {s t : ℕ}

/-- **A standing handle and a component that runs once through it are deleted.** -/
theorem alike_erase (l : List ℕ) (n : ℕ)
    (T : withStates legs (bundle (2 * s)) l ⊗ legs n ⟶ bundle (2 * t)) :
    Alike (s := s) (t := t) ⟨(n + 1) :: l, _ ◁ innerCap n ≫ T⟩
      ⟨l, (ρ_ _).inv ≫ _ ◁ minima n ≫ T⟩ := by
  have hsum := sum_legNumber (⟨(n + 1) :: l, _ ◁ innerCap n ≫ T⟩ : NormalForm (2 * s) (2 * t))
  rw [show List.length ((n + 1) :: l) = l.length + 1 from rfl, Fin.sum_univ_castSucc, Fin.val_last,
    legNumber_length, List.sum_cons, add_comm (n + 1), add_left_inj] at hsum
  obtain ⟨a, c, a', c', S, S', W, W', hS, hS', hW, hW', hWW⟩ := exists_erased (s := s) (t := t)
    (m := l.length)
    (k := legNumber (⟨(n + 1) :: l, _ ◁ innerCap n ≫ T⟩ : NormalForm (2 * s) (2 * t)))
    (legNumber_length _ _ _)
    (by rw [rank_withStates, mul_add]; exact congrArg (2 * s + 2 * ·) hsum.symm) T
  exact ⟨W, W', ⟨a, c, S, hS, hW⟩,
    ⟨a', c', S', hS', hW'.congr fun i hi => legNumber_of_lt _ _ _ hi⟩, hWW⟩

end FurtherNotions.KirbyHandles.NormalForm
