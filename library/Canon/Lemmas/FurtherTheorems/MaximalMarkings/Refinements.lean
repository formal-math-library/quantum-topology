/-
The finest refinements of an element are joined if this holds for two steps.
-/
import Mathlib.Data.Set.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto

/-!
# The finest refinements of an element

In a system of elements which are refined step by step, any two of the finest refinements of one
element are joined by steps and exchanges between such refinements.  It suffices to look at two
steps which end at the same element.

## Main result

* `FurtherTheorems.MaximalMarkings.IsRefinement.joined`
-/

open Relation

namespace FurtherTheorems.MaximalMarkings

variable {K : Type*} {r s : K → K → Prop} {μ : K → ℕ} {m a b N : K}

/-- A step of the relation `r` is *proper* when it leads nearer to the finest elements, those with
`μ m = 0`. -/
def IsProper (r : K → K → Prop) (μ : K → ℕ) (N m : K) : Prop :=
  r N m ∧ μ N < μ m

/-- The relation `r N m` says that `N` refines `m` by one step, and `μ` measures the distance from
the finest elements.  Two proper steps to `m` are joined by such steps, where neighbours have a
common proper refinement or are finest elements in the relation `s`.  For every other step there is
a way round. -/
structure IsRefinement (r s : K → K → Prop) (μ : K → ℕ) : Prop where
  exists_proper : ∀ m, μ m ≠ 0 → ∃ N, IsProper r μ N m
  proper : ∀ m N N', IsProper r μ N m → IsProper r μ N' m →
    ReflTransGen (fun P Q => IsProper r μ Q m ∧
      ((∃ L, IsProper r μ L P ∧ IsProper r μ L Q) ∨ μ P = 0 ∧ μ Q = 0 ∧ s P Q)) N N'
  improper : ∀ m N, r N m → μ N = 0 ∨ μ N < μ m ∨
    ∃ M L, r M m ∧ r L M ∧ IsProper r μ L N ∧ (μ M < μ m ∨ μ L = 0 ∧ μ M = 0 ∧ μ m = 0)

/-- The finest refinements of `m`. -/
def finest (r : K → K → Prop) (μ : K → ℕ) (m : K) : Set K :=
  {a | μ a = 0 ∧ ReflTransGen r a m}

/-- Two elements are joined in a set when steps and exchanges between its elements lead from the one
to the other. -/
def JoinedIn (r s : K → K → Prop) (T : Set K) : K → K → Prop :=
  ReflTransGen fun x y => (x ∈ T ∧ y ∈ T) ∧ (r x y ∨ r y x ∨ s x y ∨ s y x)

/-- Being joined is symmetric. -/
theorem JoinedIn.symm {T : Set K} (h : JoinedIn r s T a b) : JoinedIn r s T b a :=
  have : Std.Symm fun x y => (x ∈ T ∧ y ∈ T) ∧ (r x y ∨ r y x ∨ s x y ∨ s y x) :=
    ⟨fun _ _ h => ⟨h.1.symm, by tauto⟩⟩
  ReflTransGen.stdSymm.symm _ _ h

/-- Elements joined in a set are joined in every larger one. -/
theorem JoinedIn.mono {T T' : Set K} (hT : T ⊆ T') (h : JoinedIn r s T a b) :
    JoinedIn r s T' a b :=
  ReflTransGen.mono (fun _ _ hxy => ⟨⟨hT hxy.1.1, hT hxy.1.2⟩, hxy.2⟩) _ _ h

/-- Refinements of a refinement are refinements. -/
theorem finest_subset (h : r N m) : finest r μ N ⊆ finest r μ m :=
  fun _ ha => ⟨ha.1, ha.2.tail h⟩

/-- A finest element has no proper refinement. -/
theorem eq_of_mem_finest (hm : μ m = 0) (ha : a ∈ finest (IsProper r μ) μ m) : a = m := by
  obtain h | ⟨N, -, hN⟩ := ha.2.cases_tail
  · exact h.symm
  · exact absurd hN.2 (by omega)

namespace IsRefinement

variable (h : IsRefinement r s μ)
include h

/-- There are finest refinements by proper steps. -/
theorem nonempty_finest (m : K) : (finest (IsProper r μ) μ m).Nonempty := by
  induction hk : μ m using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    by_cases hm : μ m = 0
    · exact ⟨m, hm, .refl⟩
    · obtain ⟨N, hN⟩ := h.exists_proper m hm
      exact (ih _ (hk ▸ hN.2) N rfl).mono (finest_subset hN)

/-- The finest refinements by proper steps are joined. -/
theorem joined_of_proper (ha : a ∈ finest (IsProper r μ) μ m)
    (hb : b ∈ finest (IsProper r μ) μ m) : JoinedIn r s (finest r μ m) a b := by
  induction hk : μ m using Nat.strong_induction_on generalizing m a b with
  | _ k ih =>
    by_cases hm : μ m = 0
    · rw [eq_of_mem_finest hm ha, eq_of_mem_finest hm hb]
      exact .refl
    obtain e | ⟨N, haN, hN⟩ := ha.2.cases_tail
    · exact absurd (e ▸ ha.1) hm
    obtain e | ⟨N', hbN, hN'⟩ := hb.2.cases_tail
    · exact absurd (e ▸ hb.1) hm
    suffices key : ∀ P, ReflTransGen _ N P → IsProper r μ P m ∧
        ∀ c ∈ finest (IsProper r μ) μ P, JoinedIn r s (finest r μ m) a c from
      (key N' (h.proper m N N' hN hN')).2 b ⟨hb.1, hbN⟩
    intro P hP
    induction hP with
    | refl => exact ⟨hN, fun c hc => (ih _ (hk ▸ hN.2) ⟨ha.1, haN⟩ hc rfl).mono
        (finest_subset hN.1)⟩
    | @tail P Q hP hPQ ihP =>
      refine ⟨hPQ.1, fun c hc => ?_⟩
      obtain ⟨L, hLP, hLQ⟩ | ⟨hP0, hQ0, hs⟩ := hPQ.2
      · obtain ⟨e, he⟩ := h.nonempty_finest L
        exact (ihP.2 e (finest_subset hLP he)).trans
          ((ih _ (hk ▸ hPQ.1.2) (finest_subset hLQ he) hc rfl).mono (finest_subset hPQ.1.1))
      · rw [eq_of_mem_finest hQ0 hc]
        exact (ihP.2 P ⟨hP0, .refl⟩).tail
          ⟨⟨⟨hP0, .single ihP.1.1⟩, hQ0, .single hPQ.1.1⟩, .inr (.inr (.inl hs))⟩

/-- After each step some finest refinement is joined to one of the element before it. -/
theorem exists_joined (hN : r N m) : ∃ a ∈ finest (IsProper r μ) μ N,
    ∃ b ∈ finest (IsProper r μ) μ m, JoinedIn r s (finest r μ m) a b := by
  induction hk : μ m using Nat.strong_induction_on generalizing m N with
  | _ k ih =>
    by_cases hlt : μ N < μ m
    · obtain ⟨a, ha⟩ := h.nonempty_finest N
      exact ⟨a, ha, a, finest_subset ⟨hN, hlt⟩ ha, .refl⟩
    obtain hN0 | hlt' | ⟨M, L, hM, hLM, hLN, hlt' | ⟨hL0, hM0, hm0⟩⟩ := h.improper m N hN
    · have hm0 : μ m = 0 := by omega
      exact ⟨N, ⟨hN0, .refl⟩, m, ⟨hm0, .refl⟩,
        .single ⟨⟨⟨hN0, .single hN⟩, hm0, .refl⟩, .inl hN⟩⟩
    · exact absurd hlt' hlt
    · obtain ⟨a, ha, b, hb, hab⟩ := ih _ (hk ▸ hlt') hLM rfl
      exact ⟨a, finest_subset hLN ha, b, finest_subset ⟨hM, hlt'⟩ hb, hab.mono (finest_subset hM)⟩
    · refine ⟨L, ⟨hL0, .single hLN⟩, m, ⟨hm0, .refl⟩, .tail (.single
        ⟨⟨⟨hL0, .tail (.single hLM) hM⟩, hM0, .single hM⟩, .inl hLM⟩) ?_⟩
      exact ⟨⟨⟨hM0, .single hM⟩, hm0, .refl⟩, .inl hM⟩

/-- **The finest refinements of an element are joined.** -/
theorem joined (ha : a ∈ finest r μ m) (hb : b ∈ finest r μ m) :
    JoinedIn r s (finest r μ m) a b := by
  suffices key : ∀ a ∈ finest r μ m, ∀ b ∈ finest (IsProper r μ) μ m,
      JoinedIn r s (finest r μ m) a b by
    obtain ⟨c, hc⟩ := h.nonempty_finest m
    exact (key a ha c hc).trans (key b hb c hc).symm
  clear ha hb
  rintro a ⟨ha0, ha⟩
  induction ha with
  | refl => exact fun b hb => eq_of_mem_finest ha0 hb ▸ .refl
  | @tail N m _ hN ih =>
    intro b hb
    obtain ⟨c, hc, d, hd, hcd⟩ := h.exists_joined hN
    exact (((ih c hc).mono (finest_subset hN)).trans hcd).trans (h.joined_of_proper hd hb)

end IsRefinement

end FurtherTheorems.MaximalMarkings
