/-
Spanning by the grown A2 webs without arcs and forks in the sides of a polygon.
-/
import Canon.Lemmas.Skein.Spider.A2.Spanning

/-!
# Layered webs in a polygon

The ends of the layered webs with the word `w` are distributed over the sides of a polygon: the
places between two sides are those of `C`. An evaluation that multiplies by scalars under isotopy,
that replaces loops, bigons and squares by smaller webs, and that vanishes on a web with an arc or
a fork in one side has its values in the span of the grown webs of the paths with no such pair of
ends.

## Main definitions

* `FurtherTheorems.SLnInjective.IsLoose`: a pair of ends that belongs to an arc or to a fork.
* `FurtherTheorems.SLnInjective.grownWeb`: a grown web of a path.

## Main results

* `FurtherTheorems.SLnInjective.mem_span_grown_of_span`: the span of grown webs, for evaluations which
  are invariant up to scalars.
* `FurtherTheorems.SLnInjective.mem_span_tight`: the span of the grown webs of a polygon.
-/

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein.A2Layers

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Multiples of a multiple. -/
theorem mem_span_singleton_trans {x y z : M} (h : x ∈ Submodule.span R {y})
    (h' : y ∈ Submodule.span R {z}) : x ∈ Submodule.span R {z} :=
  Submodule.span_le.2 (Set.singleton_subset_iff.2 h') h

/-- Erasing loops changes a value by a scalar. -/
theorem mem_span_of_erase {ev : List Layer → M} {w : List Bool}
    (iso : ∀ l l', exec [] l = some w → Iso [] l l' → ev l ∈ Submodule.span R {ev l'})
    (loop : ∀ (p q : List Layer) (u v : List Bool) (x : Bool), exec [] p = some (u ++ v) →
      exec (u ++ v) q = some w →
      ev (p ++ shift u.length (loopWeb x) ++ q) ∈ Submodule.span R {ev (p ++ q)})
    {l l' : List Layer} (h : Erase [] l l') (hl : exec [] l = some w) :
    ev l ∈ Submodule.span R {ev l'} := by
  induction h with
  | iso h => exact iso _ _ hl h
  | @trans a b c h₁ _ ih₁ ih₂ =>
    exact mem_span_singleton_trans (ih₁ hl) (ih₂ (h₁.exec_eq.symm.trans hl))
  | @erase u v p x q hp =>
    refine loop p q u v x hp ?_
    have h := (Erase.erase p x q hp).exec_eq.symm.trans hl
    rwa [exec_append, hp, Option.bind_some] at h

/-- The values of all webs lie in the span of the values of grown webs, for an evaluation which is
invariant up to scalars. -/
theorem mem_span_grown_of_span (ev : List Layer → M) {w : List Bool}
    (iso : ∀ l l', exec [] l = some w → Iso [] l l' → ev l ∈ Submodule.span R {ev l'})
    (loop : ∀ (p q : List Layer) (u v : List Bool) (x : Bool), exec [] p = some (u ++ v) →
      exec (u ++ v) q = some w →
      ev (p ++ shift u.length (loopWeb x) ++ q) ∈ Submodule.span R {ev (p ++ q)})
    (bad : ∀ (p q : List Layer) (u v d : List Bool) (B : List Layer), Bad d B →
      exec [] p = some (u ++ d ++ v) → exec (u ++ d ++ v) q = some w →
      ev (p ++ shift u.length B ++ q) ∈ Submodule.span R (ev ''
        {l | exec [] l = some w ∧ vertices l < vertices (p ++ shift u.length B ++ q)}))
    (l : List Layer) (hl : exec [] l = some w) :
    ev l ∈ Submodule.span R (ev '' {g | (∃ π, Grow π g) ∧ exec [] g = some w}) := by
  induction hV : vertices l using Nat.strong_induction_on generalizing l with
  | _ V ih =>
    obtain ⟨l', hi, hc⟩ := good_of_exec hl
    have hl' : exec [] l' = some w := hi.exec_eq.symm.trans hl
    have hV' : vertices l' = V := hi.vertices_eq.symm.trans hV
    refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_) (mem_span_of_erase iso loop hi hl)
    rw [SetLike.mem_coe]
    rcases hc with ⟨u, v, d, B, p, q, hB, hp, h⟩ | ⟨π, hπ⟩
    · have hl'' : exec [] (p ++ shift u.length B ++ q) = some w := h.exec_eq.symm.trans hl'
      have hV'' : vertices (p ++ shift u.length B ++ q) = V := h.vertices_eq.symm.trans hV'
      have hq : exec (u ++ d ++ v) q = some w := by
        rw [exec_append, exec_append, hp, Option.bind_some, exec_shift hB.exec_eq u v,
          Option.bind_some] at hl''
        exact hl''
      refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_) (iso _ _ hl' h)
      refine Submodule.span_le.2 ?_ (bad p q u v d B hB hp hq)
      rintro _ ⟨l₁, ⟨h₁, h₂⟩, rfl⟩
      rw [hV''] at h₂
      exact ih _ h₂ l₁ h₁ rfl
    · exact Submodule.subset_span ⟨l', ⟨⟨π, hπ⟩, hl'⟩, rfl⟩

/-- Two neighbouring ends which belong to a fork or to an arc. -/
def IsLoose (e f : End) : Prop :=
  (e.1 = f.1 ∧ e.2 < f.2) ∨ (f.1 = !e.1 ∧ e.2 = 0 ∧ f.2 = 2)

open Classical in
/-- A grown web of a path. -/
def grownWeb (π : List End) : List Layer :=
  if h : Fits 0 π 0 then (exists_grow π h).choose else []

/-- The grown web of a returning path is grown. -/
theorem grow_grownWeb {π : List End} (h : Fits 0 π 0) : Grow π (grownWeb π) := by
  rw [grownWeb, dif_pos h]
  exact (exists_grow π h).choose_spec

/-- **Webs in a polygon.** If arcs and forks in one side are sent to zero, then the values of all
webs lie in the span of the values of the grown webs of the paths without loose pairs of ends in
one side. -/
theorem mem_span_tight (ev : List Layer → M) {w : List Bool} (C : Set ℕ)
    (iso : ∀ l l', exec [] l = some w → Iso [] l l' → ev l ∈ Submodule.span R {ev l'})
    (loop : ∀ (p q : List Layer) (u v : List Bool) (x : Bool), exec [] p = some (u ++ v) →
      exec (u ++ v) q = some w →
      ev (p ++ shift u.length (loopWeb x) ++ q) ∈ Submodule.span R {ev (p ++ q)})
    (bad : ∀ (p q : List Layer) (u v d : List Bool) (B : List Layer), Bad d B →
      exec [] p = some (u ++ d ++ v) → exec (u ++ d ++ v) q = some w →
      ev (p ++ shift u.length B ++ q) ∈ Submodule.span R (ev ''
        {l | exec [] l = some w ∧ vertices l < vertices (p ++ shift u.length B ++ q)}))
    (cup : ∀ (l : List Layer) (u v : List Bool) (x : Bool), exec [] l = some (u ++ v) →
      u ++ [x, !x] ++ v = w → u.length + 1 ∉ C → ev (l ++ [(u.length, .cup x)]) = 0)
    (hfork : ∀ (l : List Layer) (u v : List Bool) (x : Bool), exec [] l = some (u ++ [!x] ++ v) →
      u ++ [x, x] ++ v = w → u.length + 1 ∉ C → ev (l ++ fork u.length x) = 0)
    (l : List Layer) (hl : exec [] l = some w) :
    ev l ∈ Submodule.span R ((fun π => ev (grownWeb π)) '' {π | letters π = w ∧ Fits 0 π 0 ∧
      ∀ u v e f, π = u ++ [e, f] ++ v → u.length + 1 ∉ C → ¬ IsLoose e f}) := by
  refine Submodule.span_le.2 ?_ (mem_span_grown_of_span ev iso loop bad l hl)
  rintro _ ⟨g, ⟨⟨π, hπ⟩, hg⟩, rfl⟩
  have hw : letters π = w := Option.some.inj (hπ.exec_eq.symm.trans hg)
  by_cases h : ∀ u v e f, π = u ++ [e, f] ++ v → u.length + 1 ∉ C → ¬ IsLoose e f
  · have hs := iso _ _ hg (hπ.iso (grow_grownWeb hπ.fits))
    refine Submodule.span_le.2 (Set.singleton_subset_iff.2 ?_) hs
    exact Submodule.subset_span ⟨π, ⟨hw, hπ.fits, h⟩, rfl⟩
  · push Not at h
    obtain ⟨u, v, e, f, rfl, hC, hef⟩ := h
    obtain ⟨pre, p, hr, hz⟩ : ∃ pre p, Rule pre [e, f] p ∧
        ∀ l₀, exec [] l₀ = some (letters (u ++ pre ++ v)) → ev (l₀ ++ shift u.length p) = 0 := by
      obtain ⟨x, a⟩ := e
      obtain ⟨y, b⟩ := f
      rcases hef with ⟨hxy, hab⟩ | ⟨hxy, ha, hb⟩
      · obtain rfl : x = y := hxy
        have hab' : (a : ℕ) < b := hab
        refine ⟨_, _, Rule.fork x a b ⟨a + b - 1, by omega⟩ hab (by simp; omega), fun l₀ h₀ => ?_⟩
        rw [shift_fork, Nat.add_zero, show u.length = (letters u).length by simp]
        exact hfork l₀ (letters u) (letters v) x (by simpa [letters] using h₀)
          (by simpa [letters] using hw) (by simpa using hC)
      · obtain rfl : y = !x := hxy
        obtain rfl : a = 0 := ha
        obtain rfl : b = 2 := hb
        refine ⟨_, _, Rule.cup x, fun l₀ h₀ => ?_⟩
        have h := cup l₀ (letters u) (letters v) x (by simpa [letters] using h₀)
          (by simpa [letters] using hw) (by simpa using hC)
        simpa [shift] using h
    obtain ⟨l₀, g₀, hi⟩ := hπ.exists_iso_of_step (Step.mk u v hr)
    have h := iso _ _ hg hi
    rw [hz l₀ g₀.exec_eq, Submodule.span_zero_singleton] at h
    rw [SetLike.mem_coe, (Submodule.mem_bot R).1 h]
    exact zero_mem _

end FurtherTheorems.SLnInjective
