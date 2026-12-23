/-
Maps of the strip `ℝ × [-1, 1]` which repeat after one step.
-/
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.UnitInterval

/-!
# Periodic maps of a strip

A closed band is a map of the strip `ℝ × [-1, 1]` which repeats after one step, either as it is
(an annulus) or after the flip `s ↦ -s` of the interval (a Möbius band).  The boundary of the band
is the image of the two lines `s = 1` and `s = -1`: for a Möbius band it is connected
(`Knot.KTG.isConnected_strip_boundary`), for an annulus it is not
(`Knot.KTG.not_isPreconnected_strip_boundary`).
-/

open Set

namespace Knot.KTG

/-- A map `r` of a line of copies of `α` which repeats after one step up to an involution `σ`
takes all its values on the first step. -/
theorem exists_fundamental {α X : Type*} (r : ℝ → α → X) (σ : α → α)
    (hσ : Function.Involutive σ) (h : ∀ t a, r (t + 1) a = r t (σ a)) (t : ℝ) (a : α) :
    ∃ t₀ ∈ Ico (0 : ℝ) 1, ∃ a₀, (a₀ = a ∨ a₀ = σ a) ∧ r t a = r t₀ a₀ := by
  have key : ∀ n : ℕ, ∀ t a, r (t + n) a = r t (σ^[n] a) := by
    intro n
    induction n with
    | zero => intro t a; simp
    | succ n ih =>
      intro t a
      rw [Nat.cast_succ, ← add_assoc, h, ih, ← Function.iterate_succ_apply]
  have hpar : ∀ n : ℕ, ∀ a, σ^[n] a = a ∨ σ^[n] a = σ a := by
    intro n a
    rcases Nat.even_or_odd n with hn | hn
    · exact .inl (by rw [hσ.iterate_even hn]; rfl)
    · exact .inr (by rw [hσ.iterate_odd hn])
  have hfr : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  rcases Int.eq_nat_or_neg ⌊t⌋ with ⟨m, hm | hm⟩
  · refine ⟨Int.fract t, hfr, σ^[m] a, hpar m a, ?_⟩
    rw [← key]
    congr 1
    have := Int.fract_add_floor t
    rw [hm] at this
    exact_mod_cast this.symm
  · refine ⟨Int.fract t, hfr, σ^[m] a, hpar m a, ?_⟩
    have ht : Int.fract t = t + m := by
      have := Int.fract_add_floor t
      rw [hm] at this
      push_cast at this
      linarith
    rw [ht, key, ← Function.iterate_add_apply, hσ.iterate_even (Even.add_self m)]
    rfl

/-- The side `s` of a band after closing up with the sign `ε`: the side `ε * s`. -/
def flipSide (ε : ℤˣ) (s : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 :=
  ⟨((ε : ℤ) : ℝ) * s, by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · simpa using ⟨by linarith [s.2.2], by linarith [s.2.1]⟩⟩

/-- The side `flipSide ε s` is the number `ε * s`. -/
@[simp]
theorem coe_flipSide (ε : ℤˣ) (s : Icc (-1 : ℝ) 1) :
    (flipSide ε s : ℝ) = ((ε : ℤ) : ℝ) * s :=
  rfl

/-- The sign `1` does not move the sides. -/
@[simp]
theorem flipSide_one (s : Icc (-1 : ℝ) 1) : flipSide 1 s = s :=
  Subtype.ext (by simp)

/-- Closing up twice with the same sign gives every side back. -/
theorem flipSide_involutive (ε : ℤˣ) : Function.Involutive (flipSide ε) := by
  intro s
  apply Subtype.ext
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

variable {X : Type*}

/-- The boundary of a strip consists of its two boundary lines, the sides `1` and `-1`. -/
theorem strip_boundary_eq (r : ℝ × Icc (-1 : ℝ) 1 → X) :
    r '' {q | |(q.2 : ℝ)| = 1} =
      (range fun t : ℝ => r (t, ⟨1, by norm_num⟩)) ∪
        range fun t : ℝ => r (t, ⟨-1, by norm_num⟩) := by
  ext x
  constructor
  · rintro ⟨⟨t, s⟩, hq, rfl⟩
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hq with h | h
    · exact .inl ⟨t, congrArg (fun s => r (t, s)) (Subtype.ext h.symm)⟩
    · exact .inr ⟨t, congrArg (fun s => r (t, s)) (Subtype.ext h.symm)⟩
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨(t, ⟨1, by norm_num⟩), by simp, rfl⟩
    · exact ⟨(t, ⟨-1, by norm_num⟩), by simp, rfl⟩

variable [TopologicalSpace X]

/-- The boundary of a strip which repeats after one step and the flip of the interval is
connected: a Möbius band has one boundary circle. -/
theorem isConnected_strip_boundary (r : C(ℝ × Icc (-1 : ℝ) 1, X))
    (h : ∀ t s, r (t + 1, s) = r (t, flipSide (-1) s)) :
    IsConnected (r '' {q | |(q.2 : ℝ)| = 1}) := by
  have hflip : flipSide (-1) ⟨1, by norm_num⟩ = ⟨-1, by norm_num⟩ := by
    apply Subtype.ext
    simp
  have hsub : (range fun t : ℝ => r (t, ⟨-1, by norm_num⟩)) ⊆
      range fun t : ℝ => r (t, ⟨1, by norm_num⟩) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t + 1, by simp only [h, hflip]⟩
  rw [strip_boundary_eq, union_eq_left.2 hsub]
  exact isConnected_range (r.continuous.comp (by fun_prop))

/-- The boundary of a strip which repeats after one step, and is injective on one step, is not
connected: an annulus has two boundary circles. -/
theorem not_isPreconnected_strip_boundary [T2Space X] (r : C(ℝ × Icc (-1 : ℝ) 1, X))
    (h : ∀ t s, r (t + 1, s) = r (t, s)) (hr : InjOn r {q | q.1 ∈ Ico (0 : ℝ) 1}) :
    ¬ IsPreconnected (r '' {q | |(q.2 : ℝ)| = 1}) := by
  intro hpre
  have hred : ∀ (s : Icc (-1 : ℝ) 1) (t : ℝ), ∃ t₀ ∈ Ico (0 : ℝ) 1, r (t, s) = r (t₀, s) := by
    intro s t
    obtain ⟨t₀, ht₀, s₀, hs₀, hq⟩ := exists_fundamental (fun t s => r (t, s)) id
      (fun _ => rfl) h t s
    have hs : s₀ = s := by
      rcases hs₀ with hs₀ | hs₀ <;> exact hs₀
    exact ⟨t₀, ht₀, by rw [hq, hs]⟩
  have hclosed : ∀ s : Icc (-1 : ℝ) 1, IsClosed (range fun t : ℝ => r (t, s)) := by
    intro s
    have : (range fun t : ℝ => r (t, s)) = (fun t : ℝ => r (t, s)) '' Icc 0 1 := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        obtain ⟨t₀, ht₀, hq⟩ := hred s t
        exact ⟨t₀, ⟨ht₀.1, ht₀.2.le⟩, hq.symm⟩
      · rintro ⟨t, -, rfl⟩
        exact ⟨t, rfl⟩
    rw [this]
    exact (isCompact_Icc.image (r.continuous.comp (by fun_prop))).isClosed
  obtain ⟨x, -, ⟨t, ht⟩, ⟨t', ht'⟩⟩ := (isPreconnected_closed_iff.1 hpre) _ _
    (hclosed ⟨1, by norm_num⟩) (hclosed ⟨-1, by norm_num⟩) (strip_boundary_eq r).subset
    ⟨_, ⟨(0, ⟨1, by norm_num⟩), by simp, rfl⟩, ⟨0, rfl⟩⟩
    ⟨_, ⟨(0, ⟨-1, by norm_num⟩), by simp, rfl⟩, ⟨0, rfl⟩⟩
  obtain ⟨t₁, ht₁, e₁⟩ := hred ⟨1, by norm_num⟩ t
  obtain ⟨t₂, ht₂, e₂⟩ := hred ⟨-1, by norm_num⟩ t'
  have heq : r (t₁, ⟨1, by norm_num⟩) = r (t₂, ⟨-1, by norm_num⟩) := by
    rw [← e₁, ← e₂]
    exact ht.trans ht'.symm
  have := hr (x₁ := (t₁, ⟨1, by norm_num⟩)) (x₂ := (t₂, ⟨-1, by norm_num⟩)) ht₁ ht₂ heq
  have h1 : (1 : ℝ) = -1 := congrArg (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.2 : ℝ)) this
  norm_num at h1

end Knot.KTG
