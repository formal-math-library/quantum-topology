/-
The model of a finger move of two planes in `ℂ²`.
-/
import Canon.Published3.FourManifold.FingerMove

/-!
# The model of a finger move

Two disjoint planes of `ℂ²` with a cone of height `2` that is pushed from the first across the
second.

## Main results

* `Published3.FingerModel.exists_eq_one_iff`: a profile passes the height `1` at two points.
* `Published3.FingerModel.isFingerProfile_cone`: the cone is a finger profile.
* `Published3.FingerModel.bijOn_sheets`: the two planes are covered once.
-/

open Set Topology Complex

noncomputable section

namespace Published3.FingerModel

open FourManifold

/-- A finger profile takes the value `1` at exactly two points of the real axis. -/
theorem exists_eq_one_iff {φ : ℂ → ℝ} (h : IsFingerProfile φ) :
    ∃ a b : ℝ, a < b ∧ ∀ x : ℝ, φ x = 1 ↔ x = a ∨ x = b := by
  obtain ⟨a, b, hab, hlt, hle⟩ := h.exists_interval
  have h1 : ∀ x : ℝ, 1 < φ x ↔ a < x ∧ x < b := fun x => Set.ext_iff.1 hlt x
  have h2 : ∀ x : ℝ, 1 ≤ φ x ↔ a ≤ x ∧ x ≤ b := fun x => Set.ext_iff.1 hle x
  refine ⟨a, b, hab, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have h3 := (h2 x).1 hx.ge
    by_contra hne
    push Not at hne
    exact absurd ((h1 x).2 ⟨lt_of_le_of_ne h3.1 hne.1.symm, lt_of_le_of_ne h3.2 hne.2⟩)
      (by simp [hx])
  · rintro (rfl | rfl)
    · exact le_antisymm (not_lt.1 fun hx => lt_irrefl _ ((h1 _).1 hx).1) ((h2 _).2 ⟨le_rfl, hab.le⟩)
    · exact le_antisymm (not_lt.1 fun hx => lt_irrefl _ ((h1 _).1 hx).2) ((h2 _).2 ⟨hab.le, le_rfl⟩)

/-- The cone of height `2` over the disc of radius `2`. -/
def cone (z : ℂ) : ℝ := max 0 (2 - ‖z‖)

/-- The plane `w = 0` for `false`, and the plane `im z = 0`, `re w = 1` for `true`. -/
def sheets (b : Bool) (z : ℂ) : ℂ × ℂ := if b then ((z.re : ℂ), 1 + z.im * I) else (z, 0)

/-- The planes after the move: the first is replaced by the graph of the cone. -/
def pushed (b : Bool) (z : ℂ) : ℂ × ℂ := if b then sheets true z else (z, cone z)

/-- The cone is a finger profile: on the real axis it passes the height `1` at `-1` and `1`. -/
theorem isFingerProfile_cone : IsFingerProfile cone where
  continuous := by unfold cone; fun_prop
  hasCompactSupport := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) fun z hz => by
    rw [mem_closedBall_zero_iff, not_le] at hz
    exact max_eq_left (by linarith)
  exists_interval := by
    refine ⟨-1, 1, by norm_num, Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · simp only [cone, mem_ofPred_eq, lt_max_iff, norm_real, Real.norm_eq_abs, mem_Ioo, ← abs_lt]
      constructor
      · rintro (h | h) <;> linarith
      · exact fun h => Or.inr (by linarith)
    · simp only [cone, mem_ofPred_eq, le_max_iff, norm_real, Real.norm_eq_abs, mem_Icc, ← abs_le]
      constructor
      · rintro (h | h) <;> linarith
      · exact fun h => Or.inr (by linarith)

/-- The two planes are disjoint and each is covered once. -/
theorem injective_sheets : Function.Injective fun s : Σ _ : Bool, ℂ => sheets s.1 s.2 := by
  rintro ⟨b, z⟩ ⟨b', z'⟩ h
  have h2 := congrArg (fun q : ℂ × ℂ => q.2.re) h
  have h3 := congrArg (fun q : ℂ × ℂ => q.1) h
  have h4 := congrArg (fun q : ℂ × ℂ => q.2.im) h
  cases b <;> cases b'
  · simp only [sheets, Bool.false_eq_true, if_false] at h3
    rw [h3]
  · simp [sheets] at h2
  · simp [sheets] at h2
  · have h5 : z = z' := Complex.ext (by simpa [sheets] using h3) (by simpa [sheets] using h4)
    rw [h5]

/-- The images of the two planes. -/
theorem exists_sheets_iff (q : ℂ × ℂ) :
    (∃ s : Σ _ : Bool, ℂ, sheets s.1 s.2 = q) ↔ q.2 = 0 ∨ q.1.im = 0 ∧ q.2.re = 1 := by
  constructor
  · rintro ⟨⟨b, z⟩, rfl⟩
    cases b <;> simp [sheets]
  · rintro (h | ⟨h1, h2⟩)
    · exact ⟨⟨false, q.1⟩, Prod.ext rfl (by simp [sheets, h])⟩
    · refine ⟨⟨true, ⟨q.1.re, q.2.im⟩⟩, Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_)⟩ <;>
        simp [sheets, h1, h2]

/-- The two planes are covered once, in any chart that is the identity on them. -/
theorem bijOn_sheets {e : ℂ × ℂ → ℂ × ℂ}
    (he : ∀ q : ℂ × ℂ, q.2 = 0 ∨ q.1.im = 0 ∧ q.2.re = 1 → e q = q) :
    BijOn (fun s : Σ _ : Bool, ℂ => sheets s.1 s.2) {s | sheets s.1 s.2 ∈ range e}
      (e '' {q | q.2 = 0 ∨ q.1.im = 0 ∧ q.2.re = 1}) := by
  refine ⟨fun s _ => ?_, injective_sheets.injOn, ?_⟩
  · have h := (exists_sheets_iff _).1 ⟨s, rfl⟩
    exact ⟨_, h, he _ h⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨s, hs⟩ := (exists_sheets_iff q).2 hq
    exact ⟨s, ⟨q, by rw [he q hq, hs]⟩, by rw [he q hq]; exact hs⟩

end Published3.FingerModel
