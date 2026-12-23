/-
Simply connected subsets of a unit sphere.
-/
import Canon.Lemmas.Knot.BridgeArcsFree

/-!
# Simply connected subsets of a unit sphere

A subset of the unit sphere of a normed space is simply connected if it contains the great arcs from
its points to one of them.  So are the caps, which are given by linear inequalities.

## Main results

* `IsSimplyConnected.of_greatArcs`
* `IsSimplyConnected.of_lt_linear`
-/

open Metric Set
open scoped unitInterval

namespace IsSimplyConnected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset of the unit sphere is simply connected if it contains the great arcs from its points to
one of them. -/
theorem of_greatArcs {U : Set (sphere (0 : E) 1)} {u : sphere (0 : E) 1} (hu : u ∈ U)
    (h : ∀ z ∈ U, ∀ s ∈ Ico (0 : ℝ) 1, ∃ w ∈ U, ∃ r : ℝ, 0 < r ∧
      r • w.1 = (1 - s) • z.1 + s • u.1) : IsSimplyConnected U := by
  have h' : ∀ (z : U) (s : I), ∃ w ∈ U, ∃ r : ℝ, 0 < r ∧
      r • w.1 = (1 - (s : ℝ)) • z.1.1 + (s : ℝ) • u.1 := fun z s => by
    rcases s.2.2.eq_or_lt with hs | hs
    · exact ⟨u, hu, 1, one_pos, by rw [hs]; simp⟩
    · exact h z z.2 s ⟨s.2.1, hs⟩
  set x : I × U → E := fun p => (1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • u.1 with hx
  have key : ∀ p, x p ≠ 0 ∧ ∃ w ∈ U, ‖x p‖⁻¹ • x p = w.1 := fun p => by
    obtain ⟨w, hw, r, hr, e⟩ := h' p.2 p.1
    have e' : x p = r • w.1 := e.symm
    have hn : ‖x p‖ = r := by
      rw [e', norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one, Real.norm_of_nonneg hr.le]
    refine ⟨norm_ne_zero_iff.1 (hn ▸ hr.ne'), w, hw, ?_⟩
    rw [hn, e', smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hcx : Continuous x := by fun_prop
  have hmem : ∀ p, ‖x p‖⁻¹ • x p ∈ sphere (0 : E) 1 := fun p => by
    obtain ⟨w, -, e⟩ := (key p).2
    exact e ▸ w.2
  have hmemU : ∀ p, (⟨‖x p‖⁻¹ • x p, hmem p⟩ : sphere (0 : E) 1) ∈ U := fun p => by
    obtain ⟨w, hw, e⟩ := (key p).2
    rwa [show (⟨‖x p‖⁻¹ • x p, hmem p⟩ : sphere (0 : E) 1) = w from Subtype.ext e]
  have hF : Continuous fun p => (⟨⟨‖x p‖⁻¹ • x p, hmem p⟩, hmemU p⟩ : U) :=
    ((((hcx.norm).inv₀ fun p => norm_ne_zero_iff.2 (key p).1).smul hcx).subtype_mk _).subtype_mk _
  refine of_id_homotopic_const (x₀ := ⟨u, hu⟩) ⟨⟨⟨_, hF⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact Subtype.ext (Subtype.ext (by simp [hx]))
  · exact Subtype.ext (Subtype.ext (by simp [hx]))

/-- A nonempty set of points of the unit sphere at which two linear functions exceed given
nonnegative numbers is simply connected. -/
theorem of_lt_linear (f g : E →ₗ[ℝ] ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : {z : sphere (0 : E) 1 | a < f z.1 ∧ b < g z.1}.Nonempty) :
    IsSimplyConnected {z : sphere (0 : E) 1 | a < f z.1 ∧ b < g z.1} := by
  obtain ⟨u, hu⟩ := h
  refine of_greatArcs hu fun z hz s hs => ?_
  set x := (1 - s) • z.1 + s • u.1 with hx
  have hs1 : 0 < 1 - s := sub_pos.2 hs.2
  have hlt : ∀ {f : E →ₗ[ℝ] ℝ} {a : ℝ}, a < f z.1 → a < f u.1 → a < f x := fun {f a} h1 h2 => by
    rw [hx, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hs.1, mul_lt_mul_of_pos_left h1 hs1, mul_le_mul_of_nonneg_left h2.le hs.1]
  have hx0 : x ≠ 0 := fun h0 => by
    have := hlt hz.1 hu.1
    rw [h0, map_zero] at this
    exact absurd ha this.not_ge
  have hr := norm_pos_iff.2 hx0
  have hr1 : ‖x‖ ≤ 1 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.1 z.2, mem_sphere_zero_iff_norm.1 u.2,
      Real.norm_of_nonneg hs1.le, Real.norm_of_nonneg hs.1]
    linarith
  have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hlt' : ∀ {f : E →ₗ[ℝ] ℝ} {a : ℝ}, 0 ≤ a → a < f z.1 → a < f u.1 → a < f (‖x‖⁻¹ • x) :=
    fun {f a} h0 h1 h2 => by
      have h3 := hlt h1 h2
      rw [map_smul, smul_eq_mul]
      exact h3.trans_le (le_mul_of_one_le_left (h0.trans h3.le) (one_le_inv_iff₀.2 ⟨hr, hr1⟩))
  exact ⟨⟨_, hmem⟩, ⟨hlt' ha hz.1 hu.1, hlt' hb hz.2 hu.2⟩, ‖x‖, hr, by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩

end IsSimplyConnected
