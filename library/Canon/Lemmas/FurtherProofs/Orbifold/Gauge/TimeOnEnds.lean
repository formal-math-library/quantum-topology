/-
Smooth functions on an orbifold which are the time on its ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothFunction
import Canon.Lemmas.FurtherProofs.Orbifold.Product

/-!
# The time on the ends of an orbifold

Let disjoint closed parts of an orbifold look like half cylinders, which begin a little before the
time zero.  Then a smooth function on the orbifold is the time from the time zero on, and negative
elsewhere.

## Main result

* `FurtherProofs.Orbifold.exists_timeOnEnds`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function
open FurtherProofs.InstantonKnot (pushFun pushFun_apply pushFun_of_mem)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- Smooth functions are carried along a lift. -/
private theorem isSmoothFunctionAt_comp_symm {S : Type*} [TopologicalSpace S] [OrbifoldSpace J S]
    {j : OpenPartialHomeomorph S M} {f : S → ℝ} (hf : IsSmoothFunction J f) {x : S}
    {e : OpenPartialHomeomorph (Cover J S) (Cover I M)} (he : IsLift j x e) :
    IsSmoothFunctionAt I (fun y => f (j.symm y)) (j x) :=
  (ContMDiff.contMDiffAt hf |>.comp _ (he.symm.contMDiffAt he.symm.lift_mem_source)
    ).congr_of_eventuallyEq (he.symm.comp_eventuallyEq f he.symm.lift_mem_source)

variable {κ : Type*} [Finite κ] {ε : κ → ℝ}

/-- **A smooth function which is the time on the ends.** -/
theorem exists_timeOnEnds {S : κ → Type*} [∀ k, TopologicalSpace (S k)]
    [∀ k, OrbifoldSpace J (S k)] {j : ∀ k, OpenPartialHomeomorph (ℝ × S k) M} {δ : ℝ} (hδ : 0 < δ)
    (hj : ∀ k, ∀ x ∈ (j k).source, ∃ e, IsLift (I := I) (I' := 𝓘(ℝ, ℝ).prod J) (j k) x e)
    (hd : Pairwise (onFun Disjoint fun k => (j k).target))
    (hs : ∀ k p, -δ ≤ ε k * p.1 → p ∈ (j k).source)
    (hC : ∀ k, IsClosed (j k '' {p | -δ ≤ ε k * p.1})) :
    ∃ τ : M → ℝ, IsSmoothFunction I τ ∧ (∀ k p, 0 ≤ ε k * p.1 → τ (j k p) = ε k * p.1) ∧
      ∀ x, 0 ≤ τ x → ∃ k p, 0 ≤ ε k * p.1 ∧ j k p = x := by
  have := Fintype.ofFinite κ
  let θ : ℝ → ℝ := fun s => (s + δ) * Real.smoothTransition (2 / δ * s + 1)
  have hθ : ContDiff ℝ ∞ θ := (contDiff_id.add contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const))
  have hθ0 {s : ℝ} (h : s ≤ -δ) : θ s = 0 := by
    refine mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos ?_)
    have h1 : 2 / δ * s ≤ 2 / δ * -δ := mul_le_mul_of_nonneg_left h (by positivity)
    have h2 : 2 / δ * -δ = -2 := by field_simp
    linarith
  have hθ1 {s : ℝ} (h : 0 ≤ s) : θ s = s + δ :=
    (congrArg ((s + δ) * ·) (Real.smoothTransition.one_of_one_le
      (le_add_of_nonneg_left (by positivity)))).trans (mul_one _)
  have hθ2 {s : ℝ} (h : δ ≤ θ s) : 0 ≤ s := by
    by_contra! h1
    have h2 : 0 ≤ Real.smoothTransition (2 / δ * s + 1) := Real.smoothTransition.nonneg _
    have h3 : Real.smoothTransition (2 / δ * s + 1) ≤ 1 := Real.smoothTransition.le_one _
    refine h.not_gt ?_
    rcases le_total (s + δ) 0 with h4 | h4
    · exact (mul_nonpos_of_nonpos_of_nonneg h4 h2).trans_lt hδ
    · exact (mul_le_of_le_one_right h4 h3).trans_lt (by linarith)
  let f (k : κ) : M → ℝ := pushFun (j k) 0 fun p => θ (ε k * p.1)
  have hf0 (k : κ) {x : M} (hx : x ∉ j k '' {p | -δ ≤ ε k * p.1}) : f k x = 0 := by
    by_cases hk : x ∈ (j k).target
    · refine (pushFun_of_mem _ _ hk).trans (hθ0 ?_)
      by_contra! h
      exact hx ⟨_, h.le, (j k).right_inv hk⟩
    · exact if_neg hk
  have hf (k : κ) : IsSmoothFunction I (f k) := isSmoothFunction_iff.2 fun x => by
    by_cases hk : x ∈ (j k).target
    · have h1 : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × S k => θ (ε k * p.1) :=
        (hθ.comp (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst
      obtain ⟨e, he⟩ := hj k _ ((j k).map_target hk)
      have h2 := isSmoothFunctionAt_comp_symm h1 he
      rw [(j k).right_inv hk] at h2
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(j k).open_target.mem_nhds hk] with y hy using pushFun_of_mem _ _ hy
    · refine ((isSmoothFunction_const (0 : ℝ)).isSmoothFunctionAt x).congr_of_eventuallyEq ?_
      filter_upwards [(hC k).isOpen_compl.mem_nhds fun ⟨p, hp, hpx⟩ =>
        hk (hpx ▸ (j k).map_source (hs k p hp))] with y hy using hf0 k hy
  have hsum (k : κ) {x : M} (hx : x ∈ (j k).target) : ∑ l, f l x = f k x :=
    Finset.sum_eq_single k (fun l _ hl => if_neg fun h => disjoint_left.1 (hd hl) h hx)
      fun h => absurd (Finset.mem_univ k) h
  refine ⟨fun x => ∑ k, f k x - δ, (contMDiff_finsetSum fun k _ => hf k).sub contMDiff_const,
    fun k p hp => ?_, fun x hx => ?_⟩
  · have h1 := hs k p (by linarith)
    show ∑ l, f l (j k p) - δ = _
    rw [hsum k ((j k).map_source h1), show f k (j k p) = _ from pushFun_apply _ _ h1, hθ1 hp,
      add_sub_cancel_right]
  · obtain ⟨k, hk⟩ : ∃ k, x ∈ (j k).target := by
      by_contra! h
      have h1 : ∑ k, f k x = 0 := Finset.sum_eq_zero fun k _ => if_neg (h k)
      linarith
    have h1 : f k x = θ (ε k * ((j k).symm x).1) := pushFun_of_mem _ _ hk
    have h2 : 0 ≤ ∑ l, f l x - δ := hx
    rw [hsum k hk, h1] at h2
    exact ⟨k, _, hθ2 (by linarith), (j k).right_inv hk⟩

end FurtherProofs.Orbifold
