/-
The straightening of a handle as a homeomorphism of the closed bidisc.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The straightening on the closed bidisc

A bijection of the part `‖u‖ < 1` of `ℂ × ℂ` that tends to the identity at the edge extends by the
identity to a homeomorphism of the closed bidisc.

## Main result

* `Lasagna.exists_bidiscHomeomorph`: the homeomorphism.
-/

open Set Metric Function Filter
open scoped Topology

namespace Lasagna

/-- A bijection `S` of `ℂ × D` with inverse `G`, near the identity at the edge and the identity
away from a thin collar of the torus, is a homeomorphism of the closed bidisc, which fixes the
attaching region and a neighbourhood of the free side off the corner. -/
theorem exists_bidiscHomeomorph {G S : ℂ × ℂ → ℂ × ℂ}
    (hoff : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → min (1 / 2) (1 - ‖q.2‖) ≤ |‖q.1‖ - 1| → G q = q)
    (hnear : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖G q - q‖ ≤ (1 - ‖q.2‖) / 8)
    (hS : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖(S q).2‖ < 1 ∧ G (S q) = q ∧ ContinuousAt S q ∧
      (‖(S q).1‖ ≤ 1 ↔ ‖q.1‖ ≤ 1) ∧ (‖q.1‖ = 1 → S q = q))
    (hG : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → ‖(G q).2‖ < 1 ∧ S (G q) = q) :
    ∃ B : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 ≃ₜ
        closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1,
      (∀ q, ‖(q.2 : ℂ)‖ < 1 → (((B q).1 : ℂ), ((B q).2 : ℂ)) = S (q.1, q.2)) ∧
      ∀ q, ‖(q.1 : ℂ)‖ = 1 ∨ ‖(q.1 : ℂ)‖ ≤ ‖(q.2 : ℂ)‖ → B q = q := by
  classical
  set F : ℂ × ℂ → ℂ × ℂ := fun q => if ‖q.2‖ < 1 then S q else q with hF
  set F' : ℂ × ℂ → ℂ × ℂ := fun q => if ‖q.2‖ < 1 then G q else q with hF'
  have hFlt : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → F q = S q := fun q hq => if_pos hq
  have hFge : ∀ q : ℂ × ℂ, ¬ ‖q.2‖ < 1 → F q = q := fun q hq => if_neg hq
  have hF'lt : ∀ q : ℂ × ℂ, ‖q.2‖ < 1 → F' q = G q := fun q hq => if_pos hq
  have hF'ge : ∀ q : ℂ × ℂ, ¬ ‖q.2‖ < 1 → F' q = q := fun q hq => if_neg hq
  have hdist : ∀ q, ‖F q - q‖ ≤ max 0 (1 - ‖q.2‖) := fun q => by
    by_cases hq : ‖q.2‖ < 1
    · rw [hFlt q hq]
      obtain ⟨h1, h2, -⟩ := hS q hq
      have h3 := hnear (S q) h1
      rw [h2, norm_sub_rev] at h3
      have h4 := (norm_snd_le (S q - q))
      have h5 := norm_le_norm_sub_add q.2 (S q).2
      rw [norm_sub_rev, show q.2 = q.2 from rfl] at h5
      have h6 : ‖(S q - q).2‖ = ‖(S q).2 - q.2‖ := rfl
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [hFge q hq, sub_self, norm_zero]
      exact le_max_left _ _
  have hc : Continuous F := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : ‖q.2‖ < 1
    · refine (hS q hq).2.2.1.congr ?_
      filter_upwards [continuous_snd.norm.continuousAt.eventually_lt continuousAt_const hq]
        with y hy using (hFlt y hy).symm
    · have h0 : Tendsto (fun y => F y - y) (𝓝 q) (𝓝 0) := by
        refine squeeze_zero_norm hdist ?_
        have : Continuous fun y : ℂ × ℂ => max 0 (1 - ‖y.2‖) := by fun_prop
        have h := this.tendsto q
        rwa [max_eq_left (by linarith [not_lt.1 hq])] at h
      have := h0.add tendsto_id
      simpa [ContinuousAt, hFge q hq] using this
  have hmem : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 → ‖(F q).1‖ ≤ 1 ∧ ‖(F q).2‖ ≤ 1 := by
    intro q h1 h2
    by_cases hq : ‖q.2‖ < 1
    · rw [hFlt q hq]
      exact ⟨(hS q hq).2.2.2.1.2 h1, (hS q hq).1.le⟩
    · rw [hFge q hq]
      exact ⟨h1, h2⟩
  have hmem' : ∀ q : ℂ × ℂ, ‖q.1‖ ≤ 1 → ‖q.2‖ ≤ 1 → ‖(F' q).1‖ ≤ 1 ∧ ‖(F' q).2‖ ≤ 1 := by
    intro q h1 h2
    by_cases hq : ‖q.2‖ < 1
    · rw [hF'lt q hq]
      obtain ⟨h3, h4⟩ := hG q hq
      refine ⟨?_, h3.le⟩
      have := (hS _ h3).2.2.2.1
      rw [h4] at this
      exact this.1 h1
    · rw [hF'ge q hq]
      exact ⟨h1, h2⟩
  have hl : ∀ q, F' (F q) = q := fun q => by
    by_cases hq : ‖q.2‖ < 1
    · rw [hFlt q hq, hF'lt _ (hS q hq).1, (hS q hq).2.1]
    · rw [hFge q hq, hF'ge q hq]
  have hr : ∀ q, F (F' q) = q := fun q => by
    by_cases hq : ‖q.2‖ < 1
    · rw [hF'lt q hq, hFlt _ (hG q hq).1, (hG q hq).2]
    · rw [hF'ge q hq, hFge q hq]
  have hb : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ ≤ 1 := fun x => mem_closedBall_zero_iff.1 x.2
  let e : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 ≃
      closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 :=
    { toFun := fun q =>
        (⟨(F ((q.1 : ℂ), (q.2 : ℂ))).1, mem_closedBall_zero_iff.2 (hmem _ (hb _) (hb _)).1⟩,
        ⟨(F ((q.1 : ℂ), (q.2 : ℂ))).2, mem_closedBall_zero_iff.2 (hmem _ (hb _) (hb _)).2⟩)
      invFun := fun q =>
        (⟨(F' ((q.1 : ℂ), (q.2 : ℂ))).1, mem_closedBall_zero_iff.2 (hmem' _ (hb _) (hb _)).1⟩,
        ⟨(F' ((q.1 : ℂ), (q.2 : ℂ))).2, mem_closedBall_zero_iff.2 (hmem' _ (hb _) (hb _)).2⟩)
      left_inv := fun q => Prod.ext (Subtype.ext (congrArg Prod.fst (hl ((q.1 : ℂ), (q.2 : ℂ)))))
        (Subtype.ext (congrArg Prod.snd (hl ((q.1 : ℂ), (q.2 : ℂ)))))
      right_inv := fun q => Prod.ext (Subtype.ext (congrArg Prod.fst (hr ((q.1 : ℂ), (q.2 : ℂ)))))
        (Subtype.ext (congrArg Prod.snd (hr ((q.1 : ℂ), (q.2 : ℂ))))) }
  have he : Continuous e := by
    have h : Continuous fun q : closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1 =>
        F ((q.1 : ℂ), (q.2 : ℂ)) := hc.comp (by fun_prop)
    exact (h.fst.subtype_mk _).prodMk (h.snd.subtype_mk _)
  refine ⟨he.homeoOfEquivCompactToT2, fun q hq => hFlt ((q.1 : ℂ), (q.2 : ℂ)) hq, fun q hq => ?_⟩
  suffices h : F ((q.1 : ℂ), (q.2 : ℂ)) = ((q.1 : ℂ), (q.2 : ℂ)) from
    Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  by_cases hq2 : ‖(q.2 : ℂ)‖ < 1
  · rw [hFlt _ hq2]
    rcases hq with h | h
    · exact (hS _ hq2).2.2.2.2 h
    · have h1 : G ((q.1 : ℂ), (q.2 : ℂ)) = ((q.1 : ℂ), (q.2 : ℂ)) := hoff _ hq2 (by
        have := hb q.1
        rw [abs_of_nonpos (by linarith)]
        exact (min_le_right _ _).trans (by simp only; linarith))
      have := (hG ((q.1 : ℂ), (q.2 : ℂ)) hq2).2
      rwa [h1] at this
  · exact hFge _ hq2

end Lasagna
