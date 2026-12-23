/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Closing

/-!
# The end points of the tangles that a tangle cobordism shows

All tangles that a tangle cobordism shows have the same end points, with the same orientation.

## Main result

* `FurtherTheorems.TangleCobordism.exists_endsAgree`.
-/

open Set Filter
open scoped ContDiff Topology Manifold

namespace FurtherTheorems.TangleCobordism

open Knot (wedge)
open TangleB (toDiagramSpace toDiagramSpaceL)

variable {k l k' l' k₀ l₀ k₁ l₁ : ℕ} {T₀ : TangleB k₀ l₀} {T₁ : TangleB k₁ l₁} {T : TangleB k l}
  {T' : TangleB k' l'}

/-- Two tangles that run along the same half-lines in the same directions have the same end
points. -/
theorem exists_arc_eq (hT : HasRays T) (hT' : HasRays T') (hh : T'.height = T.height)
    (h : ∀ i s, (T.arc i s).2.2 ∉ Icc 0 T.height → ∃ y s', T'.curve y s' = T.arc i s ∧
      deriv (T'.curve y) s' ≠ -deriv (T.arc i) s) (i : Fin k) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃ i', T.arc i t = T'.arc i' t := by
  have e : T.arc i (t + (2 * t - 1) * 1) = rayPoint (T.arc i t) 1 := by
    rcases ht with rfl | rfl
    · rw [← hT.start i 1 zero_le_one]
      norm_num
    · rw [← hT.stop i 1 zero_le_one]
      norm_num
  have hz : (T.arc i (t + (2 * t - 1) * 1)).2.2 ∉ Icc 0 T.height := by
    rw [e]
    rintro ⟨h1, h2⟩
    rcases rayPoint_height T.height_pos (height_of_mem T i ht) 1 with h3 | h3 <;> linarith
  obtain ⟨i' | j, s', e', hd⟩ := h i _ hz
  · have hs : s' ∉ Icc (0 : ℝ) 1 := fun hs => hz (by
      rw [← e', ← hh]
      exact (arc_mem_box T' i' hs).2)
    obtain ⟨t', ht', d, hd0, e1, e2⟩ := hT'.exists_rayPoint i' hs
    have e3 : rayPoint (T.arc i t) 1 = rayPoint (T'.arc i' t') d := e.symm.trans (e'.symm.trans e2)
    obtain ⟨e4, rfl⟩ := eq_of_rayPoint_eq T.height_pos (height_of_mem T i ht)
      (hh ▸ height_of_mem T' i' ht') zero_le_one hd0.le e3
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
    · exact ⟨i', e4⟩
    · refine (hd ((hT'.deriv_of_one_lt i' (by linarith)).trans ?_)).elim
      rw [hT.deriv_of_neg i (by linarith), e4]
      simp
    · refine (hd ((hT'.deriv_of_neg i' (by linarith)).trans ?_)).elim
      rw [hT.deriv_of_one_lt i (by linarith), e4]
      simp
    · exact ⟨i', e4⟩
  · have h1 := T'.circle_mem_openBox j s'
    rw [show T'.circle j s' = _ from e', hh] at h1
    exact (hz ⟨h1.2.2.2.2.1.le, h1.2.2.2.2.2.le⟩).elim

/-- A surface that is constant in time near a point of a tangle has the orientation of the tangle
there at all times if it has it at one time. -/
theorem wedge_pos_of_hasLevel (S : TangleMovie.TangleCobordism T₀ T₁) (h₀ : HasRays T₀)
    {x : Fin k₀ ⊕ Fin l₀} {s : ℝ} (hx : (T₀.curve x s).2.2 ∉ Icc 0 T₀.height) (t : ℝ) :
    0 < wedge (S.coframe (T₀.curve x s, t)) (deriv (T₀.curve x) s, 0) (0, 1) := by
  obtain ⟨K, hK, -, hS⟩ := S.side'
  obtain ⟨δ, hδ, hb⟩ := S.bottom'
  have hc : Differentiable ℝ (T₀.curve x) := by
    rcases x with i | j
    · exact (T₀.arc_contDiff i).differentiable (by simp)
    · exact (T₀.circle_contDiff j).differentiable (by simp)
  have hd : deriv (fun s => toDiagramSpace (T₀.curve x s)) s =
      toDiagramSpace (deriv (T₀.curve x) s) :=
    (toDiagramSpaceL.hasFDerivAt.comp_hasDerivAt s hc.differentiableAt.hasDerivAt).deriv
  have hmem : ∀ s, (T₀.curve x s).2.2 ∉ Icc 0 T₀.height → ∀ t,
      (toDiagramSpace (T₀.curve x s), t) ∈ (push timeEquiv (S.carrier, S.coframe)).1 :=
    fun s hs t => ⟨(T₀.curve x s, t), (hS _ (fun h => hs ⟨(hK h).2.2.2.2.1.le,
      (hK h).2.2.2.2.2.le⟩) t).2 (mem_iUnion.2 ⟨x, s, rfl⟩), rfl⟩
  have h1 := wedge_pos_of_still (A := push timeEquiv (S.carrier, S.coframe)) (t₀ := 0)
    (γ := fun s => toDiagramSpace (T₀.curve x s)) (s := s) ?_ ?_
    (fun t => exists_chart_push timeEquiv S.exists_chart' (hmem s hx t)) ?_ t
  · rwa [hd, wedge_push_timeEquiv] at h1
  · rw [hd]
    exact fun h => h₀.deriv_curve_ne_zero x s (TangleB.toDiagramSpace_injective
      (h.trans (map_zero toDiagramSpaceL).symm))
  · have hc' : Continuous fun s => (T₀.curve x s).2.2 := by
      have := hc.continuous
      fun_prop
    exact (hc'.tendsto s).eventually (isClosed_Icc.isOpen_compl.mem_nhds hx) |>.mono hmem
  · rw [hd, wedge_push_timeEquiv]
    exact (hb 0 hδ).2.2.2.2 x s

/-- **All tangles that a tangle cobordism shows have the same end points.** -/
theorem exists_endsAgree (S : TangleMovie.TangleCobordism T₀ T₁) {t : ℝ} (h : S.HasLevel T t) :
    ∃ a b, EndsAgree T₀ T a b := by
  obtain ⟨K, hK, -, hS⟩ := S.side'
  obtain ⟨δ, hδ, hb⟩ := S.bottom'
  obtain ⟨-, hh, hT, hm, hpos⟩ := h
  have h₀ : HasRays T₀ := hasRays (hb 0 hδ).2.2.1
  have hT : HasRays T := hasRays hT
  have key : ∀ x : ℝ × ℝ × ℝ, x.2.2 ∉ Icc 0 T₀.height →
      (x ∈ TangleMovie.longCarrier T ↔ x ∈ TangleMovie.longCarrier T₀) := fun x hx =>
    (hm x).symm.trans (hS x (fun h => hx ⟨(hK h).2.2.2.2.1.le, (hK h).2.2.2.2.2.le⟩) t)
  have hneg : ∀ (c : (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ) × (((ℝ × ℝ × ℝ) × ℝ) →L[ℝ] ℝ)) (v w : ℝ × ℝ × ℝ),
      0 < wedge c (v, 0) (0, 1) → 0 < wedge c (w, 0) (0, 1) → v ≠ -w := fun c v w hv hw e => by
    rw [e, ← neg_one_smul ℝ w, wedge_smul_prodMk] at hv
    linarith
  have h1 : ∀ t ∈ ({0, 1} : Set ℝ), ∀ i, ∃ i', T.arc i t = T₀.arc i' t := fun t' ht' i =>
    exists_arc_eq hT h₀ hh.symm (fun i s hs => by
      rw [hh] at hs
      obtain ⟨y, s', e⟩ := mem_iUnion.1 ((key _ hs).1 (mem_iUnion.2 ⟨Sum.inl i, s, rfl⟩))
      refine ⟨y, s', e, hneg _ _ _ (wedge_pos_of_hasLevel S h₀ (e ▸ hs) t) ?_⟩
      rw [e]
      exact hpos (Sum.inl i) s) i ht'
  have h2 : ∀ t ∈ ({0, 1} : Set ℝ), ∀ i, ∃ i', T₀.arc i t = T.arc i' t := fun t' ht' i =>
    exists_arc_eq h₀ hT hh (fun i s hs => by
      obtain ⟨y, s', e⟩ := mem_iUnion.1 ((key _ hs).2 (mem_iUnion.2 ⟨Sum.inl i, s, rfl⟩))
      refine ⟨y, s', e, hneg _ _ _ (hpos y s') ?_⟩
      rw [e]
      exact wedge_pos_of_hasLevel S h₀ (x := Sum.inl i) hs t) i ht'
  have h3 : ∀ t ∈ ({0, 1} : Set ℝ), ∃ a : Fin k ≃ Fin k₀, ∀ i, T.arc i t = T₀.arc (a i) t :=
    fun t' ht' => by
      choose f hf using h1 t' ht'
      choose g hg using h2 t' ht'
      exact ⟨⟨f, g, fun i => (hT.arc_injective ((hf i).trans (hg _))).1.symm,
        fun i => (h₀.arc_injective ((hg i).trans (hf _))).1.symm⟩, hf⟩
  obtain ⟨a, ha⟩ := h3 0 (by simp)
  obtain ⟨b, hb⟩ := h3 1 (by simp)
  exact ⟨a, b, hh, ha, hb⟩

end FurtherTheorems.TangleCobordism
