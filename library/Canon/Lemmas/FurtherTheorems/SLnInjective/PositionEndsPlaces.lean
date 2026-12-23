/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsLine

/-!
# Moving the ends of a web to given places

The ends of a web on the walls can be moved by an isotopy near the walls to given places and
heights on the same walls, if the order of the heights on each wall stays.

## Main results

* `FurtherTheorems.SLnInjective.exists_isEndMove_place`: one end is moved along its wall.
* `FurtherTheorems.SLnInjective.exists_isEndMove_targets`: all ends are moved to given places.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.WallTangle Skein.WebPicture FurtherTheory.CornerGeneration

/-- **Changing heights one at a time.**  Heights with the same order on every wall are joined by
steps in which one of them changes without passing another one on its wall. -/
theorem heights_induction {Y C : Type*} [Finite Y] [DecidableEq Y] (w : Y → C) {P : (Y → ℝ) → Prop}
    {h h' : Y → ℝ} (hP : P h) (hinj : ∀ x y, w x = w y → h x = h y → x = y)
    (hord : ∀ x y, w x = w y → h x < h y → h' x < h' y)
    (step : ∀ (k : Y → ℝ) (x : Y) (r : ℝ), P k →
      (∀ y, y ≠ x → w y = w x → k y ∉ uIcc (k x) r) → P (update k x r)) : P h' := by
  induction hn : {x | h x ≠ h' x}.ncard using Nat.strong_induction_on generalizing h with
  | _ n ih =>
    by_cases hh : h = h'
    · rwa [← hh]
    -- one of the heights can be changed at once
    obtain ⟨x, hx, hfree⟩ : ∃ x, h x ≠ h' x ∧
        ∀ y, y ≠ x → w y = w x → h y ∉ uIcc (h x) (h' x) := by
      by_cases hup : ({x | h x < h' x} : Set Y).Nonempty
      · obtain ⟨x, hx, hmax⟩ := exists_max_image _ h' (toFinite _) hup
        refine ⟨x, (show h x < h' x from hx).ne, fun y hy hw hyx => ?_⟩
        rw [uIcc_of_le (show h x < h' x from hx).le] at hyx
        have h1 := hord x y hw.symm (lt_of_le_of_ne hyx.1 fun h1 => hy (hinj y x hw h1.symm))
        exact (hmax y (show h y < h' y from hyx.2.trans_lt h1)).not_gt h1
      · have hdown : ({x | h' x < h x} : Set Y).Nonempty := by
          by_contra h1
          refine hh (funext fun x => le_antisymm (not_lt.1 fun h2 => h1 ⟨x, h2⟩)
            (not_lt.1 fun h2 => hup ⟨x, h2⟩))
        obtain ⟨x, hx, hmin⟩ := exists_min_image _ h' (toFinite _) hdown
        refine ⟨x, (show h' x < h x from hx).ne', fun y hy hw hyx => ?_⟩
        rw [uIcc_of_ge (show h' x < h x from hx).le] at hyx
        have h1 := hord y x hw (lt_of_le_of_ne hyx.2 fun h1 => hy (hinj y x hw h1))
        exact (hmin y (show h' y < h y from h1.trans_le hyx.1)).not_gt h1
    have hne : ∀ y, y ≠ x → w y = w x → (h y < h x ∧ h y < h' x) ∨ (h x < h y ∧ h' x < h y) :=
      fun y hy hw => by
        have h1 := hfree y hy hw
        rw [mem_uIcc] at h1
        push Not at h1
        rcases lt_or_ge (h y) (h x) with h2 | h2
        · exact .inl ⟨h2, not_le.1 fun h3 => (h1.2 h3).not_gt h2⟩
        · exact .inr ⟨lt_of_le_of_ne h2 fun h3 => hy (hinj y x hw h3.symm), h1.1 h2⟩
    refine ih _ ?_ (step h x (h' x) hP hfree) (fun a b hw hab => ?_) (fun a b hw hab => ?_) rfl
    · rw [← hn]
      refine ncard_lt_ncard (ssubset_iff_subset_ne.2 ⟨fun y hy => ?_, fun h1 => ?_⟩) (toFinite _)
      · rcases eq_or_ne y x with rfl | hyx
        · exact hx
        · rwa [mem_ofPred_eq, update_of_ne hyx] at hy
      · have h2 : x ∈ {y | update h x (h' x) y ≠ h' y} := h1 ▸ hx
        exact h2 (update_self _ _ _)
    · rcases eq_or_ne a x with rfl | ha <;> rcases eq_or_ne b a with rfl | hb
      · rfl
      · rw [update_self, update_of_ne hb] at hab
        rcases hne b hb hw.symm with h1 | h1
        exacts [absurd hab h1.2.ne', absurd hab h1.2.ne]
      · rfl
      · rcases eq_or_ne b x with rfl | hb'
        · rw [update_self, update_of_ne ha] at hab
          rcases hne a ha hw with h1 | h1
          exacts [absurd hab h1.2.ne, absurd hab h1.2.ne']
        · rw [update_of_ne ha, update_of_ne hb'] at hab
          exact hinj a b hw hab
    · rcases eq_or_ne a x with rfl | ha
      · rcases eq_or_ne b a with rfl | hb
        · exact absurd hab (lt_irrefl _)
        · rw [update_self, update_of_ne hb] at hab
          rcases hne b hb hw.symm with h1 | h1
          exacts [absurd hab h1.2.not_gt, hord a b hw h1.1]
      · rcases eq_or_ne b x with rfl | hb
        · rw [update_self, update_of_ne ha] at hab
          rcases hne a ha hw with h1 | h1
          exacts [hord a b hw h1.1, absurd hab h1.2.not_gt]
        · rw [update_of_ne ha, update_of_ne hb] at hab
          exact hord a b hw hab

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {s : Fin nE → Bool → Fin n} {W : FramedWeb (𝓡∂ 2) S n} {O : Set (S × ℝ)}

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of a wall in a chart. -/
theorem symm_eq_of_mem_boundary (ch : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) {z : S}
    (hz : z ∈ (𝓡∂ 2).boundary S) (hzs : z ∈ ch.source) :
    (𝓡∂ 2).symm !₂[0, (ch z).1 1] = ch z := by
  have h3 : !₂[0, (ch z).1 1] = (𝓡∂ 2) (ch z) := by
    ext i
    fin_cases i
    exacts [((Surface.mem_boundary_iff_chart ch hzs).1 hz).symm, rfl]
  rw [h3, (𝓡∂ 2).left_inv]

/-- Moving an end in the chart at a point of the wall. -/
theorem exists_isEndMove_chartAt (hO : IsOpen O) (hbO : Prod.fst ⁻¹' (𝓡∂ 2).boundary S ⊆ O) (z : S)
    (hW : IsDrawing W c e s) {x : Fin nE × Bool} (hx : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hxs : (endFrame e x).proj.1 ∈ (chartAt (EuclideanHalfSpace 2) z).source) {z' : S} {k' : ℝ}
    (hz' : z' ∈ (𝓡∂ 2).boundary S) (hzs' : z' ∈ (chartAt (EuclideanHalfSpace 2) z).source)
    (hK : ∀ r ∈ uIcc ((chartAt (EuclideanHalfSpace 2) z (endFrame e x).proj.1).1 1)
      ((chartAt (EuclideanHalfSpace 2) z z').1 1),
        (𝓡∂ 2).symm !₂[0, r] ∈ (chartAt (EuclideanHalfSpace 2) z).target)
    (hheight : ∀ y, y ≠ x → (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e y).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e x).proj.1 →
      (endFrame e y).proj.2 ∉ uIcc (endFrame e x).proj.2 k') :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O {x} W e W' e' ∧ (endFrame e' x).proj = (z', k') := by
  obtain ⟨ρ, ξ, W', e', h, hl⟩ := exists_isEndMove_isLineEnd (j₀ := x.1) (b := x.2)
    (contMDiffOn_chart (I := 𝓡∂ 2) (x := z)) (contMDiffOn_chart_symm (I := 𝓡∂ 2) (x := z)) hW hx hxs
    hO hbO hK hheight
  refine ⟨W', e', h, ?_⟩
  have h1 : ((!₂[0, (chartAt (EuclideanHalfSpace 2) z z').1 1], k') : ModelVec) =
      wallCoord (chartAt (EuclideanHalfSpace 2) z) (z', k') := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    exacts [((Surface.mem_boundary_iff_chart _ hzs').1 hz').symm, rfl]
  have h2 := hl.endFrame_eq
  rw [h1, wallAt_wallCoord hzs'] at h2
  exact congrArg TotalSpace.proj h2

/-- **Moving an end along its wall.** -/
theorem exists_isEndMove_place (hO : IsOpen O) (hbO : Prod.fst ⁻¹' (𝓡∂ 2).boundary S ⊆ O)
    (hW : IsDrawing W c e s) {x : Fin nE × Bool} {z' : S}
    (hx : (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hz' : z' ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e x).proj.1) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O {x} W e W' e' ∧ (endFrame e' x).proj = (z', (endFrame e x).proj.2) := by
  refine isPreconnected_connectedComponentIn.induction₂' (fun z z' : S =>
    ∀ (W : FramedWeb (𝓡∂ 2) S n) (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsDrawing W c e s → (endFrame e x).proj.1 = z → ∃ (W' : FramedWeb (𝓡∂ 2) S n)
        (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
        IsEndMove c s O {x} W e W' e' ∧ (endFrame e' x).proj = (z', (endFrame e x).proj.2))
    (fun z hz => ?_) (fun z₁ z₂ z₃ _ _ _ h₁ h₂ W e hW hz => ?_) (mem_connectedComponentIn hx) hz'
    W e hW rfl
  · have hbd := connectedComponentIn_subset ((𝓡∂ 2).boundary S) (endFrame e x).proj.1
    set ch := chartAt (EuclideanHalfSpace 2) z with hch
    have hzs : z ∈ ch.source := mem_chart_source _ z
    obtain ⟨δ, hδ, hδr⟩ : ∃ δ > 0, ∀ r, dist r ((ch z).1 1) < δ →
        (𝓡∂ 2).symm !₂[0, r] ∈ ch.target := by
      have h1 : Continuous fun r : ℝ => (𝓡∂ 2).symm !₂[0, r] :=
        (𝓡∂ 2).continuous_symm.comp (by fun_prop)
      have h2 := symm_eq_of_mem_boundary ch (hbd hz) hzs
      exact Metric.eventually_nhds_iff.1 (h1.continuousAt.eventually
        (ch.open_target.mem_nhds (h2 ▸ ch.map_source hzs)))
    have hstep : ∀ y₁ y₂ : S, y₁ ∈ (𝓡∂ 2).boundary S → y₁ ∈ ch.source →
        dist ((ch y₁).1 1) ((ch z).1 1) < δ → y₂ ∈ (𝓡∂ 2).boundary S → y₂ ∈ ch.source →
        dist ((ch y₂).1 1) ((ch z).1 1) < δ → ∀ (W : FramedWeb (𝓡∂ 2) S n)
          (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
          IsDrawing W c e s → (endFrame e x).proj.1 = y₁ → ∃ (W' : FramedWeb (𝓡∂ 2) S n)
            (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
            IsEndMove c s O {x} W e W' e' ∧ (endFrame e' x).proj = (y₂, (endFrame e x).proj.2) := by
      rintro _ y₂ h1 h2 h3 h4 h5 h6 W e hW rfl
      refine exists_isEndMove_chartAt hO hbO z hW h1 h2 h4 h5 (fun r hr => hδr r ?_)
        fun y hy hyb hc hh => ?_
      · rw [← segment_eq_uIcc] at hr
        exact (convex_ball ((ch z).1 1) δ).segment_subset h3 h6 hr
      · rw [uIcc_self] at hh
        exact hy (hW.1.2.2.2.2.2.2.1 y x hyb h1 hc hh)
    have hcont : ContinuousAt (fun y => (ch y).1 1) z := by
      have h1 : Continuous fun q : EuclideanHalfSpace 2 => q.1 1 := by fun_prop
      exact h1.continuousAt.comp (ch.continuousAt hzs)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ch.open_source.mem_nhds hzs),
      mem_nhdsWithin_of_mem_nhds (hcont (Metric.ball_mem_nhds _ hδ))] with y hy1 hy2 hy3
    have h0 : dist ((ch z).1 1) ((ch z).1 1) < δ := by rwa [dist_self]
    exact ⟨hstep z y (hbd hz) hzs h0 (hbd hy1) hy2 hy3, hstep y z (hbd hy1) hy2 hy3 (hbd hz) hzs h0⟩
  · obtain ⟨W', e', h, he'⟩ := h₁ W e hW hz
    obtain ⟨W'', e'', h', he''⟩ := h₂ W' e' h.isDrawing (by rw [he'])
    exact ⟨W'', e'', h.trans h', by rw [he'', he']⟩

/-- **Moving all ends to given places** on their walls, in the same order of heights. -/
theorem exists_isEndMove_targets (hO : IsOpen O) (hbO : Prod.fst ⁻¹' (𝓡∂ 2).boundary S ⊆ O)
    (hW : IsDrawing W c e s) {Z : Fin nE × Bool → S × ℝ}
    (hZ : ∀ x, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S →
      (Z x).1 ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e x).proj.1)
    (hord : ∀ x y, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S →
      (endFrame e y).proj.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e x).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e y).proj.1 →
      (endFrame e x).proj.2 < (endFrame e y).proj.2 → (Z x).2 < (Z y).2) :
    ∃ (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O {x | (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S} W e W' e' ∧
        ∀ x, (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S → (endFrame e' x).proj = Z x := by
  classical
  set Y : Set (Fin nE × Bool) := {x | (endFrame e x).proj.1 ∈ (𝓡∂ 2).boundary S} with hY
  -- the places
  have hplace : ∀ F : Finset (Fin nE × Bool), ∃ (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O Y W e W' e' ∧ ∀ x ∈ Y, (endFrame e' x).proj =
        (if x ∈ F then (Z x).1 else (endFrame e x).proj.1, (endFrame e x).proj.2) := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨W, e, .refl hW, fun x _ => by simp⟩
    | insert x F hxF ih =>
      obtain ⟨W', e', h, he'⟩ := ih
      by_cases hx : x ∈ Y
      · have h1 : (endFrame e' x).proj = (endFrame e x).proj := by rw [he' x hx, if_neg hxF]
        obtain ⟨W'', e'', h', he''⟩ := exists_isEndMove_place hO hbO h.isDrawing (x := x)
          (z' := (Z x).1) (by rw [h1]; exact hx) (by rw [h1]; exact hZ x hx)
        refine ⟨W'', e'', h.trans (h'.mono (singleton_subset_iff.2 hx)), fun y hy => ?_⟩
        rcases eq_or_ne y x with rfl | hyx
        · rw [he'', h1, if_pos (Finset.mem_insert_self _ _)]
        · rw [h'.endFrame_eq hyx, he' y hy]
          simp only [Finset.mem_insert, hyx, false_or]
      · refine ⟨W', e', h, fun y hy => ?_⟩
        have hyx : y ≠ x := fun h1 => hx (h1 ▸ hy)
        rw [he' y hy]
        simp only [Finset.mem_insert, hyx, false_or]
  obtain ⟨W₁, e₁, h₁, he₁⟩ := hplace Finset.univ
  simp only [Finset.mem_univ, if_true] at he₁
  -- the heights
  have key := heights_induction (Y := Y) (h := fun x => (endFrame e x).proj.2)
    (h' := fun x => (Z x).2)
    (P := fun k => ∃ (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O Y W e W' e' ∧ ∀ x : Y, (endFrame e' x).proj = ((Z x).1, k x))
    (fun x => connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e x).proj.1)
    ⟨W₁, e₁, h₁, fun x => he₁ x x.2⟩
    (fun x y hxy h => Subtype.ext (hW.1.2.2.2.2.2.2.1 x y x.2 y.2 hxy h))
    (fun x y hxy h => hord x y x.2 y.2 hxy h) ?_
  · obtain ⟨W', e', h, he'⟩ := key
    exact ⟨W', e', h, fun x hx => he' ⟨x, hx⟩⟩
  rintro k x r ⟨W', e', h, he'⟩ hfree
  have hcc : ∀ y : Y, connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e' y).proj.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e y).proj.1 := fun y => by
    rw [he' y]
    exact (connectedComponentIn_eq (hZ y y.2)).symm
  have hb : (endFrame e' x).proj.1 ∈ (𝓡∂ 2).boundary S := by
    rw [he' x]
    exact connectedComponentIn_subset _ _ (hZ x x.2)
  have hs := mem_chart_source (EuclideanHalfSpace 2) (endFrame e' x).proj.1
  have key := exists_isEndMove_chartAt hO hbO _ h.isDrawing hb hs (k' := r) hb hs
    (fun r' hr' => ?_) fun y hy hyb hc => ?_
  · obtain ⟨W'', e'', h', he''⟩ := key
    refine ⟨W'', e'', h.trans (h'.mono (singleton_subset_iff.2 x.2)), fun y => ?_⟩
    rcases eq_or_ne y x with rfl | hyx
    · rw [he'', update_self, he' y]
    · rw [h'.endFrame_eq fun h1 => hyx (Subtype.ext h1), he' y, update_of_ne hyx]
  · rw [uIcc_self, mem_singleton_iff] at hr'
    rw [hr', symm_eq_of_mem_boundary _ hb hs]
    exact OpenPartialHomeomorph.map_source _ hs
  · have hyY : y ∈ Y := by
      by_contra h1
      rw [h.endFrame_eq h1] at hyb
      exact h1 hyb
    have h1 := hfree ⟨y, hyY⟩ (fun h1 => hy (congrArg Subtype.val h1))
      ((hcc ⟨y, hyY⟩).symm.trans (hc.trans (hcc x)))
    rwa [he' ⟨y, hyY⟩, he' x]

end FurtherTheorems.SLnInjective
