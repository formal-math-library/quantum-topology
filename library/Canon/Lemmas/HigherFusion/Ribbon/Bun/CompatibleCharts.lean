import Canon.Lemmas.HigherFusion.Ribbon.Bun.Charts

/-!
# Smooth structures from compatible charts

A space is determined by its charts.  If the changes between charts of a conically smooth family are
smooth across the walls, then these are the charts of a space that is smooth across its walls, and
the family is its conically smooth structure.

## Main definitions

* `HigherFusion.SmoothSpace.ofCharts`: the space with the given charts.

## Main results

* `HigherFusion.SmoothSpace.eq_of_isChart`: spaces with common charts are equal.
* `HigherFusion.SmoothSpace.isChart_ofCharts`, `HigherFusion.SmoothSpace.bend_ofCharts`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

variable {P : ParameterSpace} {X Y : SmoothSpace P 0} {e : Prop} {m m' : Set ℝ × Set ℝ}
  {O O' : Set (P.Places 0)} {t t' : P.Places 0 → Fin 3 → ℝ}
  {κ κ' : (Fin 3 → ℝ) × P.Point → P.Places 0} {x : P.Places 0} {k : ℕ} {c : Plot P (0 : Fin 1) k}
  {v : Fin k → ℝ}

/-- Maps that are smooth to a space are smooth to another one if these have common charts. -/
theorem smooth_subset_of_isChart (h : ∀ x ∈ X.space, ∃ m O t κ, x ∈ O ∧ X.IsChart e m O t κ ∧
    Y.IsChart e m O t κ) (j : Fin 1) (k : ℕ) : X.smooth j k ⊆ Y.smooth j k := by
  intro c hc
  obtain rfl := Fin.fin_one_eq_zero j
  refine Y.mem_smooth 0 k c fun v hv => ?_
  obtain ⟨m, O, t, κ, hO, hX, hY⟩ := h _ (X.mem_space 0 k c hc v hv)
  let d : Plot P (0 : Fin 1) k := ⟨c.domain ∩ {w | c.point w ∈ O}, c.base, c.place,
    c.contDiffOn.mono inter_subset_left⟩
  have hd : ∀ w ∈ d.domain, d.point w ∈ O := fun w hw => hw.2
  refine ⟨d, (hY.mem_smooth k d hd).2 ((hX.mem_smooth k d hd).1
    (restrict_mem_smooth hc inter_subset_left)), ?_⟩
  filter_upwards [self_mem_nhdsWithin, hX.isOpen 0 k c hc v hv hO] with w hw hw'
  exact ⟨⟨hw, hw'⟩, rfl, rfl⟩

/-- **Spaces with common charts are equal.** -/
theorem eq_of_isChart (hs : X.space = Y.space) (hw : X.wall = Y.wall)
    (h : ∀ x ∈ X.space, ∃ m O t κ, x ∈ O ∧ X.IsChart e m O t κ ∧ Y.IsChart e m O t κ) : X = Y := by
  have h' : ∀ x ∈ Y.space, ∃ m O t κ, x ∈ O ∧ Y.IsChart e m O t κ ∧ X.IsChart e m O t κ :=
    fun x hx => by
      obtain ⟨m, O, t, κ, hO, hX, hY⟩ := h x (hs ▸ hx)
      exact ⟨m, O, t, κ, hO, hY, hX⟩
  exact SmoothSpace.ext hs hw (funext fun j => funext fun k =>
    (smooth_subset_of_isChart h j k).antisymm (smooth_subset_of_isChart h' j k))

/-- The point `x` lies in a wall with two sides. -/
def IsTwoSidedAt (Y : SmoothSpace P 0) (x : P.Places 0) : Prop :=
  x ∈ Y.wall ∧ ∃ O t κ, x ∈ O ∧ Y.IsChart True (univ, {0}) O t κ

/-- **Changes of coordinates are smooth** near the points that lie in no wall with two sides. -/
theorem IsChart.contDiffWithinAt_of_not_isTwoSidedAt (h : Y.IsChart True m O t κ)
    (hm : m ∈ wallModels) (h' : Y.IsChart True m' O' t' κ') (hc : ∀ v ∈ c.domain, c.point v ∈ O)
    (hct : ContDiffOn ℝ ∞ (fun v => t (c.point v)) c.domain) (hv : v ∈ c.domain)
    (hvO' : c.point v ∈ O') (hvw : ¬Y.IsTwoSidedAt (c.point v)) :
    ContDiffWithinAt ℝ ∞ (fun w => t' (c.point w)) c.domain v := by
  -- near `v` the map stays on one side
  have hs : ∃ s : ℤˣ, m.2.Nonempty → ∀ᶠ w in 𝓝[c.domain] v, 0 ≤ (s : ℤ) * t (c.point w) 2 := by
    have h₁ : ∀ᶠ w in 𝓝[c.domain] v, t (c.point w) 2 ∈ m.1 := by
      filter_upwards [self_mem_nhdsWithin] with w hw using (h.left_inv _ (hc w hw)).1
    simp only [wallModels, mem_insert_iff, mem_singleton_iff] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, fun h => absurd h not_nonempty_empty⟩
    · have h₂ : t (c.point v) 2 ≠ 0 := fun h0 =>
        hvw ⟨(h.mem_wall _ (hc v hv)).2 h0, O, t, κ, hc v hv, h⟩
      have h₃ : ContinuousWithinAt (fun w => t (c.point w) 2) c.domain v :=
        (continuous_apply 2).continuousAt.comp_continuousWithinAt (hct v hv).continuousWithinAt
      rcases lt_or_gt_of_ne h₂ with h₂ | h₂
      · exact ⟨-1, fun _ => (h₃.eventually (gt_mem_nhds h₂)).mono fun w hw => by simpa using hw.le⟩
      · exact ⟨1, fun _ => (h₃.eventually (lt_mem_nhds h₂)).mono fun w hw => by simpa using hw.le⟩
    · exact ⟨1, fun _ => h₁.mono fun w hw => by simpa using hw⟩
    · exact ⟨-1, fun _ => h₁.mono fun w hw => by simpa using hw⟩
    · exact ⟨1, fun _ => h₁.mono fun w hw => by simp_all⟩
  obtain ⟨s, hs⟩ := hs
  have hs := eventually_mem_nhdsWithin.and (eventually_imp_distrib_left.2 hs)
  let d : Plot P (0 : Fin 1) k := ⟨{w ∈ c.domain | m.2.Nonempty → 0 ≤ (s : ℤ) * t (c.point w) 2},
    c.base, c.place, c.contDiffOn.mono (sep_subset _ _)⟩
  have hd : d ∈ Y.smooth 0 k := (h.mem_smooth k d fun w hw => hc w hw.1).2
    ⟨hct.mono (sep_subset _ _), fun _ hm w _ =>
      ⟨s, eventually_mem_nhdsWithin.mono fun w hw => hw.2 hm⟩⟩
  exact (h'.contDiffWithinAt hd (hs.self_of_nhdsWithin hv) hvO').mono_of_mem_nhdsWithin hs

variable [FiniteDimensional ℝ P.Vec]

/-- Maps with smooth coordinates are continuous. -/
theorem IsChart.eventually_mem_of_contDiffOn (h : Y.IsChart e m O t κ)
    (hc : ∀ v ∈ c.domain, c.point v ∈ O) (hct : ContDiffOn ℝ ∞ (fun v => t (c.point v)) c.domain)
    (hO' : Y.IsOpen O') (hv : v ∈ c.domain) (hvO' : c.point v ∈ O') :
    ∀ᶠ w in 𝓝[c.domain] v, c.point w ∈ O' := by
  have h₁ := (hct.continuousOn v hv).prodMk
    (continuousAt_fst.comp_continuousWithinAt (c.continuousOn_point v hv))
  filter_upwards [h₁.eventually (h.eventually_mem (hc v hv) hO' hvO'), self_mem_nhdsWithin]
    with w hw hw'
  obtain ⟨h₂, h₃⟩ := h.left_inv _ (hc w hw')
  exact h₃ ▸ hw h₂

/-- A conically smooth family has coordinates near every point that lies in no wall with two sides,
such that this also holds for all points near it. -/
theorem IsConicallySmooth.exists_isChart_of_not_isTwoSidedAt (hY : Y.IsConicallySmooth)
    (hx : x ∈ Y.space) (hxw : ¬Y.IsTwoSidedAt x) : ∃ m ∈ wallModels, ∃ O t κ, x ∈ O ∧
      Y.IsChart True m O t κ ∧ ∀ y ∈ O, ¬Y.IsTwoSidedAt y := by
  obtain ⟨m, hm, O, t, κ, hxO, h⟩ := hY.exists_isChart hx
  by_cases hm' : m = (univ, {0})
  · subst hm'
    let N : Set ((Fin 3 → ℝ) × P.Point) := {z | z.1 2 ≠ 0}
    have hN : _root_.IsOpen N := isOpen_ne_fun (by fun_prop) continuous_const
    exact ⟨_, hm, O ∩ (O ∩ {x | (t x, x.1.1) ∈ N}), t, κ,
      ⟨hxO, hxO, fun h0 => hxw ⟨(h.mem_wall x hxO).2 h0, O, t, κ, hxO, h⟩⟩,
      h.inter (h.isOpen_inter_preimage hN), fun y hy hyw => hy.2.2 ((h.mem_wall y hy.1).1 hyw.1)⟩
  · refine ⟨m, hm, O, t, κ, hxO, h, fun y hy hyw => hm' ?_⟩
    obtain ⟨hyw, O', t', κ', hy', h'⟩ := hyw
    exact h.eq_of_mem_wall hm hy hyw h' hy'

variable {ι : Type} {m : ι → Set ℝ × Set ℝ} {O : ι → Set (P.Places 0)}
  {t : ι → P.Places 0 → Fin 3 → ℝ} {κ : ι → (Fin 3 → ℝ) × P.Point → P.Places 0}

variable (Y O t) in
/-- The space with the points and the walls of `Y` for which a map is smooth if, near every point,
it has smooth coordinates `t i` on some `O i`. -/
def ofCharts (hO : ∀ i, O i ⊆ Y.space) : SmoothSpace P 0 where
  space := Y.space
  wall := Y.wall
  smooth _ k := {c | ∀ v ∈ c.domain, ∃ i, ∃ U ∈ 𝓝[c.domain] v, (∀ w ∈ U, c.point w ∈ O i) ∧
    ContDiffOn ℝ ∞ (fun w => t i (c.point w)) U}
  wall_subset := Y.wall_subset
  mem_space j k c hc v hv := by
    obtain ⟨i, U, hU, h, -⟩ := hc v hv
    exact hO i (h v (mem_of_mem_nhdsWithin hv hU))
  mem_smooth j k c h v hv := by
    obtain ⟨d, hd, H⟩ := h v hv
    obtain ⟨i, U, hU, h₁, h₂⟩ := hd v (H.self_of_nhdsWithin hv).1
    have hp : ∀ᶠ w in 𝓝[c.domain] v, w ∈ U ∧ d.point w = c.point w := by
      filter_upwards [nhdsWithin_le_iff.2 (H.mono fun w hw => hw.1) hU, H] with w hw ⟨_, hb, hp⟩
      exact ⟨hw, by rw [Plot.point, hb, hp, Plot.point]⟩
    exact ⟨i, {w | w ∈ U ∧ d.point w = c.point w}, hp, fun w hw => hw.2 ▸ h₁ w hw.1,
      (h₂.mono fun w hw => hw.1).congr fun w hw => congrArg (t i) hw.2.symm⟩

/-- **Compatible charts are charts of the space that they define.** -/
theorem isChart_ofCharts (h : ∀ i, Y.IsChart True (m i) (O i) (t i) (κ i))
    (hc : ∀ i j k (c : Plot P (0 : Fin 1) k), (∀ v ∈ c.domain, c.point v ∈ O i ∩ O j) →
      ContDiffOn ℝ ∞ (fun v => t i (c.point v)) c.domain →
        ContDiffOn ℝ ∞ (fun v => t j (c.point v)) c.domain) (i : ι) :
    (Y.ofCharts O t fun i => (h i).subset).IsChart False (m i) (O i) (t i) (κ i) where
  isOpen j k c hc v hv hvO := by
    obtain rfl := Fin.fin_one_eq_zero j
    obtain ⟨i', U, hU, h₁, h₂⟩ := hc v hv
    have hU' : U ∩ c.domain ∈ 𝓝[c.domain] v := inter_mem hU self_mem_nhdsWithin
    exact nhdsWithin_le_of_mem hU' ((h i').eventually_mem_of_contDiffOn
      (c := ⟨U ∩ c.domain, c.base, c.place, c.contDiffOn.mono inter_subset_right⟩)
      (fun w hw => h₁ w hw.1) (h₂.mono inter_subset_left) (h i).isOpen
        ⟨mem_of_mem_nhdsWithin hv hU, hv⟩ hvO)
  subset := (h i).subset
  left_inv := (h i).left_inv
  right_inv := (h i).right_inv
  mem_wall := (h i).mem_wall
  mem_smooth k c hcO := by
    refine ⟨fun hs => ⟨fun v hv => ?_, False.elim⟩, fun hs v hv =>
      ⟨i, c.domain, self_mem_nhdsWithin, hcO, hs.1⟩⟩
    obtain ⟨i', U, hU, h₁, h₂⟩ := hs v hv
    have := hc i' i k ⟨U ∩ c.domain, c.base, c.place, c.contDiffOn.mono inter_subset_right⟩
      (fun w hw => ⟨h₁ w hw.1, hcO w hw.2⟩) (h₂.mono inter_subset_left)
    exact (this v ⟨mem_of_mem_nhdsWithin hv hU, hv⟩).mono_of_mem_nhdsWithin
      (inter_mem hU self_mem_nhdsWithin)

/-- The conically smooth structure of the space with the given charts. -/
theorem bend_ofCharts (h : ∀ i, Y.IsChart True (m i) (O i) (t i) (κ i))
    (hc : ∀ i j k (c : Plot P (0 : Fin 1) k), (∀ v ∈ c.domain, c.point v ∈ O i ∩ O j) →
      ContDiffOn ℝ ∞ (fun v => t i (c.point v)) c.domain →
        ContDiffOn ℝ ∞ (fun v => t j (c.point v)) c.domain)
    (hm : ∀ i, m i ∈ wallModels) (hO : Y.space ⊆ ⋃ i, O i) :
    (Y.ofCharts O t fun i => (h i).subset).bend = Y :=
  eq_of_isChart rfl rfl fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hO hx)
    exact ⟨m i, O i, t i, κ i, hi, (isChart_ofCharts h hc i).bend (hm i), h i⟩

end HigherFusion.SmoothSpace

end
