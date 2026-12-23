import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Diagram.MoveCrossings
import Canon.Lemmas.Links2.Proofs.MarkedDiagram.ExitRadius
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.Skein.MarkedReidemeister.ArcCollar

/-!
# Discs which the arcs of a move enter and leave once

A move of marked diagrams changes a diagram on finitely many arcs inside a closed disc.  The disc
of an official move contains nothing else of the diagrams, but the arcs may touch its boundary from
inside and leave it tangentially.  A slightly larger disc is entered and left exactly once by each
of the slightly longer arcs.

## Main definitions and results

* `Published2.Links.MarkedDiagram.IsDiscChange`: two marked diagrams differ on arcs in a disc.
* `Published2.Links.MarkedDiagram.IsNeat`: the arcs run in the open disc, except for their ends.
* `Published2.Links.MarkedDiagram.IsDiscChange.exists_neat`: the larger disc.
-/

open Set Filter Function Metric
open scoped Topology ContDiff Manifold Real

namespace Published2.Links.MarkedDiagram

open Diagram.MarkedDiagram (IsDiscChart disc)
open Diagram.PlaneDiagram (OnArc InArc)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- The closed disc of a disc chart consists of the points with coordinates in the unit disc. -/
theorem mem_disc_iff_norm_le (he : IsDiscChart J e) {x : F} :
    x ∈ disc e ↔ x ∈ e.source ∧ ‖e x‖ ≤ 1 := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨e.map_target (he.2.2 hv), by
      rw [e.right_inv (he.2.2 hv)]
      exact mem_closedBall_zero_iff.1 hv⟩
  · rintro ⟨hx, h⟩
    exact ⟨e x, mem_closedBall_zero_iff.2 h, e.left_inv hx⟩

/-- A disc chart agrees near its closed disc with a disc chart onto the whole plane. -/
theorem exists_isDiscChart_univ (he : IsDiscChart J e) :
    ∃ e₁ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), IsDiscChart J e₁ ∧
      e₁.target = univ ∧ disc e₁ = disc e ∧ ∀ x ∈ disc e, e₁ =ᶠ[𝓝 x] e := by
  obtain ⟨δ, hδ, hδe⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    ).exists_cthickening_subset_open e.open_target he.2.2
  rw [cthickening_closedBall hδ.le zero_le_one] at hδe
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, hψσ, hψc, -⟩ := Manifold.exists_radialSqueeze
    (E := EuclideanSpace ℝ (Fin 2)) (b := δ + 1) (c := δ / 2 + 1) (by positivity) (by linarith)
  let K : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := σ
      invFun := ψ
      source := ball 0 (δ + 1)
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun w _ => mem_ball_zero_iff.2 (hψb w)
      left_inv' := fun y hy => hψσ y (mem_ball_zero_iff.1 hy)
      right_inv' := fun w _ => hσψ w
      open_source := isOpen_ball
      open_target := isOpen_univ
      continuousOn_toFun := hσ.continuousOn
      continuousOn_invFun := hψ.continuous.continuousOn }
  have hσc : ∀ y, ‖y‖ ≤ δ / 2 + 1 → σ y = y := fun y hy => by
    conv_lhs => rw [← hψc y hy]
    exact hσψ y
  refine ⟨e.trans K, ⟨?_, ?_, ?_⟩, ?_, ?_, fun x hx => ?_⟩
  · exact hσ.contMDiffOn.comp (he.1.mono inter_subset_left) inter_subset_right
  · exact he.2.1.comp hψ.contMDiff.contMDiffOn fun w hw => hw.2
  · exact fun w _ => ⟨mem_univ _, hδe (ball_subset_closedBall (mem_ball_zero_iff.2 (hψb w)))⟩
  · exact eq_univ_of_forall fun w =>
      ⟨mem_univ _, hδe (ball_subset_closedBall (mem_ball_zero_iff.2 (hψb w)))⟩
  · refine image_congr fun w hw => congrArg e.symm (hψc w ?_)
    linarith [mem_closedBall_zero_iff.1 hw]
  · obtain ⟨hxs, hx1⟩ := (mem_disc_iff_norm_le he).1 hx
    filter_upwards [(e.continuousAt hxs).norm.eventually (gt_mem_nhds
      (show ‖e x‖ < δ / 2 + 1 by linarith))] with y hy using hσc _ hy.le

/-- The marked diagrams `D` and `D'` differ only on finitely many disjoint arcs of the circles, the
arc `κ` being the arc `[lo κ, hi κ]` of the circle `comp κ`, and these arcs are all that the closed
disc of the chart `e` contains of both diagrams. -/
structure IsDiscChange (D D' : Diagram.MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {q : ℕ} (comp : Fin q → Fin n)
    (lo hi : Fin q → ℝ) : Prop where
  isDiscChart : IsDiscChart J e
  lo_lt_hi : ∀ κ, lo κ < hi κ
  hi_lt : ∀ κ, hi κ < lo κ + 2 * π
  not_onArc : ∀ κ μ, κ ≠ μ → ∀ j u, OnArc (comp κ) (lo κ) (hi κ) j u →
    ¬ OnArc (comp μ) (lo μ) (hi μ) j u
  eq_off : ∀ j u, (∀ κ, ¬ InArc (comp κ) (lo κ) (hi κ) j u) →
    D' j u = D j u ∧ (D'.IsAhead j u ↔ D.IsAhead j u)
  mem_disc_iff : ∀ j u, D j u ∈ disc e ↔ ∃ κ, OnArc (comp κ) (lo κ) (hi κ) j u
  mem_disc_iff' : ∀ j u, D' j u ∈ disc e ↔ ∃ κ, OnArc (comp κ) (lo κ) (hi κ) j u

/-- The arcs of the diagram run in the open disc of the chart `e` between two points of its
boundary, which are no vertices. -/
structure IsNeat (D : Diagram.MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) {q : ℕ} (comp : Fin q → Fin n)
    (lo hi : Fin q → ℝ) : Prop where
  mem_source : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), D (comp κ) u ∈ e.source
  norm_lt : ∀ κ, ∀ u ∈ Ioo (lo κ) (hi κ), ‖e (D (comp κ) u)‖ < 1
  norm_eq : ∀ κ, ∀ u ∈ ({lo κ, hi κ} : Set ℝ), ‖e (D (comp κ) u)‖ = 1
  sameParam : ∀ κ, ∀ u ∈ ({lo κ, hi κ} : Set ℝ), ∀ j t, D (comp κ) u = D j t →
    Diagram.SameParam (comp κ) j u t

/-- The end of an arc: the upper one for `true`, the lower one for `false`. -/
def arcEnd {q : ℕ} (lo hi : Fin q → ℝ) (x : Fin q × Bool) : ℝ := bif x.2 then hi x.1 else lo x.1

/-- The parameter at the distance `t` beyond the end of an arc. -/
def beyond {q : ℕ} (lo hi : Fin q → ℝ) (x : Fin q × Bool) (t : ℝ) : ℝ :=
  bif x.2 then hi x.1 + t else lo x.1 - t

/-- The larger disc, for a disc chart onto the whole plane. -/
theorem exists_neat_of_univ [T2Space F] {D D' : Diagram.MarkedDiagram J F n} {q : ℕ}
    {comp : Fin q → Fin n} {lo hi : Fin q → ℝ} (h : IsDiscChange D D' e comp lo hi)
    (htar : e.target = univ) (hends : Injective fun x => D (comp x.1) (arcEnd lo hi x)) :
    ∃ e' lo' hi', IsDiscChange D D' e' comp lo' hi' ∧ IsNeat D e' comp lo' hi' ∧
      IsNeat D' e' comp lo' hi' ∧ e'.target = univ ∧ (∀ κ, lo' κ < lo κ ∧ hi κ < hi' κ) ∧
      (∀ κ, ∀ u ∈ Icc (lo' κ) (hi' κ), u ∉ Icc (lo κ) (hi κ) → ∀ j t, D (comp κ) u = D j t →
        Diagram.SameParam (comp κ) j u t) ∧
      ∃ g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ g ∧
        (∀ x, 0 < (fderiv ℝ g x).det) ∧ ∀ x, e' x = g (e x) := by
  have hsrc : ∀ κ, ∀ u ∈ Icc (lo κ) (hi κ), D (comp κ) u ∈ disc e := fun κ u hu =>
    (h.mem_disc_iff _ _).2 ⟨κ, rfl, 0, by simpa using hu⟩
  obtain ⟨η₀, hη₀, hη₀1, hlen, hdisj, hsrc₀, hcol⟩ := Diagram.ArcCollar.exists_collar D comp lo hi
    (fun κ => (h.lo_lt_hi κ).le) (fun κ => by linarith [h.hi_lt κ])
    (fun κ μ hne hc u hu k hk => h.not_onArc κ μ hne (comp κ) u ⟨rfl, 0, by simpa using hu⟩
      ⟨hc, k, hk⟩) (fun κ u hu => ((mem_disc_iff_norm_le h.isDiscChart).1 (hsrc κ u hu)).1)
  -- the parameters beyond an end of an arc
  have hbI : ∀ x : Fin q × Bool, ∀ t ∈ Ioc 0 η₀,
      beyond lo hi x t ∈ Icc (lo x.1 - η₀) (hi x.1 + η₀) ∧
        beyond lo hi x t ∉ Icc (lo x.1) (hi x.1) := by
    rintro ⟨κ, _ | _⟩ t ht <;>
      simp only [beyond, cond_false, cond_true, mem_Icc, not_and_or, not_le]
    · exact ⟨⟨by linarith [ht.2], by linarith [ht.1, h.lo_lt_hi κ]⟩, .inl (by linarith [ht.1])⟩
    · exact ⟨⟨by linarith [ht.1, h.lo_lt_hi κ], by linarith [ht.2]⟩, .inr (by linarith [ht.1])⟩
  have hself : ∀ κ, ∀ u ∈ Icc (lo κ - η₀) (hi κ + η₀), ∀ μ, comp κ = comp μ → ∀ k : ℤ,
      u + k * (2 * π) ∈ Icc (lo μ - η₀) (hi μ + η₀) → μ = κ ∧ k = 0 := by
    intro κ u hu μ hμ k hk
    by_cases hκμ : κ = μ
    · subst hκμ
      exact ⟨rfl, Diagram.ArcCollar.eq_zero_of_mem_Icc (a := lo κ - η₀) (b := hi κ + η₀)
        (by linarith [hlen κ]) hu hk⟩
    · exact absurd hk (hdisj κ μ hκμ hμ u hu k)
  have honarc : ∀ κ, ∀ u ∈ Icc (lo κ - η₀) (hi κ + η₀), u ∉ Icc (lo κ) (hi κ) →
      ¬ ∃ μ, OnArc (comp μ) (lo μ) (hi μ) (comp κ) u := by
    rintro κ u hu hnot ⟨μ, hμ, k, hk⟩
    obtain ⟨rfl, rfl⟩ := hself κ u hu μ hμ k ⟨by linarith [hk.1], by linarith [hk.2]⟩
    exact hnot (by simpa using hk)
  have hout : ∀ κ, ∀ u ∈ Icc (lo κ - η₀) (hi κ + η₀), u ∉ Icc (lo κ) (hi κ) →
      1 < ‖e (D (comp κ) u)‖ := fun κ u hu hnot => by
    by_contra hle
    exact honarc κ u hu hnot ((h.mem_disc_iff _ _).1
      ((mem_disc_iff_norm_le h.isDiscChart).2 ⟨hsrc₀ κ u hu, not_lt.1 hle⟩))
  -- the curves beyond the ends
  let c : Fin q × Bool → ℝ → EuclideanSpace ℝ (Fin 2) := fun x t =>
    e (D (comp x.1) (beyond lo hi x t))
  have hb0 : ∀ x : Fin q × Bool, beyond lo hi x 0 = arcEnd lo hi x := by
    rintro ⟨κ, _ | _⟩ <;> simp [beyond, arcEnd]
  have hend : ∀ x : Fin q × Bool, arcEnd lo hi x ∈ Icc (lo x.1) (hi x.1) := by
    rintro ⟨κ, _ | _⟩
    · exact left_mem_Icc.2 (h.lo_lt_hi κ).le
    · exact right_mem_Icc.2 (h.lo_lt_hi κ).le
  have hends' : ∀ x, arcEnd lo hi x ∈ Icc (lo x.1 - η₀) (hi x.1 + η₀) := fun x =>
    ⟨by linarith [(hend x).1], by linarith [(hend x).2]⟩
  have hcs : ∀ x, ContDiffAt ℝ ∞ (c x) 0 := by
    intro x
    have h1 := D.contDiffAt_chart h.isDiscChart.1 (comp x.1) (s := beyond lo hi x 0)
      (by rw [hb0]; exact hsrc₀ _ _ (hends' x))
    refine h1.comp (f := fun t => beyond lo hi x t) 0 ?_
    obtain ⟨κ, _ | _⟩ := x
    · exact contDiffAt_const.sub contDiffAt_id
    · exact contDiffAt_const.add contDiffAt_id
  have hcd : ∀ x, deriv (c x) 0 ≠ 0 := by
    intro x h0
    refine D.deriv_chart_ne_zero h.isDiscChart.1 h.isDiscChart.2.1 (comp x.1)
      (hsrc₀ _ _ (hends' x)) ?_
    rw [← hb0]
    obtain ⟨κ, _ | _⟩ := x
    · have h1 := deriv_comp_const_sub (fun u => e (D (comp κ) u)) (lo κ) 0
      exact neg_eq_zero.1 (h1.symm.trans h0)
    · exact (deriv_comp_const_add (fun u => e (D (comp κ) u)) (hi κ) 0).symm.trans h0
  have hcout : ∀ x, ∀ t ∈ Ioc 0 η₀, 1 < ‖c x t‖ := fun x t ht =>
    hout _ _ (hbI x t ht).1 (hbI x t ht).2
  have hcout' : ∀ x, ∀ᶠ t in 𝓝[>] 0, 1 < ‖c x t‖ := fun x => by
    filter_upwards [Ioc_mem_nhdsGT hη₀] with t ht using hcout x t ht
  have hc1 : ∀ x, ‖c x 0‖ = 1 := fun x => by
    refine le_antisymm ?_ (ge_of_tendsto (((hcs x).continuousAt.norm).mono_left
      nhdsWithin_le_nhds) ((hcout' x).mono fun t ht => ht.le))
    have := hsrc x.1 _ (hend x)
    rw [← hb0] at this
    exact ((mem_disc_iff_norm_le h.isDiscChart).1 this).2
  choose ℓ ε hε hexit using fun x =>
    exists_isExit ((hcs x).of_le (by simp)) (hc1 x) (hcout' x) (hcd x)
  -- different ends are left in different directions
  have hdir : ∀ z : (Fin q × Bool) × (Fin q × Bool), ∃ ε > 0, ∀ η ∈ Ioc (0 : ℝ) ε, z.1 ≠ z.2 →
      ∀ s ∈ Icc 0 η, ∀ t ∈ Icc 0 η, direction (c z.1 s) ≠ direction (c z.2 t) := by
    rintro ⟨x, y⟩
    by_cases hxy : x = y
    · exact ⟨1, one_pos, fun η _ h => absurd hxy h⟩
    have hd : ∀ x, ContinuousAt (fun t => direction (c x t)) 0 := fun x =>
      ((hcs x).continuousAt.norm.inv₀ (by rw [hc1]; exact one_ne_zero)).smul (hcs x).continuousAt
    have hd0 : ∀ x, direction (c x 0) = c x 0 := fun x => by
      rw [direction, hc1, inv_one, one_smul]
    have hne : direction (c x 0) ≠ direction (c y 0) := fun e0 => hxy (hends (by
      rw [hd0, hd0] at e0
      simp only [c, hb0] at e0
      exact e.injOn (hsrc₀ _ _ (hends' x)) (hsrc₀ _ _ (hends' y)) e0))
    have h1 : ∀ᶠ z : ℝ × ℝ in 𝓝 (0, 0), direction (c x z.1) ≠ direction (c y z.2) := by
      have h2 : ContinuousAt (fun z : ℝ × ℝ => direction (c x z.1) - direction (c y z.2)) (0, 0) :=
        (ContinuousAt.comp (f := Prod.fst) (x := ((0 : ℝ), (0 : ℝ))) (hd x) continuousAt_fst).sub
          (ContinuousAt.comp (f := Prod.snd) (x := ((0 : ℝ), (0 : ℝ))) (hd y) continuousAt_snd)
      exact (h2.eventually_ne (sub_ne_zero.2 hne)).mono fun z => sub_ne_zero.1
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε / 2, half_pos hε, fun η hη _ s hs t ht => hb (y := (s, t)) ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_0_eq_abs, Real.dist_0_eq_abs, abs_of_nonneg hs.1,
      abs_of_nonneg ht.1]
    exact ⟨by linarith [hs.2, hη.2], by linarith [ht.2, hη.2]⟩
  -- short collars and a slightly larger disc
  obtain ⟨η₁, hη₁, -, H₁⟩ := Diagram.ArcCollar.exists_pos_forall_Ioc
    (P := fun x η => IsExit (c x) (ℓ x) η) fun x => ⟨ε x, hε x, hexit x⟩
  obtain ⟨η₂, hη₂, -, H₂⟩ := Diagram.ArcCollar.exists_pos_forall_Ioc hdir
  obtain ⟨η, hη, hηη₀, hηη₁, hηη₂⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ η₀ ∧ η ≤ η₁ ∧ η ≤ η₂ :=
    ⟨min η₀ (min η₁ η₂), lt_min hη₀ (lt_min hη₁ hη₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨ρ, hρ, hrad⟩ := Diagram.ArcCollar.exists_radius D htar comp
    (fun κ => lo κ - η) (fun κ => hi κ + η) (ρ := 1) fun l u hs hn => by
      obtain ⟨κ, hκ, k, hk⟩ := (h.mem_disc_iff l u).1
        ((mem_disc_iff_norm_le h.isDiscChart).2 ⟨hs, hn⟩)
      exact ⟨κ, hκ.symm, k, by linarith [hk.1], by linarith [hk.2]⟩
  have hτ : ∀ x, ∃ τ ∈ Ioo 0 η, ∀ t ∈ Icc 0 τ, ‖c x t‖ < 1 + (ρ - 1) := fun x => by
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 ((hcs x).continuousAt.norm.eventually
      (gt_mem_nhds (show ‖c x 0‖ < ρ by rw [hc1]; exact hρ)))
    refine ⟨min (η / 2) (r / 2), ⟨lt_min (half_pos hη) (half_pos hr),
      (min_le_left _ _).trans_lt (half_lt_self hη)⟩, fun t ht => ?_⟩
    rw [add_sub_cancel]
    refine hb ?_
    rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_right _ _)]
  choose τ hτη hτρ using hτ
  obtain ⟨Θ, hΘ, hΘ1, hΘτ⟩ := exists_adapted_family (fun x => H₁ x η ⟨hη, hηη₁⟩)
    (fun x y hxy => H₂ (x, y) η ⟨hη, hηη₂⟩ hxy) hτη (sub_pos.2 hρ) hτρ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  let T : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := Θ 1
      invFun := Θ' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      continuous_toFun := (hΘ.contDiff 1).continuous
      continuous_invFun := (hΘ'.contDiff 1).continuous }
  have he' : IsDiscChart J (e.transHomeomorph T) :=
    ⟨(hΘ.contDiff 1).contMDiff.comp_contMDiffOn h.isDiscChart.1,
      h.isDiscChart.2.1.comp (hΘ'.contDiff 1).contMDiff.contMDiffOn fun w hw => hw,
      fun w _ => by
        change Θ' 1 w ∈ e.target
        rw [htar]
        exact mem_univ _⟩
  have htar' : (e.transHomeomorph T).target = univ := by
    change Θ' 1 ⁻¹' e.target = univ
    rw [htar, preimage_univ]
  -- the longer arcs
  let lo' : Fin q → ℝ := fun κ => lo κ - τ (κ, false)
  let hi' : Fin q → ℝ := fun κ => hi κ + τ (κ, true)
  have hτ0 : ∀ x, 0 < τ x := fun x => (hτη x).1
  have hτ1 : ∀ x, τ x < η := fun x => (hτη x).2
  have hloc : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η),
      (‖Θ 1 (e (D (comp κ) u))‖ < 1 ↔ u ∈ Ioo (lo' κ) (hi' κ)) ∧
        (‖Θ 1 (e (D (comp κ) u))‖ ≤ 1 ↔ u ∈ Icc (lo' κ) (hi' κ)) := by
    intro κ u hu
    have t0 := hτ0 (κ, false)
    have t1 := hτ0 (κ, true)
    have hlt := h.lo_lt_hi κ
    rcases lt_or_ge u (lo κ) with h1 | h1
    · have h2 := hΘτ (κ, false) (lo κ - u) ⟨by linarith, by linarith [hu.1]⟩
      simp only [c, beyond, cond_false, sub_sub_cancel] at h2
      rw [h2.1, h2.2]
      simp only [lo', hi', mem_Ioo, mem_Icc]
      exact ⟨⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩,
        ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.1]⟩⟩
    rcases lt_or_ge (hi κ) u with h3 | h3
    · have h2 := hΘτ (κ, true) (u - hi κ) ⟨by linarith, by linarith [hu.2]⟩
      simp only [c, beyond, cond_true, add_sub_cancel] at h2
      rw [h2.1, h2.2]
      simp only [lo', hi', mem_Ioo, mem_Icc]
      exact ⟨⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩,
        ⟨fun h => ⟨by linarith, by linarith⟩, fun h => by linarith [h.2]⟩⟩
    · have h2 := hΘ1 _ ((mem_disc_iff_norm_le h.isDiscChart).1 (hsrc κ u ⟨h1, h3⟩)).2
      exact ⟨iff_of_true h2 ⟨by simp only [lo']; linarith, by simp only [hi']; linarith⟩,
        iff_of_true h2.le ⟨by simp only [lo']; linarith, by simp only [hi']; linarith⟩⟩
  have hoff : ∀ κ, ∀ u ∈ Icc (lo κ - η₀) (hi κ + η₀), u ∉ Ioo (lo κ) (hi κ) →
      D' (comp κ) u = D (comp κ) u := fun κ u hu hnot => (h.eq_off _ _ fun μ ⟨hμ, k, hk⟩ => by
    obtain ⟨rfl, rfl⟩ := hself κ u hu μ hμ k ⟨by linarith [hk.1], by linarith [hk.2]⟩
    exact hnot (by simpa using hk)).1
  have hloc' : ∀ κ, ∀ u ∈ Icc (lo κ - η) (hi κ + η),
      (‖Θ 1 (e (D' (comp κ) u))‖ < 1 ↔ u ∈ Ioo (lo' κ) (hi' κ)) ∧
        (‖Θ 1 (e (D' (comp κ) u))‖ ≤ 1 ↔ u ∈ Icc (lo' κ) (hi' κ)) := by
    intro κ u hu
    by_cases hin : u ∈ Ioo (lo κ) (hi κ)
    · have h2 := hΘ1 _ ((mem_disc_iff_norm_le h.isDiscChart).1 ((h.mem_disc_iff' (comp κ) u).2
        ⟨κ, rfl, 0, by simpa using Ioo_subset_Icc_self hin⟩)).2
      have t0 := hτ0 (κ, false)
      have t1 := hτ0 (κ, true)
      have h3 : u ∈ Ioo (lo' κ) (hi' κ) :=
        ⟨by simp only [lo']; linarith [hin.1], by simp only [hi']; linarith [hin.2]⟩
      exact ⟨iff_of_true h2 h3, iff_of_true h2.le (Ioo_subset_Icc_self h3)⟩
    · rw [hoff κ u ⟨by linarith [hu.1], by linarith [hu.2]⟩ hin]
      exact hloc κ u hu
  have hmem : ∀ j u, D j u ∈ disc (e.transHomeomorph T) ↔
      ∃ κ, OnArc (comp κ) (lo' κ) (hi' κ) j u := by
    intro j u
    rw [mem_disc_iff_norm_le he']
    change D j u ∈ e.source ∧ ‖Θ 1 (e (D j u))‖ ≤ 1 ↔ _
    constructor
    · rintro ⟨hs, hn⟩
      have h1 : ‖e (D j u)‖ ≤ ρ := by
        by_contra hlt
        rw [hΘ.eq_of_notMem 1 (fun hb => hlt (by
          have := mem_ball_zero_iff.1 hb
          linarith))] at hn
        linarith [not_le.1 hlt]
      obtain ⟨κ, rfl, k, hk⟩ := hrad j u hs h1
      refine ⟨κ, rfl, k, ((hloc κ _ (Ioo_subset_Icc_self hk)).2.1 ?_)⟩
      rw [(D.periodic (comp κ)).int_mul k u]
      exact hn
    · rintro ⟨κ, rfl, k, hk⟩
      have hk' : u + k * (2 * π) ∈ Icc (lo κ - η) (hi κ + η) := by
        simp only [lo', hi'] at hk
        exact ⟨by linarith [hk.1, hτ1 (κ, false)], by linarith [hk.2, hτ1 (κ, true)]⟩
      have h1 := (hloc κ _ hk').2.2 hk
      have h2 := hsrc₀ κ (u + k * (2 * π)) ⟨by linarith [hk'.1], by linarith [hk'.2]⟩
      rw [(D.periodic (comp κ)).int_mul k u] at h1 h2
      exact ⟨h2, h1⟩
  have hsub : ∀ κ, Icc (lo' κ) (hi' κ) ⊆ Icc (lo κ - η) (hi κ + η) := fun κ =>
    Icc_subset_Icc (by simp only [lo']; linarith [hτ1 (κ, false)])
      (by simp only [hi']; linarith [hτ1 (κ, true)])
  have hsub₀ : ∀ κ, Icc (lo κ - η) (hi κ + η) ⊆ Icc (lo κ - η₀) (hi κ + η₀) := fun κ =>
    Icc_subset_Icc (by linarith) (by linarith)
  have hlong : ∀ κ, lo' κ < lo κ ∧ hi κ < hi' κ := fun κ =>
    ⟨sub_lt_self _ (hτ0 _), lt_add_of_pos_right _ (hτ0 _)⟩
  have hin : ∀ {κ j u}, InArc (comp κ) (lo κ) (hi κ) j u → InArc (comp κ) (lo' κ) (hi' κ) j u :=
    fun {κ j u} ⟨hj, k, hk⟩ => ⟨hj, k, (hlong κ).1.trans hk.1, hk.2.trans (hlong κ).2⟩
  have hmem' : ∀ j u, D' j u ∈ disc (e.transHomeomorph T) ↔
      ∃ κ, OnArc (comp κ) (lo' κ) (hi' κ) j u := by
    intro j u
    by_cases hu : ∃ κ, InArc (comp κ) (lo κ) (hi κ) j u
    · obtain ⟨κ, hκ⟩ := hu
      refine iff_of_true ?_ ⟨κ, (hin hκ).onArc⟩
      obtain ⟨hs, hn⟩ := (mem_disc_iff_norm_le h.isDiscChart).1
        ((h.mem_disc_iff' j u).2 ⟨κ, hκ.onArc⟩)
      exact (mem_disc_iff_norm_le he').2 ⟨hs, (hΘ1 _ hn).le⟩
    · push Not at hu
      rw [(h.eq_off j u hu).1]
      exact hmem j u
  have hends₂ : ∀ κ, ∀ u ∈ ({lo' κ, hi' κ} : Set ℝ), u ∈ Icc (lo' κ) (hi' κ) ∧
      u ∉ Icc (lo κ) (hi κ) ∧ u ∉ Ioo (lo' κ) (hi' κ) := by
    rintro κ u (rfl | rfl)
    · exact ⟨left_mem_Icc.2 (by linarith [(hlong κ).1, (hlong κ).2, h.lo_lt_hi κ]),
        fun hu => hu.1.not_gt (hlong κ).1, fun hu => hu.1.false⟩
    · exact ⟨right_mem_Icc.2 (by linarith [(hlong κ).1, (hlong κ).2, h.lo_lt_hi κ]),
        fun hu => hu.2.not_gt (hlong κ).2, fun hu => hu.2.false⟩
  have harc : ∀ κ, ∀ u ∈ Icc (lo' κ) (hi' κ), ∃ μ, OnArc (comp μ) (lo' μ) (hi' μ) (comp κ) u :=
    fun κ u hu => ⟨κ, rfl, 0, by simpa using hu⟩
  refine ⟨e.transHomeomorph T, lo', hi', ⟨he', fun κ => ?_, fun κ => ?_, fun κ μ hne j u => ?_,
    fun j u hu => h.eq_off j u fun κ hκ => hu κ (hin hκ), hmem, hmem'⟩,
    ⟨fun κ u hu => ((mem_disc_iff_norm_le he').1 ((hmem _ u).2 (harc κ u hu))).1,
      fun κ u hu => ?_, fun κ u hu => ?_, fun κ u hu => ?_⟩,
    ⟨fun κ u hu => ((mem_disc_iff_norm_le he').1 ((hmem' _ u).2 (harc κ u hu))).1,
      fun κ u hu => ?_, fun κ u hu => ?_, fun κ u hu => ?_⟩, htar', hlong,
    fun κ u hu hnot => hcol κ u (hsub₀ κ (hsub κ hu)) hnot,
    Θ 1, hΘ.contDiff 1, hΘ.det_fderiv_pos 1, fun x => rfl⟩
  · linarith [(hlong κ).1, (hlong κ).2, h.lo_lt_hi κ]
  · simp only [lo', hi']
    linarith [hτ1 (κ, false), hτ1 (κ, true), hlen κ]
  · rintro ⟨rfl, k, hk⟩ ⟨hc, l, hl⟩
    refine hne (hself κ (u + k * (2 * π)) (hsub₀ κ (hsub κ hk)) μ hc (l - k) ?_).1.symm
    have e1 : u + k * (2 * π) + ((l - k : ℤ) : ℝ) * (2 * π) = u + l * (2 * π) := by
      push_cast
      ring
    rw [e1]
    exact hsub₀ μ (hsub μ hl)
  · exact (hloc κ u (hsub κ (Ioo_subset_Icc_self hu))).1.2 hu
  · obtain ⟨h1, -, h3⟩ := hends₂ κ u hu
    exact le_antisymm ((hloc κ u (hsub κ h1)).2.2 h1)
      (not_lt.1 fun hlt => h3 ((hloc κ u (hsub κ h1)).1.1 hlt))
  · exact hcol κ u (hsub₀ κ (hsub κ (hends₂ κ u hu).1)) (hends₂ κ u hu).2.1
  · exact (hloc' κ u (hsub κ (Ioo_subset_Icc_self hu))).1.2 hu
  · obtain ⟨h1, -, h3⟩ := hends₂ κ u hu
    exact le_antisymm ((hloc' κ u (hsub κ h1)).2.2 h1)
      (not_lt.1 fun hlt => h3 ((hloc' κ u (hsub κ h1)).1.1 hlt))
  · obtain ⟨h1, h2, -⟩ := hends₂ κ u hu
    have h3 := hsub₀ κ (hsub κ h1)
    intro j t hjt
    have h4 : ¬ ∃ μ, OnArc (comp μ) (lo μ) (hi μ) j t := fun h4 => honarc κ u h3 h2
      ((h.mem_disc_iff' _ _).1 (by rw [hjt]; exact (h.mem_disc_iff' _ _).2 h4))
    refine hcol κ u h3 h2 j t ?_
    rw [← (h.eq_off j t fun μ hμ => h4 ⟨μ, hμ.onArc⟩).1, ← hjt]
    exact (hoff κ u h3 fun h5 => h2 (Ioo_subset_Icc_self h5)).symm

/-- A linear map of the plane multiplies the determinants of pairs of vectors by its own. -/
theorem planeDet_apply_apply (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (u v : EuclideanSpace ℝ (Fin 2)) :
    Diagram.planeDet (L u) (L v) = L.det * Diagram.planeDet u v := by
  have key : ∀ u v : EuclideanSpace ℝ (Fin 2),
      Diagram.planeDet u v = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![u, v] := by
    intro u v
    rw [Module.Basis.det_apply, Matrix.det_fin_two]
    simp [Module.Basis.toMatrix_apply, Diagram.planeDet]
    ring
  have h := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det_comp L.toLinearMap ![u, v]
  rw [key, key]
  convert h using 2
  ext i
  fin_cases i <;> rfl

/-- **A disc which the arcs enter and leave once.** If two marked diagrams differ on arcs in the
disc of a chart and the ends of the arcs are different points of the surface, then they differ on
slightly longer arcs in the disc of another chart, whose boundary the arcs meet only at their ends.
The longer arcs have no new vertices, and the signs of the vertices are the same in both charts. -/
theorem IsDiscChange.exists_neat [T2Space F] {D D' : Diagram.MarkedDiagram J F n} {q : ℕ}
    {comp : Fin q → Fin n} {lo hi : Fin q → ℝ} (h : IsDiscChange D D' e comp lo hi)
    (hends : Injective fun x => D (comp x.1) (arcEnd lo hi x)) :
    ∃ e' lo' hi', IsDiscChange D D' e' comp lo' hi' ∧ IsNeat D e' comp lo' hi' ∧
      IsNeat D' e' comp lo' hi' ∧ e'.target = univ ∧ (∀ κ, lo' κ < lo κ ∧ hi κ < hi' κ) ∧
      (∀ κ, ∀ u ∈ Icc (lo' κ) (hi' κ), u ∉ Icc (lo κ) (hi κ) → ∀ j t, D (comp κ) u = D j t →
        Diagram.SameParam (comp κ) j u t) ∧
      ∀ (G : Diagram.MarkedDiagram J F n) i s j t, G i s ∈ disc e → G i s = G j t →
        (0 < Diagram.planeDet (deriv (fun u => e' (G i u)) s) (deriv (fun u => e' (G j u)) t) ↔
          0 < Diagram.planeDet (deriv (fun u => e (G i u)) s) (deriv (fun u => e (G j u)) t)) := by
  obtain ⟨e₁, he₁, htar, hdisc, hnear⟩ := exists_isDiscChart_univ h.isDiscChart
  obtain ⟨e', lo', hi', h1, h2, h3, h4, h5, h6, g, hg, hgd, hge⟩ := exists_neat_of_univ
    (D := D) (D' := D') (e := e₁) (comp := comp) (lo := lo) (hi := hi)
    ⟨he₁, h.lo_lt_hi, h.hi_lt, h.not_onArc, h.eq_off, hdisc ▸ h.mem_disc_iff,
      hdisc ▸ h.mem_disc_iff'⟩ htar hends
  refine ⟨e', lo', hi', h1, h2, h3, h4, h5, h6, fun G i s j t hs hst => ?_⟩
  have key : ∀ i s, G i s ∈ disc e → deriv (fun u => e' (G i u)) s =
      fderiv ℝ g (e (G i s)) (deriv (fun u => e (G i u)) s) := fun i s hs => by
    have e1 : (fun u => e' (G i u)) =ᶠ[𝓝 s] fun u => g (e (G i u)) := by
      filter_upwards [(G.contMDiff i).continuous.continuousAt.eventually (hnear _ hs)] with u hu
      rw [hge, hu]
    rw [e1.deriv_eq]
    have hs' := ((mem_disc_iff_norm_le h.isDiscChart).1 hs).1
    exact (((hg.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s
      ((G.contDiffAt_chart h.isDiscChart.1 i hs').differentiableAt (by simp)).hasDerivAt).deriv
  rw [key i s hs, key j t (hst ▸ hs), ← hst, planeDet_apply_apply]
  exact mul_pos_iff_of_pos_left (hgd _)

end Published2.Links.MarkedDiagram
