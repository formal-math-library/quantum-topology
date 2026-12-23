/-
A smooth closed curve between two compact subsets of the plane.
-/
import Canon.Lemmas.Analysis.Sard
import Canon.Lemmas.Jordan.SmoothDisc
import Mathlib.Analysis.Convex.Topology
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A smooth closed curve between two sets

Two compact subsets of the plane have at most two common points, and near each of these points they
are the two halves of a smooth regular curve.  A smooth function is at most zero on the first set
and positive on the second one away from the common points; the circles of a regular level of this
function near zero keep the two sets apart, up to one point of the second set near each common
point.

## Main results

* `FurtherNotions.PrimeDiagram.exists_curve_of_sides`: the circle through the first of these points.
-/

open Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherNotions.PrimeDiagram

/-- A smooth function of the plane that is nonpositive on one compact set, positive on another one
off their common points, prescribed near these two points, and at least one far away. -/
theorem exists_contDiff_of_sides {F G : Set ℂ} (hF : IsCompact F) (hG : IsCompact G)
    {p : Fin 2 → ℂ} (hp : p 0 ≠ p 1) (hFG : F ∩ G ⊆ range p) {l : Fin 2 → ℂ → ℝ}
    (hl : ∀ j, ContDiff ℝ ∞ (l j)) (hlF : ∀ j, ∀ᶠ z in 𝓝 (p j), z ∈ F → l j z ≤ 0)
    (hlG : ∀ j, ∀ᶠ z in 𝓝 (p j), z ∈ G → z ≠ p j → 0 < l j z) :
    ∃ (f : ℂ → ℝ) (R : ℝ), ContDiff ℝ ∞ f ∧ (∀ j, f =ᶠ[𝓝 (p j)] l j) ∧ (∀ z ∈ F, f z ≤ 0) ∧
      (∀ z ∈ G, z ∉ range p → 0 < f z) ∧ ∀ z, R ≤ ‖z‖ → 1 ≤ f z := by
  -- small discs about the two points
  obtain ⟨r, hr, hrl⟩ : ∃ r > 0, ∀ j, ∀ z ∈ ball (p j) (2 * r),
      (z ∈ F → l j z ≤ 0) ∧ (z ∈ G → z ≠ p j → 0 < l j z) ∧ ∀ k ≠ j, z ∉ closedBall (p k) r := by
    have h1 : ∀ j, ∃ r > 0, ∀ z ∈ ball (p j) r,
        (z ∈ F → l j z ≤ 0) ∧ (z ∈ G → z ≠ p j → 0 < l j z) := fun j =>
      Metric.eventually_nhds_iff_ball.1 ((hlF j).and (hlG j))
    choose ρ hρ hρl using h1
    have hd : 0 < dist (p 0) (p 1) := dist_pos.2 hp
    refine ⟨min (min (ρ 0) (ρ 1)) (dist (p 0) (p 1)) / 3, by
      have := hρ 0; have := hρ 1; positivity, fun j z hz => ?_⟩
    set r := min (min (ρ 0) (ρ 1)) (dist (p 0) (p 1)) / 3 with hr
    have e0 : 3 * r ≤ ρ 0 := by
      rw [hr]; linarith [min_le_left (min (ρ 0) (ρ 1)) (dist (p 0) (p 1)), min_le_left (ρ 0) (ρ 1)]
    have e1 : 3 * r ≤ ρ 1 := by
      rw [hr]; linarith [min_le_left (min (ρ 0) (ρ 1)) (dist (p 0) (p 1)), min_le_right (ρ 0) (ρ 1)]
    have e2 : 3 * r ≤ dist (p 0) (p 1) := by
      rw [hr]; linarith [min_le_right (min (ρ 0) (ρ 1)) (dist (p 0) (p 1))]
    have hr0 : 0 < r := by have := hρ 0; have := hρ 1; positivity
    rw [mem_ball] at hz
    have hj : 3 * r ≤ ρ j := by fin_cases j <;> assumption
    have h2 := hρl j z (mem_ball.2 (by linarith))
    refine ⟨h2.1, h2.2, fun k hk hzk => ?_⟩
    rw [mem_closedBall] at hzk
    have h3 := dist_triangle_left (p j) (p k) z
    have h4 : dist (p j) (p k) = dist (p 0) (p 1) := by
      fin_cases j <;> fin_cases k <;> simp_all [dist_comm]
    linarith
  -- a large disc
  obtain ⟨R, hR⟩ := ((hF.union hG).union (isCompact_closedBall (p 0) (2 * r) |>.union
    (isCompact_closedBall (p 1) (2 * r)))).isBounded.subset_ball (0 : ℂ)
  have hRF : ∀ z ∈ F, ‖z‖ < R := fun z hz => by simpa using hR (.inl (.inl hz))
  have hRp : ∀ j, ∀ z ∈ ball (p j) (2 * r), ‖z‖ < R := fun j z hz => by
    have : z ∈ ball (0 : ℂ) R := hR (.inr (by
      fin_cases j
      exacts [.inl (ball_subset_closedBall hz), .inr (ball_subset_closedBall hz)]))
    simpa using this
  let t : ℂ → Set ℝ := fun z => {y | (∀ j, z ∈ closedBall (p j) r → y = l j z) ∧ (z ∈ F → y ≤ 0) ∧
    (z ∈ G → z ∉ range p → 0 < y) ∧ (R ≤ ‖z‖ → 1 ≤ y)}
  have ht : ∀ z, Convex ℝ (t z) := fun z => by
    refine Set.OrdConnected.convex ⟨fun a ha b hb c hc => ⟨fun j hj => ?_, fun h => ?_,
      fun h h' => ?_, fun h => ?_⟩⟩
    · exact le_antisymm (hc.2.trans_eq (hb.1 j hj)) ((ha.1 j hj).symm.trans_le hc.1)
    · exact hc.2.trans (hb.2.1 h)
    · exact (ha.2.2.1 h h').trans_le hc.1
    · exact (ha.2.2.2 h).trans hc.1
  have hcl : IsClosed (⋃ j, closedBall (p j) r) :=
    isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) 𝓘(ℝ, ℂ) ht fun x => by
    by_cases hx : x ∈ ⋃ j, closedBall (p j) r
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      refine ⟨ball (p j) (2 * r), isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hj),
        l j, (hl j).contMDiff.contMDiffOn, fun z hz => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hrl j z hz
      refine ⟨fun k hk => ?_, h1, fun h h' => h2 h fun e => h' ⟨j, e.symm⟩,
        fun h => absurd (hRp j z hz) (not_lt.2 h)⟩
      by_cases hkj : k = j
      · rw [hkj]
      · exact absurd hk (h3 k hkj)
    · by_cases hxF : x ∈ F
      · have hxG : x ∉ G := fun h => by
          obtain ⟨j, rfl⟩ := hFG ⟨hxF, h⟩
          exact hx (mem_iUnion.2 ⟨j, mem_closedBall_self hr.le⟩)
        refine ⟨((⋃ j, closedBall (p j) r) ∪ G)ᶜ ∩ ball 0 R,
          (((hcl.union hG.isClosed).isOpen_compl).inter isOpen_ball).mem_nhds
            ⟨fun h => h.elim hx hxG, by simpa using hRF x hxF⟩, fun _ => -1, contMDiffOn_const,
          fun z hz => ⟨fun j hj => absurd (.inl (mem_iUnion.2 ⟨j, hj⟩)) hz.1, fun _ => by norm_num,
            fun h => absurd (.inr h) hz.1, fun h => absurd h (not_le.2 (by simpa using hz.2))⟩⟩
      · refine ⟨((⋃ j, closedBall (p j) r) ∪ F)ᶜ, (hcl.union hF.isClosed).isOpen_compl.mem_nhds
          fun h => h.elim hx hxF, fun _ => 1, contMDiffOn_const,
          fun z hz => ⟨fun j hj => absurd (.inl (mem_iUnion.2 ⟨j, hj⟩)) hz,
            fun h => absurd (.inr h) hz, fun _ _ => one_pos, fun _ => le_rfl⟩⟩
  exact ⟨f, R, f.contMDiff.contDiff, fun j => Filter.mem_of_superset (closedBall_mem_nhds _ hr)
    fun z hz => (hf z).1 j hz, fun z => (hf z).2.1, fun z => (hf z).2.2.1, fun z => (hf z).2.2.2⟩

/-- **A smooth closed curve between two sets.**  Two compact subsets of the plane have at most two
common points, and near each of them the sets are the two halves of a smooth regular curve.  Then
a smooth Jordan curve, a circle of a level of a smooth function, crosses the first of these two
curves close to the common point, and meets the two sets in at most one further point, at which it
crosses the second curve close to the other common point. -/
theorem exists_curve_of_sides {F G : Set ℂ} (hF : IsCompact F) (hG : IsCompact G)
    {w v : Fin 2 → ℝ → ℂ} (hw : ∀ j t, HasDerivAt (w j) (v j t) t) (hv : ∀ j, Continuous (v j))
    (hv0 : ∀ j, v j 0 ≠ 0) (hp : w 0 0 ≠ w 1 0) (hFG : F ∩ G ⊆ range fun j => w j 0)
    (hwF : ∀ j, ∀ η > 0, ∀ᶠ z in 𝓝 (w j 0), z ∈ F → ∃ τ ∈ Ioc (-η) 0, w j τ = z)
    (hwG : ∀ j, ∀ η > 0, ∀ᶠ z in 𝓝 (w j 0), z ∈ G → ∃ τ ∈ Ico 0 η, w j τ = z)
    {η : ℝ} (hη : 0 < η) :
    ∃ (γ : Circle → ℂ) (τ : Fin 2 → ℝ) (f : ℂ → ℝ) (c : ℝ), Continuous γ ∧ Function.Injective γ ∧
      (∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) ∧ (∀ j, τ j ∈ Ioo 0 η) ∧
      (∀ z ∈ range γ, z ∉ F ∧ (z ∈ G → ∃ j, z = w j (τ j))) ∧ w 0 (τ 0) ∈ range γ ∧
      ContDiff ℝ ∞ f ∧ (∀ z ∈ range γ, f z = c) ∧
      ∀ j, fderiv ℝ f (w j (τ j)) (v j (τ j)) ≠ 0 := by
  -- the coordinates along the two curves
  let L : Fin 2 → ℂ →L[ℝ] ℝ := fun j => innerSL ℝ (v j 0)
  let l : Fin 2 → ℂ → ℝ := fun j z => L j (z - w j 0)
  have hl : ∀ j, ContDiff ℝ ∞ (l j) := fun j =>
    (L j).contDiff.comp (contDiff_id.sub contDiff_const)
  have hlw : ∀ j t, HasDerivAt (fun τ => l j (w j τ)) (L j (v j t)) t := fun j t =>
    (L j).hasFDerivAt.comp_hasDerivAt t ((hw j t).sub_const _)
  obtain ⟨ε, hε, hεη, hpos⟩ : ∃ ε > 0, ε ≤ η ∧ ∀ j, ∀ t ∈ Icc (-ε) ε, 0 < L j (v j t) := by
    have h1 : ∀ j, ∃ ε > 0, ∀ t ∈ ball (0 : ℝ) ε, 0 < L j (v j t) := fun j =>
      Metric.eventually_nhds_iff_ball.1 (((L j).continuous.comp (hv j)).continuousAt.eventually
        (lt_mem_nhds (real_inner_self_pos.2 (hv0 j))))
    choose ρ hρ hρl using h1
    have h0 := hρ 0
    have h1 := hρ 1
    refine ⟨min η (min (ρ 0) (ρ 1)) / 2, by positivity, by
      linarith [min_le_left η (min (ρ 0) (ρ 1))], fun j t ht => hρl j t ?_⟩
    have h2 : min η (min (ρ 0) (ρ 1)) ≤ ρ j := (min_le_right _ _).trans (by
      fin_cases j
      exacts [min_le_left _ _, min_le_right _ _])
    have h3 : 0 < min η (min (ρ 0) (ρ 1)) := by positivity
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_le.2 ht).trans_lt (by linarith)
  have hmono : ∀ j, StrictMonoOn (fun τ => l j (w j τ)) (Icc (-ε) ε) := fun j =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hlw j t).continuousAt.continuousWithinAt) fun t ht => by
        rw [(hlw j t).deriv]
        exact hpos j t (interior_subset ht)
  have hl0 : ∀ j, l j (w j 0) = 0 := fun j => by simp [l]
  obtain ⟨f, R, hf, hfl, hfF, hfG, hfR⟩ := exists_contDiff_of_sides hF hG hp hFG hl
    (fun j => (hwF j ε hε).mono fun z hz h => by
      obtain ⟨τ, hτ, rfl⟩ := hz h
      rw [← hl0 j]
      exact (hmono j).monotoneOn ⟨hτ.1.le, hτ.2.trans hε.le⟩ ⟨by linarith, hε.le⟩ hτ.2)
    (fun j => (hwG j ε hε).mono fun z hz h h' => by
      obtain ⟨τ, hτ, rfl⟩ := hz h
      have h0 : 0 < τ := lt_of_le_of_ne hτ.1 fun e => h' (by rw [← e])
      rw [← hl0 j]
      exact hmono j ⟨by linarith, hε.le⟩ ⟨by linarith, hτ.2.le⟩ h0)
  -- discs in which the function is the coordinate
  have hball : ∀ j, ∃ r > 0, ∀ z ∈ ball (w j 0) r, f =ᶠ[𝓝 z] l j ∧
      (z ∈ F → ∃ τ ∈ Ioc (-ε) 0, w j τ = z) ∧ (z ∈ G → ∃ τ ∈ Ico 0 ε, w j τ = z) := fun j =>
    Metric.eventually_nhds_iff_ball.1
      ((hfl j).eventually_nhds.and ((hwF j ε hε).and (hwG j ε hε)))
  choose r hr hrl using hball
  -- the level
  have hK : IsCompact (G \ ⋃ j, ball (w j 0) (r j)) :=
    hG.diff (isOpen_iUnion fun _ => isOpen_ball)
  obtain ⟨δ, hδ, hδG⟩ : ∃ δ > 0, ∀ z ∈ G \ ⋃ j, ball (w j 0) (r j), δ ≤ f z := by
    rcases (G \ ⋃ j, ball (w j 0) (r j)).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun z hz => by rw [he] at hz; exact hz.elim⟩
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hf.continuous.continuousOn
    refine ⟨f z₀, hfG z₀ hz₀.1 ?_, fun z hz => hmin hz⟩
    rintro ⟨j, rfl⟩
    exact hz₀.2 (mem_iUnion.2 ⟨j, mem_ball_self (hr j)⟩)
  have hstep : ∀ j, ∃ a ∈ Ioo 0 ε, ∀ t ∈ Icc 0 a, w j t ∈ ball (w j 0) (r j) := fun j => by
    obtain ⟨b, hb, hbr⟩ := Metric.eventually_nhds_iff_ball.1
      ((hw j 0).continuousAt.eventually (ball_mem_nhds _ (hr j)))
    refine ⟨min b ε / 2, ⟨by positivity, by linarith [min_le_right b ε]⟩, fun t ht => hbr t ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have : 0 < min b ε := lt_min hb hε
    linarith [ht.2, min_le_left b ε]
  choose a ha har using hstep
  have hla : ∀ j, 0 < l j (w j (a j)) := fun j => by
    rw [← hl0 j]
    exact hmono j ⟨by linarith, hε.le⟩ ⟨by linarith [(ha j).1], (ha j).2.le⟩ (ha j).1
  set M := min (min δ 1) (min (l 0 (w 0 (a 0))) (l 1 (w 1 (a 1))))
  have hM : 0 < M := lt_min (lt_min hδ one_pos) (lt_min (hla 0) (hla 1))
  obtain ⟨c, ⟨hc0, hcm⟩, hcr⟩ :
      (Ioo 0 M \ f '' {x | x ∈ univ ∧ fderiv ℝ f x = 0}).Nonempty := by
    refine MeasureTheory.nonempty_of_measure_ne_zero (μ := MeasureTheory.volume) ?_
    rw [MeasureTheory.measure_sdiff_null
      (Sard.volume_image_setOf_fderiv_eq_zero isOpen_univ hf.contDiffOn), Real.volume_Ioo]
    simpa using hM
  have hcδ : c < δ := hcm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hc1 : c < 1 := hcm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hca : ∀ j, c < l j (w j (a j)) := fun j => hcm.trans_le ((min_le_right _ _).trans (by
    fin_cases j
    exacts [min_le_left _ _, min_le_right _ _]))
  -- the points of the level on the two curves
  have hτ : ∀ j, ∃ τ ∈ Ioo 0 (a j), l j (w j τ) = c := fun j =>
    intermediate_value_Ioo (ha j).1.le (fun t _ => (hlw j t).continuousAt.continuousWithinAt)
      ⟨by simpa only [hl0] using hc0, hca j⟩
  choose τ hτ hτc using hτ
  have hτr : ∀ j, w j (τ j) ∈ ball (w j 0) (r j) := fun j =>
    har j _ (Ioo_subset_Icc_self (hτ j))
  have hfτ : ∀ j, f (w j (τ j)) = c := fun j =>
    (hrl j _ (hτr j)).1.self_of_nhds.trans (hτc j)
  have hmeet : ∀ z ∈ G, f z = c → ∃ j, z = w j (τ j) := by
    intro z hzG hzc
    obtain ⟨j, hj⟩ : ∃ j, z ∈ ball (w j 0) (r j) := by
      by_contra! hno
      have := hδG z ⟨hzG, fun h => let ⟨j, hj⟩ := mem_iUnion.1 h; hno j hj⟩
      linarith
    obtain ⟨s, hs, rfl⟩ := (hrl j z hj).2.2 hzG
    refine ⟨j, congrArg (w j) ((hmono j).injOn ⟨by linarith [hs.1], hs.2.le⟩
      ⟨by linarith [(hτ j).1], by linarith [(hτ j).2, (ha j).2]⟩ ?_)⟩
    exact ((hrl j _ hj).1.self_of_nhds.symm.trans hzc).trans (hτc j).symm
  -- the circles of the level
  have hX : IsCompact {z | f z = c} := by
    refine isCompact_of_isClosed_isBounded (isClosed_eq hf.continuous continuous_const)
      (isBounded_ball (x := (0 : ℂ)) (r := R) |>.subset fun z hz => ?_)
    rw [mem_ball_zero_iff]
    by_contra! h
    have := hfR z h
    rw [show f z = c from hz] at this
    linarith
  have hreg : ∀ z ∈ {z | f z = c}, PlaneCurve.IsCurveAt {z | f z = c} z := fun z hz =>
    ⟨univ, fun z => f z - c, isOpen_univ, mem_univ _, (hf.sub contDiff_const).contDiffOn, by
      rw [fderiv_sub_const]
      exact fun h => hcr ⟨z, ⟨mem_univ _, h⟩, hz⟩, by simp [sub_eq_zero]⟩
  obtain ⟨𝒞, -, hU, -, h𝒞⟩ := PlaneCurve.exists_circles hX hreg
  obtain ⟨C, hC, hwC⟩ : ∃ C ∈ 𝒞, w 0 (τ 0) ∈ C := by
    have : w 0 (τ 0) ∈ ⋃₀ 𝒞 := hU ▸ hfτ 0
    exact this
  obtain ⟨⟨γ, hγ, hinj, rfl⟩, hγr⟩ := h𝒞 C hC
  have hγc : ∀ z ∈ range γ, f z = c := fun z hz => by
    have : z ∈ {z | f z = c} := hU ▸ mem_sUnion_of_mem hz hC
    exact this
  refine ⟨γ, τ, f, c, hγ, hinj, hγr, fun j => ⟨(hτ j).1, by linarith [(hτ j).2, (ha j).2]⟩,
    fun z hz => ⟨fun h => (hγc z hz ▸ hfF z h).not_gt hc0, fun h => hmeet z h (hγc z hz)⟩, hwC, hf,
    hγc, fun j => ?_⟩
  have hd : HasFDerivAt (l j) (L j) (w j (τ j)) :=
    (L j).hasFDerivAt.comp (w j (τ j)) ((hasFDerivAt_id (w j (τ j))).sub_const (w j 0))
  rw [(hrl j _ (hτr j)).1.fderiv_eq, hd.fderiv]
  exact (hpos j _ ⟨by linarith [(hτ j).1], by linarith [(hτ j).2, (ha j).2]⟩).ne'

end FurtherNotions.PrimeDiagram
