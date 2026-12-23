/-
Turns of maps to the circle near a vertex of maps of the disc converging in windows.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Deficit
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.WindowTurns
import Canon.Lemmas.FloerAnalysis.TRI.TriangleCharts
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.EdgeTurns

/-!
# Turns near a vertex

Let maps of the disc converge, in windows that move to a vertex in a turned chart, to discs, and
let them be near the common ends of these on the slices in the gaps.  Then along the end an angle
of a map to the circle increases as along the discs: at a fixed time far out it is near its value at
the vertex less the increases along the discs, in the direction of the vertex.

## Main definitions

* `FloerAnalysis.Bubble.HasEndTurns`: angles near a vertex increase as along given discs.

## Main results

* `FloerAnalysis.Bubble.exists_radius_end_turns`: the angle near a vertex.
* `FloerAnalysis.Bubble.HasEndTurns.of_subfamily`: discs with equal total increases.
-/

open Complex Filter Set Metric Topology HeegaardFloer
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Bubble

open _root_.FloerAnalysis

/-- Far out in the chart turned by `r`, in the direction `σ`, angles of the maps `h` along `u n`
are eventually, at each time and all over the slice, within a quarter turn of their values at the
vertex less `σ` times their increases along the discs `v j`. -/
def HasEndTurns {X : Type*} [TopologicalSpace X] {κ : Type*} (h : κ → C(X, Circle)) (r : ℂ)
    (σ : ℝ) (u : ℕ → C(closedBall (0 : ℂ) 1, X)) {m : ℕ}
    (v : Fin m → C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ R₀ : ℝ, ∀ i, ∀ R' ≥ R₀, ∀ᶠ n in atTop, ∀ Θ : C(closedBall (0 : ℂ) 1, ℝ),
    (∀ z, Circle.exp (Θ z) = h i (u n z)) → ∀ Θ' : Fin m → C(closedBall (0 : ℂ) 1, ℝ),
    (∀ j z, Circle.exp (Θ' j z) = h i (v j z)) →
    ∀ V z : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → ∀ s ∈ Icc (0 : ℝ) 1,
      (z : ℂ) = discChart r (s + (σ * R' : ℝ) * I) →
      |Θ z - (Θ V - σ * ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint))| < π / 2

/-- Two angles of one map from a connected space to the circle differ by a constant. -/
theorem sub_eq_sub_of_exp_eq {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {f g : Y → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ z, Circle.exp (f z) = Circle.exp (g z))
    (x y : Y) : f x - g x = f y - g y := by
  have hsub : range (fun z => f z - g z) ⊆ range fun k : ℤ => (k : ℝ) * (2 * π) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h z)
    exact ⟨k, by linarith⟩
  exact Set.Countable.isTotallyDisconnected ((countable_range _).mono hsub) _ subset_rfl
    (isPreconnected_range (hf.sub hg)) ⟨x, rfl⟩ ⟨y, rfl⟩

/-- The angles of a map from the disc to the circle have one increase from the lower end to the
upper. -/
theorem exists_forall_turn_eq (g : C(closedBall (0 : ℂ) 1, Circle)) :
    ∃ τ : ℝ, ∀ Θ : C(closedBall (0 : ℂ) 1, ℝ), (∀ z, Circle.exp (Θ z) = g z) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = τ := by
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  obtain ⟨L, hL⟩ := exists_angle_closedBall g
  refine ⟨L StripPath.topPoint - L StripPath.bottomPoint, fun Θ hΘ => ?_⟩
  linarith [sub_eq_sub_of_exp_eq Θ.continuous L.continuous (fun z => (hΘ z).trans (hL z).symm)
    StripPath.topPoint StripPath.bottomPoint]

variable {X : Type*} [TopologicalSpace X] {κ : Type*} {h : κ → C(X, Circle)} {r : ℂ} {σ : ℝ}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {m : ℕ} {v : Fin m → C(closedBall (0 : ℂ) 1, X)}

/-- Turns of a sequence are those of every sequence that moves out along it. -/
theorem HasEndTurns.comp_tendsto (hv : HasEndTurns h r σ u v) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : HasEndTurns h r σ (fun n => u (φ n)) v :=
  hv.imp fun _ hR i R' hR' => hφ.eventually (hR i R' hR')

/-- Turns along a family of discs are those along a subfamily with the same total increases. -/
theorem HasEndTurns.of_subfamily (hv : HasEndTurns h r σ u v) {l : ℕ} (ι : Fin l → Fin m)
    {f : Fin m → κ → ℝ}
    (hf : ∀ j i (Θ : C(closedBall (0 : ℂ) 1, ℝ)), (∀ z, Circle.exp (Θ z) = h i (v j z)) →
      Θ StripPath.topPoint - Θ StripPath.bottomPoint = f j i)
    (hsum : ∑ a, f (ι a) = ∑ j, f j) : HasEndTurns h r σ u (v ∘ ι) := by
  obtain ⟨R₀, hR₀⟩ := hv
  refine ⟨R₀, fun i R' hR' => ?_⟩
  choose L hL using fun j => exists_angle_closedBall ((h i).comp (v j))
  filter_upwards [hR₀ i R' hR'] with n hn Θ hΘ Θ' hΘ' V z hV s hs hz
  have hrw : ∑ j, (L j StripPath.topPoint - L j StripPath.bottomPoint) =
      ∑ a, (Θ' a StripPath.topPoint - Θ' a StripPath.bottomPoint) := by
    simp only [hf _ i _ (hL _), hf _ i _ (hΘ' _)]
    simpa using (congrFun hsum i).symm
  exact hrw ▸ hn Θ hΘ L hL V z hV s hs hz

end FurtherProofs.RationalSurgery.FloerAnalysis.Bubble

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Bubble

open _root_.FloerAnalysis _root_.FloerAnalysis.Bubble

/-- Some line of the strip in the direction of time avoids finitely many finite sets. -/
theorem exists_line_avoiding {m : ℕ} {B : Fin m → Set (ℝ × ℝ)} (hB : ∀ i, (B i).Finite) :
    ∃ s₀ ∈ Icc (0 : ℝ) 1, ∀ j, ∀ z ∈ B j, z.1 ≠ s₀ := by
  obtain ⟨s₀, hs₀, hs₀'⟩ := ((Icc_infinite zero_lt_one).sdiff
    ((finite_iUnion hB).image Prod.fst)).nonempty
  exact ⟨s₀, hs₀, fun j z hz he' => hs₀' ⟨z, mem_iUnion.2 ⟨j, hz⟩, he'⟩⟩

/-- On a line of the strip discs are, before and after some time, near their ends. -/
theorem exists_time_near_ends {X W : Type*} [TopologicalSpace X] [PseudoMetricSpace W] {e : X → W}
    (he : Continuous e) {m : ℕ} {v : Fin m → C(closedBall (0 : ℂ) 1, X)} {p : Fin (m + 1) → X}
    (hv : ∀ i, v i StripPath.bottomPoint = p i.castSucc ∧ v i StripPath.topPoint = p i.succ)
    (s₀ : unitInterval) {ρ : ℝ} (hρ : 0 < ρ) (R₁ : ℝ) :
    ∃ R₂, (R₁ ≤ R₂ ∧ 0 ≤ R₂) ∧
      (∀ j, ∀ τ ≤ -R₂, dist (e (v j (StripPath.stripPoint (τ, s₀)))) (e (p j.castSucc)) < ρ) ∧
      ∀ j, ∀ τ ≥ R₂, dist (e (v j (StripPath.stripPoint (τ, s₀)))) (e (p j.succ)) < ρ := by
  have hline : ∀ (V : closedBall (0 : ℂ) 1) (j : Fin m),
      ∀ᶠ z in 𝓝 V, dist (e (v j z)) (e (v j V)) < ρ := fun V j =>
    ((he.comp (v j).continuous).tendsto V).eventually (ball_mem_nhds _ hρ)
  have h1 : ∀ᶠ R₂ : ℝ in atTop, ∀ j, ∀ τ ≤ -R₂,
      dist (e (v j (StripPath.stripPoint (τ, s₀)))) (e (p j.castSucc)) < ρ :=
    eventually_all.2 fun j => by
      obtain ⟨M, hM⟩ := StripPath.exists_forall_mem_bottom (hline StripPath.bottomPoint j)
      filter_upwards [eventually_ge_atTop (-M)] with R₂ hR₂ τ hτ
      exact (hv j).1 ▸ hM (τ, s₀) (show τ ≤ M by linarith)
  have h2 : ∀ᶠ R₂ : ℝ in atTop, ∀ j, ∀ τ ≥ R₂,
      dist (e (v j (StripPath.stripPoint (τ, s₀)))) (e (p j.succ)) < ρ :=
    eventually_all.2 fun j => by
      obtain ⟨M, hM⟩ := StripPath.exists_forall_mem_top (hline StripPath.topPoint j)
      filter_upwards [eventually_ge_atTop M] with R₂ hR₂ τ hτ
      exact (hv j).2 ▸ hM (τ, s₀) (hR₂.trans hτ)
  exact (((eventually_ge_atTop R₁).and (eventually_ge_atTop 0)).and (h1.and h2)).exists

/-- On a line that avoids the points of concentration the translated maps are eventually near the
limit discs in compact intervals of time. -/
theorem eventually_near_windows {X W : Type*} [TopologicalSpace X] [PseudoMetricSpace W]
    {e : X → W} {m : ℕ} {f : ℕ → ℝ × ℝ → X} {c : ℕ → Fin m → ℝ} {B : Fin m → Set (ℝ × ℝ)}
    {v : Fin m → C(closedBall (0 : ℂ) 1, X)}
    (hlim : ∀ i, TendstoLocallyUniformlyOn (fun n z => e (shiftTime (f n) (c n i) z))
      (fun z => e (stripForm (v i) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B i))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hs₀B : ∀ j, ∀ z ∈ B j, z.1 ≠ s₀) {ρ : ℝ} (hρ : 0 < ρ)
    (R : ℝ) : ∀ᶠ n in atTop, ∀ j, ∀ τ ∈ Icc (-R) R,
      dist (e (f n (s₀, c n j + τ))) (e (v j (StripPath.stripPoint (τ, ⟨s₀, hs₀⟩)))) < ρ :=
  eventually_all.2 fun j => by
    have hK : IsCompact ((fun τ : ℝ => (s₀, τ)) '' Icc (-R) R) :=
      isCompact_Icc.image (by fun_prop)
    have hsub : (fun τ : ℝ => (s₀, τ)) '' Icc (-R) R ⊆ Icc (0 : ℝ) 1 ×ˢ univ \ B j := by
      rintro _ ⟨τ, -, rfl⟩
      exact ⟨⟨hs₀, mem_univ _⟩, fun hz => hs₀B j _ hz rfl⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 ((hlim j).mono hsub))
      ρ hρ] with n hn τ hτ
    have h := hn _ (mem_image_of_mem _ hτ)
    have hv : stripForm (v j) (s₀, τ) = v j (StripPath.stripPoint (τ, ⟨s₀, hs₀⟩)) :=
      (StripPath.stripArc_eq_stripForm (v j) τ ⟨s₀, hs₀⟩).symm
    rwa [hv, shiftTime, add_comm, dist_comm] at h

/-- **Turns along an end.**  Near enough to the common ends in the gaps, an angle of a map to the
circle is, at the time `σ R'` and all over the slice there, within a quarter turn of its value at
the vertex less `σ` times the increases along the limit discs. -/
theorem exists_radius_end_turns {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {W : Type*} [MetricSpace W] {e : X → W} (he : IsEmbedding e) {κ : Type*} [Finite κ]
    (h : κ → C(X, Circle)) :
    ∃ ρ > 0, ∀ {m : ℕ} {R₁ σ : ℝ} {r : ℂ} {c : ℕ → Fin m → ℝ} {B : Fin m → Set (ℝ × ℝ)}
      {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {v : Fin m → C(closedBall (0 : ℂ) 1, X)}
      {p : Fin (m + 1) → X},
      (σ = 1 ∨ σ = -1) → ‖r‖ = 1 →
      (∀ i j, i < j → Tendsto (fun n => c n j - c n i) atTop atTop) →
      (∀ i, Tendsto (fun n => σ * c n i) atTop atTop) → (∀ i, (B i).Finite) →
      (∀ i, TendstoLocallyUniformlyOn
        (fun n z => e (shiftTime (cornerForm r (diskExtension (u n))) (c n i) z))
        (fun z => e (stripForm (v i) z)) atTop (Icc (0 : ℝ) 1 ×ˢ univ \ B i)) →
      (∀ n, ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) →
        σ = 1 ∧ u n V = p (Fin.last m) ∨ σ = -1 ∧ u n V = p 0) →
      (∀ i, v i StripPath.bottomPoint = p i.castSucc ∧ v i StripPath.topPoint = p i.succ) →
      (∀ᶠ n in atTop, ∀ (j : Fin (m + 1)) (t : ℝ), R₁ ≤ σ * t →
        (∀ i, i.castSucc < j → c n i + R₁ ≤ t) → (∀ i, j ≤ i.castSucc → t ≤ c n i - R₁) →
          ∀ s ∈ Icc (0 : ℝ) 1,
            dist (e (cornerForm r (diskExtension (u n)) (s, t))) (e (p j)) < ρ) →
      HasEndTurns h r σ u v := by
  obtain ⟨ρ, hρ, hh⟩ := exists_radius_dist_lt he h
  refine ⟨ρ, hρ, fun {m R₁ σ r c B u v p} hσ hr hdrift hmoves hB hlim hu hv hgaps =>
    ⟨R₁, fun i R' hR' => ?_⟩⟩
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  -- a line of the strip off the finite sets
  obtain ⟨s₀, hs₀, hs₀B⟩ := exists_line_avoiding hB
  let pt : ℝ → closedBall (0 : ℂ) 1 := fun t => StripPath.stripPoint (t, ⟨s₀, hs₀⟩)
  have hpt : Continuous pt := StripPath.stripPoint.continuous.comp (by fun_prop)
  have hbot : Tendsto pt atBot (𝓝 StripPath.bottomPoint) := fun U hU => by
    obtain ⟨R'', hR''⟩ := StripPath.exists_forall_mem_bottom hU
    exact mem_map.2 (mem_of_superset (Iic_mem_atBot R'') fun t ht => hR'' _ ht)
  have htop : Tendsto pt atTop (𝓝 StripPath.topPoint) := fun U hU => by
    obtain ⟨R'', hR''⟩ := StripPath.exists_forall_mem_top hU
    exact mem_map.2 (mem_of_superset (Ici_mem_atTop R'') fun t ht => hR'' _ ht)
  -- the points of the chart
  let qt : ℝ × unitInterval → closedBall (0 : ℂ) 1 := fun x =>
    ⟨discChart r (((x.2 : ℝ) : ℂ) + x.1 * I),
      mem_closedBall_zero_iff.2 (norm_discChart_le hr (by simp))⟩
  have hqt : Continuous qt := Continuous.subtype_mk
    (((continuous_const : Continuous fun _ : ℝ × unitInterval => r).mul
      (continuous_subtype_val.comp StripPath.stripPoint.continuous)).congr
      fun x => by simp [discChart, StripPath.coe_stripPoint, StripPath.stripPair]) _
  have hqval : ∀ (n : ℕ) (x : ℝ × unitInterval),
      cornerForm r (diskExtension (u n)) ((x.2 : ℝ), x.1) = u n (qt x) := fun n x =>
    dif_pos (qt x).2
  -- the limits are near their ends far out
  obtain ⟨R₂, ⟨hR₂, hR₂0⟩, hlo, hhi⟩ :=
    exists_time_near_ends he.continuous hv ⟨s₀, hs₀⟩ hρ R₁
  have hsep : ∀ᶠ n in atTop, ∀ j l : Fin m, j < l → c n j + R₂ ≤ c n l - R₂ :=
    eventually_all.2 fun j => eventually_all.2 fun l => by
      by_cases hjl : j < l
      · exact ((hdrift j l hjl).eventually_ge_atTop (2 * R₂)).mono fun n hn _ => by linarith
      · exact Eventually.of_forall fun n h' => absurd h' hjl
  have hout : ∀ᶠ n in atTop, ∀ j, R' + R₂ ≤ σ * c n j :=
    eventually_all.2 fun j => (hmoves j).eventually_ge_atTop _
  have hwin := eventually_near_windows hlim hs₀ hs₀B hρ R₂
  filter_upwards [hsep, hout, hwin, hgaps] with n hsep hout hwin hgaps Θ hΘ Θ' hΘ' V z hV s hs hz
  let Φ : ℝ → ℝ := fun t => Θ (qt (t, ⟨s₀, hs₀⟩))
  have hΦ : Continuous Φ := Θ.continuous.comp (hqt.comp (by fun_prop))
  have hlimV : Tendsto (fun t => qt (σ * t, ⟨s₀, hs₀⟩)) atTop (𝓝 V) := by
    rw [tendsto_subtype_rng, hV]
    rcases hσ with rfl | rfl
    · rw [ofReal_one, one_mul]
      refine (tendsto_discChart_atTop r).comp (tendsto_comap_iff.2 ?_)
      exact tendsto_id.congr fun t => by simp
    · rw [ofReal_neg, ofReal_one, neg_one_mul]
      refine (tendsto_discChart_atBot r).comp (tendsto_comap_iff.2 ?_)
      exact tendsto_neg_atTop_atBot.congr fun t => by simp
  set S := ∑ j, (Θ' j StripPath.topPoint - Θ' j StripPath.bottomPoint)
  have hL : σ = 1 ∧ Circle.exp (Θ V) = h i (p (Fin.last m)) ∨
      σ = -1 ∧ Circle.exp (Θ V) = h i (p 0) :=
    (hu n V hV).imp (fun h' => ⟨h'.1, by rw [hΘ, h'.2]⟩) fun h' => ⟨h'.1, by rw [hΘ, h'.2]⟩
  have hza : ∀ j, Circle.exp (Θ' j StripPath.bottomPoint) = h i (p j.castSucc) := fun j => by
    rw [hΘ', (hv j).1]
  have hzb : ∀ j, Circle.exp (Θ' j StripPath.topPoint) = h i (p j.succ) := fun j => by
    rw [hΘ', (hv j).2]
  have hend := abs_sub_end_lt (z := fun j => h i (p j)) (Φ := Φ) (L := Θ V) (R₀ := R')
    (Θ := fun j => Θ' j ∘ pt) (a := fun j => Θ' j StripPath.bottomPoint)
    (b := fun j => Θ' j StripPath.topPoint) hR₂0 hsep hσ hout hΦ
    ((Θ.continuous.tendsto V).comp hlimV) hL
    (fun j t h0 h1 h2 => by
      simp only [Φ, hΘ]
      refine hh i _ _ ?_
      rw [← hqval]
      exact hgaps j t (hR'.trans h0) (fun l hl => le_trans (by linarith) (h1 l hl))
        (fun l hl => le_trans (h2 l hl) (by linarith)) s₀ hs₀)
    (fun j => (Θ' j).continuous.comp hpt) (fun j => ((Θ' j).continuous.tendsto _).comp hbot)
    (fun j => ((Θ' j).continuous.tendsto _).comp htop) hza hzb
    (fun j τ hτ => by
      simp only [Function.comp_apply, Φ, hΘ, hΘ']
      refine hh i _ _ ?_
      rw [← hqval]
      exact hwin j τ hτ)
    (fun j τ hτ => by simp only [Function.comp_apply, hΘ']; exact hh i _ _ (hlo j τ hτ))
    (fun j τ hτ => by simp only [Function.comp_apply, hΘ']; exact hh i _ _ (hhi j τ hτ))
  -- all over the slice the angle is near the same lift
  obtain ⟨j₀, hj₀, hlo₀, hhi₀⟩ : ∃ j₀ : Fin (m + 1),
      Circle.exp (Θ V - σ * S) = h i (p j₀) ∧
      (∀ l : Fin m, l.castSucc < j₀ → c n l + R₁ ≤ σ * R') ∧
      ∀ l : Fin m, j₀ ≤ l.castSucc → σ * R' ≤ c n l - R₁ := by
    obtain ⟨C, hC0, hC, -, hClast⟩ := exists_gap_lifts (z := fun j => h i (p j)) hza hzb
      (L := Complex.arg (h i (p 0))) (Circle.exp_arg _)
    rcases hL with ⟨rfl, hL⟩ | ⟨rfl, hL⟩
    · refine ⟨0, ?_, fun l hl => absurd hl (Fin.not_lt_zero _), fun l _ => ?_⟩
      · rw [one_mul, show Θ V - S = C 0 + (Θ V - C (Fin.last m)) by rw [hClast, hC0]; ring,
          Circle.exp_add, Circle.exp_sub, hC, hC, hL, div_self', mul_one]
      · linarith [hout l]
    · refine ⟨Fin.last m, ?_, fun l _ => ?_,
        fun l hl => absurd hl (not_le.2 (Fin.castSucc_lt_last l))⟩
      · rw [neg_one_mul, sub_neg_eq_add,
          show Θ V + S = C (Fin.last m) + (Θ V - C 0) by rw [hClast, hC0]; ring,
          Circle.exp_add, Circle.exp_sub, hC, hC, hL, div_self', mul_one]
      · linarith [hout l]
  obtain rfl : qt (σ * R', ⟨s, hs⟩) = z := Subtype.ext hz.symm
  let D : ℝ → ℝ := fun t => Θ (qt (σ * R', projIcc 0 1 zero_le_one t)) - (Θ V - σ * S)
  have hD := abs_lt_of_cos_pos (D := D) isPreconnected_Icc
    ((Θ.continuous.comp (hqt.comp (continuous_const.prodMk continuous_projIcc))).sub
      continuous_const).continuousOn
    (fun t _ => cos_sub_pos_of_dist (by
      rw [hΘ, hj₀]
      refine hh i _ _ ?_
      rw [← hqval]
      exact hgaps j₀ _ (by rw [← mul_assoc, hσσ, one_mul]; exact hR') hlo₀ hhi₀ _
        (projIcc 0 1 zero_le_one t).2))
    hs₀ (by
      simp only [D, projIcc_of_mem zero_le_one hs₀]
      linarith [hend, Real.pi_pos]) hs
  simpa only [D, projIcc_of_mem zero_le_one hs] using hD

end FurtherProofs.RationalSurgery.FloerAnalysis.Bubble
