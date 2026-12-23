/-
Continuity of conjugated operators along a segment of moves.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MovedMap

/-!
# Conjugates along a segment of moves

For two moves to one height every member of their segment fixes a neighbourhood of both punctures
up to the same translation.  Away from these neighbourhoods the weight is bounded and a potential
is uniformly continuous, as it tends to a constant high up.  So the conjugates of one potential
along the segment depend norm continuously on the parameter.

## Main results

* `FloerTheory.RectangleSigns.exists_uniform_potential`: the uniform continuity.
* `FloerTheory.RectangleSigns.continuousOn_moveOperator_segment`: the conjugates.
-/

open Set Filter MeasureTheory Topology
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured
open FloerAnalysis.Gauge (mulI)
open scoped Real ContDiff

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H : ℝ} {g g' : ℝ → ℝ} {φ : Fin 4 → Fin d → ℝ}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The part of the strip above `1 / 20` outside the window at the height `H`. -/
def windowFree (H : ℝ) : Set (ℝ × ℝ) :=
  {y | y.1 ∈ Icc (0 : ℝ) 1 ∧ 1 / 20 ≤ y.2 ∧ 1 / 40 ≤ |y.2 - H|}

/-- Outside the windows there is no puncture. -/
theorem windowFree_subset : windowFree H ⊆ puncturedStrip ({0, H} : Finset ℝ) := by
  rintro y ⟨h₁, h₂, h₃⟩
  refine mem_puncturedStrip_iff.2 ⟨⟨h₁, trivial⟩, fun c hc he => ?_⟩
  rcases Finset.mem_insert.1 hc with rfl | hc
  · norm_num [he] at h₂
  · rw [Finset.mem_singleton] at hc
    norm_num [he, hc] at h₃

/-- **A potential is bounded and uniformly continuous outside the windows.** -/
theorem exists_uniform_potential (hB : IsRectanglePotential H φ B) :
    (∃ M, ∀ y ∈ windowFree H, ‖B y‖ ≤ M) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ windowFree H, ∀ z ∈ windowFree H, dist y z < δ →
        ‖B y - B z‖ ≤ ε := by
  obtain ⟨Jl, hJ⟩ := hB.top
  set Φ : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := CR.diagTerm (fun k _ => φ 3 k) (0, 0)
  have hlim : ∀ ε > 0, ∃ T, ∀ y : ℝ × ℝ, y.1 ∈ Icc (0 : ℝ) 1 → T ≤ y.2 → ‖B y - Φ‖ ≤ ε := by
    intro ε hε
    have h₀ : ∀ s ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝[Icc (0 : ℝ) 1] s, ∃ T, ∀ a ∈ U, ∀ t, T ≤ t →
        ‖B (a, t) - Φ‖ ≤ ε := fun s hs => by
      obtain ⟨U, hU, V, hV, hUV⟩ :=
        mem_prod_iff.1 ((hJ.tendsto_term s hs) (Metric.closedBall_mem_nhds _ hε))
      obtain ⟨T, hT⟩ := mem_atTop_sets.1 hV
      refine ⟨U, hU, T, fun a ha t ht => ?_⟩
      have h' : B (a, t) ∈ Metric.closedBall Φ ε := hUV (mk_mem_prod ha (hT t ht))
      exact (dist_eq_norm (B (a, t)) Φ).ge.trans (Metric.mem_closedBall.1 h')
    choose U hU T hT using h₀
    obtain ⟨F, hF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).elim_nhdsWithin_subcover' U hU
    refine ⟨∑ s ∈ F, |T s.1 s.2|, fun y hy ht => ?_⟩
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 (hF hy)
    exact hT s.1 s.2 y.1 hys y.2 (((le_abs_self _).trans (Finset.single_le_sum
      (f := fun s : Icc (0 : ℝ) 1 => |T s.1 s.2|) (fun _ _ => abs_nonneg _) hs)).trans ht)
  have hcpt : ∀ T : ℝ, IsCompact (windowFree H ∩ {y | y.2 ≤ T}) := fun T => by
    refine (isCompact_Icc.prod (isCompact_Icc (a := (1 / 20 : ℝ)) (b := T))).of_isClosed_subset ?_
      fun y hy => ⟨hy.1.1, hy.1.2.1, hy.2⟩
    exact ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_const (continuous_snd.sub continuous_const).abs))).inter
          (isClosed_le continuous_snd continuous_const)
  have hcont : ∀ T : ℝ, ContinuousOn B (windowFree H ∩ {y | y.2 ≤ T}) := fun T =>
    hB.continuousOn_term.mono fun y hy => windowFree_subset hy.1
  refine ⟨?_, fun ε hε => ?_⟩
  · obtain ⟨T, hT⟩ := hlim 1 one_pos
    obtain ⟨M, hM⟩ := (hcpt T).exists_bound_of_continuousOn (hcont T)
    refine ⟨max M (‖Φ‖ + 1), fun y hy => ?_⟩
    rcases le_total y.2 T with ht | ht
    · exact (hM y ⟨hy, ht⟩).trans (le_max_left _ _)
    · exact (norm_le_norm_add_norm_sub' _ Φ).trans
        ((add_le_add le_rfl (hT y hy.1 ht)).trans (le_max_right _ _))
  · obtain ⟨T, hT⟩ := hlim (ε / 2) (half_pos hε)
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.1
      ((hcpt (T + 1)).uniformContinuousOn_of_continuous (hcont (T + 1))) ε hε
    refine ⟨min δ 1, lt_min hδ one_pos, fun y hy z hz hd => ?_⟩
    have h₂ : |y.2 - z.2| < 1 := by
      rw [← Real.dist_eq]
      exact ((le_max_right _ _).trans_eq Prod.dist_eq.symm).trans_lt
        (hd.trans_le (min_le_right _ _))
    rw [abs_lt] at h₂
    by_cases hle : y.2 ≤ T + 1 ∧ z.2 ≤ T + 1
    · exact (dist_eq_norm (B y) (B z)).ge.trans
        (hclose y ⟨hy, hle.1⟩ z ⟨hz, hle.2⟩ (hd.trans_le (min_le_left _ _))).le
    · obtain ⟨hy', hz'⟩ : T ≤ y.2 ∧ T ≤ z.2 := by
        rcases not_and_or.1 hle with h' | h' <;> constructor <;> linarith [not_le.1 h']
      refine (norm_sub_le_norm_sub_add_norm_sub _ Φ _).trans ?_
      rw [norm_sub_rev Φ]
      linarith [hT y hy.1 hy', hT z hz.1 hz']

/-- A move carries the part outside the windows into the part outside the windows. -/
theorem mapsTo_windowFree (hg : IsHeightMove h H g) :
    MapsTo (movePoint g) (windowFree h) (windowFree H) := by
  rintro x ⟨h₁, h₂, h₃⟩
  have hH : g h = H := by rw [hg.high h (by simp)]; ring
  refine ⟨h₁, (hg.low (1 / 20) le_rfl).ge.trans (hg.strictMono.monotone h₂), ?_⟩
  have := hg.window (c := h) (fun s hs => by rw [hH]; exact hg.high s hs) h₃
  rwa [hH] at this

/-- Two multiples differ by at most the two differences, weighted. -/
theorem norm_smul_sub_smul_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : ℝ)
    (u v : V) : ‖a • u - b • v‖ ≤ |a| * ‖u - v‖ + |a - b| * ‖v‖ := by
  rw [show a • u - b • v = a • (u - v) + (a - b) • v by module]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

/-- Along a segment of moves the speed and the moved potential change uniformly little. -/
theorem exists_segment_close (hg : IsHeightMove h H g) (hg' : IsHeightMove h H g')
    (hB : IsRectanglePotential H φ B) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {e : ℝ} (he0 : 0 < e) :
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] σ, ∀ x ∈ interior strip,
      |deriv (fun t => (1 - τ) * g t + τ * g' t) x.2 -
          deriv (fun t => (1 - σ) * g t + σ * g' t) x.2| ≤ e ∧
        scale ({0, h} : Finset ℝ) x *
          ‖moveTerm (fun t => (1 - τ) * g t + τ * g' t) B x -
            moveTerm (fun t => (1 - σ) * g t + σ * g' t) B x‖ ≤ e := by
  obtain ⟨⟨M, hM⟩, hunif⟩ := exists_uniform_potential hB
  obtain ⟨m₁, hm₁⟩ := hg.exists_deriv_le
  obtain ⟨m₂, hm₂⟩ := hg'.exists_deriv_le
  set P := |m₁| + |m₂|
  have hP : 0 ≤ P := by positivity
  obtain ⟨D, hD⟩ : ∃ D, ∀ t, |g' t - g t| ≤ D := by
    obtain ⟨T, c, hc⟩ := hg.far
    obtain ⟨T', c', hc'⟩ := hg'.far
    obtain ⟨D, hD⟩ := (isCompact_Icc (a := (1 / 20 : ℝ)) (b := max T T')).exists_bound_of_continuousOn
      (hg'.contDiff.continuous.sub hg.contDiff.continuous).continuousOn
    refine ⟨|D| + |c' - c|, fun t => ?_⟩
    rcases le_or_gt t (1 / 20) with ht | ht
    · rw [hg.low t ht, hg'.low t ht, sub_self, abs_zero]
      positivity
    rcases le_or_gt t (max T T') with ht' | ht'
    · exact ((hD t ⟨ht.le, ht'⟩).trans (le_abs_self D)).trans
        (le_add_of_nonneg_right (abs_nonneg _))
    · rw [hc t ((le_max_left _ _).trans ht'.le), hc' t ((le_max_right _ _).trans ht'.le),
        add_sub_add_left_eq_sub]
      exact le_add_of_nonneg_left (abs_nonneg _)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain ⟨δ, hδ, hclose⟩ := hunif (e / (2 * (P + 1))) (by positivity)
  set η := min (e / (2 * (P + 1) * (|M| + 1))) (δ / (2 * (D + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds σ hη)]
    with τ hτ hd
  rw [Metric.mem_ball, Real.dist_eq] at hd
  have hd₁ : |τ - σ| * ((P + 1) * (|M| + 1)) ≤ e / 2 := by
    have h' : |τ - σ| ≤ e / (2 * (P + 1) * (|M| + 1)) := hd.le.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h'
    linarith
  have hd₂ : |τ - σ| * (D + 1) ≤ δ / 2 := by
    have h' : |τ - σ| ≤ δ / (2 * (D + 1)) := hd.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h'
    linarith
  intro x hx
  refine ⟨?_, ?_⟩
  all_goals
    have hder : ∀ ρ t, deriv (fun t => (1 - ρ) * g t + ρ * g' t) t =
        (1 - ρ) * deriv g t + ρ * deriv g' t := fun ρ t =>
      (((hg.hasDerivAt t).const_mul (1 - ρ)).fun_add ((hg'.hasDerivAt t).const_mul ρ)).deriv
    have hdiff : |deriv (fun t => (1 - τ) * g t + τ * g' t) x.2 -
        deriv (fun t => (1 - σ) * g t + σ * g' t) x.2| ≤ |τ - σ| * P := by
      rw [hder, hder, show (1 - τ) * deriv g x.2 + τ * deriv g' x.2 -
        ((1 - σ) * deriv g x.2 + σ * deriv g' x.2) =
          (τ - σ) * (deriv g' x.2 - deriv g x.2) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
      rw [abs_of_pos (hg.deriv_pos _), abs_of_pos (hg'.deriv_pos _), add_comm]
      exact add_le_add ((hm₁ _).trans (le_abs_self _)) ((hm₂ _).trans (le_abs_self _))
  · exact hdiff.trans (by nlinarith [abs_nonneg (τ - σ), abs_nonneg M])
  rw [moveTerm, moveTerm]
  set a := deriv (fun t => (1 - τ) * g t + τ * g' t) x.2 with ha
  set b := deriv (fun t => (1 - σ) * g t + σ * g' t) x.2 with hb
  set y := movePoint (fun t => (1 - τ) * g t + τ * g' t) x with hy
  set z := movePoint (fun t => (1 - σ) * g t + σ * g' t) x with hz
  have hs := scale_spec ({0, h} : Finset ℝ) x
  by_cases hlow : x.2 < 1 / 20
  · have k₁ : deriv g x.2 = 1 := by
      rw [EventuallyEq.deriv_eq (f := id) ((eventually_lt_nhds hlow).mono fun t ht =>
        hg.low t ht.le), deriv_id]
    have k₂ : deriv g' x.2 = 1 := by
      rw [EventuallyEq.deriv_eq (f := id) ((eventually_lt_nhds hlow).mono fun t ht =>
        hg'.low t ht.le), deriv_id]
    rw [ha, hb, hder, hder, k₁, k₂, hy, hz, movePoint, movePoint, hg.low _ hlow.le,
      hg'.low _ hlow.le]
    simp only [← add_mul, sub_add_cancel, one_mul, mul_one, sub_self, norm_zero, mul_zero]
    exact he0.le
  by_cases hwin : |x.2 - h| < 1 / 40
  · have hev := (continuous_id.sub continuous_const).abs.continuousAt.eventually_lt
      (continuousAt_const (y := (1 / 40 : ℝ))) hwin
    have k₁ : deriv g x.2 = 1 := by
      rw [EventuallyEq.deriv_eq (f := fun t => t + (H - h)) (hev.mono fun t ht =>
        hg.high t (le_of_lt ht)), deriv_add_const, deriv_id'']
    have k₂ : deriv g' x.2 = 1 := by
      rw [EventuallyEq.deriv_eq (f := fun t => t + (H - h)) (hev.mono fun t ht =>
        hg'.high t (le_of_lt ht)), deriv_add_const, deriv_id'']
    rw [ha, hb, hder, hder, k₁, k₂, hy, hz, movePoint, movePoint, hg.high _ hwin.le,
      hg'.high _ hwin.le]
    simp only [← add_mul, sub_add_cancel, one_mul, mul_one, sub_self, norm_zero, mul_zero]
    exact he0.le
  have hx' : x ∈ windowFree h :=
    ⟨(interior_subset hx : x ∈ strip).1, not_lt.1 hlow, not_lt.1 hwin⟩
  have hyz : dist y z < δ := by
    rw [Prod.dist_eq, hy, hz, movePoint, movePoint, dist_self, max_eq_right dist_nonneg,
      Real.dist_eq, show (1 - τ) * g x.2 + τ * g' x.2 - ((1 - σ) * g x.2 + σ * g' x.2) =
        (τ - σ) * (g' x.2 - g x.2) by ring, abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hD x.2) (abs_nonneg (τ - σ)), abs_nonneg (τ - σ)]
  have hByz := hclose y (mapsTo_windowFree (hg.segment hg' hτ) hx') z
    (mapsTo_windowFree (hg.segment hg' hσ) hx') hyz
  have hBz := (hM z (mapsTo_windowFree (hg.segment hg' hσ) hx')).trans (le_abs_self M)
  have haP : |a| ≤ P := by
    rw [abs_of_pos ((hg.segment hg' hτ).deriv_pos _), hder]
    nlinarith [hm₁ x.2, hm₂ x.2, le_abs_self m₁, le_abs_self m₂, hτ.1, hτ.2, hg.deriv_pos x.2,
      hg'.deriv_pos x.2]
  have h2 : |a| * ‖B y - B z‖ ≤ e / 2 := by
    refine (mul_le_mul haP hByz (norm_nonneg _) hP).trans ?_
    have hn : (P + 1) * (e / (2 * (P + 1))) = e / 2 := by field_simp
    nlinarith [show (0 : ℝ) ≤ e / (2 * (P + 1)) by positivity]
  have h3 : |a - b| * ‖B z‖ ≤ e / 2 := by
    refine (mul_le_mul hdiff hBz (norm_nonneg _) (by positivity)).trans ?_
    nlinarith [abs_nonneg (τ - σ), abs_nonneg M]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.1).trans
    ((norm_smul_sub_smul_le a b (B y) (B z)).trans (by linarith))

/-- **The conjugates of one potential along a segment of moves are norm continuous.** -/
theorem continuousOn_moveOperator_segment (hg : IsHeightMove h H g) (hg' : IsHeightMove h H g')
    (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H) (hB : IsRectanglePotential H φ B)
    {L : ℝ → RectangleW d hh →L[ℝ] RectangleE d h}
    (hL : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1),
      L σ = moveOperator (hg.segment hg' hσ) hh hH (rectangleModelMap hH B)) :
    ContinuousOn L (Icc 0 1) := by
  have hA : IsPuncturedTerm (d := d) fun _ : ℝ × ℝ => mulI d - mulI d :=
    ⟨continuousOn_const, ‖mulI d - mulI d‖, fun _ _ => le_rfl⟩
  have hmodel : rectangleFieldMap hH (fun _ => mulI d) B = rectangleModelMap hH B := by
    refine ContinuousLinearMap.ext fun η => Lp.ext ?_
    rw [rectangleModelMap, dif_pos (hB.isPuncturedTerm hH)]
    filter_upwards [coeFn_rectangleFieldMap hA (hB.isPuncturedTerm hH) η,
      coeFn_puncturedOperator (hB.isPuncturedTerm hH) (isSpaced_pair hH) η] with x h₁ h₂
    rw [h₁, h₂]
    rfl
  intro σ hσ
  refine (Metric.tendsto_nhds (α := RectangleW d hh →L[ℝ] RectangleE d h)).2 fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin,
    exists_segment_close hg hg' hB hσ (show 0 < ε / 4 by positivity)] with τ hτ hx
  refine lt_of_le_of_lt ((dist_eq_norm (L τ) (L σ)).trans_le ?_)
    (show 3 * (ε / 4) < ε by linarith)
  rw [hL τ hτ, hL σ hσ, ← hmodel]
  exact norm_moveOperator_fieldMap_sub_le (hg.segment hg' hτ) hh hH (hg.segment hg' hσ) hH hA hA
    (hB.isPuncturedTerm hH) (hB.isPuncturedTerm hH) (by positivity) fun x hxi =>
      ⟨(hx x hxi).1, by rw [sub_self, norm_zero]; positivity, (hx x hxi).2⟩

end FloerTheory.RectangleSigns

end
