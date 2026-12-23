/-
Legs that stay away from a closed set.
-/
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegDirection
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.LegFlowExists
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Trajectory

/-!
# Free legs

The trajectory of the Liouville field from a point of a page to the binding misses a closed set.
Then the tubes about the binding may be made so thin that all legs from the points near this one
miss the set.

## Main results

* `FurtherProofs.ContactClass.exists_isLegFlow_of_disjoint`: the legs that run in a closed part of
  the page.
* `FurtherProofs.ContactClass.exists_isLegFlow_of_notMem`: the legs from the points near a point.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Thin boxes about the binding.**  An open set contains a closed one.  Then thin boxes about the
binding that belong to points of the closed set lie in the open one. -/
theorem exists_thinBox_subset (T : Knot.Tube L) {J O : Set M} (hJ : IsClosed J) (hO : IsOpen O)
    (hJO : J ⊆ O) : ∃ ε > 0, ∀ i t w, T i (t, w) ∈ J → ‖w‖ < ε → ∀ t' w', |t' - t| < ε → ‖w'‖ < ε →
      T i (t', w') ∈ O := by
  have h1 : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc 0 (2 * Real.pi), ∀ w, T i (t, w) ∈ J → ‖w‖ < ε →
      ∀ t' w', |t' - t| < ε → ‖w'‖ < ε → T i (t', w') ∈ O := fun i => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t₀ _ => ?_
    have hc : Continuous (T i) := (T.contMDiff i).continuous
    by_cases h0 : T i (t₀, 0) ∈ J
    · obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1
        (hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (hJO h0)))
      filter_upwards [prod_mem_nhds (Iio_mem_nhds (half_pos hδ))
        (Metric.ball_mem_nhds t₀ (half_pos hδ))] with p hp w _ _ t' w' ht' hw'
      have hp1 : p.1 < δ / 2 := hp.1
      have hp2 : |p.2 - t₀| < δ / 2 := hp.2
      refine h (Metric.mem_ball.2 (max_lt ?_ ?_))
      · exact (abs_sub_le t' p.2 t₀).trans_lt (by linarith)
      · exact (dist_zero_right w').trans_lt (by linarith)
    · obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1
        (hc.continuousAt.preimage_mem_nhds (hJ.isOpen_compl.mem_nhds h0))
      filter_upwards [prod_mem_nhds (Iio_mem_nhds hδ) (Metric.ball_mem_nhds t₀ hδ)]
        with p hp w hw hwp
      exact absurd hw (h (Metric.mem_ball.2 (max_lt hp.2
        ((dist_zero_right w).trans_lt (hwp.trans hp.1)))))
  obtain ⟨ε, hε, h⟩ := (((eventually_all.2 h1).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨ε, h, fun i t w hw hwε t' w' ht' hw' => ?_⟩
  have hper : ∀ w (m : ℤ) t, T i (t - m * (2 * Real.pi), w) = T i (t, w) := fun w m t =>
    Periodic.sub_int_mul_eq (f := fun t => T i (t, w)) (fun t => T.periodic i t w) m
  have h2 := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 t
  rw [zsmul_eq_mul, zero_add] at h2
  rw [← hper w' (toIcoDiv Real.two_pi_pos 0 t)]
  refine hε i _ (Ico_subset_Icc_self h2) w ((hper w _ t).symm ▸ hw) hwε _ _ ?_ hw'
  rwa [sub_sub_sub_cancel_right]

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- **Legs beside a closed set.**  A closed part `D` of the page misses a closed set.  Then the
tubes may be made so thin that there is a leg flow whose legs stay away from the set, if they follow
trajectories of the Liouville field that run in `D`. -/
theorem exists_isLegFlow_of_disjoint [T2Space M] [CompactSpace M] [CompactSpace P] [Nonempty P]
    (h : IsBookPage o π T H j B lam φ) {D : Set P} (hD : IsClosed D) {E : Set M} (hE : IsClosed E)
    (hDE : Disjoint (j '' D) E) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ 1 ∧ ∃ V Φ S r c,
      IsLegFlow π (T.scale ρ hρ.ne') j B lam φ V Φ S r c ∧ ∃ C, IsClosed C ∧ Disjoint C E ∧
        ∀ p y v, j p ∉ (T.scale (1 / 2) (by norm_num)).closedTube → HasDirection B (φ p) y v →
          (∀ p' y' v', HasDirection B (φ p') y' v' → (y' : Real.Angle) = y → v ≤ v' → p' ∈ D) →
            ∀ s, 0 ≤ s → Φ s (j p) ∈ C := by
  set J : Set M := j '' D with hJdef
  have hJ : IsClosed J := (hD.isCompact.image h.contMDiff_page.continuous).isClosed
  obtain ⟨O, hO, hJO, hOE⟩ :=
    normal_exists_closure_subset hJ hE.isOpen_compl hDE.subset_compl_right
  obtain ⟨ε, hε, hbox⟩ := exists_thinBox_subset T hJ hO hJO
  -- thin tubes
  set ρ := min 1 (ε / 2) with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  obtain ⟨V, Φ, S, r, c, hΦ, hdrift⟩ := exists_isLegFlow_of_pos (h.scale hρ hρ1) hε
  refine ⟨ρ, hρ, hρ1, V, Φ, S, r, c, hΦ, closure O, isClosed_closure,
    disjoint_left.2 fun x hx => hOE hx, fun p y v hpT hpy hpD s hs => subset_closure ?_⟩
  set Tρ := T.scale ρ hρ.ne' with hTρ
  have hpL : j p ∉ ⋃ i, range (L i) := fun hm => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
    exact hpT (ht ▸ T.core i t ▸ T.apply_mem_closedTube_scale _ i t (by simp))
  have hpπ : π (j p) = -1 := (h.range_page.subset (mem_range_self p)).resolve_left hpL
  have hpage := fun s => hΦ.page s _ hpL hpπ
  have hhalf : ∀ x, x ∈ (Tρ.scale (1 / 2) (by norm_num)).closedTube →
      ∃ i t w, ‖w‖ ≤ 1 / 2 ∧ x = Tρ i (t, w) := fun x hx => by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    refine ⟨i, t, _, ?_, rfl⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 hw]
  have hpTρ : j p ∉ (Tρ.scale (1 / 2) (by norm_num)).closedTube := fun hm => by
    obtain ⟨i, t, w, hw, hx⟩ := hhalf _ hm
    rw [hx, hTρ, Knot.Tube.scale_apply] at hpT
    refine hpT (T.apply_mem_closedTube_scale _ i t ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le, abs_of_pos one_half_pos]
    nlinarith [norm_nonneg w]
  -- before the leg enters the tubes it follows the trajectory
  have hS : ∀ s, 0 ≤ s → Φ s (j p) ∈ S → Φ s (j p) ∈ J := fun s hs hm => by
    obtain ⟨p', hp'⟩ := h.range_page.superset (Or.inr (hpage s).2)
    obtain ⟨y', v', h1, h2, h3, -⟩ := hΦ.exists_hasDirection (h.scale hρ hρ1) hs
      (hΦ.mem_of_notMem _ hpTρ hpπ) (hp'.symm ▸ hm) hp'.symm hpy
    exact ⟨p', hpD p' y' v' h1 h2.symm h3, hp'⟩
  by_cases hm : Φ s (j p) ∈ S
  · exact hJO (hS s hs hm)
  -- afterwards it stays in one box
  have hleg : Continuous fun s => Φ s (j p) :=
    hΦ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hcl := (Tρ.scale (1 / 2) (by norm_num)).isCompact_closedTube.isClosed
  obtain ⟨σ, ⟨hσ, hσT⟩, hmin⟩ := (isCompact_Icc.inter_right (hcl.preimage hleg)).exists_isLeast
    ⟨s, ⟨hs, le_rfl⟩, by_contra fun h1 => hm (hΦ.mem_of_notMem _ h1 (hpage s).2)⟩
  have hσ0 : 0 ≠ σ := by
    rintro rfl
    rw [mem_preimage, hΦ.zero] at hσT
    exact hpTρ hσT
  have hσJ : Φ σ (j p) ∈ J := by
    have h1 : σ ∈ closure (Ico 0 σ) := closure_Ico hσ0 ▸ ⟨hσ.1, le_rfl⟩
    refine closure_minimal (fun σ' hσ' => ?_) (hJ.preimage hleg) h1
    exact hS σ' hσ'.1 (hΦ.mem_of_notMem _ (fun h2 => (hmin ⟨⟨hσ'.1, hσ'.2.le.trans hσ.2⟩,
      h2⟩).not_gt hσ'.2) (hpage σ').2)
  obtain ⟨i, t₀, w₀, hw₀, hx⟩ := hhalf (Φ σ (j p)) hσT
  have hw0 : w₀ ≠ 0 := by
    rintro rfl
    exact (hpage σ).1 (mem_iUnion.2 ⟨i, t₀, by rw [hx, Knot.Tube.core]⟩)
  have hw1 : w₀ = -(‖w₀‖ : ℂ) := by
    have h1 := (h.scale hρ hρ1).angle_tube i t₀ w₀ hw0
    rw [← hTρ, ← hx, (hpage σ).2, eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)),
      neg_one_mul] at h1
    exact h1.symm
  obtain ⟨t, ρ', ht, h0, h1, h2⟩ := hdrift i t₀ ‖w₀‖ (s - σ) (norm_pos_iff.2 hw0) hw₀
    (sub_nonneg.2 hσ.2)
  rw [← hw1, ← hx, ← hΦ.add, sub_add_cancel] at h2
  rw [h2, hTρ, Knot.Tube.scale_apply]
  refine hbox i t₀ (ρ * w₀) ?_ ?_ t _ ht ?_
  · rwa [← Knot.Tube.scale_apply T ρ hρ.ne', ← hTρ, ← hx]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    nlinarith [norm_nonneg w₀]
  · rw [norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg h0.le]
    nlinarith

/-- **Free legs.**  If the trajectory of the Liouville field from a point of the page to the binding
misses a closed set, then the tubes may be made so thin that there is a leg flow whose legs from the
points near this one stay away from the set. -/
theorem exists_isLegFlow_of_notMem [T2Space M] [CompactSpace M] [CompactSpace P]
    (h : IsBookPage o π T H j B lam φ) {p : P} {y v₀ : ℝ}
    (hpT : j p ∉ (T.scale (1 / 2) (by norm_num)).closedTube) (hpy : HasDirection B (φ p) y v₀)
    (hy : ∀ k : ℕ, (y : Real.Angle) ≠ (Real.pi * k / d : ℝ)) {E : Set M} (hE : IsClosed E)
    (hEw : ∀ p' y' v', HasDirection B (φ p') y' v' → (y' : Real.Angle) = y → v₀ ≤ v' → j p' ∉ E) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ 1 ∧ ∃ V Φ S r c,
      IsLegFlow π (T.scale ρ hρ.ne') j B lam φ V Φ S r c ∧ ∃ U ∈ 𝓝 (j p), ∃ C, IsClosed C ∧
        Disjoint C E ∧ ∀ x ∈ U, ∀ s, 0 ≤ s → Φ s x ∈ C := by
  have : Nonempty P := ⟨p⟩
  have hv₀ : 0 < v₀ := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hpy
    exact exitSize_pos _
  obtain ⟨ρ, hρ, hρ1, V, Φ, S, r, c, hΦ, C, hC, hCE, hleg⟩ := exists_isLegFlow_of_disjoint h
    ((isClosed_setOf_hasDirection B (isClosed_singleton (x := (y : Real.Angle)))
      (fun k hk => hy k hk.symm) hv₀).preimage h.contMDiff_coord.continuous) hE <| by
    refine disjoint_left.2 ?_
    rintro _ ⟨p', ⟨-, y', v', h1, h2, h3⟩, rfl⟩
    exact hEw p' y' v' h1 h2 h3
  set Tρ := T.scale ρ hρ.ne'
  have hp := hleg p y v₀ hpT hpy fun p' y' v' h1 h2 h3 =>
    ⟨h.range_coord.subset ⟨p', rfl⟩, y', v', h1, h2, h3⟩
  obtain ⟨O, hO, hCO, hOE⟩ :=
    normal_exists_closure_subset hC hE.isOpen_compl hCE.subset_compl_right
  have hΦc : Continuous fun q : ℝ × M => Φ q.1 q.2 := hΦ.contMDiff.continuous
  -- the end of the leg
  obtain ⟨s₁, hs₁, i, t, w, hw, h1⟩ : ∃ s₁, 0 ≤ s₁ ∧ ∃ i t w, ‖w‖ < r ∧
      Φ s₁ (j p) = Tρ i (t, w) := by
    obtain ⟨s₁, hs₁, i, t, w, hw, h1⟩ := hΦ.exists_mem_tube p fun hm =>
      hpy.notMem_skeleton hy (Or.inl hm)
    refine ⟨1 + s₁, by positivity, i, t, _, ?_, by rw [hΦ.add, h1, hΦ.tube 1 zero_le_one i t w hw]⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have h3 := hΦ.radius_pos
    nlinarith [norm_nonneg w, Real.exp_pos (-1)]
  have h2 : ∀ a ∈ Icc (0 : ℝ) 1, Tρ i (t, a * w) ∈ C := by
    have hc : Continuous fun a : ℝ => Tρ i (t, a * w) :=
      (Tρ.contMDiff i).continuous.comp (by fun_prop)
    rw [← closure_Ioc zero_ne_one]
    refine closure_minimal (fun a ha => ?_) (hC.preimage hc)
    have h3 := Real.log_nonpos ha.1.le ha.2
    have h4 := hp (-Real.log a + s₁) (by linarith)
    rwa [hΦ.add, h1, hΦ.tube _ (by linarith) i t w hw.le, neg_neg, Real.exp_log ha.1] at h4
  have h3 : ∀ᶠ q in 𝓝 (t, w), ∀ a ∈ Icc (0 : ℝ) 1, Tρ i (q.1, a * q.2) ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun a ha =>
      (((Tρ.contMDiff i).continuous.comp (g := Tρ i) (f := fun q : (ℝ × ℂ) × ℝ =>
        (q.1.1, (q.2 : ℂ) * q.1.2)) (by fun_prop)).continuousAt.eventually
          (hO.mem_nhds (hCO (h2 a ha))))
  -- the legs of the points near this one
  have h4 : ∀ᶠ x in 𝓝 (j p), Φ s₁ x ∈
      Tρ i '' {q | (∀ a ∈ Icc (0 : ℝ) 1, Tρ i (q.1, a * q.2) ∈ O) ∧ ‖q.2‖ < r} := by
    refine (hΦc.comp (continuous_const.prodMk continuous_id)).continuousAt.eventually ?_
    rw [comp_apply, id, h1]
    exact (Tρ.isOpenMap i).image_mem_nhds
      (h3.and (continuous_snd.norm.continuousAt.eventually (gt_mem_nhds hw)))
  have h5 : ∀ᶠ x in 𝓝 (j p), ∀ s ∈ Icc 0 s₁, Φ s x ∈ O :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (hΦc.comp continuous_swap).continuousAt.eventually (hO.mem_nhds (hCO (hp s hs.1)))
  refine ⟨ρ, hρ, hρ1, V, Φ, S, r, c, hΦ, _, h4.and h5, closure O, isClosed_closure,
    disjoint_left.2 fun x hx => hOE hx, fun x hx s hs => subset_closure ?_⟩
  obtain ⟨⟨⟨a, b⟩, ⟨hab, hb⟩, he⟩, hx⟩ := hx
  rcases le_total s s₁ with h6 | h6
  · exact hx s ⟨hs, h6⟩
  · have h7 : Φ s x = Φ (s - s₁) (Tρ i (a, b)) := by rw [he, ← hΦ.add, sub_add_cancel]
    rw [h7, hΦ.tube _ (sub_nonneg.2 h6) i a b (le_of_lt hb)]
    exact hab _ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩

end FurtherProofs.ContactClass
