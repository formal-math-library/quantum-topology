/-
A homotopy whose zeros lie over finitely many points can be given finitely many zeros.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Separation.Hausdorff

/-!
# Zeros over finitely many points, shrunk to points

A homotopy of maps of a manifold with no zero at the ends and none off finitely many points is
changed over small balls round those points, by the cone on its values on the boundary of the box
over each ball, into one with the same ends whose zeros are the centres of the boxes.  The centres
can be kept off a given set without interior.

## Main results

* `FloerTheory.NegativeDefinite.exists_coneMap`: one box.
* `FloerTheory.NegativeDefinite.exists_homotopy_point_zeros`: all of them.
-/

open scoped Topology
open Set Filter Metric

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **The cone over the boundary of a box.** -/
theorem exists_coneMap [ProperSpace E] {c : E} {r : ℝ} (hr : 0 < r) {H : ℝ × E → V}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ closedBall c r))
    (h0 : ∀ y ∈ closedBall c r, H (0, y) ≠ 0 ∧ H (1, y) ≠ 0)
    (hrim : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ sphere c r, H (t, y) ≠ 0) :
    ∃ H' : ℝ × E → V, ContinuousOn H' (Icc 0 1 ×ˢ closedBall c r) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall c r, p ≠ (1 / 2, c) → H' p ≠ 0) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall c r,
        (p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ sphere c r) → H' p = H p := by
  set o : ℝ × E := (1 / 2, c)
  set N : ℝ × E → ℝ := fun p => max |2 * p.1 - 1| (‖p.2 - c‖ / r)
  set q : ℝ × E → ℝ × E := fun p => o + (N p)⁻¹ • (p - o)
  have hNc : Continuous N := by fun_prop
  have hN0 : ∀ p, 0 ≤ N p := fun p => le_max_of_le_left (abs_nonneg _)
  have hNo : ∀ p, N p = 0 → p = o := fun p hp => by
    have h1 : |2 * p.1 - 1| ≤ 0 := hp ▸ le_max_left _ _
    have h2 : ‖p.2 - c‖ / r ≤ 0 := hp ▸ le_max_right _ _
    rw [abs_nonpos_iff] at h1
    rw [div_le_iff₀ hr, zero_mul, norm_le_zero_iff, sub_eq_zero] at h2
    exact Prod.ext (by show p.1 = 1 / 2; linarith) h2
  have hq : ∀ p, p ≠ o → (q p ∈ Icc (0 : ℝ) 1 ×ˢ closedBall c r) ∧
      ((q p).1 = 0 ∨ (q p).1 = 1 ∨ (q p).2 ∈ sphere c r) := fun p hp => by
    have hN : 0 < N p := lt_of_le_of_ne (hN0 p) fun e => hp (hNo p e.symm)
    have h1 : |2 * p.1 - 1| / N p ≤ 1 := (div_le_one hN).2 (le_max_left _ _)
    have h2 : ‖p.2 - c‖ / N p ≤ r := by
      rw [div_le_iff₀ hN, mul_comm, ← div_le_iff₀ hr]
      exact le_max_right _ _
    have e1 : (q p).1 = 1 / 2 + (2 * p.1 - 1) / (2 * N p) := by
      simp [q, o]
      field_simp
    have e2 : ‖(q p).2 - c‖ = ‖p.2 - c‖ / N p := by
      simp [q, o, norm_smul, abs_of_pos hN, div_eq_inv_mul]
    have e3 : |2 * (q p).1 - 1| = |2 * p.1 - 1| / N p := by
      rw [show 2 * (q p).1 - 1 = (2 * p.1 - 1) / N p by rw [e1]; field_simp; ring, abs_div,
        abs_of_pos hN]
    have h3 := abs_le.1 (e3 ▸ h1)
    refine ⟨⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, mem_closedBall_iff_norm.2 (e2 ▸ h2)⟩, ?_⟩
    rcases max_choice |2 * p.1 - 1| (‖p.2 - c‖ / r) with e | e
    · have h4 : |2 * (q p).1 - 1| = 1 := by
        rw [e3, show N p = |2 * p.1 - 1| from e, div_self (ne_of_gt (by rw [← e]; exact hN))]
      rcases abs_choice (2 * (q p).1 - 1) with h5 | h5 <;> rw [h4] at h5
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inl (by linarith)
    · refine Or.inr (Or.inr ?_)
      rw [mem_sphere_iff_norm, e2, show N p = ‖p.2 - c‖ / r from e]
      have : ‖p.2 - c‖ / r ≠ 0 := ne_of_gt (by rw [← e]; exact hN)
      have hne : ‖p.2 - c‖ ≠ 0 := fun h => this (by rw [h, zero_div])
      field_simp
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall c r)).exists_bound_of_continuousOn hH
  refine ⟨fun p => N p • H (q p), fun p hp => ?_, fun p hp hpo => ?_, fun p hp hb => ?_⟩
  · by_cases hpo : p = o
    · have hN : N p = 0 := by simp [hpo, N, o]
      have hlim : Tendsto (fun p' => N p' * C) (𝓝 p) (𝓝 0) := by
        simpa [hN] using (hNc.tendsto p).mul_const C
      show Tendsto _ _ (𝓝 (N p • H (q p)))
      rw [hN, zero_smul]
      refine squeeze_zero_norm' (.of_forall fun p' => ?_) (hlim.mono_left nhdsWithin_le_nhds)
      rw [norm_smul, Real.norm_of_nonneg (hN0 p')]
      by_cases hp' : p' = o
      · simp [hp', N, o]
      · exact mul_le_mul_of_nonneg_left (hC _ (hq p' hp').1) (hN0 p')
    · have hN : N p ≠ 0 := fun e => hpo (hNo p e)
      have hqc : ContinuousAt q p :=
        continuousAt_const.add ((hNc.continuousAt.inv₀ hN).smul
            (continuousAt_id.sub continuousAt_const))
      refine hNc.continuousWithinAt.smul (ContinuousWithinAt.comp_of_preimage_mem_nhdsWithin
        (hH _ (hq p hpo).1) hqc.continuousWithinAt ?_)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hpo)] with p' hp'
      exact (hq p' hp').1
  · refine smul_ne_zero (fun e => hpo (hNo p e)) ?_
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq p hpo
    rcases h3 with h | h | h
    · rw [show q p = (0, (q p).2) from Prod.ext h rfl]; exact (h0 _ h2).1
    · rw [show q p = (1, (q p).2) from Prod.ext h rfl]; exact (h0 _ h2).2
    · exact hrim _ h1 _ h
  · have h1 : |2 * p.1 - 1| ≤ 1 := abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have h2 : ‖p.2 - c‖ / r ≤ 1 := (div_le_one hr).2 (mem_closedBall_iff_norm.1 hp.2)
    have hN : N p = 1 := by
      refine le_antisymm (max_le h1 h2) ?_
      rcases hb with h | h | h
      · exact le_max_of_le_left (by rw [h]; norm_num)
      · exact le_max_of_le_left (by rw [h]; norm_num)
      · exact le_max_of_le_right (by rw [mem_sphere_iff_norm.1 h, div_self hr.ne'])
    show N p • H (q p) = H p
    simp [q, hN]

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **Zeros over finitely many points become finitely many zeros.** -/
theorem exists_homotopy_point_zeros {F : Set M} (hF : F.Finite) {S : Set M} (hS : interior S = ∅)
    {H : ℝ × M → V}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ)) (h01 : ∀ x, H (0, x) ≠ 0 ∧ H (1, x) ≠ 0)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∉ F, H (t, x) ≠ 0) :
    ∃ (P : Set (ℝ × M)) (H' : ℝ × M → V), P.Finite ∧ (∀ p ∈ P, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∉ S) ∧
      ContinuousOn H' (Icc 0 1 ×ˢ univ) ∧ (∀ p ∈ (Icc (0 : ℝ) 1 ×ˢ univ) \ P, H' p ≠ 0) ∧
      ∀ x, H' (0, x) = H (0, x) ∧ H' (1, x) = H (1, x) := by
  classical
  obtain ⟨U, hU, hUd⟩ := hF.t2_separation
  set e : F → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) := fun x =>
    chartAt (EuclideanSpace ℝ (Fin 3)) (x : M) with he
  have hball : ∀ x : F, ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧ e x x ∈ ball c r ∧
      (e x).symm c ∉ S ∧ closedBall c r ⊆ (e x).target ∩ (e x).symm ⁻¹' U x := fun x => by
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (((e x).isOpen_inter_preimage_symm (hU x).2).mem_nhds
      ⟨(e x).map_source (mem_chart_source _ _), by
        rw [mem_preimage, (e x).left_inv (mem_chart_source _ _)]; exact (hU x).1⟩)
    have hhalf : ball (e x x) (r / 2) ⊆ (e x).target :=
      ((ball_subset_ball (half_le_self hr.le)).trans ball_subset_closedBall).trans
        (hsub.trans inter_subset_left)
    obtain ⟨c, hc, hcS⟩ : ∃ c ∈ ball (e x x) (r / 2), (e x).symm c ∉ S := by
      by_contra! h
      have h1 : (e x).symm (e x x) ∈ interior S := interior_maximal (image_subset_iff.2 h)
        ((e x).isOpen_image_symm_of_subset_target isOpen_ball hhalf)
        (mem_image_of_mem _ (mem_ball_self (half_pos hr)))
      simp [hS] at h1
    refine ⟨c, r / 2, half_pos hr, mem_ball_comm.1 hc, hcS,
      (closedBall_subset_closedBall' ?_).trans hsub⟩
    linarith [mem_ball.1 hc]
  choose c r hr hxc hcS hsub using hball
  set B : F → Set M := fun x => (e x).symm '' closedBall (c x) (r x)
  set O : F → Set M := fun x => (e x).symm '' ball (c x) (r x)
  have hbt : ∀ x, closedBall (c x) (r x) ⊆ (e x).target := fun x =>
    (hsub x).trans inter_subset_left
  have hBU : ∀ x, B x ⊆ U x := fun x => by
    rintro _ ⟨y, hy, rfl⟩
    exact (hsub x hy).2
  have huniq : ∀ {x y : F} {q : M}, q ∈ B x → q ∈ B y → x = y := fun {x y q} hx hy =>
    not_ne_iff.1 fun hne => disjoint_left.1 (hUd x.2 y.2 fun h => hne (Subtype.ext h)) (hBU x hx)
      (hBU y hy)
  have hOo : ∀ x, IsOpen (O x) := fun x =>
    (e x).isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans (hbt x))
  have hBc : ∀ x, IsClosed (B x) := fun x => ((isCompact_closedBall _ _).image_of_continuousOn
    ((e x).continuousOn_symm.mono (hbt x))).isClosed
  have hback : ∀ x, ∀ q ∈ B x, q ∈ (e x).source ∧ e x q ∈ closedBall (c x) (r x) ∧
      (q ∉ O x → e x q ∈ sphere (c x) (r x)) := fun x => by
    rintro _ ⟨y, hy, rfl⟩
    rw [(e x).right_inv (hbt x hy)]
    exact ⟨(e x).map_target (hbt x hy), hy, fun h => mem_sphere.2 (le_antisymm (mem_closedBall.1 hy)
      (not_lt.1 fun hlt => h ⟨y, mem_ball.2 hlt, rfl⟩))⟩
  have hFB : ∀ x : F, (x : M) ∈ O x := fun x =>
    ⟨e x x, hxc x, (e x).left_inv (mem_chart_source _ _)⟩
  choose K hKc hK0 hKb using fun x : F => exists_coneMap (c := c x) (hr x)
    (H := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => H (p.1, (e x).symm p.2))
    (hH.comp (continuous_fst.continuousOn.prodMk (((e x).continuousOn_symm.mono (hbt x)).comp
      continuous_snd.continuousOn fun p hp => hp.2)) fun p hp => ⟨hp.1, mem_univ _⟩)
    (fun y _ => h01 _) fun t ht y hy => h0 t ht _ fun hyF => by
      have h1 : (e x).symm y ∈ B x := mem_image_of_mem _ (sphere_subset_closedBall hy)
      have h2 : x = ⟨_, hyF⟩ := huniq h1 (image_mono ball_subset_closedBall (hFB ⟨_, hyF⟩))
      have h3 : y = e x x := by
        rw [← (e x).right_inv (hbt x (sphere_subset_closedBall hy))]
        exact congrArg (e x) (congrArg Subtype.val h2).symm
      exact (mem_ball.1 (hxc x)).ne (h3 ▸ mem_sphere.1 hy)
  let H' : ℝ × M → V := fun p =>
    if h : ∃ x, p.2 ∈ B x then K h.choose (p.1, e h.choose p.2) else H p
  have hH'B : ∀ x, ∀ p : ℝ × M, p.2 ∈ B x → H' p = K x (p.1, e x p.2) := fun x p hp => by
    have h : ∃ y, p.2 ∈ B y := ⟨x, hp⟩
    simp only [H', dif_pos h]
    rw [huniq h.choose_spec hp]
  have hH'o : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (⋃ x, O x)ᶜ, H' p = H p := fun p hp => by
    by_cases h : ∃ x, p.2 ∈ B x
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hs, hc, hsp⟩ := hback x _ hx
      rw [hH'B x p hx, hKb x (p.1, e x p.2) ⟨hp.1, hc⟩
        (Or.inr (Or.inr (hsp fun hO => hp.2 (mem_iUnion.2 ⟨x, hO⟩))))]
      simp [(e x).left_inv hs]
    · simp only [H', dif_neg h]
  have := hF.to_subtype
  refine ⟨range fun x : F => ((1 : ℝ) / 2, (e x).symm (c x)), H', finite_range _, ?_, ?_, ?_,
    fun q => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨by norm_num, by norm_num⟩, hcS x⟩
  · have hcov : Icc (0 : ℝ) 1 ×ˢ (univ : Set M) ⊆
        (⋃ x, Icc 0 1 ×ˢ B x) ∪ Icc 0 1 ×ˢ (⋃ x, O x)ᶜ := fun p hp =>
      (em (p.2 ∈ ⋃ x, O x)).elim (fun h => Or.inl (by
        obtain ⟨x, hx⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨x, hp.1, image_mono ball_subset_closedBall hx⟩))
        fun h => Or.inr ⟨hp.1, h⟩
    refine (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_iUnion_of_finite fun x => isClosed_Icc.prod (hBc x))
      (isClosed_Icc.prod (isOpen_iUnion hOo).isClosed_compl)).mono hcov
    · refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun x => isClosed_Icc.prod (hBc x)) fun x => ?_
      refine ((hKc x).comp (continuous_fst.continuousOn.prodMk ((e x).continuousOn.comp
        continuous_snd.continuousOn fun p hp => (hback x _ hp.2).1))
        fun p hp => ⟨hp.1, (hback x _ hp.2).2.1⟩).congr fun p hp => hH'B x p hp.2
    · exact (hH.mono (prod_mono subset_rfl (subset_univ _))).congr hH'o
  · rintro p ⟨⟨ht, -⟩, hp⟩
    by_cases h : p.2 ∈ ⋃ x, O x
    · obtain ⟨x, hx⟩ := mem_iUnion.1 h
      obtain ⟨hs, hc, -⟩ := hback x _ (image_mono ball_subset_closedBall hx)
      rw [hH'B x p (image_mono ball_subset_closedBall hx)]
      refine hK0 x (p.1, e x p.2) ⟨ht, hc⟩ fun e' => hp ⟨x, Prod.ext (congrArg Prod.fst e').symm ?_⟩
      exact (congrArg (e x).symm (congrArg Prod.snd e').symm).trans ((e x).left_inv hs)
    · rw [hH'o p ⟨ht, h⟩]
      exact h0 _ ht _ fun hF' => h (mem_iUnion.2 ⟨⟨_, hF'⟩, hFB ⟨_, hF'⟩⟩)
  · by_cases h : ∃ x, q ∈ B x
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hs, hc, -⟩ := hback x _ hx
      rw [hH'B x (0, q) hx, hH'B x (1, q) hx, hKb x (0, e x q) ⟨left_mem_Icc.2 zero_le_one, hc⟩
          (Or.inl rfl),
        hKb x (1, e x q) ⟨right_mem_Icc.2 zero_le_one, hc⟩ (Or.inr (Or.inl rfl))]
      simp [(e x).left_inv hs]
    · simp only [H', dif_neg h]
      exact ⟨trivial, trivial⟩

end FloerTheory.NegativeDefinite

end
