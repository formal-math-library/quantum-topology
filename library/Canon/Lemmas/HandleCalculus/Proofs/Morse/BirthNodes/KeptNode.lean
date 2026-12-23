/-
A node kept by a change of the field away from its level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepBoxes

/-!
# Kept nodes

If a second field agrees with the field of a node on an open set about the zeros of index two and
on the parts of their orbits above the level, has the same zeros of index two and still has the cut,
then some shrinking of the node is a node of the second field.

## Main results

* `HandleCalculus.Cerf.IsFieldNode.exists_shrink_of_eqOn`: the node of the second field.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ χ : ℝ → M → M}
  {N : Node M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- Scaling by a number of absolute value at most one keeps the box. -/
theorem smul_mem_boxDomain {r : ℝ} (hr : |r| ≤ 1) {p : ℂ × ℂ} (hp : p ∈ boxDomain) :
    r • p ∈ (boxDomain : Set (ℂ × ℂ)) := by
  constructor
  · rw [Prod.smul_fst, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt hp.1
  · rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans_lt hp.2

/-- **A kept node.**  Where the field changes away from the zeros of index two and from their
orbits above the level, some shrinking of the node is a node of the new field. -/
theorem IsFieldNode.exists_shrink_of_eqOn (hN : IsFieldNode X φ N) (hχ : IsFlowOf χ Y)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    (hlin : ∀ p, Y p = 0 → ∃ i, IsLinearZero Y p i) (hcut : IsFlowCut Y N.cut)
    (hneg : ∀ p i, IsLinearZero Y p i → (N.cut p < 0 ↔ i ≤ 1))
    (hno : ∀ x p q i, IsLinearZero Y p i → 2 ≤ i → IsLinearZero Y q 2 →
      Tendsto (fun t => χ t x) atBot (𝓝 p) → Tendsto (fun t => χ t x) atTop (𝓝 q) → x = q)
    (h2 : ∀ p, IsLinearZero Y p 2 ↔ IsLinearZero X p 2) {G : Set M} (hGo : IsOpen G)
    (hG2 : ∀ q, IsLinearZero X q 2 → q ∈ G) (hGX : ∀ x ∈ G, 0 < N.cut x ∧ Y x = X x)
    (hseg : ∀ x ∈ G, ∀ t ≤ 0, 0 ≤ N.cut (φ t x) → Y (φ t x) = X (φ t x)) :
    ∃ l, 0 < l ∧ l < 1 ∧ IsFieldNode Y χ (N.shrink l) := by
  obtain ⟨c, hc, hdis, hcen, hside⟩ := hN.exists_boxes
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, ∀ p ∈ boxDomain, c i (r • p) ∈ G := by
    refine eventually_all.2 fun i => ?_
    have h0 : (0 : ℂ × ℂ) ∈ boxDomain := ⟨by simp, by simp⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((((hc i).isLocalDiffeomorphAt 0 h0).contMDiffAt.continuousAt).preimage_mem_nhds
        (hGo.mem_nhds (hG2 _ ((hcen _).2 ⟨i, rfl⟩))))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hε)] with r hr p hp
    refine hball ?_
    rw [mem_ball_zero_iff, norm_smul]
    rw [mem_ball_zero_iff] at hr
    have hp2 : ‖p‖ ≤ 2 := max_le hp.1.le hp.2.le
    nlinarith [norm_nonneg p, norm_nonneg r]
  obtain ⟨r, hGr, hr0, hr1⟩ :=
    ((hsmall.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  have habs : |r| ≤ 1 := by rw [abs_of_pos hr0]; exact hr1.le
  have hl0 : 0 < r ^ 2 := pow_pos hr0 2
  have hl1 : r ^ 2 < 1 := pow_lt_one₀ hr0.le hr1 two_ne_zero
  refine ⟨r ^ 2, hl0, hl1, hY, hχ, hlin, hcut, hneg, hno,
    (hN.shrink hl0 hl1.le).isTubeSystem, fun i p => c i (r • p), fun i => ?_, fun i j hij => ?_,
    fun p => (h2 p).trans ((hcen p).trans (exists_congr fun i => by simp)), fun i s w => ?_⟩
  · refine isFlowBox_of_eqOn (isFlowBox_precomp (hc i)
      (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr0.ne'))
      (fun p hp => smul_mem_boxDomain habs hp) fun t p => map_smul (boxFlow t) r p) hN.isFlow hχ hY
      ?_
    rintro _ ⟨p, hp, rfl⟩
    exact (hGX _ (hGr i p hp)).2
  · refine (hdis hij).mono ?_ ?_ <;>
    · rintro _ ⟨p, hp, rfl⟩
      exact mem_image_of_mem _ (smul_mem_boxDomain habs hp)
  · obtain ⟨t, ht⟩ := hside i s (shrinkDisc (r ^ 2) w)
    rw [squash_shrinkDisc (pow_le_one₀ hl0.le hl1.le)] at ht
    set q : ℂ × ℂ := ((Circle.exp s : ℂ), squash w)
    have hq : q ∈ (boxDomain : Set (ℂ × ℂ)) :=
      ⟨by simp [q], (norm_squash_lt_one w).trans one_lt_two⟩
    have hq' : (((Circle.exp s : ℂ), r ^ 2 • squash w) : ℂ × ℂ) ∈ boxDomain :=
      ⟨by simp, by
        rw [norm_smul, Real.norm_of_nonneg hl0.le]
        exact (mul_le_of_le_one_left (norm_nonneg _) hl1.le).trans_lt hq.2⟩
    -- the point of the small box is on the orbit of the one of the old side
    have he : boxFlow (-Real.log r) (((Circle.exp s : ℂ), r ^ 2 • squash w) : ℂ × ℂ) = r • q := by
      rw [boxFlow_apply, neg_neg, Real.exp_log hr0, Real.exp_neg, Real.exp_log hr0, smul_smul,
        show r⁻¹ * r ^ 2 = r by field_simp]
      rfl
    have hy := (hc i).flow_eq _ hq' (-Real.log r) (he ▸ smul_mem_boxDomain habs hq)
    rw [he] at hy
    set u := t + Real.log r
    set y := c i (r • q)
    have hu : φ u y = N.tube i (s, shrinkDisc (r ^ 2) w) := by
      rw [← hy, ← hN.isFlow.map_add, show u + -Real.log r = t by simp [u], ht]
    have hu0 : N.cut (φ u y) = 0 := hu ▸ hN.isTubeSystem.mem i _
    have hyG : y ∈ G := hGr i q hq
    have hult : u < 0 := by
      rcases lt_trichotomy u 0 with h | h | h
      · exact h
      · rw [h, hN.isFlow.map_zero] at hu0
        exact absurd hu0 (hGX y hyG).1.ne'
      · refine absurd hu0 (hN.isFlowCut.pos_of_lt hN.isFlow (s := 0) ?_ h).ne'
        rw [hN.isFlow.map_zero]
        exact (hGX y hyG).1.le
    refine ⟨u, ?_⟩
    show χ u y = _
    rw [flow_eq_of_segment hN.isFlow hχ hY fun v hv => ?_]
    · exact hu
    rw [uIcc_of_ge hult.le] at hv
    refine hseg y hyG v hv.2 ?_
    rcases hv.1.eq_or_lt with e | e
    · rw [← e, hu0]
    · exact (hN.isFlowCut.pos_of_lt hN.isFlow hu0.ge e).le

end HandleCalculus.Cerf

end
