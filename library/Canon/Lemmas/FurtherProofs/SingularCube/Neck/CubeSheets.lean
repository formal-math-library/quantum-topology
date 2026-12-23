/-
The early and the late sheet of a neck in a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Sheets
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InCube
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TurnedGraphs

/-!
# The sheets of a neck in a cube

In the shell of a ball a neck round two changes consists of an early and of a late sheet.  In the
turned metric of the cube both are pieces of cylinders.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.IsNeck.exists_isSheeted`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N m : ℕ} {X : SaddleCube N} {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯}
  {R : X.Realization (m + 1)} {α : ℝ} {κ : ℝ × S3 → ℝ} {G : R.frame.Stretch} {φ : ℝ × S3 → ℝ}
  {k : Fin N} {j : Fin m} {δ : ℝ}

/-- The late sheet of a neck. -/
private def lateSheet (s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯) (k : Fin N) (j : Fin m) :
    C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯ :=
  ⟨fun y => eventTime k j.succ + 9 / 2 + s k y * (eventTime k j.castSucc - eventTime k j.succ),
    contMDiff_const.add ((s k).contMDiff.mul contMDiff_const)⟩

private theorem eventTime_succ_le (k : Fin N) (j : Fin m) :
    eventTime k j.succ + 20 ≤ eventTime k j.castSucc := by
  linarith [eventTime_add_period_le (i := k) (Fin.castSucc_lt_succ (i := j)),
    twenty_le_period (m + 1) k]

/-- The pictures which the balls show at the late sheet. -/
private theorem exists_late_subset_stillRegion (hs : X.AreSteps s) (k : Fin N) (j : Fin m) :
    ∃ v : Fin N → Fin (m + 2), ∀ p : ℝ × S3, |p.1 - lateSheet s k j p.2| < 1 / 2 →
      p ∈ stillRegion X.ball v := by
  have h1 (l : Fin N) (hl : l ≠ k) : ∃ a : Fin (m + 2), Ioo (eventTime k j.succ + 9 / 2 - 1 / 2)
      (eventTime k j.succ + 9 / 2 + 1 / 2) ⊆ restTimes l a := exists_subset_restTimes l fun j' => by
    rcases le_abs.1 (ten_le_abs_eventTime_sub (i := l) (j := j') (i' := k) (j' := j.succ)
      fun h => hl (congrArg Prod.fst h)) with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  choose! a ha using h1
  refine ⟨update a k j.castSucc.castSucc, fun p hp l hl => ?_⟩
  have hp : |p.1 - (eventTime k j.succ + 9 / 2 + s k p.2 *
    (eventTime k j.castSucc - eventTime k j.succ))| < 1 / 2 := hp
  obtain rfl | hlk := eq_or_ne l k
  · rw [update_self]
    rw [(hs.eventually_eq_one l).self_of_nhdsSet _ hl, abs_lt] at hp
    refine fun j' => ⟨fun hj => ?_, fun hj => ?_⟩
    · obtain rfl | hj := (Fin.castSucc_le_castSucc_iff.1 hj).eq_or_lt
      · linarith
      · linarith [eventTime_add_period_le (i := l) hj, twenty_le_period (m + 1) l]
    · linarith [eventTime_add_period_le (i := l) (Fin.succ_le_castSucc_iff.1 hj),
        twenty_le_period (m + 1) l]
  · rw [update_of_ne hlk]
    rw [(hs.eventually_eq_zero k).self_of_nhdsSet _ fun h => disjoint_left.1
      (X.isSaddleCube.disjoint hlk) (image_mono (closedBall_subset_closedBall (by norm_num)) hl)
        (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) h),
      abs_lt] at hp
    exact ha l hlk ⟨by linarith, by linarith⟩

/-- The sheet of a neck in the turned metric, the late one or the early one. -/
private theorem exists_cylinder (hG : R.IsTurned s (α / 2) κ G φ) (hs : X.AreSteps s) (hα : 0 < α)
    (hδ : 0 < δ) (hδ' : δ < 1 / 2) (k : Fin N) (j : Fin m) (i : Bool) :
    ∃ (v : Fin N → Fin 3) (A : (R.frame.stretch G).Stretch)
      (S' : MetricFrame (𝓡 3) (R.slice v).Space 3) (P' : QuaternionBundle S')
      (O : Set (R.slice v).Space) (c : OpenPartialHomeomorph (ℝ × (R.slice v).Space)
        (ConeManifold (R.equations.surface X.isSaddleCube (m + 1)))),
      (∀ y, s k (R.homeo _ y) ∈ Icc α (1 - α) → y ∈ O) ∧ c.source = Ioo (-δ) δ ×ˢ O ∧
      (∀ p, c p = (bif i then lateSheet s k j (R.homeo _ p.2) + p.1 else
        eventTime k j.succ - 3 - p.1, R.homeo _ p.2)) ∧
      P'.cylinder.toMetricBundle.IsIdentification
        ((R.bundle.stretch G).stretch A).toMetricBundle c ∧
      (∀ p : ℝ × S3, 1 / 2 ≤ |p.1 - bif i then lateSheet s k j p.2 else eventTime k j.succ - 3| →
        A.toFun p = 1) ∧
      ∀ p ∈ c.source, ∀ a > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
        ((1 + (a - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c p))) := by
  cases i with
  | false => exact hG.exists_stretch_level hδ hδ' le_rfl (half_lt_self hα)
  | true =>
    obtain ⟨v, hv⟩ := exists_late_subset_stillRegion hs k j
    obtain ⟨A, c, h1, h2, h3, h4, h5⟩ := hG.exists_stretch_graph hs hδ hδ' hv fun k' j' y hy _ => by
      obtain rfl | hk := eq_or_ne k' k
      · exact ⟨_, _, by linarith [eventTime_succ_le k' j], .of_forall fun z =>
          congrArg (eventTime k' j.succ + 9 / 2 + ·) (mul_comm _ _)⟩
      · have h1 := (((isCompact_closedBall _ _).image
          (X.isSaddleCube.isLocalDiffeomorph k).contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
            (hs.notMem_ball hy hk.symm))
        refine ⟨eventTime k j.succ + 9 / 2, 0, le_rfl, Filter.mem_of_superset h1 fun z hz => ?_⟩
        show _ + s k z * _ = _
        rw [(hs.eventually_eq_zero k).self_of_nhdsSet z fun h => hz (image_mono
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) h), zero_mul,
          zero_mul]
    exact ⟨_, A, _, _, univ, c, fun _ _ => trivial, h1, h2, h3, h4, h5⟩

variable {P : Set S3} {D : SliceDatum (𝓡 3)} {c : OpenPartialHomeomorph (ℝ × D.Slice)
    (ConeManifold (R.equations.surface X.isSaddleCube (m + 1)))}
  {n : ℝ × D.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : ℝ × S3 → ℝ}

/-- **The sheets of a neck** are pieces of cylinders in the turned metric. -/
theorem SaddleCube.Realization.IsNeck.exists_isSheeted
    (h : R.IsNeck k j.succ j.castSucc P (s k) δ D c n f) (hs : X.AreSteps s) (hα : 0 < α)
    (hG : R.IsTurned s (α / 2) κ G φ) (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∃ (T' : MetricFrame (𝓡 3) D.Slice 3) (B : QuaternionBundle T') (V : D.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (A : (R.frame.stretch G).Stretch) (n' : ℝ × D.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (W' : Set D.Slice),
      D.frame.IsPositive T' (.refl _) ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
      D.bundle.IsCovered B.toMetricBundle (.refl _) V ∧
      ∀ S, IsSheeted (R.bundle.stretch G) A δ
        { Slice := D.Slice, frame := T', bundle := B, term := S } c n'
          {u | s k (c (0, u)).2 ∈ Icc (2 * α) (1 - 2 * α)} W' := by
  choose v A S' P' O c₁ h1 h2 h3 h4 h5 h6 using exists_cylinder hG hs hα hδ hδ' k j
  have h7 (y : S3) : eventTime k j.succ + 9 / 2 ≤ lateSheet s k j y :=
    le_add_of_nonneg_right (mul_nonneg (hs.mem_Icc k y).1 (by linarith [eventTime_succ_le k j]))
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_iff_pos.2 hδ, hδ⟩
  have hc : Continuous fun u => c (0, u) :=
    c.continuousOn.comp_continuous (by fun_prop) fun u => h.source_eq ▸ ⟨h0, trivial⟩
  have hcs : Continuous fun u => s k (c (0, u)).2 := (s k).contMDiff.continuous.comp
    (continuous_snd.comp (Y := ℝ × S3) hc)
  -- one metric for both sheets
  have h8 (i) {p : ℝ × (R.slice (v i)).Space} (hp : p ∈ (c₁ i).source) :
      (A true * A false).toFun (c₁ i p) = (A i).toFun (c₁ i p) := by
    have hp : p.1 ∈ Ioo (-δ) δ := (h2 i ▸ hp).1
    have h9 := h7 (R.homeo _ p.2)
    rw [MetricFrame.Stretch.mul_toFun, h3]
    cases i with
    | false =>
      rw [h5 true, one_mul]
      exact le_abs.2 (.inr (by simp only [cond_true, cond_false]; linarith [hp.1]))
    | true =>
      rw [h5 false, mul_one]
      exact le_abs.2 (.inl (by simp only [cond_true, cond_false]; linarith [hp.1]))
  -- the sheets
  let W (i : Bool) : Set D.Slice := {u | s k (c (0, u)).2 ∈ Ioo α (1 - α) ∧
    0 < (bif i then 1 else -1) * ((c (0, u)).1 - eventTime k j.succ)}
  have h9 {u : D.Slice} (hu : s k (c (0, u)).2 ∈ Icc α (1 - α)) : ∃ i, ∃ y ∈ O i,
      0 < (bif i then 1 else -1) * ((c (0, u)).1 - eventTime k j.succ) ∧
        ∀ t ∈ Ioo (-δ) δ, c (t, u) = c₁ i (t, y) := by
    obtain ⟨y, hy | hy⟩ := h.exists_eq_or h0 (hα.trans_le hu.1).ne'
    · rw [hy 0 h0] at hu ⊢
      refine ⟨false, (R.homeo _).symm y, h1 false _ ?_, ?_, fun t ht => ?_⟩
      · rwa [Homeomorph.apply_symm_apply]
      · norm_num
      · rw [hy t ht, h3, cond_false, Homeomorph.apply_symm_apply]
    · have h10 := h7 y
      rw [hy 0 h0] at hu ⊢
      refine ⟨true, (R.homeo _).symm y, h1 true _ ?_, ?_, fun t ht => ?_⟩
      · rwa [Homeomorph.apply_symm_apply]
      · show 0 < 1 * (lateSheet s k j y + 0 - _)
        linarith
      · rw [hy t ht, h3, cond_true, Homeomorph.apply_symm_apply]
        rfl
  have h11 (i) {u : D.Slice} (hu : u ∈ W i) :
      ∃ y ∈ O i, ∀ t ∈ Ioo (-δ) δ, c (t, u) = c₁ i (t, y) := by
    obtain ⟨i', y, hy, h12, h13⟩ := h9 (Ioo_subset_Icc_self hu.1)
    obtain rfl : i' = i := by
      have h14 := hu.2
      revert h12 h14
      cases i <;> cases i' <;> simp <;> intros <;> linarith
    exact ⟨y, hy, h13⟩
  have k1 := h.isPositive.trans (R.bundle.toMetricBundle.agreesAlong_stretch G).symm.isPositive
  have k2 := h.isCovered.trans (R.bundle.toMetricBundle.agreesAlong_stretch G).symm.isCovered
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at k1 k2
  have k3 (i) : (P' i).cylinder.toMetricBundle.IsIdentification
      ((R.bundle.stretch G).stretch (A true * A false)).toMetricBundle (c₁ i) := by
    refine ((h4 i).trans (MetricBundle.IsIdentification.stretch (G := A true * A false)
      (G' := A i) ((R.bundle.stretch G).toMetricBundle.isIdentification_ofSet (c₁ i).open_target)
        fun x (hx : x ∈ (c₁ i).target) => ?_)).of_eqOnSource
          ⟨ext fun p => ⟨fun hp => ⟨hp, (c₁ i).map_source hp⟩, And.left⟩, fun _ _ => rfl⟩
    have h12 := h8 i ((c₁ i).map_target hx)
    rwa [(c₁ i).right_inv hx] at h12
  have hd : Pairwise (onFun Disjoint W) := fun i i' hi => disjoint_left.2 fun u hu hu' => by
    have h12 := hu.2
    have h13 := hu'.2
    revert hi h12 h13
    cases i <;> cases i' <;> simp <;> intros <;> linarith
  obtain ⟨T', B, V, n', W', hT', hV, hB, hW'⟩ := Orbifold.exists_isSheeted hδ h.source_eq k1
    (F := R.bundle.stretch G) h.map_mul k2 (A := A true * A false) h2 k3
      (fun i p hp a ha t ht => by rw [h8 i hp]; exact h6 i p hp a ha t ht) (W := W)
      (fun i => (isOpen_Ioo.preimage hcs).inter (isOpen_lt continuous_const
        (continuous_const.mul ((continuous_fst.comp (Y := ℝ × S3) hc).sub continuous_const))))
      hd h11 (C := {u | s k (c (0, u)).2 ∈ Icc (2 * α) (1 - 2 * α)}) (isClosed_Icc.preimage hcs)
      fun u (hu : s k (c (0, u)).2 ∈ Icc (2 * α) (1 - 2 * α)) => by
        obtain ⟨i, y, -, h12, -⟩ := h9 ⟨by linarith [hu.1], by linarith [hu.2]⟩
        exact mem_iUnion.2 ⟨i, ⟨by linarith [hu.1], by linarith [hu.2]⟩, h12⟩
  exact ⟨T', B, V, _, n', W', hT', hV, hB, hW'⟩

end FurtherProofs.SingularCube
