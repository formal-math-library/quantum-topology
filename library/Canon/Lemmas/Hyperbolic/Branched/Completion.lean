/-
The completion of a covering with the lifted length metric.
-/
import Canon.Lemmas.Hyperbolic.Branched.Basic
import Canon.Lemmas.Hyperbolic.Branched.Cover
import Canon.Lemmas.Hyperbolic.IsometryExtension
import Canon.Lemmas.Topology.Variation.LocalIsometry
import Canon.Lemmas.Geometry.Metric.HypConvex.Global

/-!
# The completion of a lifted covering

Over the points of the covered set the completion adds nothing, so the lift of the covered set is
open, and a map to hyperbolic space that is a local isometry for the metric downstairs extends to
a branched developing map whose singular set is the rest of the completion.

## Main results

* `Hyperbolic.Branched.LiftedSpace.range_coe`: the points over the covered set.
* `Hyperbolic.Branched.LiftedSpace.isDeveloping_extension`: the branched developing map.
* `Hyperbolic.Branched.LiftedSpace.isLengthMetric`: the completion is a length space.
-/

open Set Metric Filter Topology unitInterval
open UniformSpace (Completion)
open scoped ENNReal NNReal

noncomputable section

namespace Hyperbolic.Branched.LiftedSpace

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] [CompleteSpace Y] {π : E → Y}
  {h : IsLiftCover π}

/-- The lifted distance downstairs bounds the distance of the completion from below. -/
theorem dist_proj_le (x x' : Completion (LiftedSpace h)) :
    dist (proj x) (proj x') ≤ dist x x' := by
  have := lipschitz_proj_completion.dist_le_mul x x'
  rwa [NNReal.coe_one, one_mul] at this

/-- A point of the completion over the covered set is a point of the covering space. -/
theorem range_coe :
    range ((↑) : LiftedSpace h → Completion (LiftedSpace h)) = proj ⁻¹' range π := by
  refine Subset.antisymm (range_subset_iff.2 fun p => ⟨p, (proj_coe p).symm⟩) fun x hx => ?_
  obtain ⟨ε, hε, hU, hnear⟩ := exists_sheets h hx
  obtain ⟨ps, hps⟩ : ∃ ps : ℕ → LiftedSpace h, Tendsto (fun n => (ps n : Completion _)) atTop (𝓝 x) := by
    choose ps hps using fun n : ℕ => Metric.denseRange_iff.1 Completion.denseRange_coe x
      (1 / (n + 1)) (by positivity)
    refine ⟨ps, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (hps n).le) tendsto_one_div_add_atTop_nhds_zero_nat)⟩
  have hd := tendsto_iff_dist_tendsto_zero.1 hps
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hd).2 (ε / 4) (by positivity))
  have hπ : ∀ n ≥ N, dist (π (ps n)) (proj x) < ε / 4 := fun n hn => by
    have := dist_proj_le (ps n : Completion (LiftedSpace h)) x
    rw [proj_coe] at this
    exact this.trans_lt (hN n hn)
  have hex : ∀ n ≥ N, ∃ q : LiftedSpace h, base q = proj x ∧
      dist (q : Completion (LiftedSpace h)) (ps n) = dist (proj x) (base (ps n)) := fun n hn => by
    obtain ⟨q', hq', hqd⟩ := hnear (ps n) (mem_ball.2 ((hπ n hn).trans (by linarith)))
    have key : ∀ q : LiftedSpace h, liftEDist π q (ps n) = edist (proj x) (base (ps n)) →
        dist (q : Completion (LiftedSpace h)) (ps n) = dist (proj x) (base (ps n)) := fun q e => by
      rw [Completion.dist_eq, dist_edist, edist_eq, dist_edist, e]
    exact ⟨q', hq', key q' hqd⟩
  choose qs hqs hqd using hex
  have heq : ∀ n (hn : N ≤ n), qs n hn = qs N le_rfl := fun n hn => by
    obtain ⟨U, -, hqU, -, hinj, hsub, -⟩ := hU (qs N le_rfl) (hqs N le_rfl)
    refine hinj (hsub ⟨?_, ?_⟩) hqU ((hqs n hn).trans (hqs N le_rfl).symm)
    · exact mem_ball.2 (lt_of_eq_of_lt
        (dist_eq_zero.2 ((hqs n hn).trans (hqs N le_rfl).symm)) hε)
    · refine lt_of_eq_of_lt (edist_eq (qs N le_rfl) (qs n hn)).symm ?_
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε, ← Completion.dist_eq]
      have e := hπ n hn
      have e' := hπ N le_rfl
      rw [dist_comm] at e e'
      have f₁ : dist (qs n hn : Completion (LiftedSpace h)) (ps n) < ε / 4 := (hqd n hn).trans_lt e
      have f₂ : dist (qs N le_rfl : Completion (LiftedSpace h)) (ps N) < ε / 4 :=
        (hqd N le_rfl).trans_lt e'
      linarith [dist_triangle4 (qs N le_rfl : Completion (LiftedSpace h)) (ps N) (ps n) (qs n hn),
        dist_triangle_right (ps N : Completion (LiftedSpace h)) (ps n) x, hN N le_rfl, hN n hn,
        dist_comm (ps n : Completion (LiftedSpace h)) (qs n hn)]
  refine ⟨qs N le_rfl, eq_of_forall_dist_le fun δ hδ => ?_⟩
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hd).2 (δ / 2) (by positivity))
  have h1 := dist_proj_le (ps (max N M) : Completion (LiftedSpace h)) x
  rw [proj_coe] at h1
  have h2 := hqd _ (le_max_left N M)
  rw [heq, dist_comm (proj x)] at h2
  linarith [dist_triangle (qs N le_rfl : Completion (LiftedSpace h)) (ps (max N M)) x,
    hM _ (le_max_right N M)]

/-- The points of the covering space form an open set of the completion. -/
theorem isOpen_range_coe :
    IsOpen (range ((↑) : LiftedSpace h → Completion (LiftedSpace h))) := by
  rw [range_coe]
  exact h.isOpen_range.preimage lipschitz_proj_completion.continuous

omit [CompleteSpace Y] in
/-- A developing map does not increase the lifted distance. -/
theorem lipschitz_dev {dev : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q')) :
    LipschitzWith 1 (fun p : LiftedSpace h => dev p) := fun p q => by
  rw [ENNReal.coe_one, one_mul, edist_eq]
  revert p q
  suffices key : ∀ p q : E, edist (dev p) (dev q) ≤ liftEDist π p q from key
  intro p q
  refine le_iInf fun c => ?_
  have h1 : edist (dev p) (dev q) ≤ eVariationOn (fun t => dev (c t)) univ := by
    have := eVariationOn.edist_le (fun t => dev (c t)) (mem_univ (0 : I)) (mem_univ (1 : I))
    rwa [c.source, c.target] at this
  refine h1.trans (eVariationOn_univ_le_of_eventually_edist_le fun t => ?_)
  obtain ⟨U, hU, hd⟩ := hdev (c t)
  exact ⟨c ⁻¹' U, c.continuous.continuousAt.preimage_mem_nhds hU, fun s hs s' hs' =>
    (by rw [edist_dist, edist_dist, hd _ hs _ hs'] :
      edist (dev (c s)) (dev (c s')) = edist (π (c s)) (π (c s'))).le⟩

/-- The extension of a developing map to the completion. -/
def extend (dev : E → UpperHalfSpace) : Completion (LiftedSpace h) → UpperHalfSpace :=
  Completion.extension fun p : LiftedSpace h => dev p

variable {dev : E → UpperHalfSpace}
  (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q'))
include hdev

/-- The extension extends. -/
theorem extend_coe (p : LiftedSpace h) : extend dev (p : Completion (LiftedSpace h)) = dev p :=
  Completion.extension_coe (lipschitz_dev hdev).uniformContinuous p

/-- **The branched developing map** of the completion. -/
theorem isDeveloping_extension :
    IsDeveloping (extend dev : Completion (LiftedSpace h) → UpperHalfSpace)
      (range ((↑) : LiftedSpace h → Completion (LiftedSpace h)))ᶜ where
  lipschitz := (lipschitz_dev hdev).completion_extension
  isClosed_sing := isOpen_range_coe.isClosed_compl
  chart := by
    intro x hx
    obtain ⟨p, rfl⟩ := notMem_compl_iff.1 hx
    obtain ⟨ε, hε, U, hU, hpU, himg, hinj, hsub, hiso⟩ := exists_sheet h p
    obtain ⟨V, hV, hdV⟩ := hdev p
    obtain ⟨ε₀, hε₀, f, hf, hfimg⟩ := h.smooth p
    obtain ⟨δ, hδ, hδUV⟩ := Metric.mem_nhds_iff.1
      (show (U ∩ V : Set (LiftedSpace h)) ∈ 𝓝 p from inter_mem (hU.mem_nhds hpU) hV)
    obtain ⟨r, hr, hrange⟩ := Metric.isOpen_iff.1 (isOpen_range_coe (h := h))
      (p : Completion (LiftedSpace h)) (mem_range_self p)
    set ρ := min (min δ r) (min (ε / 4) ε₀) with hρ
    have hρ0 : 0 < ρ := lt_min (lt_min hδ hr) (lt_min (by positivity) hε₀)
    have hρδ : ρ ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hρr : ρ ≤ r := (min_le_left _ _).trans (min_le_right _ _)
    have hρε : ρ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hρ₀ : ρ ≤ ε₀ := (min_le_right _ _).trans (min_le_right _ _)
    have hmem : ∀ q : LiftedSpace h, dist q p < ρ → q ∈ U ∧ q ∈ V :=
      fun q hq => hδUV (mem_ball.2 (hq.trans_le hρδ))
    have hbase : ∀ q : LiftedSpace h, dist q p < ρ → dist (base q) (base p) < ρ := fun q hq => by
      have := lipschitz_base.dist_le_mul q p
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans_lt hq
    have hdist : ∀ q q' : LiftedSpace h, dist q p < ρ → dist q' p < ρ →
        dist (dev q) (dev q') = dist q q' ∧ dist (base q) (base q') = dist q q' := fun q q' hq hq' => by
      have e : dist q q' = dist (base q) (base q') := by
        rw [dist_edist, edist_eq, hiso q (hmem q hq).1 q' (hmem q' hq').1 (by
          have := hbase q hq; have := hbase q' hq'
          show dist (base q) (base p) + dist (base p) (base q') < ε
          linarith [dist_comm (base q') (base p)])]
        exact (dist_edist _ _).symm
      exact ⟨(hdV q (hmem q hq).2 q' (hmem q' hq').2).trans e.symm, e.symm⟩
    refine ⟨ρ, hρ0, fun x hx => ?_, fun x hx x' hx' => ?_, ?_⟩
    · exact notMem_compl_iff.2 (hrange (ball_subset_ball hρr hx))
    · obtain ⟨q, rfl⟩ := hrange (ball_subset_ball hρr hx)
      obtain ⟨q', rfl⟩ := hrange (ball_subset_ball hρr hx')
      rw [mem_ball, Completion.dist_eq] at hx hx'
      rw [extend_coe hdev, extend_coe hdev, Completion.dist_eq]
      exact (hdist q q' hx hx').1
    · refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun u hu => ?_
      · obtain ⟨q, rfl⟩ := hrange (ball_subset_ball hρr hx)
        rw [mem_ball, Completion.dist_eq] at hx
        rw [mem_preimage, mem_ball, extend_coe hdev, extend_coe hdev,
          (hdist q p hx (by rwa [dist_self])).1]
        exact hx
      · have hlift : ∀ w ∈ ball (f (base p)) ρ, ∃ q : LiftedSpace h, dist q p < ρ ∧ f (base q) = w := by
          intro w hw
          obtain ⟨y, hy, rfl⟩ := (hfimg ▸ ball_subset_ball hρ₀ hw : w ∈ f '' ball (π p) ε₀)
          have hw' : dist y (π p) < ρ := by
            rw [← hf y hy _ (mem_ball_self hε₀)]
            exact hw
          obtain ⟨q, hqU, rfl⟩ := (himg ▸ mem_ball.2 (hw'.trans_le (hρε.trans (by linarith))) :
            y ∈ π '' U)
          refine ⟨q, ?_, rfl⟩
          have key : ∀ q' : LiftedSpace h, liftEDist π q' p = edist (base q') (base p) →
              dist q' p = dist (base q') (base p) := fun q' e => by
            rw [dist_edist, edist_eq, e, ← dist_edist]
          exact (key q (hiso q hqU p hpU (by rw [dist_self, add_zero]; linarith))).trans_lt hw'
        have : Nonempty (LiftedSpace h) := ⟨p⟩
        choose! φ hφ hφf using hlift
        obtain ⟨g, hg⟩ := UpperHalfSpace.exists_isometryEquiv_eqOn isOpen_ball ⟨f (base p), mem_ball_self hρ0⟩
          (φ := fun w => dev (φ w)) fun a ha b hb => by
            rw [(hdist _ _ (hφ a ha) (hφ b hb)).1, ← (hdist _ _ (hφ a ha) (hφ b hb)).2,
              ← hf _ (ball_subset_ball hρ₀ (hbase _ (hφ a ha))) _
                (ball_subset_ball hρ₀ (hbase _ (hφ b hb))), hφf a ha, hφf b hb]
        have hp : g (f (base p)) = dev p := by
          rw [← hg _ (mem_ball_self hρ0)]
          refine dist_eq_zero.1 ?_
          have hpp : dist p p < ρ := by rwa [dist_self]
          have hq := hφ _ (mem_ball_self hρ0 (x := f (base p)))
          rw [(hdist _ p hq hpp).1, ← (hdist _ p hq hpp).2,
            ← hf _ (ball_subset_ball hρ₀ (hbase _ hq)) (base p) (mem_ball_self hε₀)]
          exact dist_eq_zero.2 (hφf _ (mem_ball_self hρ0))
        rw [extend_coe hdev, mem_ball] at hu
        have hw : g.symm u ∈ ball (f (base p)) ρ := by
          rw [mem_ball, ← g.isometry.dist_eq, g.apply_symm_apply, hp]
          exact hu
        refine ⟨φ (g.symm u), ?_, ?_⟩
        · rw [mem_ball, Completion.dist_eq]
          exact hφ _ hw
        · rw [extend_coe hdev, hg _ hw, g.apply_symm_apply]

omit hdev

omit [CompleteSpace Y] in
/-- A short path of the covering space is a short path of the completion. -/
theorem exists_path_coe {r : ℝ≥0∞} {p q : E} (hlt : liftEDist π p q < r) :
    ∃ c' : Path (((↑) : LiftedSpace h → Completion (LiftedSpace h)) p)
      (((↑) : LiftedSpace h → Completion (LiftedSpace h)) q), eVariationOn c' univ < r := by
  obtain ⟨c, hc⟩ := iInf_lt_iff.1 (show ⨅ c : Path p q, eVariationOn (fun t => π (c t)) univ < r
    from hlt)
  refine ⟨{ toFun := fun t => ((↑) : LiftedSpace h → Completion (LiftedSpace h)) (c t)
            continuous_toFun := (Completion.continuous_coe _).comp c.continuous
            source' := by simp
            target' := by simp }, lt_of_le_of_lt ?_ hc⟩
  refine eVariationOn_univ_le_of_eventually_edist_le fun t => ?_
  obtain ⟨ρ, hρ, U, hU, htU, himg, -, -, hiso⟩ := exists_sheet h (c t)
  refine ⟨c ⁻¹' (U ∩ π ⁻¹' ball (π (c t)) (ρ / 2)), c.continuous.continuousAt.preimage_mem_nhds
    (inter_mem (hU.mem_nhds htU) (h.continuous.continuousAt.preimage_mem_nhds
      (ball_mem_nhds _ (by positivity)))), fun s hs s' hs' => le_of_eq ?_⟩
  have key : ∀ u v : LiftedSpace h, liftEDist π u v = edist (base u) (base v) →
      edist (u : Completion (LiftedSpace h)) v = edist (base u) (base v) := fun u v e => by
    rw [Completion.coe_isometry.edist_eq, edist_eq, e]
  refine key (c s) (c s') (hiso _ hs.1 _ hs'.1 ?_)
  have h1 : dist (π (c s)) (π (c t)) < ρ / 2 := hs.2
  have h2 : dist (π (c s')) (π (c t)) < ρ / 2 := hs'.2
  linarith [dist_comm (π (c s')) (π (c t))]

/-- If balls are hyperbolically convex, the completion is a length space. -/
theorem isLengthMetric (hloc : ∀ x : Completion (LiftedSpace h), ∃ r, HypConvex.IsHypBall x r) :
    HypConvex.IsLengthMetric (Completion (LiftedSpace h)) := by
  intro x y ε hε
  have key : ∀ (x : Completion (LiftedSpace h)) (η : ℝ), 0 < η → ∃ (p : LiftedSpace h)
      (c : Path x (p : Completion (LiftedSpace h))),
      dist x (p : Completion (LiftedSpace h)) ≤ η ∧
        eVariationOn c univ ≤ ENNReal.ofReal (dist x (p : Completion (LiftedSpace h))) := fun x η hη => by
    obtain ⟨r, hr⟩ := hloc x
    obtain ⟨p, hp⟩ := Metric.denseRange_iff.1 Completion.denseRange_coe x (min η r) (lt_min hη hr.pos)
    obtain ⟨c, hc, -⟩ := hr.segment x (mem_ball_self hr.pos) p
      (by rw [mem_ball, dist_comm]; exact hp.trans_le (min_le_right _ _))
    refine ⟨p, ⟨⟨fun t => c t, hc.continuousOn.comp_continuous continuous_subtype_val fun t => t.2⟩,
      by simp [hc.zero], by simp [hc.one]⟩, hp.le.trans (min_le_left _ _), iSup_le ?_⟩
    rintro ⟨n, u, hu, -⟩
    calc ∑ i ∈ Finset.range n, edist (c (u (i + 1))) (c (u i))
        = ∑ i ∈ Finset.range n,
            ENNReal.ofReal (((u (i + 1) : ℝ) - u i) * dist x (p : Completion (LiftedSpace h))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [edist_dist, hc.dist_eq _ (u (i + 1)).2 _ (u i).2,
            abs_of_nonneg (sub_nonneg.2 (show (u i : ℝ) ≤ u (i + 1) from hu i.le_succ))]
      _ = ENNReal.ofReal (((u n : ℝ) - u 0) * dist x (p : Completion (LiftedSpace h))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg
            (sub_nonneg.2 (show (u i : ℝ) ≤ u (i + 1) from hu i.le_succ)) dist_nonneg,
            ← Finset.sum_mul, Finset.sum_range_sub fun i => (u i : ℝ)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left dist_nonneg
          (by linarith [(u n).2.2, (u 0).2.1]))
  obtain ⟨p, a, hap, ha⟩ := key x (ε / 5) (by positivity)
  obtain ⟨q, b, hbq, hb⟩ := key y (ε / 5) (by positivity)
  have hlt : liftEDist π p q < ENNReal.ofReal (dist p q + ε / 5) := by
    rw [← edist_eq p q, edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg |>.2 (by linarith)
  obtain ⟨c', hc'⟩ := exists_path_coe (h := h) hlt
  set γ : Path x y := (a.trans c').trans b.symm with hγ
  refine ⟨γ.extend, γ.continuous_extend.continuousOn, γ.extend_zero, γ.extend_one, ?_⟩
  have hv : eVariationOn γ.extend (Icc 0 1) ≤ eVariationOn γ univ := by
    have e : eVariationOn γ.extend (Icc 0 1) ≤ eVariationOn (fun t : I => γ.extend t) univ := by
      have := eVariationOn.comp_eq_of_monotoneOn γ.extend (t := univ) (Subtype.val : I → ℝ)
        fun a _ b _ hab => hab
      rw [image_univ, Subtype.range_coe] at this
      exact this.symm.le
    simpa using e
  have hbs : eVariationOn b.symm univ ≤ eVariationOn b univ := by
    refine le_of_eq (Eq.trans ?_ (congrArg _ (image_univ_of_surjective
      (fun t => ⟨σ t, symm_symm t⟩))))
    exact eVariationOn.comp_eq_of_antitoneOn (b : I → _) σ (fun u _ v _ huv => symm_le_symm.2 huv)
  refine hv.trans ((Path.eVariationOn_trans_le _ _).trans ?_)
  refine (add_le_add ((Path.eVariationOn_trans_le _ _).trans
    (add_le_add ha hc'.le)) (hbs.trans hb)).trans ?_
  rw [← ENNReal.ofReal_add dist_nonneg (by positivity), ← ENNReal.ofReal_add (by positivity)
    dist_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 := dist_triangle4 (p : Completion (LiftedSpace h)) x y q
  rw [Completion.dist_eq, dist_comm (p : Completion (LiftedSpace h)) x] at h4
  linarith

end Hyperbolic.Branched.LiftedSpace
