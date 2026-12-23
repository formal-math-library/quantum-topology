import Canon.Bridge.Proofs.Heegaard.CappedPants
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.SideTransport

/-!
# The disc of a circle

The points of the level which flow back to a saddle bound the unstable disc of the saddle: a
small disc of its unstable plane, carried out along the trajectories.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.LowerFlow.exists_disc_circle`
-/

open Set Function Filter Metric PoleDegree EulerVect FloerTheory.NegativeDefinite

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinClass.LowerFlow

open _root_.FloerAnalysis.SpinClass _root_.FloerAnalysis.SpinClass.LowerFlow

open FurtherProofs.DInvariant

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g) {i : Fin g}

omit [T2Space M] in
/-- The map of a small disc of the unstable plane. -/
theorem exists_planeDisc {R : ℝ} (hR : F.IsRadius i R) :
    ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) F.below ∧
      ∀ θ, D (rim θ) = F.cyl i R (0, θ) := by
  have hball : ∀ v ∈ closedBall (0 : ℂ) 1, !₂[0, R * v.re, R * v.im] ∈ ball (0 : R3) (3 * R) := by
    intro v hv
    rw [mem_closedBall_zero_iff] at hv
    have h2 : v.re * v.re + v.im * v.im ≤ 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact pow_le_one₀ (norm_nonneg v) hv
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ?_ (show R < 3 * R by linarith [hR.1])
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hR.1.le]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg R)]
  refine ⟨fun v => (F.e i).symm !₂[0, R * v.re, R * v.im], ?_,
    fun v hv => (hR.2 _ (hball v hv)).2.le, fun θ => ?_⟩
  · exact (F.e i).continuousOn_symm.comp (f := fun v : ℂ => !₂[0, R * v.re, R * v.im])
      (by fun_prop) fun v hv => (hR.2 _ (hball v hv)).1
  · simp [rim, cyl, cylPoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **A circle bounds a disc of the handlebody.** -/
theorem exists_disc_circle (hC : IsCompact (F.circle i)) {e : Circle → M}
    (he : Topology.IsEmbedding e) (hr : range e = F.circle i) :
    ∃ D : ℂ → M, ContinuousOn D (closedBall 0 1) ∧ MapsTo D (closedBall 0 1) F.below ∧
      ∀ θ, D (rim θ) = e (Circle.exp θ) := by
  classical
  have hne : (F.circle i).Nonempty := hr ▸ range_nonempty e
  obtain ⟨R, hR⟩ := F.exists_isRadius i
  obtain ⟨D₀, hD₀, hD₀K, hD₀r⟩ := F.exists_planeDisc hR
  have hcr : ∀ θ, F.cyl i R (0, θ) ∈ F.crossing := equator_mem_crossing hR hC hne
  have hcy : Continuous fun θ : ℝ => F.cyl i R (0, θ) := continuous_iff_continuousAt.2 fun θ =>
    (continuousAt_cyl hR (p := (0, θ)) (by simp [hR.1.le])).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hper : Periodic (fun θ : ℝ => F.cyl i R (0, θ)) (2 * π) := fun θ => by
    simp only [cyl, cylPoint_add_two_pi]
  have hb : ∀ θ, F.cyl i R (0, θ) ∈ F.below := fun θ => (hR.2 _ (mem_ball_zero_iff.2
    (norm_cylPoint_lt hR (by simp [hR.1.le]) θ))).2.le
  obtain ⟨D, hD, hDK, hDr⟩ := exists_disc_of_homotopy (c := fun τ θ =>
      F.Θ (max 0 (min 1 τ) * F.time (F.cyl i R (0, θ))) (F.cyl i R (0, θ))) hD₀ hD₀K
    (F.continuous_flow.comp ((((continuous_const.max (continuous_const.min continuous_fst)).mul
      (F.continuousOn_time.comp_continuous (hcy.comp continuous_snd) fun q => hcr q.2))).prodMk
        (hcy.comp continuous_snd)))
    (fun τ θ => by simp only [show F.cyl i R (0, θ + 2 * π) = F.cyl i R (0, θ) from hper θ])
    (fun τ hτ θ => by
      have hm := (F.strictMono_flow (F.ne_zero_of_crossing (hcr θ))).monotone
        (mul_le_of_le_one_left (F.time_nonneg (hb θ) (hcr θ))
          (max_le zero_le_one (min_le_left 1 τ)))
      exact hm.trans (le_of_eq (F.exit_mem_level (hcr θ))))
    (fun θ => by simp [hD₀r, F.flow_zero])
  have hD1 : ∀ θ, D (rim θ) = F.annulus i R (0, θ) := fun θ => by
    rw [hDr]
    norm_num [annulus, exit]
  -- any parametrisation
  have hmem : ∀ u : Circle, (u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by simp [Circle.norm_coe]
  have hrim : ∀ θ, rim θ = (Circle.exp θ : ℂ) := fun θ => by simp [rim, Circle.coe_exp]
  set E : Circle → M := fun u => D u with hE
  have hEexp : ∀ θ, E (Circle.exp θ) = F.annulus i R (0, θ) := fun θ => by
    show D (Circle.exp θ : ℂ) = _
    rw [← hrim]
    exact hD1 θ
  have hEe : Topology.IsEmbedding E := by
    have hc : Continuous E := hD.comp_continuous
      (f := fun u : Circle => (u : ℂ)) continuous_subtype_val hmem
    refine (hc.isClosedEmbedding fun u u' huu => ?_).isEmbedding
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective u'
    have h := equator_injective hR (i := i) ((hEexp θ).symm.trans (huu.trans (hEexp θ')))
    have h1 := congrArg (fun v : R3 => v 1) h
    have h2 := congrArg (fun v : R3 => v 2) h
    simp [cylPoint, hR.1.ne'] at h1 h2
    exact Circle.coe_injective (Complex.ext (by simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      using h1) (by simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using h2))
  have hEr : range E = F.circle i := by
    ext q
    rw [mem_circle_iff hR hC hne, mem_range]
    refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨θ, hθ⟩ => ⟨Circle.exp θ, (hEexp θ).trans hθ⟩⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨θ, (hEexp θ).symm.trans hu⟩
  obtain ⟨D', hD', hD'K, hD'r⟩ := Bridge.BoundsSingularDisc.of_disc (T := F.below) hEe hEr
    (F := fun z : closedBall (0 : ℂ) 1 => D z) hD.domRestrict (fun z => hDK z.2)
    (fun z u hz => congrArg D hz) e he hr
  refine ⟨fun v => if hv : v ∈ closedBall (0 : ℂ) 1 then D' ⟨v, hv⟩
    else D' ⟨0, mem_closedBall_self zero_le_one⟩, ?_, fun v hv => ?_, fun θ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hD'.congr fun z => by simp only [domRestrict_apply, dif_pos z.2, Subtype.coe_eta]
  · simp only [dif_pos hv]
    exact hD'K _
  · rw [hrim]
    simp only [dif_pos (hmem _)]
    exact hD'r _ _ rfl

end FurtherProofs.DInvariant.FloerAnalysis.SpinClass.LowerFlow

end
