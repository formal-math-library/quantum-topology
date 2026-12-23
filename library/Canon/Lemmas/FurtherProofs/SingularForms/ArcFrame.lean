/-
Parallel frames of adjoint bundles near the arc of a link with an arc.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.Covering.CodimensionTwo
import Canon.Lemmas.FurtherProofs.SingularForms.ArcChart
import Canon.Lemmas.FurtherProofs.SingularForms.FrameCircle

/-!
# Parallel frames near the arc

The holonomy of a model singular connection round the arc is `-1`, which acts trivially on the
adjoint bundle.  So the adjoint bundle has parallel frames near the inner points of the arc.

## Main results

* `FurtherProofs.InstantonKnot.exists_arcCircles`: circles with the holonomy `-1`.
* `FurtherProofs.InstantonKnot.exists_isAdjointFrameNear_arc`: the frames.
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Filter SingularInstanton Metric
open GaugeAnalysis.HopfFlat (radialForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}

/-- **The holonomy round the arc**: the inner points of the arc have coordinates in which small
circles about them have the holonomy `-1`. -/
theorem exists_arcCircles (hA : IsSingularModel Γ A) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) {O : Set ℍ[ℝ]}
    (hO : O ∈ 𝓝 (toQuaternion (Γ.arcCoe s))) :
    ∃ e : OpenPartialHomeomorph ℍ[ℝ] ((ℝ × ℝ) × ℂ), e.source ⊆ O ∧
      toQuaternion (Γ.arcCoe s) ∈ e.source ∧ e (toQuaternion (Γ.arcCoe s)) = ((s, 0), 0) ∧
      (∀ x ∈ e.source, x ≠ 0 ∧ (‖x‖⁻¹ • x ∈ Γ.singularSet ↔ (e x).2 = 0)) ∧
      ∃ δ > 0, ∀ ρ : ℝ, 0 < ρ → ρ < δ → ∃ c : ℝ → ℍ[ℝ], ContDiff ℝ ∞ c ∧ holonomyAround A c = -1 ∧
        ∀ τ, ‖c τ‖ = 1 ∧ c τ ∈ e.source ∧ e (c τ) = ((s, 0), ρ * Complex.exp (τ * Complex.I)) := by
  obtain ⟨-, -, ε, hε, -, hhol⟩ := hA
  set p := toQuaternion (Γ.arcCoe s)
  have hp1 : ‖p‖ = 1 := ArcLink.norm_arc s
  have hpε : p ∈ thickening ε Γ.singularSet :=
    self_subset_thickening hε _ (Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  obtain ⟨e, J, heO, hpe, hep, hsymm, hJre, hJ, hsing⟩ := exists_arcCoordinates Γ hs
    (inter_mem hO (isOpen_thickening.mem_nhds hpε))
  obtain ⟨δ, hδ, hδe⟩ : ∃ δ > 0, ∀ z : ℂ, ‖z‖ < δ → ((s, (0 : ℝ)), z) ∈ e.target := by
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1
      (e.open_target.mem_nhds (hep ▸ e.map_source hpe))
    exact ⟨δ, hδ, fun z hz => h (by
      rw [← ball_prod_same]
      exact ⟨mem_ball_self hδ, mem_ball_zero_iff.2 hz⟩)⟩
  have he {z : ℂ} (hz : ‖z‖ < δ) :
      p * NormedSpace.exp (J z) ∈ e.source ∧ e (p * NormedSpace.exp (J z)) = ((s, 0), z) := by
    have h1 := hsymm _ (hδe z hz)
    rw [add_zero, one_smul] at h1
    exact ⟨h1 ▸ e.map_target (hδe z hz), h1 ▸ e.right_inv (hδe z hz)⟩
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : ℍ[ℝ] → ℍ[ℝ]) :=
    contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  have hexp1 (z : ℂ) : ‖p * NormedSpace.exp (J z)‖ = 1 := by
    rw [norm_mul, hp1, one_mul, Quaternion.norm_exp, hJre, NormedSpace.exp_zero, norm_one]
  refine ⟨e, fun x hx => (heO hx).1, hpe, hep, hsing, δ, hδ, fun ρ hρ hρδ =>
    ⟨fun τ => p * NormedSpace.exp (J (ρ * Complex.exp (τ * Complex.I))), contDiff_const.mul
      (hexp.comp (J.contDiff.comp (contDiff_const.mul
        ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)))), ?_, fun τ =>
          ⟨hexp1 _, he ?_⟩⟩⟩
  · -- a disc which meets the arc at its centre
    set l := Complex.orthonormalBasisOneI.repr.symm
    set d : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun y => p * NormedSpace.exp (J (ρ * l y))
    have hd : ContDiff ℝ ∞ d := contDiff_const.mul (hexp.comp (J.contDiff.comp
      (contDiff_const.mul l.toContinuousLinearEquiv.contDiff)))
    have hdc (τ : ℝ) : d !₂[Real.cos τ, Real.sin τ] =
        p * NormedSpace.exp (J (ρ * Complex.exp (τ * Complex.I))) := by
      simp only [d, l, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.exp_mul_I]
      simp
    have hdn {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ closedBall 0 1) : ‖ρ * l y‖ < δ := by
      rw [norm_mul, l.norm_map, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.1 hy)).trans_lt hρδ
    have hd' (y) : fderiv ℝ d 0 y = p * J (ρ * l y) := by
      have h1 : HasFDerivAt (fun y => J (ρ * l y))
          (J.comp ((ρ : ℂ) • l.toContinuousLinearEquiv.toContinuousLinearMap)) 0 :=
        J.hasFDerivAt.comp 0 (l.toContinuousLinearEquiv.hasFDerivAt.const_mul (ρ : ℂ))
      have h2 : HasFDerivAt (fun y => NormedSpace.exp (J (ρ * l y))) _ 0 :=
        HasFDerivAt.comp (g := NormedSpace.exp) (f := fun y => J (ρ * l y)) 0
          (by simpa using hasFDerivAt_exp_zero) h1
      rw [(h2.const_mul p).fderiv]
      rfl
    have h := (hhol d hd (fun y hy => ⟨hexp1 _, (heO (he (hdn hy)).1).2, fun hy0 hyS => hy0 ?_⟩)).2
      s hs (by simp [d, p]) ?_
    · rwa [funext hdc] at h
    · have h1 := (hsing _ (he (hdn hy)).1).2
      rw [hexp1, inv_one, one_smul, (he (hdn hy)).2] at h1
      simpa [hρ.ne'] using h1.1 hyS
    · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
      rw [Fin.sum_univ_three] at hg
      obtain ⟨h2, h01⟩ := hJ (g 2)
        (ρ * l (g 0 • EuclideanSpace.single 0 1 + g 1 • EuclideanSpace.single 1 1)) (by
          rw [← hd', map_add, map_smul, map_smul, add_comm]
          exact hg)
      have h3 := l.map_eq_zero_iff.1
        ((mul_eq_zero.1 h01).resolve_left (Complex.ofReal_ne_zero.2 hρ.ne'))
      have h4 : g 0 = 0 := by simpa using congrArg (fun y => y.ofLp 0) h3
      have h5 : g 1 = 0 := by simpa using congrArg (fun y => y.ofLp 1) h3
      exact Fin.forall_fin_succ.2 ⟨h4, Fin.forall_fin_two.2 ⟨h5, h2⟩⟩
  · rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]

/-- **Frames near the arc.** -/
theorem exists_isAdjointFrameNear_arc (hA : IsSingularModel Γ A) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ r, IsAdjointFrameNear (radialForm A) id {x | ‖x‖⁻¹ • x ∈ Γ.complement} r
      (toQuaternion (Γ.arcCoe s)) := by
  obtain ⟨hAs, hre, ε, hε, hflat, -⟩ := id hA
  set p := toQuaternion (Γ.arcCoe s)
  set D := {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ Γ.complement}
  have hp1 : ‖p‖ = 1 := ArcLink.norm_arc s
  have hN {x : ℍ[ℝ]} (hx : x ≠ 0) : ContinuousAt (fun x : ℍ[ℝ] => ‖x‖⁻¹ • x) x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id
  have hV {U : Set ℍ[ℝ]} (hU : IsOpen U) : IsOpen {x : ℍ[ℝ] | x ≠ 0 ∧ ‖x‖⁻¹ • x ∈ U} :=
    isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [isOpen_ne.mem_nhds hx.1, (hN hx.1).eventually (hU.mem_nhds hx.2)]
        with z h1 h2 using ⟨h1, h2⟩
  have hD (x : ℍ[ℝ]) : x ∈ D ↔ x ≠ 0 ∧ ‖x‖⁻¹ • x ∉ Γ.singularSet :=
    and_congr_left' ⟨fun h h0 => by simp [h0] at h, fun h => norm_smul_inv_norm h⟩
  have hDo : IsOpen D := by
    rw [show D = _ from Set.ext hD]
    exact hV Γ.isClosed_singularSet.isOpen_compl
  have hp : p ≠ 0 ∧ ‖p‖⁻¹ • p ∈ thickening ε Γ.singularSet := by
    rw [hp1, inv_one, one_smul]
    exact ⟨fun h => by simp [h] at hp1,
      self_subset_thickening hε _ (Or.inr ⟨s, Ioo_subset_Icc_self hs, rfl⟩)⟩
  obtain ⟨e, heO, hpe, hep, hsing, δ, hδ, hδc⟩ := exists_arcCircles hA hs
    ((hV isOpen_thickening).mem_nhds hp)
  have hDe {x} (hx : x ∈ e.source) : x ∈ D ↔ (e x).2 ≠ 0 := by
    rw [hD, (hsing x hx).2, and_iff_right (hsing x hx).1]
  obtain ⟨r, hr⟩ := exists_frame_of_codimension_two (D := D) (e := e) (y := p)
    (P := IsAdjointFrameNear (radialForm A) id D) (fun r x h => eventually_eventually_nhds.2 h)
    (fun r r' x h hr => by
      filter_upwards [h, (eventually_nhdsWithin_iff.1 hr).eventually_nhds] with z h1 h2 hz
      refine (h1 hz).congr ?_
      filter_upwards [h2, hDo.mem_nhds hz] with w h3 h4 using h3 h4)
    (fun r x g h => h.mono fun z hz hzD => (hz hzD).mul_const g) hpe (by rw [hep])
    (fun x hx => mem_closure_iff_nhds.2 fun U hU => by
      have h1 : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
        inter_mem (e.open_target.mem_nhds (e.map_source hx))
          ((e.symm.continuousAt (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
      obtain ⟨q, hq, hqt, hqU⟩ :=
        (dense_univ.prod (dense_compl_singleton (0 : ℂ))).inter_nhds_nonempty h1
      exact ⟨e.symm q, hqU, (hDe (e.map_target hqt)).2 (by rw [e.right_inv hqt]; exact hq.2)⟩)
    (fun z hz hz0 r r' hr hr' => by
      have hzD := (hDe hz).2 hz0
      obtain ⟨k, hk⟩ := (hr.self_of_nhds hzD).exists_eventually_eq_mul (hr'.self_of_nhds hzD)
        continuousAt_id
      exact ⟨k, hk.filter_mono nhdsWithin_le_nhds⟩)
    (fun z hz hz0 => by
      have hzD := (hDe hz).2 hz0
      obtain ⟨r, hr⟩ := exists_isAdjointFrame_radialForm (A := A) (p := id) (x := z)
        (V := Γ.complement ∩ thickening ε Γ.singularSet) (by
          rw [show {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ Γ.complement ∩ thickening ε Γ.singularSet} =
            D ∩ {x | x ≠ 0 ∧ ‖x‖⁻¹ • x ∈ thickening ε Γ.singularSet} from Set.ext fun y =>
              ⟨fun h => ⟨h.1, ((hD y).1 h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩]
          exact hDo.inter (hV isOpen_thickening))
        (fun a => (hAs a).mono fun y hy => hy.1) (fun a y hy => hre a y hy.1) hflat
        continuousAt_id (heO hz).1 ⟨hzD, (heO hz).2⟩
      exact ⟨r, (hr.eventually continuous_id).mono fun _ h _ => h⟩)
    (fun η hη => by
      obtain ⟨ρ, hρ, hρη, hρδ⟩ : ∃ ρ, 0 < ρ ∧ ρ < η ∧ ρ < δ :=
        ⟨min η δ / 2, by positivity, by linarith [min_le_left η δ, lt_min hη hδ],
          by linarith [min_le_right η δ, lt_min hη hδ]⟩
      obtain ⟨c, hc, hol, hce⟩ := hδc ρ hρ hρδ
      have hsymm (τ : ℝ) : e.symm ((s, 0), ρ * Complex.exp (τ * Complex.I)) = c τ := by
        rw [← (hce τ).2.2, e.left_inv (hce τ).2.1]
      have hcD (τ : ℝ) : c τ ∈ D := (hDe (hce τ).2.1).2 (by
        rw [(hce τ).2.2]
        exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _))
      refine ⟨(s, 0), ρ, by rwa [hep, sub_self, norm_zero], hρ, hρη,
        fun τ => ⟨(hce τ).2.2 ▸ e.map_source (hce τ).2.1, hsymm τ ▸ hcD τ⟩, fun R hR => ?_⟩
      have hRc (τ : ℝ) : IsAdjointFrame (radialForm A) c R τ := by
        obtain ⟨r, hr, hrR⟩ := hR τ
        rw [hsymm] at hr
        refine ((hr.self_of_nhds (hcD τ)).comp (f := c) hc.continuous.continuousAt).congr
          (hrR.mono fun σ hσ => ?_)
        rw [hσ, hsymm]
      refine Subtype.ext (LinearIsometryEquiv.ext fun q => ?_)
      have h := IsAdjointFrame.apply_mul_two_pi_radialForm hc (fun τ => (hce τ).1) (fun τ => ?_)
        hRc 1 q
      · simpa [hol] using h
      · rw [← hsymm, ← hsymm]
        push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one])
  refine ⟨r, ?_⟩
  filter_upwards [hr, e.open_source.mem_nhds hpe] with z h1 h2 h3
  exact (h1 ((hDe h2).1 h3)).self_of_nhds h3

end FurtherProofs.InstantonKnot
