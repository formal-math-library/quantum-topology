/-
The energy of anti-self-dual connections lost at a point is a multiple of 8π².
-/
import Canon.Gauge.MatrixBundle.FourManifold
import Canon.Lemmas.Gauge.ChartBridge.Density
import Canon.Lemmas.Gauge.EnergyQuantization.GaugeMap
import Canon.Lemmas.Gauge.MatrixBundle.BallTrivialisation

/-!
# The mass of a bubble

Let anti-self-dual connections on an `SU(2)`-bundle over a compact oriented Riemannian
four-manifold converge smoothly off finitely many points to an anti-self-dual connection on a
second bundle.  Over a coordinate ball round one of the points both bundles are trivial, the
connections become forms on the ball whose energy density is that of `tr (F ∧ F)`, and the forms
converge on the punctured ball up to maps to `SU(2)`; so the energy lost at the point is in
`8π² ℤ`.

## Main results

* `Gauge.EnergyQuantization.exists_int_bubbleMass`: the theorem.
-/

open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator Real
open Gauge.CurvatureEstimates (Space basisVec pd)
open Gauge.ChartBridge

set_option maxSynthPendingDepth 3

noncomputable section

universe w w'

namespace Gauge.EnergyQuantization

/-- The density of `τ (F ∧ F)` of a smooth form is continuous. -/
theorem continuousOn_pontryagin {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] (τ : 𝔹 →L[ℝ] ℝ)
    {U : Set (Space 4)} (hU : IsOpen U) {a : Fin 4 → Space 4 → 𝔹}
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) : ContinuousOn (pontryagin τ a) U := by
  have hd : ∀ i j, ContinuousOn (fun x => pd i (a j) x) U := fun i j =>
    (contDiffOn_pd (n := 0) hU ((ha j).of_le (by simp)) i).continuousOn
  have hF : ∀ i j, ContinuousOn (formCurv a i j) U := fun i j =>
    ((hd i j).sub (hd j i)).add (((ha i).continuousOn.mul (ha j).continuousOn).sub
      ((ha j).continuousOn.mul (ha i).continuousOn))
  have hT : ∀ i j k l, ContinuousOn (fun x => τ (formCurv a i j x * formCurv a k l x)) U :=
    fun i j k l => τ.continuous.comp_continuousOn ((hF i j).mul (hF k l))
  refine ContinuousOn.congr ?_ fun x _ => (show pontryagin τ a x =
    1 / 4 * alt4 (fun i j k l => τ (formCurv a i j x * formCurv a k l x)) from rfl)
  simp only [alt4, alt3]
  fun_prop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
  {P' : MatrixBundle.{w'} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
    (fun x : M => TangentSpace (𝓡 4) x))
  (o : Manifold.Orientation (𝓡 4) M)

/-- **The energy lost at a point is a multiple of `8π²`.**  If anti-self-dual connections converge
smoothly off the finite set `S` to an anti-self-dual connection, then for every cut-off near a
point `s`, whether in `S` or not, a limit of the differences of their energies is in `8π² ℤ`. -/
theorem exists_int_bubbleMass {S : Finset M} (Φ : ℕ → MatrixBundle.IsomorphismOn P' P (S : Set M)ᶜ)
    (A : ℕ → P.Connection) (A' : P'.Connection) (hA : ∀ n, (A n).IsAntiSelfDual g o)
    (hA' : A'.IsAntiSelfDual g o) (hconv : MatrixBundle.IsomorphismOn.ConvergesSmoothly Φ A A')
    (s : M) :
    ∃ W ∈ 𝓝 s, ∀ χ : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ → tsupport χ ⊆ W → χ =ᶠ[𝓝 s] 1 → ∀ L,
      Tendsto (fun n => ∫ x, χ x * ((A n).curvatureDensity g x - A'.curvatureDensity g x)
        ∂(Riemannian.volumeMeasure g)) atTop (𝓝 L) → ∃ m : ℤ, L = 8 * π ^ 2 * m := by
  obtain ⟨e, R₁, hR₁, he, hse, hes, hR₁t, -, hpos⟩ := exists_oriented_chart g o s
  have he0 : e.symm 0 = s := by rw [← hes, e.left_inv hse]
  -- a ball that contains no other point of the set
  have hne : e.symm ⁻¹' ((S : Set M) \ {s})ᶜ ∈ 𝓝 (0 : Space 4) :=
    (e.continuousAt_symm (hR₁t (mem_closedBall_self hR₁.le))).preimage_mem_nhds
      (((S.finite_toSet.subset sdiff_subset).isClosed).isOpen_compl.mem_nhds
        (by rw [he0]; exact fun h => h.2 rfl))
  obtain ⟨R, hR, hRsub⟩ := nhds_basis_closedBall.mem_iff.1
    (inter_mem (closedBall_mem_nhds (0 : Space 4) hR₁) hne)
  have hRt : closedBall (0 : Space 4) R ⊆ e.target := fun z hz => hR₁t (hRsub hz).1
  set B := ball (0 : Space 4) R
  have hBt : B ⊆ e.target := ball_subset_closedBall.trans hRt
  set U := e.source ∩ e ⁻¹' B
  have hU : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hBU : B ⊆ e.target ∩ e.symm ⁻¹' U := fun z hz =>
    ⟨hBt hz, e.map_target (hBt hz), show e (e.symm z) ∈ B by rwa [e.right_inv (hBt hz)]⟩
  obtain ⟨σ, hσ⟩ := MatrixBundle.exists_isLocalGauge_ball P he hR hRt
  obtain ⟨σ', hσ'⟩ := MatrixBundle.exists_isLocalGauge_ball P' he hR hRt
  set a := fun n => coordGaugedForm (A n) σ e
  set b := coordGaugedForm A' σ' e
  have ha : ∀ n i, ContDiffOn ℝ ∞ (a n i) B := fun n i =>
    (contDiffOn_coordGaugedForm (fun _ => mem_unitary) he (A n) hU hσ i).mono hBU
  have hb : ∀ i, ContDiffOn ℝ ∞ (b i) B := fun i =>
    (contDiffOn_coordGaugedForm (fun _ => mem_unitary) he A' hU hσ' i).mono hBU
  have hO : IsOpen ((S : Set M)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  have hpunct : B \ {0} ⊆ e.target ∩ e.symm ⁻¹' (U ∩ (S : Set M)ᶜ) := fun z hz =>
    ⟨hBt hz.1, (hBU hz.1).2, fun hzS => hz.2 <| by
      have hzs : e.symm z = s :=
        by_contra fun h => (hRsub (ball_subset_closedBall hz.1)).2 ⟨hzS, h⟩
      rw [mem_singleton_iff, ← e.right_inv (hBt hz.1), hzs, hes]⟩
  refine ⟨U, hU.mem_nhds ⟨hse, show e s ∈ B by rw [hes]; exact mem_ball_self hR⟩,
    fun χ hχ hχU hone L hL => ?_⟩
  -- the cut-off in coordinates
  set K := e '' tsupport χ
  have hK : IsCompact K := (isClosed_tsupport χ).isCompact.image_of_continuousOn
    (e.continuousOn.mono fun x hx => (hχU hx).1)
  have hKB : K ⊆ B := image_subset_iff.2 fun x hx => (hχU hx).2
  set η : Space 4 → ℝ := B.indicator (χ ∘ e.symm)
  have hηK : ∀ z, z ∉ K → η z = 0 := fun z hz => by
    by_cases hzB : z ∈ B
    · rw [show η z = χ (e.symm z) from indicator_of_mem hzB _]
      exact image_eq_zero_of_notMem_tsupport fun h => hz ⟨_, h, e.right_inv (hBt hzB)⟩
    · exact indicator_of_notMem (s := B) hzB _
  have hηt : tsupport η ⊆ K :=
    closure_minimal (Function.support_subset_iff'.2 hηK) hK.isClosed
  have hηs : ContDiff ℝ ∞ η := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hzB : z ∈ B
    · refine (contMDiffAt_iff_contDiffAt.1
        (hχ.contMDiffAt.comp z (he.contMDiffAt_symm (hBt hzB)))).congr_of_eventuallyEq ?_
      exact eventually_of_mem (isOpen_ball.mem_nhds hzB) fun w hw => indicator_of_mem hw _
    · exact contDiffAt_const.congr_of_eventuallyEq
        (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun h => hzB (hKB h)) hηK)
  have hηc : HasCompactSupport η := hK.of_isClosed_subset (isClosed_tsupport η) hηt
  have hη1 : ∀ z ∈ ({0} : Set (Space 4)), η =ᶠ[𝓝 z] fun _ => 1 := by
    rintro z rfl
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR),
      (e.continuousAt_symm (hBt (mem_ball_self hR))).eventually (he0.symm ▸ hone)] with w hw hw'
    rw [show η w = χ (e.symm w) from indicator_of_mem hw _]
    exact hw'
  have hdη : tsupport (fderiv ℝ η) ⊆ B \ {0} := fun z hz =>
    ⟨hKB (hηt (tsupport_fderiv_subset ℝ hz)), fun h => notMem_tsupport_iff_eventuallyEq.2
      ((hη1 z h).eventuallyEq_nhds.mono fun y hy => by simp [hy.fderiv_eq]) hz⟩
  -- the maps to the group
  set u := fun n z => gaugeMap (Φ n) σ σ' (e.symm z)
  have hu : ∀ n, ContDiffOn ℝ ∞ (u n) (B \ {0}) := fun n z hz =>
    (contDiffAt_gaugeMap he hU hO (Φ n) hσ hσ' (hpunct hz).1 (hpunct hz).2).contDiffWithinAt
  have huG : ∀ n, ∀ z ∈ B \ {0}, u n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := fun n z hz =>
    gaugeMap_mem (Φ n) hσ hσ' (hpunct hz).2
  have hKd : IsCompact (tsupport (fderiv ℝ η)) :=
    hK.of_isClosed_subset (isClosed_tsupport _) ((tsupport_fderiv_subset ℝ).trans hηt)
  have hlim := fun i => tendstoUniformlyOn_gaugeAct_gaugeMap he hU hO hconv hσ hσ' hKd
    (hdη.trans hpunct) i
  obtain ⟨k, hk⟩ := exists_tendsto_setIntegral_pontryagin isOpen_ball isClosed_singleton ha hb hu
    huG hηs hηc (hηt.trans hKB) hη1 (fun i => (hlim i).1) fun i => (hlim i).2
  -- the energy in coordinates
  have hdensA : ∀ n, ∀ z ∈ B, √(gram g e z).det * (A n).curvatureDensity g (e.symm z) =
      pontryagin traceRe (a n) z := fun n z hz =>
    sqrt_det_gram_mul_curvatureDensity g o he (hA n) hU hσ
      (hpos z (hRsub (ball_subset_closedBall hz)).1) (hBt hz) (hBU hz).2
  have hdensA' : ∀ z ∈ B, √(gram g e z).det * A'.curvatureDensity g (e.symm z) =
      pontryagin traceRe b z := fun z hz =>
    sqrt_det_gram_mul_curvatureDensity g o he hA' hU hσ'
      (hpos z (hRsub (ball_subset_closedBall hz)).1) (hBt hz) (hBU hz).2
  have hint : ∀ n, ∫ x, χ x * ((A n).curvatureDensity g x - A'.curvatureDensity g x)
      ∂(Riemannian.volumeMeasure g) = (∫ z in B, η z * pontryagin traceRe (a n) z) -
        ∫ z in B, η z * pontryagin traceRe b z := fun n => by
    set f := fun x => χ x * ((A n).curvatureDensity g x - A'.curvatureDensity g x)
    have hfU : ∀ x, x ∉ tsupport χ → f x = 0 := fun x hx => by
      simp [f, image_eq_zero_of_notMem_tsupport hx]
    have hρ : ContinuousOn (fun z => √(gram g e z).det) B :=
      (contDiffOn_inv_gram g o (fun z hz => hpos z (hRsub (ball_subset_closedBall hz)).1)
        fun p q => (he.contDiffOn_gram g p q).mono hBt).2.continuousOn
    have hρ0 : ∀ z ∈ B, √(gram g e z).det ≠ 0 := fun z hz =>
      (Real.sqrt_pos.2 ((hpos z (hRsub (ball_subset_closedBall hz)).1).det_gram_pos g o)).ne'
    have hcont : ContinuousOn (fun z => η z *
        ((pontryagin traceRe (a n) z - pontryagin traceRe b z) / √(gram g e z).det)) B :=
      hηs.continuous.continuousOn.mul
        (((continuousOn_pontryagin traceRe isOpen_ball (ha n)).sub
          (continuousOn_pontryagin traceRe isOpen_ball hb)).div hρ hρ0)
    have hfB : ∀ z ∈ B, √(gram g e z).det * f (e.symm z) =
        η z * pontryagin traceRe (a n) z - η z * pontryagin traceRe b z := fun z hz => by
      rw [← hdensA n z hz, ← hdensA' z hz, show η z = χ (e.symm z) from indicator_of_mem hz _]
      simp only [f]
      ring
    have hf : Continuous f := continuous_iff_continuousAt.2 fun x => by
      by_cases hx : x ∈ U
      · refine ((hcont.continuousAt (isOpen_ball.mem_nhds hx.2)).comp
          (e.continuousAt hx.1)).congr ?_
        filter_upwards [hU.mem_nhds hx] with y hy
        have h := hfB (e y) hy.2
        rw [e.left_inv hy.1] at h
        rw [Function.comp_apply, ← mul_div_assoc, mul_sub, ← h,
          mul_div_cancel_left₀ _ (hρ0 _ hy.2)]
      · refine continuousAt_const.congr (eventually_of_mem
          ((isClosed_tsupport χ).isOpen_compl.mem_nhds fun h => hx (hχU h))
          fun y hy => (hfU y hy).symm)
    rw [integral_of_support_subset g he hf.aestronglyMeasurable
      fun x hx => (hχU (by_contra fun h => hx (hfU x h))).1]
    simp only [smul_eq_mul]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hBt ?_,
      ← integral_sub ?_ ?_]
    · exact setIntegral_congr_fun measurableSet_ball hfB
    · exact integrableOn_of_eq_zero isOpen_ball hK hKB (hηs.continuous.continuousOn.mul
        (continuousOn_pontryagin traceRe isOpen_ball (ha n))) fun z _ hz => by simp [hηK z hz]
    · exact integrableOn_of_eq_zero isOpen_ball hK hKB (hηs.continuous.continuousOn.mul
        (continuousOn_pontryagin traceRe isOpen_ball hb)) fun z _ hz => by simp [hηK z hz]
    · rintro z ⟨hzt, hzB⟩
      rw [hfU _ fun h => hzB (hKB ⟨_, h, e.right_inv hzt⟩), mul_zero]
  exact exists_int_eq_of_tendsto (hL.congr hint) hk

end Gauge.EnergyQuantization

end
