/-
The projective plane is rigid near the circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.FlatConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeCoord
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LatitudeStability
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.PlaneCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TermSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeCore
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Rigid

/-!
# The projective plane is rigid

The projective plane has metrics and connections which are flat in a thin tube about a circle of
latitude.  With the term of the circles parallel to it, every approximate solution of the equation
of anti-self-duality is near such a connection.

## Main results

* `FurtherProofs.InstantonKnot.IsFrozen.curvature_latitudeConnection`: the connection is flat near
  the circle.
* `FurtherProofs.InstantonKnot.exists_isRigid_latitude`: the approximate solutions.
-/

open scoped Manifold Topology
open Set Manifold MeasureTheory Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {t R : ℝ} {G : latitudeFrame.Stretch}

/-- **The connection is flat near the circle.** -/
theorem IsFrozen.curvature_latitudeConnection (hG : IsFrozen t R G) (ht : t ∈ Ioo 0 1)
    (hR : R ∈ Ioo 0 (1 / 32))
    (U : FlatTube (latitudeFrame.stretch G) Real.pi √(latitudeScale t) (-1) (2 * R))
    (hU : U.gauge = (none : latitudeCover.Index)) (hU' : U.map = latitudeMap t)
    {x : ProjectivePlane} (hx : x ∈ U.core (R / 4)) (i j : Fin 4) :
    (latitudeBundle.stretch G).curvature (latitudeConnection G t R) i j x = 0 := by
  obtain ⟨v, hv, rfl⟩ := hx
  have hv' : ‖v.2‖ ≤ R / 4 := hv
  have h0 := hR.1
  have h1 := hR.2
  have hl : 0 < latitudeScale t := mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2)
  refine U.curvature_eq_zero (Real.sqrt_pos.2 hl).ne'
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), by linarith⟩ (isConnection_latitudeConnection ht hR)
    (b := fun i => (√(latitudeScale t))⁻¹ * ![t, 0, 0, 0] i) (q := ⟨0, 1, 0, 0⟩) ?_ i j
  have h2 : ∀ᶠ w in 𝓝 v, ‖w.2‖ < R / 2 :=
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by linarith)
  filter_upwards [h2] with w hw hw' i
  have h3 : ‖w.2‖ < 1 / 8 := by linarith
  have h4 : U.map w ∈ latitudeTube t (R / 2) := by
    rw [hU']
    exact ⟨latitudeMap_mem_source ht h3 w.1,
      (congrArg norm (latitudeCoord_latitudeMap ht h3 w.1)).trans_le hw.le⟩
  have h5 := hG.potential_add_latitudeConnection ht hR h4 i
  rw [← hU] at h5
  exact h5

/-- **The projective plane is rigid**: for the term of the circles parallel to a circle of latitude,
every approximate solution is near the connection which is flat near this circle. -/
theorem exists_isRigid_latitude [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane] :
    ∃ R₀ > 0, ∃ η > 0, ∃ C : ℝ, ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo 0 1,
    ∀ G : latitudeFrame.Stretch, IsFrozen t R G →
    ∀ U : FlatTube (latitudeFrame.stretch G) Real.pi √(latitudeScale t) (-1) (2 * R),
      U.gauge = (none : latitudeCover.Index) → U.map = latitudeMap t →
      ∀ r ∈ Ioc 0 (Real.sin (Real.pi * t) / 2),
        U.IsRigid (latitudeBundle.stretch G) (U.circleTerm (latitudeBundle.stretch G) R r)
          (latitudeConnection G t R) (R / 4) η C := by
  obtain ⟨R₁, hR₁, η, hη, C, hC⟩ := exists_gaugeTransform_near_latitude
  obtain ⟨K, hK⟩ := exists_tubePotential_le
  let V := K ^ 2 * (Real.pi * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
  refine ⟨min (min R₁ (1 / 32)) (max V 1)⁻¹, by positivity, η, hη, C,
    fun R hR t ht G hG U hU hU' r hr => ?_⟩
  obtain ⟨h0, h1⟩ := hR
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h1
  obtain ⟨h1, h3⟩ := lt_min_iff.1 h1
  have hσ : (-1 : ℝ) < R / 2 := by linarith
  have hρ : R < 2 * R := by linarith
  have hl : 0 < latitudeScale t := mul_pos (mul_pos four_pos ht.1) (sub_pos.2 ht.2)
  have hl' : latitudeScale t ≤ 1 := by
    rw [latitudeScale]
    nlinarith [sq_nonneg (2 * t - 1)]
  have hB := isConnection_latitudeConnection (G := G) ht ⟨h0, h3⟩
  have hd := disjoint_left.1
    (U.disjoint_core_shell (r := R / 4) neg_one_lt_zero (by linarith) h0 hρ)
  exact {
    isConnection := hB
    curvature_eq_zero := fun hx => hG.curvature_latitudeConnection ht ⟨h0, h3⟩ U hU hU' hx
    isSmooth_term := fun hA => U.isSmooth_circleTerm Real.pi_pos h0 hσ hρ hr.1 hA
    term_apply_zero := fun _ => U.circleTerm_apply_zero hσ hρ
    term_eq_zero := fun _ _ hx => by
      rw [FlatTube.circleTerm, MetricBundle.ofGauge, indicator_of_notMem (hd hx)]
    term_congr := fun h => U.circleTerm_congr hσ hρ fun x hx => h x fun hx' => hd hx' hx
    integral_norm_term_sq_le := fun hA => by
      refine (U.integral_norm_circleTerm_sq_le Real.pi_pos (Real.sqrt_pos.2 hl) h0 hσ hρ hr.1 hA
        fun y => (hK R h0 y).2).trans ?_
      have h4 : √(latitudeScale t) ^ 4 ≤ 1 :=
        pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 hl')
      have h5 : R ^ 3 ≤ (max V 1)⁻¹ :=
        (pow_le_of_le_one h0.le (by linarith) three_ne_zero).trans h2.le
      calc K ^ 2 * (√(latitudeScale t) ^ 4 * (Real.pi * (R ^ 3 *
              volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)))) =
            √(latitudeScale t) ^ 4 * (R ^ 3 * V) := by ring
        _ ≤ 1 * ((max V 1)⁻¹ * max V 1) := by
            gcongr
            exact le_max_left _ _
        _ = 1 := by rw [one_mul, inv_mul_cancel₀ (by positivity)]
    integral_chargeDensity_le := (integral_chargeDensity_latitudeBundle G hB).le
    exists_gaugeTransform := fun hA ε hε h4 => by
      obtain ⟨u, hu, h5, -, h6⟩ := hC R ⟨h0, h1⟩ t ht G hG U hU hU' r hr _ hA ε hε h4
      exact ⟨u, hu, h5, h6⟩ }

end FurtherProofs.InstantonKnot
