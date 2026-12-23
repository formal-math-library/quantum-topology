/-
The integrals of a one-form along the orbits on a rim.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.OrbitIntegral
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.RimAngles

/-!
# Integrals along the orbits on a rim

The orbits on the rim of a disc run along arcs between saddles.  The rim is cut at a point, and the
integral of a one-form from the cut on is a function on the rim.  Its differences are the integrals
along the orbits, up to the integral around the rim for the orbits over the cut.

## Main results

* `orbitIntegral_eq_integral_onRim`: the integral along an orbit on a rim;
* `exists_rimPotential`: the function on the rim.
-/

noncomputable section

open Set Filter Topology Complex MeasureTheory
open Canon Canon.MorseDynamics
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N} {i : Fin N}
  {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The rims are smooth. -/
theorem contMDiff_rim (B : FlowBoxes M.carrier N) (i : Fin N) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun a : ℝ => B.point i (exp (a * I), 0) := by
  refine (contMDiffOn_symm_of_mem_maximalAtlas (B.chart_mem i)).comp_contMDiff
    (ContDiff.contMDiff ?_) fun a => B.subset_target i ⟨_, B.mem_box_rim ?_, rfl⟩
  · refine (ofModel B.radius B.halfHeight).contDiff.comp (ContDiff.prodMk ?_ contDiff_const)
    exact ((ofRealCLM.contDiff.mul contDiff_const).cexp)
  · exact norm_exp_ofReal_mul_I a

theorem pullback_rim (θ v : ℝ) : Manifold.pullback 𝓘(ℝ, ℝ) (𝓡 3)
    (fun a : ℝ => B.point i (exp (a * I), 0)) l θ ![v] = l (B.point i (exp (θ * I), 0))
      ![mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun a : ℝ => B.point i (exp (a * I), 0)) θ v] := by
  rw [Manifold.pullback_apply]
  congr 1
  ext k
  fin_cases k
  rfl

theorem continuous_onRim (hl : Manifold.IsSmoothForm (𝓡 3) l) : Continuous (onRim B l i) := by
  rw [show onRim B l i = fun θ => _ from funext fun θ => (pullback_rim θ 1).symm]
  exact (Manifold.IsSmoothForm.contDiff_apply_one (hl.pullback (contMDiff_rim B i))).continuous

private theorem apply_congr {x y : M.carrier} {v v' : Space} (h : x = y) (hv : v = v') :
    l x ![v] = l y ![v'] := by
  subst h hv
  rfl

theorem periodic_onRim : Function.Periodic (onRim B l i) (2 * Real.pi) := fun θ => by
  set R : ℝ → M.carrier := fun a => B.point i (exp (a * I), 0)
  have hR : R ∘ (fun a => a + 2 * Real.pi) = R := funext fun a => by
    simp only [R, Function.comp_apply]
    rw [ofReal_add, add_mul, exp_add]
    simp
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (R ∘ fun a => a + 2 * Real.pi) θ 1 =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) R (θ + 2 * Real.pi)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun a => a + 2 * Real.pi) θ 1) :=
    mfderiv_comp_apply θ ((contMDiff_rim B i).mdifferentiableAt (by simp))
      (differentiableAt_id.add_const _).mdifferentiableAt 1
  rw [hR, mfderiv_eq_fderiv, fderiv_add_const, fderiv_fun_id] at h1
  exact apply_congr (congrFun hR θ) h1.symm

/-- The flow on a rim. -/
theorem flow_rim {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField) {u : ℝ → ℂ} {w w' : ℂ}
    (hu : IsRimOrbit (B.turning i) u w w') (t : ℝ) :
    ψ t (B.point i (u 0, 0)) = B.point i (u t, 0) := by
  have hγ : ∀ τ, HasDerivAt (fun τ => (u τ, (0 : ℝ)))
      (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (u τ, 0)) τ := fun τ => by
    refine ((hu.hasDerivAt τ).prodMk (hasDerivAt_const τ 0)).congr_deriv ?_
    have h1 : level (toPlane (u τ, 0)) = 1 := by
      simp [toPlane, level, normSq_eq_norm_sq, hu.norm_eq]
    rw [spaceField, h1, cut_eq_one B.thickness_pos (by linarith [B.thickness_pos]),
      lift_eq B.thickness_pos (by linarith [B.thickness_pos])]
    simp
  have hbox τ := B.mem_box_rim (hu.norm_eq τ)
  rcases le_total 0 t with ht | ht
  · simpa using B.flow_point hψ i hγ ht fun τ _ => hbox τ
  · have h1 := B.flow_point hψ i hγ ht fun τ _ => hbox τ
    rw [← h1, ← hψ.map_add]
    simp [hψ.map_zero]

/-- **The integral along an orbit on a rim** is one over the angle. -/
theorem orbitIntegral_eq_integral_onRim (h : B.Settles) (h' : B.reverse.Settles)
    (hl : Manifold.IsSmoothForm (𝓡 3) l) (hz : ∀ p ∈ B.newZeros, ∀ᶠ x in 𝓝 p, l x = 0)
    {u : ℝ → ℂ} {w w' : ℂ} (hu : IsRimOrbit (B.turning i) u w w') {φ : ℝ → ℝ}
    (hφ : ∀ τ, HasDerivAt φ (B.turning i (u τ)) τ) (hφu : ∀ τ, u τ = exp (φ τ * I)) {a b : ℝ}
    (ha : Tendsto φ atBot (𝓝 a)) (hb : Tendsto φ atTop (𝓝 b)) :
    orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l (B.point i (u 0, 0)) =
      ∫ θ in a..b, onRim B l i θ := by
  set ψ := (FlowBoxes.toLinearZeroFlow h h').flow
  have hψ : IsFlowOf ψ B.newField := (FlowBoxes.toLinearZeroFlow h h').isFlow
  set x := B.point i (u 0, 0)
  set R : ℝ → M.carrier := fun a => B.point i (exp (a * I), 0)
  have hR : (fun t => ψ t x) = R ∘ φ := funext fun t => by
    simp only [x, R, Function.comp_apply]
    rw [flow_rim hψ hu, ← hφu]
  have hrim := continuous_onRim (B := B) (i := i) hl
  -- the integrand
  have hE (t : ℝ) : l (ψ t x) ![B.newField (ψ t x)] = onRim B l i (φ t) * B.turning i (u t) := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => ψ t x) t 1 = B.newField (ψ t x) := by
      rw [(hψ.isIntegralCurve x t).mfderiv]
      exact one_smul ℝ _
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (R ∘ φ) t 1 =
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) R (φ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t 1) :=
      mfderiv_comp_apply t ((contMDiff_rim B i).mdifferentiableAt (by simp))
        (hφ t).differentiableAt.mdifferentiableAt 1
    rw [← hR, h1, mfderiv_eq_fderiv, (hφ t).hasFDerivAt.fderiv] at h2
    have h3 := Manifold.apply_eq_smul_apply_one (Manifold.pullback 𝓘(ℝ, ℝ) (𝓡 3) R l) (φ t)
      (B.turning i (u t))
    rw [pullback_rim, pullback_rim] at h3
    exact (apply_congr (congrFun hR t) (h2.trans (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) R (φ t))
      (one_smul ℝ _)))).trans (h3.trans (mul_comm _ _))
  have hc : Continuous fun t => onRim B l i (φ t) * B.turning i (u t) :=
    (hrim.comp (continuous_iff_continuousAt.2 fun t => (hφ t).continuousAt)).mul
      ((B.isTurning i).contDiff.continuous.comp hu.contDiff.continuous)
  have hsupp : HasCompactSupport fun t => onRim B l i (φ t) * B.turning i (u t) := by
    have hlim {L : Filter ℝ} {v : ℂ} (hv : ‖v‖ = 1) (hv0 : B.turning i v = 0)
        (hL : Tendsto u L (𝓝 v)) : ∀ᶠ t in L, onRim B l i (φ t) * B.turning i (u t) = 0 := by
      have h1 : Tendsto (fun t => B.point i (u t, 0)) L (𝓝 (B.point i (v, 0))) :=
        (B.continuousAt_point i (B.mem_box_rim hv)).tendsto.comp (hL.prodMk_nhds tendsto_const_nhds)
      filter_upwards [h1.eventually (hz _ (mem_iUnion.2 ⟨i, _, .inr ⟨v, ⟨hv, hv0⟩, rfl⟩, rfl⟩))]
        with t ht
      rw [← flow_rim hψ hu] at ht
      rw [← hE, ht]
      rfl
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
      cocompact_eq_atBot_atTop]
    exact eventually_sup.2
      ⟨hlim hu.source_mem.1 (eq_zero_of_mem_rimZeros hu.source_mem) hu.tendsto_atBot,
        hlim hu.target_mem.1 (eq_zero_of_mem_rimZeros hu.target_mem) hu.tendsto_atTop⟩
  have hF (θ : ℝ) : HasDerivAt (fun θ => ∫ s in 0..θ, onRim B l i s) (onRim B l i θ) θ :=
    intervalIntegral.integral_hasDerivAt_right (hrim.intervalIntegrable _ _)
      (hrim.stronglyMeasurableAtFilter _ _) hrim.continuousAt
  refine (integral_congr_ae (.of_forall hE)).trans ?_
  rw [integral_of_hasDerivAt_of_tendsto (fun t => (hF (φ t)).comp t (hφ t))
    (hc.integrable_of_hasCompactSupport hsupp) ((hF a).continuousAt.tendsto.comp ha)
      ((hF b).continuousAt.tendsto.comp hb)]
  exact intervalIntegral.integral_interval_sub_left (hrim.intervalIntegrable _ _)
    (hrim.intervalIntegrable _ _)

open Classical in
/-- **The potential of a one-form on a rim** that is cut at the point `v₀`. -/
theorem exists_rimPotential (h : B.Settles) (h' : B.reverse.Settles)
    (hl : Manifold.IsSmoothForm (𝓡 3) l) (hz : ∀ p ∈ B.newZeros, ∀ᶠ x in 𝓝 p, l x = 0) (i : Fin N)
    {v₀ : ℂ} (hv₀ : ‖v₀‖ = 1) (h0 : B.turning i v₀ ≠ 0) :
    ∃ f : M.carrier → ℝ, (∀ x, |f x| ≤ ∫ θ in 0..2 * Real.pi, |onRim B l i θ|) ∧
      (∀ x ∉ (B.chart i).source, f x = 0) ∧
      ∀ (v : ℂ) (p q : M.carrier), ‖v‖ = 1 → B.turning i v ≠ 0 →
        Tendsto (fun t => (FlowBoxes.toLinearZeroFlow h h').flow t (B.point i (v, 0))) atBot (𝓝 p) →
        Tendsto (fun t => (FlowBoxes.toLinearZeroFlow h h').flow t (B.point i (v, 0))) atTop (𝓝 q) →
        p ∈ (B.chart i).source ∧ q ∈ (B.chart i).source ∧
        (v ∉ arc (B.turning i) v₀ →
          orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l (B.point i (v, 0)) = f q - f p) ∧
        (v ∈ arc (B.turning i) v₀ →
          orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l (B.point i (v, 0)) = f q - f p +
            SignType.sign (B.turning i v₀) * ∫ θ in 0..2 * Real.pi, onRim B l i θ) := by
  have hrim := continuous_onRim (B := B) (i := i) hl
  have hi (a b : ℝ) : IntervalIntegrable (onRim B l i) volume a b := hrim.intervalIntegrable _ _
  obtain ⟨α, rfl⟩ : ∃ α : ℝ, exp (α * I) = v₀ := ⟨arg v₀, by
    have h1 := norm_mul_exp_arg_mul_I v₀
    rwa [hv₀, ofReal_one, one_mul] at h1⟩
  set J := ∫ θ in 0..2 * Real.pi, onRim B l i θ
  set F : ℝ → ℝ := fun x => ∫ θ in α..x, onRim B l i θ
  have hF (x : ℝ) (k : ℤ) : F (x - k * (2 * Real.pi)) = F x - k * J := by
    have h1 := periodic_onRim.intervalIntegral_add_zsmul_eq (-k) x hi
    rw [periodic_onRim.intervalIntegral_add_eq x 0, zero_add, zsmul_eq_mul, zsmul_eq_mul,
      Int.cast_neg, neg_mul, neg_mul, ← sub_eq_add_neg] at h1
    exact (intervalIntegral.integral_add_adjacent_intervals (hi α x) (hi x _)).symm.trans
      ((congrArg (F x + ·) h1).trans (sub_eq_add_neg _ _).symm)
  set f : M.carrier → ℝ := fun x =>
    if x ∈ (B.chart i).source then F (angleFrom α (B.coord i x).1) else 0
  have hs {z : ℂ} (hz : ‖z‖ = 1) := B.point_mem_source i (B.mem_box_rim hz)
  have hf {z : ℂ} (hz : ‖z‖ = 1) : f (B.point i (z, 0)) = F (angleFrom α z) := by
    simp only [f]
    rw [if_pos (hs hz), B.coord_point i (B.mem_box_rim hz)]
  refine ⟨f, fun x => ?_, fun x hx => if_neg hx, fun v p q hv hcv hp hq => ?_⟩
  · have h1 := (periodic_onRim (B := B) (l := l) (i := i)).comp abs
      |>.intervalIntegral_add_eq 0 α
    rw [zero_add] at h1
    simp only [Function.comp_apply] at h1
    simp only [f]
    split_ifs
    · obtain ⟨h2, h3⟩ := angleFrom_mem α (B.coord i x).1
      rw [h1]
      exact (intervalIntegral.abs_integral_le_integral_abs h2.le).trans
        (intervalIntegral.integral_mono_interval le_rfl h2.le h3 (.of_forall fun _ => abs_nonneg _)
          (hrim.abs.intervalIntegrable _ _))
    · rw [abs_zero]
      exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ => abs_nonneg _
  · obtain ⟨u, w, w', hu, rfl⟩ := exists_isRimOrbit (B.isTurning i) hv hcv
    obtain ⟨φ, k, k', hφ, hφu, hbot, htop, hk, hk'⟩ := hu.exists_angle (B.isTurning i) h0
    have hend {L : Filter ℝ} [L.NeBot] {x : M.carrier} {z : ℂ} (hz : ‖z‖ = 1)
        (hL : Tendsto u L (𝓝 z)) (hx : Tendsto (fun t =>
          (FlowBoxes.toLinearZeroFlow h h').flow t (B.point i (u 0, 0))) L (𝓝 x)) :
        x = B.point i (z, 0) := by
      simp only [flow_rim (FlowBoxes.toLinearZeroFlow h h').isFlow hu] at hx
      exact tendsto_nhds_unique hx ((B.continuousAt_point i (B.mem_box_rim hz)).tendsto.comp
        (hL.prodMk_nhds tendsto_const_nhds))
    obtain rfl := hend hu.source_mem.1 hu.tendsto_atBot hp
    obtain rfl := hend hu.target_mem.1 hu.tendsto_atTop hq
    have hint : orbitIntegral (FlowBoxes.toLinearZeroFlow h h') l (B.point i (u 0, 0)) =
        f (B.point i (w', 0)) - f (B.point i (w, 0)) + (k - k' : ℤ) * J := by
      rw [hf hu.source_mem.1, hf hu.target_mem.1,
        orbitIntegral_eq_integral_onRim h h' hl hz hu hφ hφu hbot htop,
        ← intervalIntegral.integral_interval_sub_left (hi α _) (hi α _)]
      refine (congrArg₂ (· - ·) (hF _ k') (hF _ k)).trans ?_
      push_cast
      ring
    refine ⟨hs hu.source_mem.1, hs hu.target_mem.1, fun hv => ?_, fun hv => ?_⟩
    · rw [hint, hk fun τ hτ => hv (hτ ▸ hu.mem_arc (B.isTurning i) τ 0), sub_self, Int.cast_zero,
        zero_mul, add_zero]
    · rw [hint, hk' (hu.exists_eq_of_mem_arc (B.isTurning i) hv₀ h0 hv)]
      simp

end FurtherProofs.TautFoliation

end
