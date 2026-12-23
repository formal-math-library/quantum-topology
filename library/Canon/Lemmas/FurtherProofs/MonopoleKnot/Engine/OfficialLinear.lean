/-
The linearised Seiberg-Witten equations on a cylinder over a framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.SpinorBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Symbol

/-!
# The linearised Seiberg-Witten equations on a cylinder

Along a path of configurations on a framed three-manifold, in temporal gauge, the linearised
Seiberg-Witten equations with gauge fixing are the time derivative plus the extended Hessian of the
configurations.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.hasDerivAt_equation`: the linearised equations are the
  derivative of the equations.
* `FurtherProofs.MonopoleKnot.fixing_toPath`: the gauge fixing along a path.
* `FurtherProofs.MonopoleKnot.linearisation_toPath`: the linearised equations along a path.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {u v : M → PairSpace} {x : M}

open SpincBundle in
/-- **The derivative of the Seiberg-Witten equations.** -/
theorem SpincBundle.hasDerivAt_equation (hu : S.pairs.IsDiffAt u x) (hv : S.pairs.IsDiffAt v x) :
    HasDerivAt (fun s : ℝ => S.equation (fun y => u y + s • v y) x)
      (S.linearisation u v x - fixing T u v x) 0 := by
  have h1 (s : ℝ) : S.linearisation u (fun y => s • v y) x = s • S.linearisation u v x := by
    simp only [linearisation, MetricBundle.deriv_const_smul hv, map_smul, smul_add,
      Finset.smul_sum]
  have h2 (s : ℝ) : fixing T u (fun y => s • v y) x = s • fixing T u v x := by
    have h : (MetricBundle.trivial T ℝ).divergence (fun y => (s • v y).fst) x =
        s * (MetricBundle.trivial T ℝ).divergence (fun y => (v y).fst) x := by
      refine (Finset.sum_congr rfl fun i _ => congrArg (fun p : PiLp 2 fun _ : Fin 4 => ℝ => p i)
        (MetricBundle.deriv_const_smul (MetricBundle.isDiffAt_prod.1 hv).1 s)).trans
          (Finset.mul_sum _ _ _).symm
    refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (smul_zero s).symm)
    refine Fin.cases ?_ (fun i => (smul_zero s).symm) i
    exact (congrArg₂ (· + ·) h (real_inner_smul_right _ _ s)).trans (mul_add _ _ _).symm
  have h3 (s : ℝ) : S.equation (fun y => u y + s • v y) x = S.equation u x +
      (s • (S.linearisation u v x - fixing T u v x) +
        s ^ 2 • (1 / 2 : ℝ) • pairProduct (v x) (v x)) := by
    have h := equation_add hu (MetricBundle.IsDiffAt.smul (mdifferentiableAt_const (c := s)) hv)
    rw [h1, h2] at h
    rw [eq_sub_of_add_eq h, map_smul, LinearMap.map_smul₂]
    module
  simp only [h3]
  have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const (S.linearisation u v x - fixing T u v x)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const ((1 / 2 : ℝ) • pairProduct (v x) (v x)))
  exact (h4.const_add _).congr_deriv (by simp)

end

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)

/-- The divergence of a one-form on the slice. -/
theorem divergence_sliceCover {a : Y → PiLp 2 fun _ : Fin 3 => ℝ} {x : Y}
    (ha : (MetricBundle.trivial (sliceCover he hu h0).toMetricFrame ℝ).forms.IsDiffAt a x) :
    (MetricBundle.trivial (sliceCover he hu h0).toMetricFrame ℝ).divergence a x =
      ∑ i, (frameDeriv e i (fun y => a y i) x + frameDivergence he i x * a x i) := by
  set F := MetricBundle.trivial (sliceCover he hu h0).toMetricFrame ℝ
  obtain ⟨(b : Bool), hb⟩ := (sliceCover he hu h0).exists_mem_source x
  have h1 (y : Y) (i : Fin 3) : F.forms.read b a y i = a y i := by
    refine (F.forms_turn_apply b y (a y) i).trans ((Finset.sum_congr rfl fun m _ =>
      congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i m • a y m)
        (sliceCover_turn he hu h0 b y)).trans ?_)
    simp [Matrix.one_apply]
  refine (MetricBundle.turn_divergence hb ha).trans (Finset.sum_congr rfl fun i _ => ?_)
  have h2 : ∑ m, (sliceCover he hu h0).toMetricFrame.bracket b m i m x = frameDivergence he i x :=
    Finset.sum_congr rfl fun m _ => sliceCover_bracket he hu h0 hb m i m
  have h3 : frameDeriv ((sliceCover he hu h0).toMetricFrame.gauge b) i
      (fun y => F.forms.read b a y i) x = frameDeriv e i (fun y => a y i) x :=
    congrArg₂ (fun e f => frameDeriv e i f x) (sliceCover_gauge he hu h0 b)
      (funext fun y => h1 y i)
  rw [h1, h2, h3]
  exact (congrArg (_ + ·) (Finset.sum_eq_zero fun _ _ => smul_zero _)).trans (add_zero _)

private theorem inner_toSpinor (Φ Ψ : Y → ℍ[ℝ]) (y : Y) :
    ⟪toSpinor he hu h0 Φ y, toSpinor he hu h0 Ψ y⟫ = ⟪Φ y, Ψ y⟫ := by
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 y
  have h (p : ℍ[ℝ]) : ‖p * r‖ = ‖p‖ := CStarRing.norm_mul_coe_unitary _ _
  rw [hr, hr, real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← add_mul, h, h, h]

/-- The derivative of a path in a parameter. -/
theorem hasDerivAt_toPath {z : ℝ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    {p : ℝ × Y} {s : ℝ} (h1 : HasDerivAt (fun s => (z s p.1).1 p.2) ((w p.1).1 p.2) s)
    (h2 : HasDerivAt (fun s => (z s p.1).2 p.2) ((w p.1).2 p.2) s) :
    HasDerivAt (fun s => toPath he hu h0 0 (z s) p) (toPath he hu h0 0 w p) s := by
  let L : (Fin 3 → ℝ) × ℍ[ℝ] →ₗ[ℝ] PairSpace :=
    { toFun := fun q => toPath he hu h0 0 (fun _ => (fun _ => q.1, fun _ => q.2)) p
      map_add' := fun q q' => by
        rw [← toPath_add, add_zero]
        rfl
      map_smul' := fun s q => by
        rw [RingHom.id_apply, ← toPath_smul he hu h0 0 _ p fun _ => s]
        simp only [Pi.zero_apply, smul_zero]
        rfl }
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (h1.prodMk h2)

variable {c c' : ℝ → Y → ℝ} {z w : ℝ → MonopoleFloer.Field Y}
  (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
    fun p : ℝ × Y => (c p.1 p.2, (w p.1).1 p.2, (w p.1).2 p.2))
include hw

/-- The gauge fixing along a path. -/
theorem fixing_toPath : SpincBundle.fixing (sliceCover he hu h0).toMetricFrame.cylinder
    (toPath he hu h0 c' z) (toPath he hu h0 c w) = toPath he hu h0
      (fun t y => deriv (fun t => c t y) t + orbitAdjoint he u (z t) (w t) y) 0 := by
  funext p
  set T := (sliceCover he hu h0).toMetricFrame
  have ha : (MetricBundle.trivial T ℝ).cylinder.forms.IsDiffAt
      (fun q => (toPath he hu h0 c w q).fst) p := by
    rw [cylinder_trivial]
    exact (MetricBundle.isDiffAt_prod.1 (((isSmooth_toPath he hu h0).2 hw).isDiffAt p)).1
  have h1 (i : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (w p.1).1 y i) p.2 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] => q.2.1 i := by fun_prop
    exact ((h2.comp_contMDiff hw).comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
      (by simp)
  have h2 (i : Fin 3) : frameDeriv e i (fun y => (w p.1).1 y i / 2) p.2 =
      frameDeriv e i (fun y => (w p.1).1 y i) p.2 / 2 := by
    simp only [div_eq_inv_mul]
    exact frameDeriv_clm_apply e i (ContinuousLinearMap.mul ℝ ℝ (2 : ℝ)⁻¹) (h1 i)
  have h3 : (MetricBundle.trivial T.cylinder ℝ).divergence
      (fun q => (toPath he hu h0 c w q).fst) p = deriv (fun t => c t p.2) p.1 +
        1 / 2 * ∑ i, (frameDeriv e i (fun y => (w p.1).1 y i) p.2 +
          frameDivergence he i p.2 * (w p.1).1 p.2 i) := by
    rw [← cylinder_trivial, MetricBundle.divergence_cylinder ha, divergence_sliceCover he hu h0
      (MetricBundle.isDiffAt_forms_cylinder ha).2.slice, Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ =>
      (congrArg (· + frameDivergence he i p.2 * ((w p.1).1 p.2 i / 2)) (h2 i)).trans ?_)
    ring
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · refine Fin.cases ?_ (fun i => (zero_div _).symm) i
    refine (congrArg₂ (· + ·) h3 ((congrArg (⟪·, toSpinor he hu h0 (w p.1).2 p.2⟫)
      (phase_toSpinor he hu h0 Complex.I)).trans (inner_toSpinor he hu h0 _ _ _))).trans
        (add_assoc _ _ _)
  · obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 p.2
    exact ((hr _).trans (zero_mul _)).symm

/-- **The linearised equations along a path** in temporal gauge. -/
theorem linearisation_toPath (hz : IsSmoothFamily z) :
    (cylinderSpinors he hu h0).linearisation (toPath he hu h0 0 z) (toPath he hu h0 c w) =
      toPath he hu h0
        (fun t y => deriv (fun t => c t y) t + (pairHessian he u 0 (z t) (c t, w t)).1 y)
        fun t => timeDeriv 1 w t + (pairHessian he u 0 (z t) (c t, w t)).2 := by
  funext p
  have hws : IsSmoothFamily w := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hw,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hw⟩
  have hcs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2 :=
    contDiff_fst.comp_contMDiff hw
  have hzs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × Y => ((0 : ℝ → Y → ℝ) p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2) :=
    contMDiff_const.prodMk_space (hz.1.prodMk_space hz.2)
  have hUs : (cylinderSpinors he hu h0).pairs.IsSmooth (toPath he hu h0 0 z) :=
    (isSmooth_toPath he hu h0).2 hzs
  have hVs : (cylinderSpinors he hu h0).pairs.IsSmooth (toPath he hu h0 c w) :=
    (isSmooth_toPath he hu h0).2 hw
  have h1 := SpincBundle.hasDerivAt_equation (hUs.isDiffAt p) (hVs.isDiffAt p)
  have h2 : HasDerivAt (fun s : ℝ => (cylinderSpinors he hu h0).equation
      (fun q => toPath he hu h0 0 z q + s • toPath he hu h0 c w q) p) (toPath he hu h0 0
        (fun t => timeDeriv 1 w t + (pairHessian he u 0 (z t) (c t, w t)).2) p) 0 := by
    have h3 (s : ℝ) : (cylinderSpinors he hu h0).equation
        (fun q => toPath he hu h0 0 z q + s • toPath he hu h0 c w q) p = toPath he hu h0 0
          (fun t => timeDeriv 1 z t + s • timeDeriv 1 w t + gradient he u 0 (z t + s • w t) +
            orbitDirection he u (z t + s • w t) (s • c t)) p := by
      have h4 : (fun q => toPath he hu h0 0 z q + s • toPath he hu h0 c w q) =
          toPath he hu h0 (fun t => s • c t) fun t => z t + s • w t := funext fun q => by
        rw [← toPath_smul he hu h0 c w q fun _ => s, ← toPath_add, zero_add]
        rfl
      have h5 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
          fun p : ℝ × Y => ((s • c p.1) p.2, (z p.1 + s • w p.1).1 p.2,
            (z p.1 + s • w p.1).2 p.2) := by
        have h6 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun _ : ℝ × Y => s := contMDiff_const
        exact (h6.mul hcs).prodMk_space
          ((hz.1.add (h6.smul hws.1)).prodMk_space (hz.2.add (h6.smul hws.2)))
      rw [h4, equation_toPath he hu h0 h5]
      refine congrArg (fun f => toPath he hu h0 0 f p) (funext fun t => ?_)
      have h6 : (fun y i => deriv (fun t => (z t + s • w t).1 y i) t,
          fun y => deriv (fun t => (z t + s • w t).2 y) t) =
            timeDeriv 1 z t + s • timeDeriv 1 w t := by
        have h7 (y : Y) := hasDerivAt_timeDeriv hz t y
        have h8 (y : Y) := hasDerivAt_timeDeriv hws t y
        exact Prod.ext (funext fun y => funext fun i => ((hasDerivAt_pi.1 (h7 y).1 i).add
          ((hasDerivAt_pi.1 (h8 y).1 i).const_smul s)).deriv) (funext fun y =>
            ((h7 y).2.add ((h8 y).2.const_smul s)).deriv)
      rw [h6]
    -- the derivatives of the components
    have h4 := (isSmoothMap_gradient (SeibergWitten.contMDiff_direction he u hu h0)
      isSmoothMap_zero).hasDerivAt_line (isSmoothField_slice hz p.1) (isSmoothField_slice hws p.1)
        p.2
    have h5 (s : ℝ) : (orbitDirection he u (z p.1 + s • w p.1) (s • c p.1)).1 p.2 =
        s • (orbitDirection he u (z p.1) (c p.1)).1 p.2 := funext fun k => by
      have h6 : frameDeriv e k (s • c p.1) p.2 = s * frameDeriv e k (c p.1) p.2 :=
        frameDeriv_clm_apply e k (s • ContinuousLinearMap.id ℝ ℝ)
          ((hcs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp))
      exact (congrArg (-2 * ·) h6).trans (mul_left_comm _ _ _)
    have h6 (s : ℝ) : (orbitDirection he u (z p.1 + s • w p.1) (s • c p.1)).2 p.2 =
        s • ((orbitDirection he u (z p.1) (c p.1)).2 p.2 +
          s • (orbitDirection he u (w p.1) (c p.1)).2 p.2) := by
      simp only [orbitDirection, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
        SeibergWitten.spinorSMul_add, SeibergWitten.spinorSMul_smul]
      module
    have h7 := hasDerivAt_id (0 : ℝ)
    have h8 := (((h7.smul_const ((timeDeriv 1 w p.1).1 p.2)).const_add
      ((timeDeriv 1 z p.1).1 p.2)).add h4.1).add (h7.smul_const
        ((orbitDirection he u (z p.1) (c p.1)).1 p.2))
    have h9 := (((h7.smul_const ((timeDeriv 1 w p.1).2 p.2)).const_add
      ((timeDeriv 1 z p.1).2 p.2)).add h4.2).add (h7.smul ((h7.smul_const
        ((orbitDirection he u (w p.1) (c p.1)).2 p.2)).const_add
          ((orbitDirection he u (z p.1) (c p.1)).2 p.2)))
    simp only [h3]
    refine hasDerivAt_toPath he hu h0 ((h8.congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun s => congrArg (_ + ·) (h5 s))) ((h9.congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun s => congrArg (_ + ·) (h6 s)))
    · simp only [one_smul]
      exact add_assoc _ _ _
    · simp only [one_smul, zero_smul, zero_add, add_zero, id]
      exact add_assoc _ _ _
  refine (sub_eq_iff_eq_add.1 (h1.unique h2)).trans ?_
  refine (congrArg (_ + ·) (congrFun (fixing_toPath he hu h0 hw) p)).trans ?_
  refine (toPath_add he hu h0 _ _ _ _ p).symm.trans ?_
  rw [zero_add, add_zero]
  rfl

end FurtherProofs.MonopoleKnot
