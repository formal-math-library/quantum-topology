/-
The perturbed Seiberg-Witten equations on a cylinder along paths and at gauge transforms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.FlowLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.LinearFlow
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.EquationMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.NeckTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The perturbed equations on a cylinder

The left side of the perturbed Seiberg-Witten equations on a cylinder is the sum of the velocity of
a path and the gradient, up to an infinitesimal gauge transformation.  It is equivariant, so the
trajectories of the gradient solve the equations in every gauge.  The linearised equations at a path
are the linearised equations of the flow.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.equation_path`: the equations for a path.
* `FurtherProofs.MonopoleKnot.SliceDatum.equation_gauge`: gauge equivariance.
* `FurtherProofs.MonopoleKnot.SliceDatum.equation_eq_zero`: trajectories solve the equations.
* `FurtherProofs.MonopoleKnot.SliceDatum.hasDerivAt_equation`: the linearised equations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot
open SeibergWitten (contMDiff_direction direction spinorSMul spinorSMul_add spinorSMul_smul)

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {c : ℝ → D.Slice → ℝ} {z k : ℝ → MonopoleFloer.Field D.Slice} {w : ℝ × D.Slice → PairSpace}
  {x y : MonopoleFloer.Field D.Slice}

/-- A smooth pair on the cylinder is a smooth path of functions and a smooth path of pairs. -/
theorem isSmooth_path : D.spinc.pairs.IsSmooth (D.pathEquiv (c, z)) ↔
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × D.Slice => c p.1 p.2) ∧
      IsSmoothFamily z := by
  refine (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).trans
    ⟨fun h => ⟨contDiff_fst.comp_contMDiff h, (contDiff_fst.comp contDiff_snd).comp_contMDiff h,
      (contDiff_snd.comp contDiff_snd).comp_contMDiff h⟩, fun h =>
        h.1.prodMk_space (h.2.1.prodMk_space h.2.2)⟩

/-- Pairs on the cylinder are added point by point. -/
theorem pathEquiv_add_smul (c c' : ℝ → D.Slice → ℝ) (z z' : ℝ → MonopoleFloer.Field D.Slice)
    (s : ℝ) : D.pathEquiv (c, z) + s • D.pathEquiv (c', z') =
      D.pathEquiv (c + s • c', z + s • z') :=
  funext fun q => .symm ((toPath_add D.isLocalFrameOn D.contMDiff_field D.field_ne_zero _ _ _ _
    q).trans (congrArg (_ + ·) (toPath_smul D.isLocalFrameOn D.contMDiff_field D.field_ne_zero _ _ q
      fun _ => s)))

theorem pathEquiv_zero : D.pathEquiv (0, 0) = 0 := by
  have h := pathEquiv_add_smul (D := D) 0 0 0 0 1
  rw [one_smul, one_smul, add_zero, one_smul, add_zero] at h
  simpa using h

/-- **The perturbed equations for a path** of pairs and a path of functions. -/
theorem equation_path (h : D.spinc.pairs.IsSmooth (D.pathEquiv (c, z))) :
    D.equation p (D.pathEquiv (c, z)) = D.pathEquiv (0, fun t =>
      timeDeriv 1 z t + gradient D.isLocalFrameOn D.field p (z t) +
        orbitDirection D.isLocalFrameOn D.field (z t) (c t)) := by
  have he := D.isLocalFrameOn
  obtain ⟨hc, hz⟩ := isSmooth_path.1 h
  funext q
  have h2 : D.equation p (D.pathEquiv (c, z)) q = D.spinc.equation (D.pathEquiv (c, z)) q +
      D.pathEquiv (0, fun t => p (z t)) q := by
    rw [equation, D.pathEquiv.symm_apply_apply]
  have h3 (t : ℝ) : timeDeriv 1 z t = (fun y i => deriv (fun t => (z t).1 y i) t,
      fun y => deriv (fun t => (z t).2 y) t) :=
    Prod.ext (funext fun y => funext fun i => (hasDerivAt_pi.1 (hasDerivAt_timeDeriv hz t y).1
      i).deriv.symm) (funext fun y => (hasDerivAt_timeDeriv hz t y).2.deriv.symm)
  refine h2.trans ((congrArg (· + _) (congrFun (equation_toPath he D.contMDiff_field D.field_ne_zero
    (hc.prodMk_space (hz.1.prodMk_space hz.2))) q)).trans ((toPath_add he D.contMDiff_field
      D.field_ne_zero 0 0 _ _ q).symm.trans ?_))
  rw [add_zero]
  refine congrArg (fun z => D.pathEquiv (0, z) q) (funext fun t => ?_)
  rw [gradient_eq_add he D.field p, h3]
  exact (add_right_comm _ _ _).trans (congrArg (· + _) (add_assoc _ _ _))

/-- **The perturbed equations at a gauge transform.** -/
theorem equation_gauge (hp : IsTame D.isLocalFrameOn D.field p) {g : ℝ × D.Slice → ℂ}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (hw : D.spinc.pairs.IsSmooth w) (x : ℝ × D.Slice) :
    D.equation p (gauge D.metric.cylinder g w) x = turnPair (g x) (D.equation p w x) := by
  obtain ⟨⟨c, z⟩, rfl⟩ := D.pathEquiv.surjective w
  have he := D.isLocalFrameOn
  have h2 : (D.pathEquiv.symm (gauge D.metric.cylinder g (D.pathEquiv (c, z)))).2 = fun t =>
      gaugeField he D.field (fun y => g (t, y)) (z t) := by
    have h : gauge D.metric.cylinder g (D.pathEquiv (c, z)) = D.pathEquiv
        (fun t y => c t y - ((g (t, y))⁻¹ * deriv (fun t => g (t, y)) t).im,
          fun t => gaugeField he D.field (fun y => g (t, y)) (z t)) :=
      gauge_toPath he D.contMDiff_field D.field_ne_zero hg
    rw [h, D.pathEquiv.symm_apply_apply]
  have h3 (t : ℝ) : p (gaugeField he D.field (fun y => g (t, y)) (z t)) =
      turnField he D.field (fun y => g (t, y)) (p (z t)) :=
    apply_gaugeField_of_isTame hp D.field_ne_zero (contMDiff_direction he D.field D.contMDiff_field
      D.field_ne_zero) ⟨hg.comp (contMDiff_const.prodMk contMDiff_id), fun y => h1 _⟩
        (isSmoothField_slice (isSmooth_path.1 hw).2 t)
  rw [equation, equation, h2, map_add, D.pathEquiv.symm_apply_apply]
  refine congrArg₂ (· + ·) (SpincBundle.equation_gauge hg h1 (hw.isDiffAt x)) ?_
  exact toPath_turnField he D.contMDiff_field D.field_ne_zero
    (z := fun t => p (gaugeField he D.field (fun y => g (t, y)) (z t)))
    (w := fun t => p (z t)) (h3 x.1) x.2

/-- **Trajectories solve the equations on the cylinder**, in every gauge. -/
theorem equation_eq_zero (hp : IsTame D.isLocalFrameOn D.field p)
    (hz : IsFlowLine D.isLocalFrameOn D.field p x y z)
    (hw : IsGaugeEquivalent D.metric.cylinder (D.pathEquiv (0, z)) w) : D.equation p w = 0 := by
  obtain ⟨g, hg, h1, rfl⟩ := hw
  have h2 : D.spinc.pairs.IsSmooth (D.pathEquiv (0, z)) :=
    isSmooth_path.2 ⟨contMDiff_const, hz.smooth⟩
  funext q
  rw [equation_gauge hp hg h1 h2, equation_path h2]
  have h3 (t : ℝ) : timeDeriv 1 z t + gradient D.isLocalFrameOn D.field p (z t) +
      orbitDirection D.isLocalFrameOn D.field (z t) ((0 : ℝ → D.Slice → ℝ) t) = 0 := by
    rw [hz.flow, neg_add_cancel, zero_add]
    exact orbitDirection_zero
  simp only [h3]
  exact (congrArg _ (congrFun pathEquiv_zero q)).trans (map_zero _)

/-- The value of a path of pairs depends linearly on the values of the form and the spinor. -/
theorem exists_pathEquiv_eq (q : ℝ × D.Slice) : ∃ L : (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] PairSpace,
    ∀ z, D.pathEquiv (0, z) q = L ((z q.1).1 q.2, (z q.1).2 q.2) := by
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero q.2
  refine ⟨LinearMap.toContinuousLinearMap
    { toFun v := toLp 2 (toLp 2 (Fin.cons 0 fun i => v.1 i / 2), v.2 * r)
      map_add' v v' := ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (add_mul _ _ _))
      map_smul' c v := ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) (smul_mul_assoc _ _ _)) },
    fun z => congrArg (fun p => toLp 2 (_, p)) (hr _)⟩
  · exact Fin.cases (add_zero 0).symm (fun i => add_div _ _ _) i
  · exact Fin.cases (mul_zero c).symm (fun i => mul_div_assoc _ _ _) i

/-- **The linearised equations** at a path are those of the flow, up to an infinitesimal gauge
transformation. -/
theorem hasDerivAt_equation (hp : IsSmoothMap p) (hz : IsSmoothFamily z)
    (h : D.spinc.pairs.IsSmooth (D.pathEquiv (c, k))) (q : ℝ × D.Slice) :
    HasDerivAt (fun s : ℝ => D.equation p (D.pathEquiv (0, z) + s • D.pathEquiv (c, k)) q)
      (D.pathEquiv (0, fun t => pairFlow D.isLocalFrameOn D.field p z k t +
        orbitDirection D.isLocalFrameOn D.field (z t) (c t)) q) 0 := by
  obtain ⟨t, y⟩ := q
  obtain ⟨hc, hk⟩ := isSmooth_path.1 h
  obtain ⟨L, hL⟩ := exists_pathEquiv_eq (D := D) (t, y)
  have he := D.isLocalFrameOn
  have hn := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have h0 : D.spinc.pairs.IsSmooth (D.pathEquiv (0, z)) :=
    isSmooth_path.2 ⟨contMDiff_const, hz⟩
  have h1 (s : ℝ) : D.spinc.pairs.IsSmooth (D.pathEquiv (0 + s • c, z + s • k)) := by
    rw [← pathEquiv_add_smul]
    exact h0.add (h.const_smul s)
  have h2 (s : ℝ) : timeDeriv 1 (z + s • k) t = timeDeriv 1 z t + s • timeDeriv 1 k t := by
    have h3 := fun y => hasDerivAt_timeDeriv (isSmooth_path.1 (h1 s)).2 t y
    have h4 := fun y => hasDerivAt_timeDeriv hz t y
    have h5 := fun y => hasDerivAt_timeDeriv hk t y
    exact Prod.ext (funext fun y => (h3 y).1.unique ((h4 y).1.add ((h5 y).1.const_smul s)))
      (funext fun y => (h3 y).2.unique ((h4 y).2.add ((h5 y).2.const_smul s)))
  have h3 := (isSmoothMap_gradient hn hp).hasDerivAt_line (isSmoothField_slice hz t)
    (isSmoothField_slice hk t) y
  have h4 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : V) :
      HasDerivAt (fun s : ℝ => s • a) a 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const a
  have h5 (s : ℝ) (i : Fin 3) :
      frameDeriv D.frame i ((0 + s • c) t) y = s * frameDeriv D.frame i (c t) y := by
    have h6 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (c t) y :=
      (hc.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    rw [zero_add]
    exact frameDeriv_clm_apply D.frame i (ContinuousLinearMap.mul ℝ ℝ s) h6
  have h6 : HasDerivAt
      (fun s : ℝ => (orbitDirection he D.field ((z + s • k) t) ((0 + s • c) t)).1 y)
        ((orbitDirection he D.field (z t) (c t)).1 y) 0 := by
    refine (h4 _).congr_of_eventuallyEq (.of_forall fun s => funext fun i => ?_)
    simp only [orbitDirection, h5, Pi.smul_apply, smul_eq_mul]
    exact mul_left_comm _ _ _
  have h7 : HasDerivAt
      (fun s : ℝ => (orbitDirection he D.field ((z + s • k) t) ((0 + s • c) t)).2 y)
        ((orbitDirection he D.field (z t) (c t)).2 y) 0 := by
    refine (((h4 (c t y)).smul ((h4 (spinorSMul (direction he D.field y) Complex.I
      ((k t).2 y))).const_add (spinorSMul (direction he D.field y) Complex.I
        ((z t).2 y)))).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp [orbitDirection]
    · simp [orbitDirection, spinorSMul_add, spinorSMul_smul]
  simp only [pathEquiv_add_smul, equation_path (h1 _), hL, h2]
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (HasDerivAt.prodMk
    ((((h4 _).const_add _).add h3.1).add h6) ((((h4 _).const_add _).add h3.2).add h7))

end FurtherProofs.MonopoleKnot.SliceDatum
