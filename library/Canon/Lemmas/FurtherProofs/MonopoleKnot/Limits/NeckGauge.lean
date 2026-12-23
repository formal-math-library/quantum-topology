/-
Gauge transformations of pairs on a neck as functions on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TurnPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.GaugeLimits

/-!
# Gauge transformations on necks

On a neck of a four-manifold a gauge transformation is a function on the cylinder.  It acts on the
slices of a pair, and its derivative by the time changes the time component of the form.

## Main results

* `FurtherProofs.MonopoleKnot.gauge_comp`: identifications.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.slabField_gauge`: the transforms on a neck.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.slabField_turnPath`: paths in two gauges.
-/

open scoped Manifold ContDiff Quaternion ENNReal Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold I' ∞ N] {T : MetricFrame I M 4} {T' : MetricFrame I' N 4}
  {j : OpenPartialHomeomorph N M} {x : N}

/-- Identifications carry gauge transforms to gauge transforms. -/
theorem gauge_comp (h : T'.IsIdentification T j) (hx : x ∈ j.source) {g : M → ℂ}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g (j x)) (v : M → PairSpace) :
    gauge T' (g ∘ j) (v ∘ j) x = gauge T g v (j x) := by
  have h1 : gaugeForm T' (g ∘ j) x = gaugeForm T g (j x) := PiLp.ext fun i =>
    congrArg (fun w => ((g (j x))⁻¹ * w).im) (h.frameDeriv_comp hx i hg)
  rw [gauge, gauge, h1]
  rfl

end Comp

section Turn

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- Gauge transformations that depend on the time are smooth functions on the cylinder. -/
theorem contMDiff_phaseTurn {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => phaseTurn θ g p.1 p.2 :=
  contMDiff_bilin (ContinuousLinearMap.mul ℝ ℂ) ((show ContDiff ℝ ∞ fun t : ℝ =>
    Complex.exp ((t / 2 : ℝ) * Complex.I) from ((Complex.ofRealCLM.contDiff.comp
      (contDiff_id.div_const 2)).mul contDiff_const).cexp).comp_contMDiff hθ)
    (hg.1.comp contMDiff_snd)

end Turn

section Path

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  {hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))} {h0 : ∀ x, u x ≠ 0}

/-- The pair on the cylinder at a point determines the function of the path there. -/
theorem slabField_congr {c c' : ℝ → Y → ℝ} {z z' : ℝ → MonopoleFloer.Field Y} {p : ℝ × Y}
    (h : toPath he hu h0 c z p = toPath he hu h0 c' z' p) :
    slabField (fun t y => 2 * c t y) z p = slabField (fun t y => 2 * c' t y) z' p := by
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 p.2
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · refine Fin.cases (congrArg (fun q : PairSpace => 2 * q.fst 0) h) (fun i => ?_) i
    have h1 : (z p.1).1 p.2 i / 2 = (z' p.1).1 p.2 i / 2 :=
      congrArg (fun q : PairSpace => q.fst i.succ) h
    exact (div_left_inj' two_ne_zero).1 h1
  · have h1 : toSpinor he hu h0 (z p.1).2 p.2 = toSpinor he hu h0 (z' p.1).2 p.2 :=
      congrArg WithLp.snd h
    rw [hr, hr] at h1
    exact (Unitary.mulRight ℝ r).injective h1

end Path

namespace SpincBundle.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck) {v : M → PairSpace}

/-- **Gauge transforms on a neck** as functions on the cylinder. -/
theorem slabField_gauge {h : ℝ × N.datum.Slice → ℂ}
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ h) (v : M → PairSpace) {p : ℝ × N.datum.Slice}
    (hp : p ∈ N.map.source) :
    slabField (fun t y => 2 * N.time (gauge T (h ∘ N.map.symm) v) t y)
        (N.slice (gauge T (h ∘ N.map.symm) v)) p =
      slabField (fun t y => 2 * (N.time v t y - ((h (t, y))⁻¹ * deriv (fun t => h (t, y)) t).im))
        (fun t => gaugeField N.datum.isLocalFrameOn N.datum.field (fun y => h (t, y))
          (N.slice v t)) p := by
  have hj := N.isIdentification_plus.toIsIdentification
  refine slabField_congr (he := N.datum.isLocalFrameOn) (hu := N.datum.contMDiff_field)
    (h0 := N.datum.field_ne_zero) ((N.toPath_time_slice _ p).trans ?_)
  have h1 : MDifferentiableAt I 𝓘(ℝ, ℂ) (h ∘ N.map.symm) (N.map p) :=
    ((hh _).comp (N.map p) (hj.contMDiffAt_symm hp)).mdifferentiableAt (by simp)
  have h2 : (h ∘ N.map.symm) ∘ N.map =ᶠ[𝓝 p] h := by
    filter_upwards [N.map.open_source.mem_nhds hp] with q hq
    exact congrArg h (N.map.left_inv hq)
  have h3 : v ∘ N.map = toPath N.datum.isLocalFrameOn N.datum.contMDiff_field
    N.datum.field_ne_zero (N.time v) (N.slice v) := funext fun q => (N.toPath_time_slice v q).symm
  rw [← gauge_comp hj hp h1, gauge_congr h2, h3]
  exact congrFun (gauge_toPath _ _ _ hh) p

/-- The transform of the trajectory of a pair as the function of a path in another gauge. -/
theorem slabField_turnPath {θ θ' : ℝ → N.datum.Slice → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N.datum.Slice => θ p.1 p.2)
    (hθ' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N.datum.Slice => θ' p.1 p.2)
    {g : N.datum.Slice → ℂ} (hg : g ∈ gaugeGroup N.datum.Slice)
    {z : ℝ → MonopoleFloer.Field N.datum.Slice} {t : ℝ} (ht : t ∈ N.times)
    (h1 : phaseTime θ t = fun y => 2 * N.time v t y)
    (h2 : turnPath N.datum.isLocalFrameOn N.datum.field θ 1 z t = N.slice v t)
    (y : N.datum.Slice) :
    let w := gauge T ((fun p => phaseTurn (θ' - θ) g p.1 p.2) ∘ N.map.symm) v
    slabField (fun t y => 2 * N.time w t y) (N.slice w) (t, y) = slabField (phaseTime θ')
      (turnPath N.datum.isLocalFrameOn N.datum.field θ' g z) (t, y) := by
  have hd : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : ℝ × N.datum.Slice => (θ' - θ) p.1 p.2 := hθ'.sub hθ
  have hone : (1 : N.datum.Slice → ℂ) ∈ gaugeGroup N.datum.Slice :=
    ⟨contMDiff_const, fun _ => norm_one⟩
  refine (N.slabField_gauge (contMDiff_phaseTurn hd hg) v (N.source_map ▸ ⟨ht, trivial⟩)).trans ?_
  have h3 : gaugeField N.datum.isLocalFrameOn N.datum.field (phaseTurn (θ' - θ) g t)
      (N.slice v t) = turnPath N.datum.isLocalFrameOn N.datum.field θ' g z t := by
    rw [← h2, turnPath, gaugeField_gaugeField N.datum.field_ne_zero
      (phaseTurn_mem_gaugeGroup hd hg t) (phaseTurn_mem_gaugeGroup hθ hone t), turnPath]
    refine congrArg (fun k => gaugeField _ _ k (z t)) (funext fun y => ?_)
    rw [phaseTurn, phaseTurn, phaseTurn, Pi.one_apply, mul_one, ← mul_assoc, ← Complex.exp_add,
      ← add_mul, ← Complex.ofReal_add, Pi.sub_apply, Pi.sub_apply, ← add_div, add_sub_cancel]
  have h4 : 2 * (N.time v t y - ((phaseTurn (θ' - θ) g t y)⁻¹ *
      deriv (fun t => phaseTurn (θ' - θ) g t y) t).im) = phaseTime θ' t y := by
    have h5 {θ : ℝ → N.datum.Slice → ℝ} (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : ℝ × N.datum.Slice => θ p.1 p.2) :
        HasDerivAt (fun s => θ s y) (-phaseTime θ t y) t := by
      rw [phaseTime, neg_neg]
      exact (IsSmoothFunctionFamily.differentiableAt hθ y t).hasDerivAt
    have h6 := ((((h5 hθ').sub (h5 hθ)).div_const 2).ofReal_comp.mul_const
      Complex.I).cexp.mul_const (g y)
    have h7 : phaseTurn (θ' - θ) g t y ≠ 0 :=
      norm_ne_zero_iff.1 (by simp [(phaseTurn_mem_gaugeGroup hd hg t).2 y])
    have h8 : (phaseTurn (θ' - θ) g t y)⁻¹ * deriv (fun t => phaseTurn (θ' - θ) g t y) t =
        ((-phaseTime θ' t y - -phaseTime θ t y) / 2 : ℝ) * Complex.I := by
      rw [inv_mul_eq_iff_eq_mul₀ h7]
      exact h6.deriv.trans (mul_right_comm _ _ _)
    rw [h8, Complex.im_ofReal_mul, Complex.I_im, mul_one, h1]
    ring
  exact WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => Fin.cases h4 (fun i =>
    congrFun (congrFun (congrArg Prod.fst h3) y) i) i) (congrFun (congrArg Prod.snd h3) y))

end SpincBundle.Neck

/-- The velocity at a time depends on the path near the time. -/
theorem gaugeVelocity_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) {c c' : ℝ → Y → ℝ} {w w' : ℝ → MonopoleFloer.Field Y}
    {t : ℝ} (hc : c t = c' t) (hw : w =ᶠ[𝓝 t] w') :
    gaugeVelocity he u c w t = gaugeVelocity he u c' w' t := by
  have h1 : timeDeriv 1 w t = timeDeriv 1 w' t := by
    rw [timeDeriv_one, timeDeriv_one]
    exact Prod.ext
      (funext fun y => (hw.fun_comp fun x : MonopoleFloer.Field Y => x.1 y).deriv_eq)
      (funext fun y => (hw.fun_comp fun x : MonopoleFloer.Field Y => x.2 y).deriv_eq)
  rw [gaugeVelocity, gaugeVelocity, h1, hc, hw.self_of_nhds]

end FurtherProofs.MonopoleKnot
