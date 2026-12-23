/-
The perturbed Chern-Simons-Dirac functional along a neck of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Density
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Identification
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Linearisation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialFlow

/-!
# The functional along a neck

On a neck of a four-manifold the Chern-Simons functional of the slices of a connection decreases by
the charge.  The perturbed Chern-Simons-Dirac functional of the slices of a monopole decreases by
the square of its gradient.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.hasDerivAt_chernSimonsDirac`: connections.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.timeDeriv_add_gradient_add`: the slices of a
  monopole follow the gradient.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.hasDerivAt_comp_slice`: functions of the slices of
  monopoles.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.hasDerivAt_functional`: monopoles.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (contMDiff_direction)

section Path

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)
  (c c' : ℝ → Y → ℝ) (z z' : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y)

/-- Paths of pairs are added point by point. -/
theorem toPath_add : toPath he hu h0 (c + c') (z + z') p =
    toPath he hu h0 c z p + toPath he hu h0 c' z' p := by
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 p.2
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · exact Fin.cases rfl (fun i => add_div _ _ _) i
  · refine (hr _).trans ((add_mul _ _ _).trans ?_)
    exact (congrArg₂ (· + ·) (hr _) (hr _)).symm

/-- A path of pairs times a function of the time. -/
theorem toPath_smul (χ : ℝ → ℝ) : toPath he hu h0 (fun t => χ t • c t) (fun t => χ t • z t) p =
    χ p.1 • toPath he hu h0 c z p := by
  obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 p.2
  refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
  · exact Fin.cases rfl (fun i => mul_div_assoc _ _ _) i
  · refine (hr _).trans (Eq.trans ?_ (congrArg (χ p.1 • ·) (hr _)).symm)
    exact smul_mul_assoc (χ p.1) ((z p.1).2 p.2) (r : ℍ[ℝ])

variable {he hu h0 c z} in
private theorem eq_zero_of_toPath {t : ℝ} (h : ∀ y, toPath he hu h0 c z (t, y) = 0) : z t = 0 := by
  refine Prod.ext (funext fun y => funext fun i => ?_) (funext fun y => ?_)
  · have h1 : (z t).1 y i / 2 = 0 := congrArg (fun q : PairSpace => q.fst i.succ) (h y)
    simpa using h1
  · have h1 : toSpinor he hu h0 (z t).2 y = 0 := congrArg WithLp.snd (h y)
    exact norm_eq_zero.1 ((norm_toSpinor he hu h0).symm.trans (norm_eq_zero.2 h1))

end Path

/-- The scalar product is additive in the second field. -/
theorem fieldInner_add_right {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {x h k : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hh : IsSmoothField h) (hk : IsSmoothField k) :
    fieldInner e x (h + k) = fieldInner e x h + fieldInner e x k := by
  have h1 (x h : MonopoleFloer.Field Y) : fieldInner e x h = fieldInner e h x := by
    simp only [fieldInner, real_inner_comm, mul_comm]
  rw [h1, fieldInner_add_left he hh hk hx, h1, h1 k]

private theorem isSmoothField_of_isSmoothFamily {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (t : ℝ) : IsSmoothField (z t) := by
  have h : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => (t, y) :=
    contMDiff_const.prodMk contMDiff_id
  exact ⟨hz.1.comp h, hz.2.comp h⟩

private theorem timeDeriv_one_fst {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsSmoothFamily z) (t : ℝ) (y : Y) (i : Fin 3) :
    (timeDeriv 1 z t).1 y i = deriv (fun s => (z s).1 y i) t := by
  have h : ContDiff ℝ ∞ fun s => (z s).1 y :=
    (hz.1.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
  rw [timeDeriv_one]
  exact (hasDerivAt_pi.1 (h.differentiable (by simp) t).hasDerivAt i).deriv.symm

/-- The perturbed functional has the perturbed gradient. -/
theorem SliceDatum.isGradientOf_functional (D : SliceDatum) : IsGradientOf D.frame D.functional
    (gradient D.isLocalFrameOn D.field D.perturbation) :=
  IsGradientOf.chernSimonsDirac_add D.contMDiff_field D.field_ne_zero
    D.isTame.exists_gradient.choose_spec.2 D.isTame.smooth

namespace SpincBundle.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck)
  {v : M → PairSpace} {t : ℝ}

/-- A field on the neck is the pair of its two paths. -/
theorem toPath_time_slice (v : M → PairSpace) (p : ℝ × N.datum.Slice) :
    toPath N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero (N.time v)
      (N.slice v) p = v (N.map p) :=
  congrFun (N.datum.pathEquiv.apply_symm_apply fun p => v (N.map p)) p

variable {N}

variable (N) in
/-- The times of a neck are an open set. -/
theorem isOpen_times [Nonempty N.datum.Slice] : IsOpen N.times := by
  obtain ⟨y⟩ := ‹Nonempty N.datum.Slice›
  convert N.map.open_source.preimage (Continuous.prodMk_left y) using 1
  ext t
  simp [N.source_map]

/-- A section over the neck, cut off in the time, is one over the cylinder. -/
private theorem isSmooth_cutoff (χ : ContDiffBump t) (hχ : Metric.closedBall t χ.rOut ⊆ N.times)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F' : MetricBundle N.datum.metric.cylinder V} {F : MetricBundle T V}
    (h : F'.IsIdentification F N.map) {f : M → V} (hf : F.IsSmooth f) :
    F'.IsSmooth fun p => χ p.1 • f (N.map p) := by
  refine MetricBundle.isSmooth_iff.2 fun p => ?_
  by_cases hp : p.1 ∈ Metric.closedBall t χ.rOut
  · have hp' : p ∈ N.map.source := N.source_map ▸ ⟨hχ hp, trivial⟩
    exact MetricBundle.IsSmoothAt.smul ((χ.contDiff.contMDiff.comp contMDiff_fst) p)
      ((h.isSmoothAt_comp_iff hp').2 (hf.isSmoothAt _))
  · refine (MetricBundle.isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq ?_
    filter_upwards [(Metric.isClosed_closedBall.isOpen_compl.preimage continuous_fst).mem_nhds
      hp] with q hq
    have h1 : χ q.1 = 0 := χ.zero_of_le_dist (not_le.1 fun h' => hq h').le
    rw [h1, zero_smul]
    rfl

/-- Near a time of the neck a smooth field is a smooth path. -/
theorem exists_path (hv : S.pairs.IsSmooth v) (ht : N.times ∈ 𝓝 t) :
    ∃ (c : ℝ → N.datum.Slice → ℝ) (z : ℝ → MonopoleFloer.Field N.datum.Slice),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
        (fun p : ℝ × N.datum.Slice => (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2)) ∧
      ∀ᶠ s in 𝓝 t, c s = N.time v s ∧ z s = N.slice v s := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.1 ht
  let χ : ContDiffBump t := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχ : Metric.closedBall t χ.rOut ⊆ N.times :=
    (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hs
  refine ⟨fun s => χ s • N.time v s, fun s => χ s • N.slice v s, (isSmooth_toPath
    N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
      (c := fun s => χ s • N.time v s) (z := fun s => χ s • N.slice v s)).1 ?_, ?_⟩
  · obtain ⟨h2, h3⟩ := MetricBundle.isSmooth_prod.1 hv
    have h5 := (N.isIdentification_plus.toIsIdentification.trivial (V := ℝ)).forms
    have h6 := isSmooth_cutoff χ hχ h5 h2
    have h7 := isSmooth_cutoff χ hχ N.isIdentification_plus h3
    have h4 : N.datum.spinc.pairs.IsSmooth fun p => χ p.1 • v (N.map p) :=
      MetricBundle.isSmooth_prod.2 ⟨h6, h7⟩
    refine Eq.subst (motive := N.datum.spinc.pairs.IsSmooth) (funext fun p => ?_) h4
    exact ((toPath_smul _ _ _ _ _ _ _).trans (congrArg _ (N.toPath_time_slice v p))).symm
  · filter_upwards [χ.eventuallyEq_one] with s hs
    simp [hs]

/-- The slices of a smooth field are smooth. -/
theorem isSmoothField_slice (hv : S.pairs.IsSmooth v) (ht : t ∈ N.times) :
    IsSmoothField (N.slice v t) := by
  rcases isEmpty_or_nonempty N.datum.Slice with hY | hY
  · exact ⟨fun y => hY.elim y, fun y => hY.elim y⟩
  obtain ⟨c, z, hz, hcz⟩ := exists_path hv (N.isOpen_times.mem_nhds ht)
  exact hcz.self_of_nhds.2 ▸ isSmoothField_of_isSmoothFamily
    ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
      (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩ t

/-- Scalar products of fields on the slices depend continuously on the time. -/
theorem continuousOn_fieldInner_slice (N : S.Neck) (hv : S.pairs.IsSmooth v)
    {q q' : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hq : IsSmoothMap q) (hq' : IsSmoothMap q') : ContinuousOn
      (fun t => fieldInner N.datum.frame (q (N.slice v t)) (q' (N.slice v t))) N.times := by
  rcases isEmpty_or_nonempty N.datum.Slice with hY | hY
  · simp only [fieldInner, Measure.eq_zero_of_isEmpty (frameVolume _), integral_zero_measure]
    exact continuousOn_const
  intro t ht
  obtain ⟨c, z, hz, hcz⟩ := exists_path hv (N.isOpen_times.mem_nhds ht)
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  refine ((contDiff_fieldInner N.datum.isLocalFrameOn (hq.isSmoothFamily hzs)
    (hq'.isSmoothFamily hzs)).continuous.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [hcz] with s hs
  rw [hs.2]

/-- Near a point of the neck a field is the pair of its two paths. -/
theorem eventuallyEq_toPath {c : ℝ → N.datum.Slice → ℝ}
    {z : ℝ → MonopoleFloer.Field N.datum.Slice}
    (h : ∀ᶠ s in 𝓝 t, c s = N.time v s ∧ z s = N.slice v s) (y : N.datum.Slice) :
    v ∘ N.map =ᶠ[𝓝 (t, y)] toPath N.datum.isLocalFrameOn N.datum.contMDiff_field
      N.datum.field_ne_zero c z := by
  filter_upwards [(continuousAt_fst (p := (t, y))).eventually h] with q hq
  refine (N.toPath_time_slice v q).symm.trans ?_
  simp only [toPath, hq.1, hq.2]

private theorem hasDerivAt_of_isEmpty {Y : Type*} [IsEmpty Y] (f : MonopoleFloer.Field Y → ℝ)
    (x : ℝ → MonopoleFloer.Field Y) {r : ℝ} (hr : r = 0) : HasDerivAt (fun s => f (x s)) r t := by
  have h1 : (fun s => f (x s)) = fun _ => f 0 :=
    funext fun s => congrArg f (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  rw [h1, hr]
  exact hasDerivAt_const t _

/-- The term of a neck on a slice. -/
theorem term_one_map (N : S.Neck) (v : M → PairSpace) (ht : t ∈ N.times) (y : N.datum.Slice) :
    N.term 1 v (N.map (t, y)) =
      N.datum.pathEquiv (0, fun t => N.datum.perturbation (N.slice v t)) (t, y) := by
  have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
  rw [term, if_pos (N.map.map_source hy), N.map.left_inv hy, Pi.one_apply, one_smul]

variable [BoundarylessManifold I M]

/-- The curvature on a slice. -/
theorem curvature_map_succ (N : S.Neck) (hv : S.pairs.IsSmooth v) (ht : t ∈ N.times)
    (y : N.datum.Slice) (i : Fin 3) :
    S.curvature (fun x => (v x).fst) (i + 1).succ (i + 2).succ (N.map (t, y)) =
      starCurvature N.datum.isLocalFrameOn N.datum.field (N.slice v t).1 y i / 2 := by
  have : Nonempty N.datum.Slice := ⟨y⟩
  obtain ⟨c, z, hz, hcz⟩ := exists_path hv (N.isOpen_times.mem_nhds ht)
  have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
  refine (curvature_comp N.isIdentification_plus hy
    ((MetricBundle.isSmooth_prod.1 hv).1.isDiffAt _) _ _).symm.trans ?_
  refine (curvature_congr ((eventuallyEq_toPath hcz y).mono fun _ hq => congrArg _ hq) _ _).trans ?_
  rw [← hcz.self_of_nhds.2]
  exact curvature_toPath_succ N.datum.isLocalFrameOn N.datum.contMDiff_field N.datum.field_ne_zero
    hz i

/-- **The Chern-Simons functional along a neck** decreases by the charge. -/
theorem hasDerivAt_chernSimonsDirac (N : S.Neck) (hv : S.pairs.IsSmooth v) (ht : t ∈ N.times) :
    HasDerivAt (fun s =>
        chernSimonsDirac N.datum.isLocalFrameOn N.datum.field ((N.slice v s).1, 0))
      (-∫ y, S.chargeDensity (fun x => (v x).fst) (N.map (t, y)) ∂frameVolume N.datum.frame) t := by
  rcases isEmpty_or_nonempty N.datum.Slice with hY | hY
  · refine hasDerivAt_of_isEmpty (fun x => chernSimonsDirac N.datum.isLocalFrameOn N.datum.field
      (x.1, 0)) (N.slice v) ?_
    rw [Measure.eq_zero_of_isEmpty (frameVolume _), integral_zero_measure, neg_zero]
  obtain ⟨c, z, hz, hcz⟩ := exists_path hv (N.isOpen_times.mem_nhds ht)
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hdir := contMDiff_direction he N.datum.field hu h0
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c t) :=
    (contDiff_fst.comp_contMDiff hz).comp (contMDiff_const.prodMk contMDiff_id)
  set w : ℝ → MonopoleFloer.Field N.datum.Slice := fun s => ((z s).1, 0) with hw
  have hws : IsSmoothFamily w :=
    ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz, contMDiff_const⟩
  have hwt : IsSmoothField (w t) := isSmoothField_of_isSmoothFamily hws t
  have h1 := (isGradientOf_chernSimonsDirac he N.datum.field hu h0).hasDerivAt_comp he
    (fun n z hz => isSmoothFamily_gradient he hdir hz) hws t
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (hcz.mono fun s hs => by simp only [hw, hs.2])
  have hws' := isSmoothField_of_isSmoothFamily (isSmoothFamily_timeDeriv hws 1) t
  have h6 := fieldInner_add_right he (isSmoothField_gradient he hdir hwt) hws'
    (isSmoothField_orbitDirection hc hdir hwt)
  rw [fieldInner_gradient_zero_orbitDirection hc hu h0 hwt, add_zero] at h6
  rw [← h6, fieldInner, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  -- the charge at a point of the slice
  have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
  have h2 (i k : Fin 4) : S.curvature (fun x => (v x).fst) i k (N.map (t, y)) =
      N.datum.spinc.curvature (fun p => (toPath he hu h0 c z p).fst) i k (t, y) :=
    (curvature_comp N.isIdentification_plus hy
      ((MetricBundle.isSmooth_prod.1 hv).1.isDiffAt _) i k).symm.trans
        (curvature_congr ((eventuallyEq_toPath hcz y).mono fun _ hq => congrArg _ hq) i k)
  have h3 (i : Fin 3) : S.curvature (fun x => (v x).fst) 0 i.succ (N.map (t, y)) =
      deriv (fun s => (z s).1 y i) t / 2 - frameDeriv N.datum.frame i (c t) y :=
    (h2 _ _).trans (curvature_toPath_zero he hu h0 hz i)
  have h4 (i : Fin 3) : S.curvature (fun x => (v x).fst) (i + 1).succ (i + 2).succ (N.map (t, y)) =
      starCurvature he N.datum.field (z t).1 y i / 2 :=
    (N.curvature_map_succ hv ht y i).trans (by rw [hcz.self_of_nhds.2])
  have h5 (i : Fin 3) : (timeDeriv 1 w t + orbitDirection he N.datum.field (w t) (c t)).1 y i =
      deriv (fun s => (z s).1 y i) t + -2 * frameDeriv N.datum.frame i (c t) y :=
    congrArg (· + _) (timeDeriv_one_fst hws t y i)
  have h7 : (timeDeriv 1 w t + orbitDirection he N.datum.field (w t) (c t)).2 y = 0 := by
    simp [timeDeriv_one, hw, orbitDirection, SeibergWitten.spinorSMul]
  have h8 (i : Fin 3) : (gradient he N.datum.field (fun _ => 0) (w t)).1 y i =
      starCurvature he N.datum.field (z t).1 y i := by
    simp [gradient, hw, SeibergWitten.im_quadratic_eq_cliffordCLM]
  simp only [chargeDensity, h3, h4, h5, h7, h8, inner_zero_right, Fin.sum_univ_three]
  ring

/-- **The equations along a neck** are those of the flow of the gradient. -/
theorem timeDeriv_add_gradient_add (N : S.Neck) (hv : S.pairs.IsSmooth v) (ht : t ∈ N.times)
    {q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (h : ∀ y, S.equation v (N.map (t, y)) +
      N.datum.pathEquiv (0, fun t => q (N.slice v t)) (t, y) = 0)
    {c : ℝ → N.datum.Slice → ℝ} {z : ℝ → MonopoleFloer.Field N.datum.Slice}
    (hz : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × N.datum.Slice => (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2))
    (hcz : ∀ᶠ s in 𝓝 t, c s = N.time v s ∧ z s = N.slice v s) :
    timeDeriv 1 z t + gradient N.datum.isLocalFrameOn N.datum.field q (z t) +
      orbitDirection N.datum.isLocalFrameOn N.datum.field (z t) (c t) = 0 := by
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  have h3 := eq_zero_of_toPath (he := he) (hu := hu) (h0 := h0) (t := t) fun y => by
    have h5 := (equation_comp N.isIdentification_plus (N.source_map ▸ ⟨ht, trivial⟩ :
      (t, y) ∈ N.map.source) (hv.isDiffAt _)).symm.trans ((equation_congr
        (eventuallyEq_toPath hcz y)).trans (congrFun (equation_toPath he hu h0 hz) (t, y)))
    exact (toPath_add he hu h0 _ _ _ _ _).trans ((congrArg (· + _) h5).symm.trans (h y))
  have h4 : timeDeriv 1 z t = (fun y i => deriv (fun t => (z t).1 y i) t,
      fun y => deriv (fun t => (z t).2 y) t) :=
    Prod.ext (funext fun y => funext (timeDeriv_one_fst hzs t y)) (by rw [timeDeriv_one])
  rw [h4, gradient_eq_add, congrArg q hcz.self_of_nhds.2]
  refine Eq.trans ?_ h3
  rw [Pi.add_apply, ← add_assoc]
  exact add_right_comm _ _ _

/-- **Functions of the slices of a monopole.**  If the gradient of a function is orthogonal to the
gauge orbits, its derivative along a neck is minus the scalar product with the gradient of the
functional. -/
theorem hasDerivAt_comp_slice (N : S.Neck) (hv : S.pairs.IsSmooth v) (ht : t ∈ N.times)
    (h : ∀ y, S.equation v (N.map (t, y)) + N.term 1 v (N.map (t, y)) = 0)
    {f : MonopoleFloer.Field N.datum.Slice → ℝ}
    {q : MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hf : IsGradientOf N.datum.frame f q) (hq : IsSmoothMap q)
    (hq0 : ∀ x c, IsSmoothField x → ContMDiff (𝓡 3) 𝓘(ℝ) ∞ c → fieldInner N.datum.frame (q x)
      (orbitDirection N.datum.isLocalFrameOn N.datum.field x c) = 0) :
    HasDerivAt (fun s => f (N.slice v s)) (-fieldInner N.datum.frame (q (N.slice v t)) (gradient
      N.datum.isLocalFrameOn N.datum.field N.datum.perturbation (N.slice v t))) t := by
  set g := gradient N.datum.isLocalFrameOn N.datum.field N.datum.perturbation (N.slice v t)
  rcases isEmpty_or_nonempty N.datum.Slice with hY | hY
  · refine hasDerivAt_of_isEmpty f (N.slice v) ?_
    rw [fieldInner, Measure.eq_zero_of_isEmpty (frameVolume _), integral_zero_measure, neg_zero]
  obtain ⟨c, z, hz, hcz⟩ := exists_path hv (N.isOpen_times.mem_nhds ht)
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hdir := contMDiff_direction he N.datum.field hu h0
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (c t) :=
    (contDiff_fst.comp_contMDiff hz).comp (contMDiff_const.prodMk contMDiff_id)
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  have hzt := isSmoothField_of_isSmoothFamily hzs t
  have hg : g = gradient he N.datum.field N.datum.perturbation (z t) :=
    congrArg (gradient he N.datum.field N.datum.perturbation) hcz.self_of_nhds.2.symm
  refine ((hf.hasDerivAt_comp he hq hzs t).congr_deriv ?_).congr_of_eventuallyEq
    (hcz.mono fun s hs => congrArg f hs.2.symm)
  have hw := isSmoothField_of_isSmoothFamily (isSmoothFamily_timeDeriv hzs 1) t
  have ho := isSmoothField_orbitDirection hc hdir hzt
  have h2 : timeDeriv 1 z t + orbitDirection he N.datum.field (z t) (c t) = -g := by
    rw [eq_neg_iff_add_eq_zero, add_right_comm, hg]
    exact N.timeDeriv_add_gradient_add hv ht (fun y => N.term_one_map v ht y ▸ h y) hz hcz
  have h3 := fieldInner_add_right he (isSmoothField_apply hq hzt) hw ho
  rw [h2, hq0 _ _ hzt hc, add_zero] at h3
  rw [← h3, ← hcz.self_of_nhds.2, fieldInner, fieldInner, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, inner_neg_right, mul_neg,
    Finset.sum_neg_distrib, neg_add_rev]
  ring

/-- **The functional of a monopole along a neck** decreases by the square of its gradient. -/
theorem hasDerivAt_functional (N : S.Neck) (hv : S.pairs.IsSmooth v) (ht : t ∈ N.times)
    (h : ∀ y, S.equation v (N.map (t, y)) + N.term 1 v (N.map (t, y)) = 0) :
    let g := gradient N.datum.isLocalFrameOn N.datum.field N.datum.perturbation (N.slice v t)
    HasDerivAt (fun s => N.datum.functional (N.slice v s)) (-fieldInner N.datum.frame g g) t :=
  N.hasDerivAt_comp_slice hv ht h N.datum.isGradientOf_functional
    (isSmoothMap_gradient (contMDiff_direction N.datum.isLocalFrameOn N.datum.field
      N.datum.contMDiff_field N.datum.field_ne_zero) N.datum.isTame.smooth) fun _ _ hx hc =>
    fieldInner_gradient_orbitDirection hc N.datum.contMDiff_field N.datum.field_ne_zero
      N.datum.isTame hx

end SpincBundle.Neck

end FurtherProofs.MonopoleKnot
