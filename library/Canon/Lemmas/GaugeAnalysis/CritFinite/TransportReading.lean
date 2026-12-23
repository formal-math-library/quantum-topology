/-
Transports along a family of curves read in the gauges of patches.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.Intertwiner
import Canon.Lemmas.GaugeAnalysis.CritFinite.TransportBounds
import Canon.Lemmas.GaugeAnalysis.WebFrameFamily

/-!
# Transports in the gauges of patches

A smooth family of transports of a connection along curves, read on a patch after a gauge, solves
the linear equation whose coefficient is the gauged form pulled back by the lift of the curves to
the patch; the curvature of the pulled back form is the curvature pulled back.  On common points of
two patches the readings differ by the change of gauge.

## Main definitions

* `GaugeAnalysis.pullCoeff`: a form pulled back to coefficients on velocities.
* `GaugeAnalysis.Patch.transportReading`.

## Main results

* `GaugeAnalysis.transportCurvature_pullCoeff`.
* `GaugeAnalysis.Patch.fderiv_transportReading`: the equation.
* `GaugeAnalysis.Patch.transportReading_eq_change`: the law on overlaps.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Gauge.RadialGauge

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

section PullCoeff

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The components `c` of a form pulled back by `γ`, as coefficients on velocities. -/
def pullCoeff (c : Fin 3 → Coord 3 → 𝔸) (γ : Y → Coord 3) (p : Y) : Y →L[ℝ] 𝔸 :=
  (∑ ν, (EuclideanSpace.proj (𝕜 := ℝ) ν).smulRight (c ν (γ p))).comp (fderiv ℝ γ p)

/-- The value of the pulled back coefficients. -/
theorem pullCoeff_apply (c : Fin 3 → Coord 3 → 𝔸) (γ : Y → Coord 3) (p w : Y) :
    pullCoeff c γ p w = ∑ ν, fderiv ℝ γ p w ν • c ν (γ p) := by
  simp [pullCoeff]

variable {ι : Type*} {k : ℕ} {γ : Y → Coord 3} {W O K : Set Y} {U : Set (Coord 3)}

/-- **Pulled back forms of bounded families are bounded.** -/
theorem IsBoundedFamily.pullCoeff {c : ι → Fin 3 → Coord 3 → 𝔸}
    (hc : ∀ ν, IsBoundedFamily k (fun n => c n ν) U) (hW : IsOpen W) (hO : IsOpen O)
    (hγ : ContDiffOn ℝ ∞ γ O) (hK : IsCompact K) (hWK : W ⊆ K) (hKO : K ⊆ O)
    (hmap : MapsTo γ W U) (w : Y) :
    IsBoundedFamily k (fun n p => GaugeAnalysis.pullCoeff (c n) γ p w) W := by
  refine (IsBoundedFamily.sum Finset.univ hW fun ν _ => ?_).congr
    fun n p _ => pullCoeff_apply (c n) γ p w
  exact (IsBoundedFamily.of_smooth (ι := ι) (k := k) hW hO
    ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
      ((hγ.fderiv_of_isOpen hO le_rfl).clm_apply (contDiffOn_const (c := w)))) hK hWK hKO).bilinear
    ((hc ν).comp_right hW hO hγ hK hWK hKO hmap) (ContinuousLinearMap.lsmul ℝ ℝ (E := 𝔸))

/-- Pulled back arrays of pairs of components of bounded families are bounded. -/
theorem IsBoundedFamily.pullPair {G : ι → Fin 3 → Fin 3 → Coord 3 → 𝔸}
    (hG : ∀ μ ν, IsBoundedFamily k (fun n => G n μ ν) U) (hW : IsOpen W) (hO : IsOpen O)
    (hγ : ContDiffOn ℝ ∞ γ O) (hK : IsCompact K) (hWK : W ⊆ K) (hKO : K ⊆ O)
    (hmap : MapsTo γ W U) (v w : Y) : IsBoundedFamily k (fun n p =>
      ∑ μ, ∑ ν, (_root_.fderiv ℝ γ p v μ * _root_.fderiv ℝ γ p w ν) • G n μ ν (γ p)) W := by
  refine IsBoundedFamily.sum Finset.univ hW fun μ _ => IsBoundedFamily.sum Finset.univ hW
    fun ν _ => ?_
  exact (IsBoundedFamily.of_smooth (ι := ι) (k := k) hW hO
    (((EuclideanSpace.proj (𝕜 := ℝ) μ).contDiff.comp_contDiffOn
      ((hγ.fderiv_of_isOpen hO le_rfl).clm_apply (contDiffOn_const (c := v)))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) ν).contDiff.comp_contDiffOn
        ((hγ.fderiv_of_isOpen hO le_rfl).clm_apply (contDiffOn_const (c := w)))))
    hK hWK hKO).bilinear
    ((hG μ ν).comp_right hW hO hγ hK hWK hKO hmap) (ContinuousLinearMap.lsmul ℝ ℝ (E := 𝔸))

/-- **The curvature of a pulled back form is the curvature pulled back.** -/
theorem transportCurvature_pullCoeff {c : Fin 3 → Coord 3 → 𝔸} {γ : ℝ × Y → Coord 3}
    {p : ℝ × Y} (hγ : ContDiffAt ℝ ∞ γ p) (hc : ∀ ν, DifferentiableAt ℝ (c ν) (γ p))
    (v w : ℝ × Y) : transportCurvature (GaugeAnalysis.pullCoeff c γ) v w p =
      ∑ μ, ∑ ν, (fderiv ℝ γ p v μ * fderiv ℝ γ p w ν) • formCurvature c μ ν (γ p) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ γ) p :=
    (hγ.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
  have h2 := hd.hasFDerivAt
  have key : ∀ v w, fderiv ℝ (fun z => GaugeAnalysis.pullCoeff c γ z w) p v =
      ∑ ν, (fderiv ℝ γ p w ν • fderiv ℝ (c ν) (γ p) (fderiv ℝ γ p v) +
        fderiv ℝ (fderiv ℝ γ) p v w ν • c ν (γ p)) := fun v w => by
    have h : HasFDerivAt (fun z => ∑ ν, fderiv ℝ γ z w ν • c ν (γ z)) _ p :=
      HasFDerivAt.fun_sum fun ν _ => ((EuclideanSpace.proj (𝕜 := ℝ) ν).hasFDerivAt.comp p
        (h2.clm_apply (hasFDerivAt_const w p))).smul
          ((hc ν).hasFDerivAt.comp p (hγ.differentiableAt (by simp)).hasFDerivAt)
    simp only [pullCoeff_apply]
    rw [h.fderiv]
    simp
  have hexp : ∀ (v : ℝ × Y) ν, fderiv ℝ (c ν) (γ p) (fderiv ℝ γ p v) =
      ∑ μ, fderiv ℝ γ p v μ • fderiv ℝ (c ν) (γ p) (EuclideanSpace.single μ 1) := fun v ν => by
    conv_lhs => rw [show fderiv ℝ γ p v = ∑ μ, fderiv ℝ γ p v μ • EuclideanSpace.single μ (1 : ℝ)
      by ext i; simp [Pi.single_apply], map_sum]
    simp
  have hsymm := ((hγ.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt
    (by simp)).eq v w
  show fderiv ℝ (fun z => GaugeAnalysis.pullCoeff c γ z w) p v -
    fderiv ℝ (fun z => GaugeAnalysis.pullCoeff c γ z v) p w + _ = _
  rw [key, key]
  simp only [pullCoeff_apply, hsymm, hexp, Finset.sum_add_distrib,
    add_sub_add_right_eq_sub, Finset.sum_mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
    Finset.smul_sum, formCurvature, smul_add, smul_sub, Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) (congrArg₂ (· - ·) ?_ ?_)
  · rw [Finset.sum_comm]
    simp only [mul_comm (fderiv ℝ γ p w _)]
  · rfl
  · simp only [mul_comm (fderiv ℝ γ p w _)]
  · rw [Finset.sum_comm]

end PullCoeff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)}

namespace Patch

variable (a b : Patch A)

/-- A transport along the curves `q (·, y)` read on the patch after the gauge `u`. -/
def transportReading (u : Coord 3 → End3) (q : ℝ × Coord 2 → M)
    (v : Coord 2 → ℝ → A.Index → Coord 3 → End3) (p : ℝ × Coord 2) : End3 :=
  star (u (a.pointInv (q p))) * v p.2 p.1 a.index (a.toFun (a.pointInv (q p)))

variable [IsManifold I ∞ M] {q : ℝ × Coord 2 → M}

/-- The lift to a patch is smooth. -/
theorem contDiffAt_pointInv_comp (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q) {p : ℝ × Coord 2}
    (hp : q p ∈ a.point '' a.source) : ContDiffAt ℝ ∞ (fun z => a.pointInv (q z)) p :=
  contMDiffAt_iff_contDiffAt.1 ((a.contMDiffOn_pointInv.contMDiffAt
    ((a.isOpen_image a.isOpen_source subset_rfl).mem_nhds hp)).comp p (hq p))

omit [IsManifold I ∞ M] in
/-- The points over the cube of a patch form an open set. -/
theorem isOpen_preimage_cube (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q) :
    IsOpen (q ⁻¹' (a.point '' cube 3 1)) :=
  (a.isOpen_image (isOpen_cube 1) (a.cube_subset le_rfl)).preimage hq.continuous

variable {P : BifoldBundle A} {B : FrameOneForm A} {t₁ t₂ : ℝ} {Ω : Set (Coord 2)}
  {v : Coord 2 → ℝ → A.Index → Coord 3 → End3} {p : ℝ × Coord 2}

/-- Near a point over a patch, the lift lies over the curves. -/
theorem eventually_lift (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q)
    (hp : q p ∈ a.point '' a.source) : ∀ᶠ z in 𝓝 p,
      a.toFun (a.pointInv (q z)) ∈ (rotationFrames P).dom a.index ∧
        (rotationFrames P).chart a.index (a.toFun (a.pointInv (q z))) = q z := by
  filter_upwards [((a.isOpen_image a.isOpen_source subset_rfl).preimage hq.continuous).mem_nhds hp]
    with z hz
  exact ⟨a.mapsTo (a.point_pointInv hz).1, (a.point_pointInv hz).2⟩

/-- The lift to the chart of a patch is smooth. -/
theorem contDiffAt_toFun_pointInv (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q)
    (hp : q p ∈ a.point '' a.source) :
    ContDiffAt ℝ ∞ (fun z => a.toFun (a.pointInv (q z))) p :=
  (a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds (a.point_pointInv hp).1)).comp p
    (a.contDiffAt_pointInv_comp hq hp)

variable (hq : ContMDiff 𝓘(ℝ, ℝ × Coord 2) I ∞ q)
  (hv : (rotationFrames P).IsTransportFamily (fun _ => formPotential B) q t₁ t₂ Ω v)

include hq hv in
/-- A smooth family of transports is smooth along the lift to a patch. -/
theorem contDiffAt_frameValue (hp : p ∈ Ioo t₁ t₂ ×ˢ Ω) (hpa : q p ∈ a.point '' a.source) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Coord 2 => v z.2 z.1 a.index (a.toFun (a.pointInv (q z)))) p :=
  hv.2 a.index _ p.1 p.2 hp.1 hp.2 (a.contDiffAt_toFun_pointInv hq hpa) (a.eventually_lift hq hpa)

include hq hv in
/-- The equation of transport along the lift to a patch, in the frames of its chart. -/
theorem fderiv_frameValue (hp : p ∈ Ioo t₁ t₂ ×ˢ Ω)
    (hpa : q p ∈ a.point '' a.source) :
    fderiv ℝ (fun z : ℝ × Coord 2 => v z.2 z.1 a.index (a.toFun (a.pointInv (q z)))) p (1, 0) =
      -pullCoeff (a.pullForm B) (fun z => a.pointInv (q z)) p (1, 0) *
        v p.2 p.1 a.index (a.toFun (a.pointInv (q p))) := by
  obtain ⟨t, y⟩ := p
  set γ : ℝ × Coord 2 → Coord 3 := fun z => a.pointInv (q z)
  set δ : ℝ → Coord 3 := fun s => a.toFun (γ (s, y))
  have hline : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Coord 2)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  have hev : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 δ s ∧ δ s ∈ (rotationFrames P).dom a.index ∧
      (rotationFrames P).chart a.index (δ s) = q (s, y) ∧ s ∈ Ioo t₁ t₂ := by
    filter_upwards [hline.continuousAt.eventually (a.eventually_lift (P := P) hq hpa),
      hline.continuousAt.preimage_mem_nhds
        (((a.isOpen_image a.isOpen_source subset_rfl).preimage hq.continuous).mem_nhds hpa),
      isOpen_Ioo.mem_nhds hp.1] with s hs hsa hst
    exact ⟨((a.contDiffAt_toFun_pointInv hq hsa).comp s (f := fun s : ℝ => (s, y))
      (contDiffAt_id.prodMk contDiffAt_const)).of_le (by simp), hs.1, hs.2, hst⟩
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  have hIcc : ∀ s ∈ Icc (t - ε) (t + ε), s ∈ Metric.closedBall t ε := fun s hs => by
    rwa [Real.closedBall_eq_Icc]
  have hd := ((hv.1 y hp.2).1.2 (t - ε) (t + ε) a.index δ
    (hball (hIcc _ (left_mem_Icc.2 (by linarith)))).2.2.2.1.le
    (hball (hIcc _ (right_mem_Icc.2 (by linarith)))).2.2.2.2.le
    (fun s hs => (hball (hIcc s hs)).1.contDiffWithinAt)
    fun s hs => ⟨(hball (hIcc s hs)).2.1, (hball (hIcc s hs)).2.2.1⟩).2 t
      ⟨by linarith, by linarith⟩
  have hγd : DifferentiableAt ℝ γ (t, y) :=
    (a.contDiffAt_pointInv_comp hq hpa).differentiableAt (by simp)
  have had : DifferentiableAt ℝ a.toFun (γ (t, y)) :=
    (a.contDiffOn_toFun.differentiableOn (by simp)).differentiableAt
      (a.isOpen_source.mem_nhds (a.point_pointInv hpa).1)
  have hδ : deriv δ t = fderiv ℝ a.toFun (γ (t, y)) (fderiv ℝ γ (t, y) (1, 0)) :=
    (had.hasFDerivAt.comp_hasDerivAt t
      (hγd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, y)) t hline)).deriv
  have hf := ((a.contDiffAt_frameValue hq hv hp hpa).differentiableAt (by simp)).hasFDerivAt
  rw [(hf.comp_hasDerivAt (f := fun s : ℝ => (s, y)) t hline).unique hd, hδ]
  congr 2
  set z := fderiv ℝ γ (t, y) (1, 0)
  rw [pullCoeff_apply]
  conv_lhs => rw [show z = ∑ ν, z ν • EuclideanSpace.single ν (1 : ℝ) by
    ext i; simp [Pi.single_apply], map_sum, map_sum]
  exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, map_smul]; rfl

variable {u : Coord 3 → End3}

include hq hv in
/-- A reading is smooth. -/
theorem contDiffOn_transportReading (hu : ContDiffOn ℝ ∞ u (cube 3 1)) :
    ContDiffOn ℝ ∞ (a.transportReading u q v)
      ((Ioo t₁ t₂ ×ˢ Ω) ∩ q ⁻¹' (a.point '' cube 3 1)) := by
  rintro p ⟨hp, hpa⟩
  have hps : q p ∈ a.point '' a.source := image_mono (a.cube_subset le_rfl) hpa
  refine (ContDiffAt.mul ((starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contDiffAt.comp p ?_)
    (a.contDiffAt_frameValue hq hv hp hps)).contDiffWithinAt
  exact (hu.contDiffAt ((isOpen_cube 1).mem_nhds (a.pointInv_mem le_rfl hpa))).comp p
    (a.contDiffAt_pointInv_comp hq hps)

include hq hv in
/-- **The equation of transport in a gauge.** -/
theorem fderiv_transportReading (hu : a.IsGauge B u) (hp : p ∈ Ioo t₁ t₂ ×ˢ Ω)
    (hpa : q p ∈ a.point '' cube 3 1) :
    fderiv ℝ (a.transportReading u q v) p (1, 0) =
      -pullCoeff (a.gaugedForm B u) (fun z => a.pointInv (q z)) p (1, 0) *
        a.transportReading u q v p := by
  set γ : ℝ × Coord 2 → Coord 3 := fun z => a.pointInv (q z)
  have hps : q p ∈ a.point '' a.source := image_mono (a.cube_subset le_rfl) hpa
  have hx : γ p ∈ cube 3 1 := a.pointInv_mem le_rfl hpa
  have hγd : DifferentiableAt ℝ γ p :=
    (a.contDiffAt_pointInv_comp hq hps).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ u (γ p) :=
    (hu.1.differentiableOn (by simp)).differentiableAt ((isOpen_cube 1).mem_nhds hx)
  have hR := mem_unitary_of_isRotation (hu.2.1 _ hx)
  have hs : fderiv ℝ (fun z => star (u (γ z))) p (1, 0) =
      -(star (u (γ p)) * fderiv ℝ u (γ p) (fderiv ℝ γ p (1, 0)) * star (u (γ p))) := by
    rw [fderiv_star_apply_of_unitary (u := fun z => u (γ z)) (a.isOpen_preimage_cube hq)
      (hud.comp p hγd) (fun z hz => mem_unitary_of_isRotation
        (hu.2.1 _ (a.pointInv_mem le_rfl hz))) hpa,
      show (fun z => u (γ z)) = u ∘ γ from rfl, fderiv_comp p hud hγd]
    rfl
  show fderiv ℝ (fun z : ℝ × Coord 2 => star (u (γ z)) * v z.2 z.1 a.index (a.toFun (γ z))) p _ = _
  have hsd : DifferentiableAt ℝ (fun z => star (u (γ z))) p := (hud.comp p hγd).star
  rw [fderiv_mul_apply hsd
    ((a.contDiffAt_frameValue hq hv hp hps).differentiableAt (by simp)), hs,
    a.fderiv_frameValue hq hv hp hps, PatchLink.fderiv_gauge hu hx]
  have e : formPotential B a.index (a.toFun (γ p))
      (fderiv ℝ a.toFun (γ p) (fderiv ℝ γ p (1, 0))) =
        pullCoeff (a.pullForm B) γ p (1, 0) := by
    set z := fderiv ℝ γ p (1, 0)
    rw [pullCoeff_apply]
    conv_lhs => rw [show z = ∑ ν, z ν • EuclideanSpace.single ν (1 : ℝ) by
      ext i; simp [Pi.single_apply], map_sum, map_sum]
    exact Finset.sum_congr rfl fun ν _ => by rw [map_smul, map_smul]; rfl
  rw [e, ← pullCoeff_apply (a.gaugedForm B u) γ p (1, 0)]
  show _ = _ * (star (u (γ p)) * _)
  simp only [mul_sub, sub_mul, ← mul_assoc, (Unitary.mem_iff.1 hR).1,
    one_mul, mul_neg, neg_mul, neg_sub]
  simp only [mul_assoc, (Unitary.mem_iff.1 hR).2, one_mul]
  abel

include hv in
/-- **On common points of two patches the readings differ by the change of gauge.** -/
theorem transportReading_eq_change {u' : Coord 3 → End3}
    (hu : ∀ x ∈ cube 3 1, IsRotation (u x)) (hp : p.1 ∈ Icc t₁ t₂ ∧ p.2 ∈ Ω)
    (hpa : q p ∈ a.point '' cube 3 1) (hpb : q p ∈ b.point '' cube 3 1) :
    b.transportReading u' q v p =
      (a.overlap b 1 le_rfl).change P u u' (a.pointInv (q p)) * a.transportReading u q v p := by
  have ha := a.point_pointInv (image_mono (a.cube_subset le_rfl) hpa)
  have hb := b.point_pointInv (image_mono (b.cube_subset le_rfl) hpb)
  have hl : (a.overlap b 1 le_rfl).map (a.pointInv (q p)) = b.pointInv (q p) :=
    congrArg b.pointInv ha.2
  have hR := mem_unitary_of_isRotation (hu _ (a.pointInv_mem le_rfl hpa))
  simp only [transportReading, PatchLink.change, hl]
  rw [(hv.1 p.2 hp.2).1.1 p.1 hp.1 a.index b.index (a.toFun (a.pointInv (q p)))
    (a.mapsTo ha.1) (b.toFun (b.pointInv (q p))) (b.mapsTo hb.1) ha.2 hb.2]
  show star (u' _) * (P.transition _ _ _ _ * _) = _
  simp only [mul_assoc, ← mul_assoc (u (a.pointInv (q p))) (star _), (Unitary.mem_iff.1 hR).2,
    one_mul]

end Patch

end GaugeAnalysis

end
