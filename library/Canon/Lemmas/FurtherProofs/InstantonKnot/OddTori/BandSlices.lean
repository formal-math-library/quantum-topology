/-
Irreducible slices from a band of curves in a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SlicedLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Band
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Slices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductVolume

/-!
# Irreducible slices from a band in a surface

A neck in the product of a surface and a torus is cut into slices which are the products of the
surface and the first circle.  The products of the curves of a band in the surface with this circle
are tori in the slices.  If the bundle is odd over them, then connections with little energy on the
neck have irreducible slices.

## Main results

* `FurtherProofs.InstantonKnot.volume_squareCircle`: the length of the circle.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.of_slice`: odd tori in slices.
* `FurtherProofs.InstantonKnot.MetricFrame.IsBand.exists_Ioo_subset_irreducibles`: irreducible
  slices.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Real

noncomputable section

namespace FurtherProofs.InstantonKnot

section Circle

/-- The length of the circle is `√π`. -/
theorem volume_squareCircle :
    squareCircle.volume = ENNReal.ofReal √π • FlatTorus.haar 1 := by
  have h0 : 0 < √π := sqrt_pos.2 pi_pos
  have h1 : squareCircle.frame = fun i q =>
      ∑ j, ((√π)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j • FlatTorus.torusFrame j q := by
    funext i q
    obtain rfl := Subsingleton.elim i 0
    simp [squareCircle]
  have h2 : ((√π)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det = (√π)⁻¹ := by simp
  have h3 : IsUnit ((√π)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)).det := by
    rw [h2]
    exact (inv_pos.2 h0).ne'.isUnit
  rw [MetricFrame.volume, h1, frameVolume_matrix_smul FlatTorus.isLocalFrameOn_torusFrame h3,
    FlatTorus.frameVolume_torusFrame_eq_haar, h2, abs_of_pos (inv_pos.2 h0),
    ENNReal.ofReal_inv_of_pos h0, inv_inv]

/-- The unit interval covers the circle once. -/
private theorem map_proj_restrict_unitInterval :
    (volume.restrict (Icc (0 : ℝ) 1)).map (fun y => FlatTorus.proj !₂[y]) = FlatTorus.haar 1 := by
  let f : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
  have hf : MeasurePreserving f :=
    (PiLp.volume_preserving_toLp (Fin 1)).comp (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h1 : f ⁻¹' FlatTorus.unitBox 1 = Ico 0 1 := by
    ext z
    simp [FlatTorus.unitBox, f]
  have h2 : volume.restrict (Icc (0 : ℝ) 1) = volume.restrict (f ⁻¹' FlatTorus.unitBox 1) := by
    rw [h1]
    exact Measure.restrict_congr_set Ico_ae_eq_Icc.symm
  have h3 : (fun y : ℝ => FlatTorus.proj !₂[y]) = FlatTorus.proj ∘ f := by
    funext z
    refine congrArg FlatTorus.proj (PiLp.ext fun i => ?_)
    fin_cases i
    rfl
  rw [h2, h3, ← Measure.map_map FlatTorus.continuous_proj.measurable f.measurable,
    (hf.restrict_preimage_emb f.measurableEmbedding _).map_eq, FlatTorus.map_proj_restrict_unitBox]

/-- The length of a vector on the circle. -/
private theorem sum_coeff_squareCircle_sq_eq (q : FlatTorus 1) (r : ℝ) :
    ∑ i, squareCircle.coeff i q (!₂[r] : EuclideanSpace ℝ (Fin 1)) ^ 2 = π * r ^ 2 := by
  have h0 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have h1 : (!₂[r] : EuclideanSpace ℝ (Fin 1)) =
      ∑ i, (fun _ => √π * r : Fin 1 → ℝ) i • squareCircle.frame i q := by
    show _ = ∑ i : Fin 1, (√π * r) • (√π)⁻¹ • EuclideanSpace.single i (1 : ℝ)
    ext i
    fin_cases i
    simp
    field_simp
  rw [h1]
  simp only [squareCircle.coeff_sum_smul]
  simp [mul_pow, sq_sqrt pi_pos.le]

end Circle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

section Prod

variable [IsManifold I ∞ B] [IsManifold J ∞ N] {m n : ℕ}

/-- The lengths of vectors in a product. -/
private theorem sum_coeff_prod_sq_eq (T : MetricFrame I B m) (T' : MetricFrame J N n) (p : B × N)
    (v : E) (w : E') : ∑ i, (T.prod T').coeff i p ((v, w) : E × E') ^ 2 =
      ∑ i, T.coeff i p.1 v ^ 2 + ∑ j, T'.coeff j p.2 w ^ 2 := by
  have h1 : ((v, w) : E × E') = ∑ i, Fin.append (fun i => T.coeff i p.1 v)
      (fun j => T'.coeff j p.2 w) i • (T.prod T').frame i p := by
    refine Eq.trans ?_ (sum_smul_productFrame _ _).symm
    simp only [Fin.append_left, Fin.append_right]
    exact Prod.ext (T.sum_coeff_smul p.1 v).symm (T'.sum_coeff_smul p.2 w).symm
  rw [h1]
  simp only [(T.prod T').coeff_sum_smul]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **The bundle over a slice** is odd over the tori in the slice. -/
theorem QuaternionBundle.IsOddTorus.of_slice {T₀ : MetricFrame J N n} {F₀ : QuaternionBundle T₀}
    {T : MetricFrame I B (n + 1)} {F : QuaternionBundle T} {j : OpenPartialHomeomorph (ℝ × N) B}
    (hj : F₀.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j) {t : ℝ}
    (ht : ∀ y, (t, y) ∈ j.source) {φ : ℝ × ℝ → N} (h : F.IsOddTorus fun z => j (t, φ z)) :
    F₀.IsOddTorus φ := by
  obtain ⟨V, p, q, hV, hp, hq, hpq⟩ := h.exists_frame
  have h1 (z : ℝ × ℝ) : j.symm (j (t, φ z)) = (t, φ z) := j.left_inv (ht _)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ φ := fun z => by
    have h3 := (hj.contMDiffOn_symm.contMDiffAt
      (j.open_target.mem_nhds (j.map_source (ht (φ z))))).comp z (h.contMDiff z)
    refine (contMDiffAt_snd.comp z h3).congr_of_eventuallyEq (.of_forall fun y => ?_)
    exact (congrArg Prod.snd (h1 y)).symm
  refine ⟨h2, fun z => congrArg Prod.snd (j.injOn (ht _) (ht _) (h.apply_add_left z)),
    fun z => congrArg Prod.snd (j.injOn (ht _) (ht _) (h.apply_add_right z)), V, p, q,
    ⟨hV.map_mul, fun {z l} u hl => ?_⟩, hp, hq, hpq⟩
  have hk := T.mem_source_index (j (t, φ z))
  have h3 := hj.symm.contMDiffAt_transition (k := l) (l := T.index (j (t, φ z)))
    (j.map_source (ht (φ z))) (by rw [h1]; exact hl) hk
  refine ((h3.comp z (h.contMDiff z)).contDiffAt.clm_apply
    (hV.contDiffAt u hk)).congr_of_eventuallyEq (.of_forall fun y => ?_)
  refine Eq.trans ?_ (congrArg (F₀.toMetricBundle.cylinder.turn l (j.symm (j (t, φ y))))
    ((F.turn (T.index (j (t, φ z))) (j (t, φ y))).symm_apply_apply (V y u)).symm)
  rw [h1]
  rfl

end Prod

section Band

variable {α : ℝ × ℝ → B}

/-- The parameters of the surface. -/
private def left : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  ContinuousLinearMap.prod (.fst ℝ ℝ _) (.fst ℝ ℝ ℝ ∘L .snd ℝ _ _)

/-- The parameter of the circle. -/
private def right : ℝ × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun _ => .snd ℝ ℝ ℝ ∘L .snd ℝ _ _

private theorem right_apply (p : ℝ × (ℝ × ℝ)) : right p = !₂[p.2.2] := by
  ext i
  fin_cases i
  simp [right]

/-- The band of tori. -/
private def band (α : ℝ × ℝ → B) (p : ℝ × (ℝ × ℝ)) : B × FlatTorus 1 :=
  (α (left p), FlatTorus.proj (right p))

private theorem contMDiff_band (hα : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ α) :
    ContMDiff 𝓘(ℝ, ℝ × (ℝ × ℝ)) (I.prod (𝓡 1)) ∞ (band α) :=
  (hα.comp left.contDiff.contMDiff).prodMk
    ((FlatTorus.contMDiff_proj ∞).comp right.contDiff.contMDiff)

private theorem mfderiv_band (hα : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ α) (p u : ℝ × (ℝ × ℝ)) :
    mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (I.prod (𝓡 1)) (band α) p u =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I α (left p) (left u), right u) : E × EuclideanSpace ℝ (Fin 1)) := by
  have h1 := (hα.mdifferentiableAt (x := left p) (by simp)).hasMFDerivAt.comp p
    left.hasFDerivAt.hasMFDerivAt
  have h2 := ((FlatTorus.contMDiff_proj ∞).mdifferentiableAt (x := right p)
    (by simp)).hasMFDerivAt.comp p right.hasFDerivAt.hasMFDerivAt
  rw [FlatTorus.mfderiv_proj] at h2
  exact congrArg (fun L : ℝ × (ℝ × ℝ) →L[ℝ] E × EuclideanSpace ℝ (Fin 1) => L u)
    (h1.prodMk h2).mfderiv

variable [IsManifold I ∞ B] [IsManifold J ∞ N] {T₂ : MetricFrame I B 2} {T₀ : MetricFrame J N 3}
  {Φ : B × FlatTorus 1 ≃ₜ N} {a : ℝ} {c : ℝ≥0}

/-- The lengths of the tangent vectors of the tori. -/
private theorem sum_coeff_band_sq_eq (hα : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ α)
    (hΦ : (T₂.prod squareCircle).IsIsometry T₀ Φ.toOpenPartialHomeomorph) (p u : ℝ × (ℝ × ℝ)) :
    ∑ i, T₀.coeff i ((Φ ∘ band α) p)
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) J (Φ ∘ band α) p u) ^ 2 =
    ∑ i, T₂.coeff i (α (left p)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I α (left p) (left u)) ^ 2 +
      π * u.2.2 ^ 2 := by
  have h1 : mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) J (Φ ∘ band α) p u = mfderiv (I.prod (𝓡 1)) J Φ (band α p)
      (mfderiv 𝓘(ℝ, ℝ × (ℝ × ℝ)) (I.prod (𝓡 1)) (band α) p u) :=
    congrArg (fun L : ℝ × (ℝ × ℝ) →L[ℝ] E' => L u) (mfderiv_comp p
      ((hΦ.contMDiffOn.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp))
      ((contMDiff_band hα).mdifferentiableAt (by simp)))
  rw [h1]
  refine (hΦ.sum_coeff_sq_eq (mem_univ (band α p)) _).trans ?_
  rw [mfderiv_band hα, right_apply]
  refine (sum_coeff_prod_sq_eq T₂ squareCircle (band α p) _ _).trans ?_
  rw [sum_coeff_squareCircle_sq_eq]
  rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I B]
  [MeasurableSpace B] [BorelSpace B]

/-- The measure of the band of tori in the product. -/
private theorem smul_map_band_le [SecondCountableTopology B] (h : T₂.IsBand α a c) :
    ENNReal.ofReal √π • (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1)).map (band α) ≤
      (c : ℝ≥0∞) • (T₂.prod squareCircle).volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc.symm : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ) :=
    volume_preserving_prodAssoc.symm
  have h2 : (MeasurableEquiv.prodAssoc.symm : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ) ⁻¹'
      (Icc (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1 := by
    ext p
    simp only [MeasurableEquiv.prodAssoc, mem_preimage, mem_prod, mem_Icc, Prod.le_def]
    simp
    tauto
  have h3 := h1.restrict_preimage (measurableSet_Icc.prod measurableSet_Icc :
    MeasurableSet (Icc (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
  rw [h2] at h3
  have h4 : Continuous fun y : ℝ => FlatTorus.proj !₂[y] :=
    FlatTorus.continuous_proj.comp (by fun_prop)
  have h5 : band α = Prod.map α (fun y : ℝ => FlatTorus.proj !₂[y]) ∘
      (MeasurableEquiv.prodAssoc.symm : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ) :=
    funext fun p => congrArg (fun y => (α (left p), FlatTorus.proj y)) (right_apply p)
  rw [h5, ← Measure.map_map (h.contMDiff.continuous.measurable.prodMap h4.measurable)
    h1.measurable, h3.map_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.map_prod_map _ _ h.contMDiff.continuous.measurable h4.measurable,
    map_proj_restrict_unitInterval, MetricFrame.volume_prod, volume_squareCircle,
    Measure.prod_smul_right, smul_comm (c : ℝ≥0∞), ← Measure.prod_smul_left (c : ℝ≥0∞)]
  exact fun s => mul_le_mul_right (Measure.prod_mono h.map_le le_rfl s) _

variable [CompactSpace B] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace N] [BorelSpace N]

/-- The measure of the band of tori in the slice. -/
private theorem map_comp_band_le (hα : T₂.IsBand α a c)
    (hΦ : (T₂.prod squareCircle).IsIsometry T₀ Φ.toOpenPartialHomeomorph) :
    (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1)).map (Φ ∘ band α) ≤
      ((c / (√π).toNNReal : ℝ≥0) : ℝ≥0∞) • T₀.volume := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H B
  have h0 : ENNReal.ofReal √π ≠ 0 := (ENNReal.ofReal_pos.2 (sqrt_pos.2 pi_pos)).ne'
  have h1 : (T₂.prod squareCircle).volume.map Φ = T₀.volume := by
    obtain ⟨S, hS, hm, h1, -⟩ := hΦ.exists_regauge
    rw [← T₀.volume_regauge hS hm]
    simpa using h1.map_restrict
  rw [← h1, ← Measure.map_smul, ← Measure.map_map Φ.continuous.measurable
    (contMDiff_band hα.contMDiff).continuous.measurable]
  refine Measure.map_mono (fun s => ?_) Φ.continuous.measurable
  have h2 : (ENNReal.ofReal √π)⁻¹ * (ENNReal.ofReal √π *
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1)).map (band α) s) ≤
        (ENNReal.ofReal √π)⁻¹ * (c * (T₂.prod squareCircle).volume s) :=
    mul_le_mul_right (smul_map_band_le hα s) _
  rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ENNReal.ofReal_ne_top, one_mul, ← mul_assoc,
    mul_comm _ (c : ℝ≥0∞), ← div_eq_mul_inv] at h2
  rwa [ENNReal.coe_div (ENNReal.coe_ne_zero.1 h0)]

variable [T2Space B] [J.Boundaryless] [CompactSpace N] [T2Space N] [ConnectedSpace N]

/-- **Irreducible slices from a band in a surface**: the energy on a piece of a neck is small
compared with its length and with the band.  The slices are isometric to the product of the surface
and a circle. -/
theorem MetricFrame.IsBand.exists_Ioo_subset_irreducibles (hα : T₂.IsBand α a c)
    (hΦ : (T₂.prod squareCircle).IsIsometry T₀ Φ.toOpenPartialHomeomorph)
    {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4} {F : QuaternionBundle T}
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      F.IsOddTorus fun z => (α (s, z.1), FlatTorus.proj !₂[z.2, t]))
    {F₀ : QuaternionBundle T₀} {j : OpenPartialHomeomorph (ℝ × N) (B × FlatTorus 2)} {O : Set ℝ}
    (hj : F₀.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) {θ : ℝ → AddCircle (1 : ℝ)}
    (hθ : ∀ t ∈ O, ∀ p, j (t, Φ p) = (p.1, torusPoint p.2 (θ t))) {s t : ℝ} (hst : Icc s t ⊆ O)
    {A : B × FlatTorus 2 → PropertyP.FormSpace} (hA : F.IsConnection A)
    (he : a ^ 2 * (c * ∫ x in j '' (Icc s t ×ˢ univ), F.energyDensity A x ∂T.volume) <
      √π * (t - s)) :
    ∃ u v, u < v ∧ Ioo u v ⊆ Ioo s t ∧
      ∀ r ∈ Ioo u v, QuaternionBundle.sliceForm j r A ∈ F₀.irreducibles := by
  have hE : 0 ≤ ∫ x in j '' (Icc s t ×ˢ univ), F.energyDensity A x ∂T.volume :=
    integral_nonneg fun x => F.energyDensity_nonneg A x
  have h0 : 0 < t - s := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) he) (sqrt_nonneg π)
  refine FurtherProofs.InstantonKnot.exists_Ioo_subset_irreducibles (W := ℝ)
    (Φ := Φ ∘ band α) (D := Icc 0 1) (a := a) (b := √π) hA hj hO hst
    ((contMDiffOn_univ.1 hΦ.contMDiffOn).comp (contMDiff_band hα.contMDiff)) isCompact_Icc
    (fun w hw => ?_) (map_comp_band_le hα hΦ) (fun p hp => ?_) (fun p hp => ?_) ?_
  · have hs : s ∈ O := hst ⟨le_rfl, (sub_pos.1 h0).le⟩
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (θ s)
    refine .of_slice hj (t := s) (fun y => hO ▸ ⟨hs, trivial⟩) ?_
    convert hF w hw r using 2 with z
    refine (hθ s hs _).trans (congrArg (Prod.mk (α (w, z.1))) ?_)
    rw [← hr]
    refine (torusPoint_proj (right (w, z)) r).trans ?_
    rw [right_apply]
    rfl
  · refine (sum_coeff_band_sq_eq hα.contMDiff hΦ p _).trans_le ?_
    have h1 : left (0, (1, 0)) = (0, 1) := by simp [left]
    rw [h1]
    refine le_of_eq_of_le (by simp) (hα.sum_coeff_sq_le (left p) ?_)
    exact ⟨⟨hp.1.1, hp.2.1.1⟩, hp.1.2, hp.2.2.1⟩
  · refine (sum_coeff_band_sq_eq hα.contMDiff hΦ p _).trans_le ?_
    have h1 : left (0, (0, 1)) = 0 := by simp [left]
    rw [h1]
    refine (congrArg (fun v => ∑ i, T₂.coeff i (α (left p)) v ^ 2 + π * (1 : ℝ) ^ 2)
      (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I α (left p)))).trans_le ?_
    simp [sq_sqrt pi_pos.le]
  · have h1 : √π * √π = π := mul_self_sqrt pi_pos.le
    have h2 : ((c / (√π).toNNReal : ℝ≥0) : ℝ) = c / √π := by simp
    have h3 : 0 < √π := sqrt_pos.2 pi_pos
    rw [h2, Real.volume_real_Icc_of_le zero_le_one, sub_zero, mul_one]
    calc a ^ 2 * √π ^ 2 * (c / √π * ∫ x in j '' (Icc s t ×ˢ univ), F.energyDensity A x ∂T.volume)
        = √π * (a ^ 2 * (c * ∫ x in j '' (Icc s t ×ˢ univ), F.energyDensity A x ∂T.volume)) := by
          field_simp
      _ < √π * (√π * (t - s)) := mul_lt_mul_of_pos_left he h3
      _ = π * (t - s) := by rw [← mul_assoc, h1]
      _ ≤ π ^ 2 * (t - s) := mul_le_mul_of_nonneg_right
        (le_self_pow₀ (by linarith [two_le_pi]) two_ne_zero) h0.le

end Band

end FurtherProofs.InstantonKnot
