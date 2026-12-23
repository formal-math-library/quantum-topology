/-
A gap which does not depend on the metric of a long circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Band
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TorusArea

/-!
# A gap for long circles

Let a bundle over the product of a surface and a torus be odd over the products of the curves of a
band in the surface with the first circle of the torus.  The second circle may have any metric.  If
the energy of a connection is small compared with the length of this circle, then its covariant
derivative bounds test sections in `L²`.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsBand.exists_hasGap`: the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Module Real
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The length of a vector along which the metric is not changed. -/
private theorem sum_coeff_stretch_sq_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {G : T.Stretch} {x : M} {r : ℝ}
    (hG : G.toFun x = Matrix.diagonal ![1, 1, 1, r]) {c : Fin 4 → ℝ} (hc : c 3 = 0) :
    ∑ i, (T.stretch G).coeff i x (∑ i, c i • T.frame i x) ^ 2 = ∑ i, c i ^ 2 := by
  have h1 : ∑ i, c i • T.frame i x = ∑ i, c i • (T.stretch G).frame i x := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (T.stretch G).frame i x = (![1, 1, 1, r] : Fin 4 → ℝ) i • T.frame i x := by
      show ∑ j, G.toFun x i j • T.frame j x = _
      rw [hG]
      simp [Matrix.diagonal_apply, ite_smul]
    rw [h2]
    fin_cases i <;> simp [hc]
  simp only [h1, (T.stretch G).coeff_sum_smul]

/-- The image of a measure with a density. -/
private theorem map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {Φ : X → Y} (hΦ : Measurable Φ) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity fun x => f (Φ x)).map Φ = (μ.map Φ).withDensity f := by
  ext s hs
  rw [Measure.map_apply hΦ hs, withDensity_apply _ (hΦ hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hΦ]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {α : ℝ × ℝ → B}

/-- The band of tori. -/
private def band (α : ℝ × ℝ → B) (p : (ℝ × ℝ) × (ℝ × ℝ)) : B × FlatTorus 2 :=
  (α (p.1.1, p.2.1), FlatTorus.proj !₂[p.2.2, p.1.2])

/-- The parameters of the surface. -/
private def left : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (.fst ℝ ℝ ℝ ∘L .fst ℝ _ _).prod (.fst ℝ ℝ ℝ ∘L .snd ℝ _ _)

/-- The parameters of the torus. -/
private def right : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi ![.snd ℝ ℝ ℝ ∘L .snd ℝ _ _, .snd ℝ ℝ ℝ ∘L .fst ℝ _ _]

private theorem right_apply (p : (ℝ × ℝ) × (ℝ × ℝ)) : right p = !₂[p.2.2, p.1.2] := by
  ext i
  fin_cases i <;> simp [right]

private theorem eq_of_left_eq {u u' : (ℝ × ℝ) × (ℝ × ℝ)} (h : left u = left u')
    (h' : right u = right u') : u = u' := by
  have h1 := Prod.ext_iff.1 h
  rw [right_apply, right_apply] at h'
  exact Prod.ext (Prod.ext h1.1 (congrFun (congrArg WithLp.ofLp h') 1))
    (Prod.ext h1.2 (congrFun (congrArg WithLp.ofLp h') 0))

omit [TopologicalSpace B] in
private theorem band_eq : band α = fun p => (α (left p), FlatTorus.proj (right p)) :=
  funext fun p => by rw [right_apply]; rfl

variable (hα : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ α)
include hα

omit [IsManifold I ∞ B] in
private theorem contMDiff_band :
    ContMDiff 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (I.prod (𝓡 2)) ∞ (band α) := by
  rw [band_eq]
  exact (hα.comp left.contDiff.contMDiff).prodMk
    ((FlatTorus.contMDiff_proj ∞).comp right.contDiff.contMDiff)

omit [IsManifold I ∞ B] in
private theorem mfderiv_band (p u : (ℝ × ℝ) × (ℝ × ℝ)) :
    mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (I.prod (𝓡 2)) (band α) p u =
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) I α (left p) (left u), right u) : E × EuclideanSpace ℝ (Fin 2)) := by
  rw [band_eq]
  have h1 := (hα.mdifferentiableAt (x := left p) (by simp)).hasMFDerivAt.comp p
    left.hasFDerivAt.hasMFDerivAt
  have h2 := ((FlatTorus.contMDiff_proj ∞).mdifferentiableAt (x := right p)
    (by simp)).hasMFDerivAt.comp p right.hasFDerivAt.hasMFDerivAt
  rw [FlatTorus.mfderiv_proj] at h2
  exact congrArg (fun L : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] E × EuclideanSpace ℝ (Fin 2) => L u)
    (h1.prodMk h2).mfderiv

variable {T₂ : MetricFrame I B 2}

/-- The differential of the band in the frame of the product. -/
private theorem mfderiv_band_eq_sum {p u : (ℝ × ℝ) × (ℝ × ℝ)} {c : Fin 2 → ℝ}
    (hc : mfderiv 𝓘(ℝ, ℝ × ℝ) I α (left p) (left u) = ∑ i, c i • T₂.frame i (α (left p))) :
    mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (I.prod (𝓡 2)) (band α) p u =
      ∑ i, (Fin.append c fun j => √π * right u j : Fin (2 + 2) → ℝ) i •
        (T₂.prod squareTorus).frame i (band α p) := by
  refine (mfderiv_band hα p u).trans (Eq.trans ?_ (sum_smul_productFrame _ _).symm)
  simp only [Fin.append_left, Fin.append_right]
  refine Prod.ext hc ?_
  show right u = ∑ j, (√π * right u j) • (√π)⁻¹ • EuclideanSpace.single j 1
  have h5 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  ext i
  fin_cases i <;> simp <;> field_simp

/-- The lengths of the tangent vectors of the tori. -/
private theorem sum_coeff_band_sq_eq {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
    {G : T.Stretch} {G₀ : (T₂.prod squareTorus).Stretch}
    (h : ((T₂.prod squareTorus).stretch G₀).IsIsometry (T.stretch G) (.refl _))
    {p u : (ℝ × ℝ) × (ℝ × ℝ)} {r : ℝ}
    (hG : G₀.toFun (band α p) = Matrix.diagonal ![1, 1, 1, r]) (hu : u.1.2 = 0) {c : Fin 2 → ℝ}
    (hc : mfderiv 𝓘(ℝ, ℝ × ℝ) I α (left p) (left u) = ∑ i, c i • T₂.frame i (α (left p))) :
    ∑ i, (T.stretch G).coeff i (band α p)
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (I.prod (𝓡 2)) (band α) p u) ^ 2 =
        ∑ i, c i ^ 2 + π * u.2.2 ^ 2 := by
  set w := mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (I.prod (𝓡 2)) (band α) p u with hw
  have h1 := h.sum_coeff_sq_eq (x := band α p) trivial w
  have h2 : mfderiv (I.prod (𝓡 2)) (I.prod (𝓡 2)) (OpenPartialHomeomorph.refl (B × FlatTorus 2))
      (band α p) w = w := congrArg (fun L : E × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        E × EuclideanSpace ℝ (Fin 2) => L w) mfderiv_id
  rw [h2] at h1
  refine h1.trans ?_
  rw [hw, mfderiv_band_eq_sum hα hc]
  refine (sum_coeff_stretch_sq_eq hG ?_).trans ?_
  · exact (Fin.append_right c (fun j => √π * right u j) 1).trans (by simp [right_apply, hu])
  · refine (Fin.sum_univ_add (a := 2) (b := 2) _).trans ?_
    simp only [Fin.append_left, Fin.append_right, right_apply]
    simp [Fin.sum_univ_two, hu, mul_pow, sq_sqrt pi_pos.le]

omit hα

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I B]
  [MeasurableSpace B] [BorelSpace B]

/-- The measure of the band of tori. -/
private theorem smul_map_band_le [SecondCountableTopology B] {a : ℝ} {c : ℝ≥0}
    (h : T₂.IsBand α a c) :
    ENNReal.ofReal π • (volume.restrict (Icc (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1)).map (band α) ≤
      (c : ℝ≥0∞) • (T₂.prod squareTorus).volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ) :=
    volume_preserving_prodAssoc
  have h2 : MeasurePreserving (MeasurableEquiv.prodAssoc :
      (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × ℝ × ℝ × ℝ) := volume_preserving_prodAssoc
  have h3 : MeasurePreserving (Prod.swap : ℝ × (ℝ × ℝ) → (ℝ × ℝ) × ℝ) :=
    Measure.measurePreserving_swap
  have h4 : MeasurePreserving fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((p.1.1, p.2.1), (p.2.2, p.1.2)) :=
    h2.symm.comp (((MeasurePreserving.id volume).prod (h1.comp h3)).comp h2)
  have h5 : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ((p.1.1, p.2.1), (p.2.2, p.1.2))) ⁻¹'
      (Icc (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1) = Icc (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1 := by
    ext p
    simp only [mem_preimage, mem_prod, mem_Icc, Prod.le_def, Prod.fst_zero, Prod.snd_zero,
      Prod.fst_one, Prod.snd_one]
    tauto
  have h6 := h4.restrict_preimage (measurableSet_Icc.prod (measurableSet_Icc (a := (0 : ℝ × ℝ))
    (b := 1)) : MeasurableSet (Icc (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1))
  rw [h5] at h6
  have h7 : Continuous fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, z.2] :=
    FlatTorus.continuous_proj.comp (by fun_prop)
  have h8 : band α = Prod.map α (fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, z.2]) ∘
    fun p => ((p.1.1, p.2.1), (p.2.2, p.1.2)) := rfl
  rw [h8, ← Measure.map_map (h.contMDiff.continuous.measurable.prodMap h7.measurable)
    h4.measurable, h6.map_eq, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← Measure.map_prod_map _ _ h.contMDiff.continuous.measurable h7.measurable,
    map_proj_restrict_unitSquare, MetricFrame.volume_prod, volume_squareTorus_eq_smul,
    Measure.prod_smul_right, smul_comm (c : ℝ≥0∞),
    ← Measure.prod_smul_left (c : ℝ≥0∞)]
  exact fun s => mul_le_mul_right (Measure.prod_mono h.map_le le_rfl s) _

variable [T2Space B] [CompactSpace B] [ConnectedSpace B]

/-- **A gap for long circles**: the second circle of the torus has the length `√π` times the
integral of `v`.  If the energy is small compared with this length and the band, then one gap serves
for all connections. -/
theorem MetricFrame.IsBand.exists_hasGap {a : ℝ} {c : ℝ≥0} (hα : T₂.IsBand α a c) {v : ℝ → ℝ}
    {G₀ : (T₂.prod squareTorus).Stretch}
    (hG₀ : ∀ x y, G₀.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (v (y 1))⁻¹])
    {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4} {G : T.Stretch}
    (h : ((T₂.prod squareTorus).stretch G₀).IsIsometry (T.stretch G) (.refl _))
    {F : QuaternionBundle T} (hF : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      F.IsOddTorus fun z => (α (s, z.1), FlatTorus.proj !₂[z.2, t])) {e : ℝ}
    (he : a ^ 2 * (c * e) < ∫ t in 0..1, v t) : ∃ C : ℝ≥0, ∀ A, F.IsConnection A →
      ∫ x, (F.stretch G).energyDensity (G.components A) x ∂(T.stretch G).volume ≤ e →
        F.HasGap A C := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H B
  have hΦ := contMDiff_band hα.contMDiff
  have hd : finrank ℝ (ℝ × ℝ) + 2 = finrank ℝ (E × EuclideanSpace ℝ (Fin 2)) := by
    have h1 : finrank ℝ E = 2 := (finrank_eq_card_basis ((T₂.isLocalFrameOn _).toBasisAt
      (T₂.mem_source_index (α 0)))).trans (Fintype.card_fin 2)
    simp [h1]
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have : (MeasureSpace.volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod MeasureSpace.volume MeasureSpace.volume).IsAddHaarMeasure
  have hΦD : ∀ p ∈ Icc (0 : ℝ × ℝ) 1 ×ˢ Icc (0 : ℝ × ℝ) 1, Function.Injective
      (mfderiv 𝓘(ℝ, (ℝ × ℝ) × (ℝ × ℝ)) (I.prod (𝓡 2)) (band α) p) := by
    rintro ⟨⟨s, t⟩, x, y⟩ ⟨⟨hs, hs'⟩, hx, hx'⟩ u u' h
    have h0 := (mfderiv_band hα.contMDiff _ u).symm.trans
      (h.trans (mfderiv_band hα.contMDiff _ u'))
    exact eq_of_left_eq (hα.injective_mfderiv (s, x) ⟨⟨hs.1, hx.1⟩, hs'.1, hx'.1⟩
      (congrArg Prod.fst h0)) (congrArg Prod.snd h0)
  have hdet (p : B) (y : EuclideanSpace ℝ (Fin 2)) :
      (G₀.toFun (p, FlatTorus.proj y)).det⁻¹ = v (y 1) := by
    rw [hG₀]
    simp [Matrix.det_diagonal, Fin.prod_univ_four]
  have hv : Continuous v := by
    have h1 : v = fun t => (G₀.toFun (α 0, FlatTorus.proj !₂[0, t])).det⁻¹ :=
      funext fun t => (hdet (α 0) !₂[0, t]).symm
    rw [h1]
    exact (G₀.continuous_det.comp (continuous_const.prodMk ((FlatTorus.contMDiff_proj
      ∞).continuous.comp (by fun_prop)))).inv₀ fun t => (G₀.det_pos _).ne'
  have hv0 (t : ℝ) : 0 < v t := by
    have h1 := inv_pos.2 (G₀.det_pos (α 0, FlatTorus.proj !₂[0, t]))
    rwa [hdet] at h1
  have he' : a ^ 2 * √π ^ 2 * (c * e) < ∫ w in Icc (0 : ℝ × ℝ) 1, π * v w.2 := by
    have h1 : ∫ w in Icc (0 : ℝ × ℝ) 1, v w.2 = ∫ t in 0..1, v t := by
      have h2 := setIntegral_prod_mul (fun _ : ℝ => (1 : ℝ)) v (Icc 0 1) (Icc 0 1)
        (μ := MeasureSpace.volume) (ν := MeasureSpace.volume)
      simp only [one_mul] at h2
      rw [Icc_prod_eq]
      refine h2.trans ?_
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      simp
    rw [integral_const_mul, h1, sq_sqrt pi_pos.le]
    linarith [mul_lt_mul_of_pos_left he pi_pos]
  obtain ⟨C', hC'⟩ := exists_hasGap_of_energy_of_weight T hΦ hd isCompact_Icc hΦD
    (ρ := fun w => π * v w.2) (continuous_const.mul (hv.comp continuous_snd))
    (fun w => mul_nonneg pi_pos.le (hv0 _).le) he'
  refine ⟨C', fun A hA hE => hC' F A G hA (fun w hw => hF w.1 ⟨hw.1.1, hw.2.1⟩ w.2) ?_ ?_ ?_ hE⟩
  · have hm : Measurable fun x => ENNReal.ofReal (G₀.toFun x).det⁻¹ :=
      G₀.continuous_det.measurable.inv.ennreal_ofReal
    have h1 : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => ENNReal.ofReal (π * v p.1.2)) =
        ENNReal.ofReal π • fun p => ENNReal.ofReal (G₀.toFun (band α p)).det⁻¹ := funext fun p => by
      rw [ENNReal.ofReal_mul pi_pos.le]
      exact congrArg (_ * ENNReal.ofReal ·) (hdet _ !₂[p.2.2, p.1.2]).symm
    rw [h1, withDensity_smul' _ _ ENNReal.ofReal_ne_top, Measure.map_smul,
      map_withDensity_comp _ hΦ.continuous.measurable hm, ← h.volume_eq, G₀.volume_stretch,
      ← withDensity_smul_measure, ← withDensity_smul_measure]
    exact Measure.le_iff.2 fun s hs => by
      rw [withDensity_apply _ hs, withDensity_apply _ hs]
      exact lintegral_mono' (Measure.restrict_mono le_rfl (smul_map_band_le hα)) le_rfl
  · rintro ⟨⟨s, t⟩, x, y⟩ ⟨⟨hs, hs'⟩, hx, hx'⟩
    refine (sum_coeff_band_sq_eq hα.contMDiff h (hG₀ _ !₂[y, t]) rfl
      (T₂.sum_coeff_smul _ _).symm).trans_le ?_
    refine le_of_eq_of_le ?_ (hα.sum_coeff_sq_le (s, x) ⟨⟨hs.1, hx.1⟩, hs'.1, hx'.1⟩)
    exact (congrArg (_ + ·) (by simp)).trans (add_zero _)
  · intro p hp
    refine (sum_coeff_band_sq_eq (c := 0) hα.contMDiff h (hG₀ _ !₂[p.2.2, p.1.2]) rfl
      ?_).trans_le ?_
    · exact (map_zero (mfderiv 𝓘(ℝ, ℝ × ℝ) I α (left p))).trans (by simp)
    · simp [sq_sqrt pi_pos.le]

end FurtherProofs.InstantonKnot
