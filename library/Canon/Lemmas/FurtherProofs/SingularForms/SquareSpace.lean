/-
The square integrable sections over the cylinder of the three-sphere, over an orbifold.
-/
import Canon.InstantonFloer.Orientation.TrajectorySign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.SingularForms.OfSection
import Canon.Lemmas.FurtherProofs.SingularForms.Volume
import Canon.Lemmas.FurtherProofs.SingularSigns.Closure

/-!
# Square integrable sections over the cylinder

The orbifold of a singular link covers the complement of the link and the arc in the three-sphere,
up to a set of measure zero.  So the cylinder over the orbifold covers the cylinder over the
complement, and the sections which are square integrable with the weight `exp(ε t)` become the
square integrable one-forms with imaginary values over the cylinder of the orbifold.

## Main results

* `SingularInstanton.SobolevData.exists_squareSpace`: normed spaces of square integrable sections.
* `FurtherProofs.Orbifold.IsSphere.map_volume_cylinder`: the volume of the cylinder.
* `FurtherProofs.Orbifold.IsSphere.quasiMeasurePreserving`,
  `FurtherProofs.Orbifold.IsSphere.ae_of_ae`: sets of measure zero.
* `FurtherProofs.Orbifold.IsSphere.exists_squareSpace`: the square integrable sections.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open SingularInstanton Set Manifold MeasureTheory Filter
open Quaternion (linearIsometryEquivTuple)
open FurtherProofs.InstantonKnot (ImaginaryForm consForm imaginary imaginaryPair imaginaryPart
  pairsIn readForm readPair toForm_imaginaryPart valuesIn)

noncomputable section

/-- A linear relation which is a bijection between the square integrable sections and a normed space
makes the normed space their space. -/
theorem SingularInstanton.SobolevData.exists_squareSpace {S : SobolevData}
    {N : PairPath → ℝ → ℍ[ℝ] → ℝ} {ε : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Γ : Submodule ℝ (SectionClass × Y))
    (h₁ : ∀ u, (∃ y, (u, y) ∈ Γ) ↔ u ∈ S.squareIntegrable N ε) (h₂ : ∀ y, ∃ u, (u, y) ∈ Γ)
    (h₃ : ∀ u, (u, 0) ∈ Γ → u = 0)
    (h₄ : ∀ u y, (u, y) ∈ Γ → S.normSq N ε u = ENNReal.ofReal (‖y‖ ^ 2)) :
    ∃ A : S.SquareSpace N ε Y, ∀ u y, A.Is u y ↔ (u, y) ∈ Γ := by
  choose J hJ using h₂
  have hJ' {u : SectionClass} {y : Y} (h : (u, y) ∈ Γ) : J y = u :=
    sub_eq_zero.1 (h₃ _ (by simpa using Γ.sub_mem (hJ y) h))
  let J' : Y →ₗ[ℝ] SectionClass :=
    { toFun := J
      map_add' := fun y z => hJ' (Γ.add_mem (hJ y) (hJ z))
      map_smul' := fun c y => hJ' (Γ.smul_mem c (hJ y)) }
  have hi : Function.Injective J' := (injective_iff_map_eq_zero J').2 fun y hy => by
    have h5 := (h₄ _ _ (hJ y)).symm.trans ((congrArg (S.normSq N ε) hy).trans (h₄ 0 0 Γ.zero_mem))
    simpa using h5
  refine ⟨⟨LinearMap.range J', ?_, (LinearEquiv.ofInjective J' hi).symm, ?_⟩, fun u y => ?_⟩
  · ext u
    rw [← h₁]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy ▸ hJ y⟩, fun ⟨y, hy⟩ => ⟨y, hJ' hy⟩⟩
  · rintro ⟨_, y, rfl⟩
    rw [show (⟨J' y, y, rfl⟩ : LinearMap.range J') = LinearEquiv.ofInjective J' hi y from rfl,
      LinearEquiv.symm_apply_apply]
    exact h₄ _ _ (hJ y)
  · exact ⟨fun h => (show J y = u from h) ▸ hJ y, hJ'⟩

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Turn

/-- Pairs of a quaternion and a triple of quaternions. -/
private def flat : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ≃L[ℝ] ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])).trans
    ((ContinuousLinearEquiv.refl ℝ ℍ[ℝ]).prodCongr (PiLp.continuousLinearEquiv 2 ℝ fun _ => ℍ[ℝ]))

/-- The triple is changed by a matrix. -/
private def turn (M : Matrix (Fin 3) (Fin 3) ℝ) :
    ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) where
  toFun z := (z.1, fun i => ∑ a, M i a • z.2 a)
  map_add' z w := Prod.ext rfl (funext fun i => by simp [smul_add, Finset.sum_add_distrib])
  map_smul' c z := Prod.ext rfl (funext fun i => by simp [smul_comm _ c, Finset.smul_sum])

private theorem turn_turn {M N : Matrix (Fin 3) (Fin 3) ℝ} (h : M * N = 1)
    (z : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) : turn M (turn N z) = z :=
  Prod.ext rfl (funext fun i => sum_smul_sum_smul h z.2 i)

private theorem re_turn (M : Matrix (Fin 3) (Fin 3) ℝ) {z : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])}
    (h : z.1.re = 0 ∧ ∀ a, (z.2 a).re = 0) :
    (turn M z).1.re = 0 ∧ ∀ i, ((turn M z).2 i).re = 0 :=
  ⟨h.1, fun _ => imaginary.sum_mem fun a _ => imaginary.smul_mem _ (h.2 a)⟩

private theorem continuous_turn : Continuous
    fun z : (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) => turn z.1 z.2 := by
  change Continuous fun z : (Fin 3 → Fin 3 → ℝ) × ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) =>
    (z.2.1, fun i => ∑ a, z.1 i a • z.2.2 a)
  fun_prop

private theorem readPair_ofClass {X : Type*} (R : Gram) (r : X → ℍ[ℝ]) (u : SectionClass) (t : ℝ)
    (x : X) : readPair R r (ofClass u t) x =
      flat.symm (turn (R (r x)) (u (t, linearIsometryEquivTuple (r x)))) := rfl

end Turn

namespace IsSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]}

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The complement lies in the sphere. -/
theorem subset_sphere (h : IsSphere V G A₀ R F r) : V ⊆ Metric.sphere 0 1 := fun _ hq =>
  let ⟨x, hx⟩ := h.subset_range hq
  hx ▸ mem_sphere_zero_iff_norm.2 (h.norm_eq_one x)

/-- The orbifold lies in the space which contains the sphere. -/
theorem measurableEmbedding (h : IsSphere V G A₀ R F r) :
    MeasurableEmbedding fun x => linearIsometryEquivTuple (r x) :=
  ((linearIsometryEquivTuple.continuous.comp h.continuous).isClosedEmbedding
    (linearIsometryEquivTuple.injective.comp h.injective)).measurableEmbedding

variable [I.Boundaryless]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- The density of the volume is measurable. -/
private theorem aemeasurable_density (h : IsSphere V G A₀ R F r) :
    AEMeasurable (fun q => ENNReal.ofReal √(G (toQuaternion q)).det)
      (((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val).restrict
        {q | toQuaternion q ∈ V}) :=
  h.isReading.aemeasurable_density _ h.measurableSet fun _ hq => ⟨hq, h.subset_sphere hq⟩

private theorem cylinderMeasure_restrict (S : Set (EuclideanSpace ℝ (Fin 4))) :
    cylinderMeasure.restrict (Prod.snd ⁻¹' S) = (volume : Measure ℝ).prod
      (((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val).restrict S) := by
  rw [cylinderMeasure, ← univ_prod, ← Measure.prod_restrict, Measure.restrict_univ]

omit [CompactSpace X] in
/-- Almost all points lie over the complement. -/
theorem restrict_volume (h : IsSphere V G A₀ R F r) : T.volume.restrict (r ⁻¹' V) = T.volume :=
  Measure.restrict_eq_self_of_ae_mem (T.ae_volume_iff.2
    ((measure_eq_zero_iff_ae_notMem.1 h.isThin.measure_eq_zero).mono fun _ hy => not_not.1 hy))

omit [CompactSpace X] in
/-- Almost all points of the cylinder lie over the complement. -/
theorem ae_mem (h : IsSphere V G A₀ R F r) : ∀ᵐ p ∂T.cylinder.volume, r p.2 ∈ V := by
  have h1 := ae_restrict_mem (μ := T.volume) h.isOpen_preimage.measurableSet
  rw [h.restrict_volume] at h1
  rw [T.volume_cylinder]
  exact Measure.quasiMeasurePreserving_snd.ae h1

/-- **The volume of the cylinder** over the complement of the link and the arc. -/
theorem map_volume_cylinder (h : IsSphere V G A₀ R F r) :
    T.cylinder.volume.map (Prod.map id fun x => linearIsometryEquivTuple (r x)) =
      (cylinderMeasure.restrict (Prod.snd ⁻¹' {q | toQuaternion q ∈ V})).withDensity fun p =>
        ENNReal.ofReal √(G (toQuaternion p.2)).det := by
  have h1 := h.map_volume
  rw [h.restrict_volume, restrict_withDensity h.measurableSet] at h1
  rw [T.volume_cylinder, ← Measure.map_prod_map _ _ measurable_id h.measurableEmbedding.measurable,
    Measure.map_id, h1, prod_withDensity_right₀ h.aemeasurable_density, cylinderMeasure_restrict]

/-- The cylinder over the orbifold covers that over the sphere, up to sets of measure zero. -/
theorem quasiMeasurePreserving (h : IsSphere V G A₀ R F r) : Measure.QuasiMeasurePreserving
    (Prod.map id fun x => linearIsometryEquivTuple (r x)) T.cylinder.volume cylinderMeasure := by
  refine ⟨(MeasurableEmbedding.id.prodMap h.measurableEmbedding).measurable, ?_⟩
  rw [h.map_volume_cylinder]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- What holds almost everywhere over the orbifold holds almost everywhere over the complement. -/
theorem ae_of_ae (h : IsSphere V G A₀ R F r) {P : ℝ × EuclideanSpace ℝ (Fin 4) → Prop}
    (hP : ∀ᵐ p ∂T.cylinder.volume, P (p.1, linearIsometryEquivTuple (r p.2))) :
    ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∈ V → P p := by
  have h1 := ((MeasurableEmbedding.id.prodMap h.measurableEmbedding).ae_map_iff (p := P)).2 hP
  rw [h.map_volume_cylinder, ae_withDensity_iff' (cylinderMeasure_restrict _ ▸
    h.aemeasurable_density.comp_snd), ae_restrict_iff' (measurable_snd h.measurableSet)] at h1
  filter_upwards [h1] with p hp hV
  refine hp hV (ENNReal.ofReal_pos.2 ?_).ne'
  rw [h.isReading.sqrt_det hV]
  exact inv_pos.2 (h.isReading.det_pos hV)

/-- Integrals over the complement. -/
theorem setLIntegral_cylinder (h : IsSphere V G A₀ R F r)
    {g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ≥0∞}
    (hg : AEMeasurable (fun p : ℝ × X => g (p.1, linearIsometryEquivTuple (r p.2)))
      T.cylinder.volume) :
    ∫⁻ p in Prod.snd ⁻¹' {q | toQuaternion q ∈ V},
      ENNReal.ofReal √(G (toQuaternion p.2)).det * g p ∂cylinderMeasure =
        ∫⁻ p, g (p.1, linearIsometryEquivTuple (r p.2)) ∂T.cylinder.volume := by
  have hφ : MeasurableEmbedding
      (Prod.map id fun x => linearIsometryEquivTuple (r x) : ℝ × X → _) :=
    MeasurableEmbedding.id.prodMap h.measurableEmbedding
  refine Eq.trans ?_ (hφ.lintegral_map g)
  have h1 := hφ.aemeasurable_map_iff.2 hg
  rw [h.map_volume_cylinder] at h1 ⊢
  exact (lintegral_withDensity_eq_lintegral_mul₀' (cylinderMeasure_restrict _ ▸
    h.aemeasurable_density.comp_snd) h1).symm

omit [CompactSpace X] in
/-- Functions on the complement are measurable over the orbifold. -/
private theorem aestronglyMeasurable_comp (h : IsSphere V G A₀ R F r) {Y : Type*}
    [NormedAddCommGroup Y] [SecondCountableTopology Y] {f : ℍ[ℝ] → Y} (hf : ContinuousOn f V) :
    AEStronglyMeasurable (fun p : ℝ × X => f (r p.2)) T.cylinder.volume := by
  have h1 := (hf.comp h.continuous.continuousOn (mapsTo_preimage r V)).aestronglyMeasurable
    (μ := T.volume) h.isOpen_preimage.measurableSet
  rw [h.restrict_volume] at h1
  rw [T.volume_cylinder]
  exact h1.comp_snd

omit [CompactSpace X] in
/-- Sections which are changed by matrices over the complement are measurable. -/
private theorem aestronglyMeasurable_turn (h : IsSphere V G A₀ R F r) {M : Gram}
    (hM : ∀ i a, ContinuousOn (fun q => M q i a) V) {f : ℝ × X → ℍ[ℝ] × (Fin 3 → ℍ[ℝ])}
    (hf : AEStronglyMeasurable f T.cylinder.volume) :
    AEStronglyMeasurable (fun p => turn (M (r p.2)) (f p)) T.cylinder.volume :=
  continuous_turn.comp_aestronglyMeasurable ((h.aestronglyMeasurable_comp
    (f := fun q i a => M q i a)
      (continuousOn_pi.2 fun i => continuousOn_pi.2 fun a => hM i a)).prodMk hf)

/-- The sections over the orbifold given by measurable sections over the sphere are measurable. -/
private theorem aestronglyMeasurable_readPair (h : IsSphere V G A₀ R F r) (ε : ℝ)
    (u : SectionClass) : AEStronglyMeasurable (fun p : ℝ × X =>
      Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2) T.cylinder.volume :=
  (Continuous.aestronglyMeasurable (f := fun p : ℝ × X => Real.exp (ε * p.1)) (by fun_prop)).smul
    (flat.symm.continuous.comp_aestronglyMeasurable (h.aestronglyMeasurable_turn
      (fun i a => (h.isReading.smoothOn i a).continuousOn h.subset_sphere)
        (u.aestronglyMeasurable.comp_quasiMeasurePreserving h.quasiMeasurePreserving)))

/-- **The square of the norm** of a section over the complement. -/
private theorem normSq_eq (h : IsSphere V G A₀ R F r) (ε : ℝ) {u : SectionClass}
    (hu : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ V → u p = 0) :
    (cylinderData V G).normSq (fun u t => pairNorm G (u t)) ε u =
      ∫⁻ p, ‖Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2‖ₑ ^ 2 ∂T.cylinder.volume := by
  let g : ℝ × EuclideanSpace ℝ (Fin 4) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (Real.exp (2 * ε * p.1) * pairNorm G (ofClass u p.1) (toQuaternion p.2) ^ 2)
  have h1 : (fun p : ℝ × X => ‖Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2‖ₑ ^ 2)
      =ᵐ[T.cylinder.volume] fun p => g (p.1, linearIsometryEquivTuple (r p.2)) := by
    filter_upwards [h.ae_mem] with p hp
    have h2 := h.isReading.norm_readPair (ofClass u p.1) (y := lift p.2) (by
      rwa [Function.comp_apply, proj_lift])
    simp only [readPair, readForm, Function.comp_apply, proj_lift] at h2
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_smul, mul_pow,
      Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    exact congrArg ENNReal.ofReal (congrArg₂ _ (by ring_nf) (congrArg (· ^ 2) h2))
  have h2 : (fun p => ENNReal.ofReal (Real.exp (2 * ε * p.1) * √(G (toQuaternion p.2)).det *
      pairNorm G (ofClass u p.1) (toQuaternion p.2) ^ 2)) =ᵐ[cylinderMeasure]
        (Prod.snd ⁻¹' {q | toQuaternion q ∈ V}).indicator fun p =>
          ENNReal.ofReal √(G (toQuaternion p.2)).det * g p := by
    filter_upwards [hu] with p hp
    by_cases hV : toQuaternion p.2 ∈ V
    · rw [indicator_of_mem (show p ∈ Prod.snd ⁻¹' {q | toQuaternion q ∈ V} from hV),
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      ring_nf
    · have h3 := hp hV
      rw [indicator_of_notMem (show p ∉ Prod.snd ⁻¹' {q | toQuaternion q ∈ V} from hV)]
      have h4 : u (p.1, linearIsometryEquivTuple (toQuaternion p.2)) = 0 :=
        (congrArg (fun q => u (p.1, q)) (linearIsometryEquivTuple.apply_symm_apply _)).trans h3
      simp only [pairNorm, ofClass, h4]
      simp
  refine (lintegral_congr_ae h2).trans ?_
  rw [lintegral_indicator (measurable_snd h.measurableSet), h.setLIntegral_cylinder (g := g)
    (((h.aestronglyMeasurable_readPair ε u).enorm.pow_const 2).congr h1), lintegral_congr_ae h1]

/-- Sections over the orbifold are sections over the complement. -/
private theorem exists_readPair_eq (h : IsSphere V G A₀ R F r) (ε : ℝ)
    {f : ℝ × X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (hf : AEStronglyMeasurable f T.cylinder.volume) :
    ∃ u : SectionClass, (∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ V → u p = 0) ∧
      ∀ᵐ p ∂T.cylinder.volume, f p = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2 := by
  have hφ : MeasurableEmbedding
      (Prod.map id fun x => linearIsometryEquivTuple (r x) : ℝ × X → _) :=
    MeasurableEmbedding.id.prodMap h.measurableEmbedding
  have hR := (smoothOn_sqrt_det h.isReading.smoothOn fun q hq => h.isReading.det_pos hq).2.2
  obtain ⟨v, hv, hfv⟩ := h.aestronglyMeasurable_turn (M := fun q => (R q)⁻¹)
    (fun i a => (hR i a).continuousOn h.subset_sphere) (flat.continuous.comp_aestronglyMeasurable
      ((Continuous.aestronglyMeasurable (f := fun p : ℝ × X => Real.exp (-(ε * p.1)))
        (by fun_prop)).smul hf))
  have hg : StronglyMeasurable (indicator (Prod.snd ⁻¹' {q | toQuaternion q ∈ V})
      (Function.extend (Prod.map id fun x => linearIsometryEquivTuple (r x)) v
        fun _ => (0 : ℍ[ℝ] × (Fin 3 → ℍ[ℝ])))) :=
    (hφ.stronglyMeasurable_extend hv stronglyMeasurable_const).indicator
      (measurable_snd h.measurableSet)
  have hu := AEEqFun.coeFn_mk _ (hg.aestronglyMeasurable (μ := cylinderMeasure))
  refine ⟨AEEqFun.mk _ hg.aestronglyMeasurable, ?_, ?_⟩
  · filter_upwards [hu] with p hp hpV
    rw [hp]
    exact indicator_of_notMem (s := Prod.snd ⁻¹' {q | toQuaternion q ∈ V}) hpV _
  · filter_upwards [h.ae_mem, hfv, h.quasiMeasurePreserving.ae hu] with p hp hpv hpu
    have h1 : AEEqFun.mk _ (hg.aestronglyMeasurable (μ := cylinderMeasure))
        (p.1, linearIsometryEquivTuple (r p.2)) =
          turn (R (r p.2))⁻¹ (flat (Real.exp (-(ε * p.1)) • f p)) := by
      refine hpu.trans ((indicator_of_mem (s := Prod.snd ⁻¹' {q | toQuaternion q ∈ V}) ?_ _).trans
        ((hφ.injective.extend_apply v _ p).trans hpv.symm))
      exact hp
    rw [readPair_ofClass, h1, turn_turn (Matrix.mul_nonsing_inv _
      (h.isReading.det_pos hp).ne'.isUnit), flat.symm_apply_apply, smul_smul, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, one_smul]

/-- A section over the complement which vanishes over the orbifold is zero. -/
private theorem eq_zero (h : IsSphere V G A₀ R F r) {ε : ℝ} {u : SectionClass}
    (hu : ∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ V → u p = 0)
    (h0 : ∀ᵐ p ∂T.cylinder.volume, Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2 = 0) :
    u = 0 := by
  have h1 := h.ae_of_ae (P := fun p => u p = 0) (by
    filter_upwards [h0, h.ae_mem] with p hp hpV
    rw [readPair_ofClass, smul_eq_zero_iff_right (Real.exp_pos _).ne', map_eq_zero_iff _
      flat.symm.injective] at hp
    rw [← turn_turn (Matrix.nonsing_inv_mul _ (h.isReading.det_pos hpV).ne'.isUnit) (u _), hp,
      map_zero])
  refine AEEqFun.ext ?_
  filter_upwards [hu, h1, AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4))
    (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ])) (μ := cylinderMeasure)] with p hp hp' h2
  rw [h2]
  by_cases hpV : toQuaternion p.2 ∈ V
  exacts [hp' hpV, hp hpV]

/-- **Square integrable sections** over the complement are square integrable sections over the
cylinder of the orbifold. -/
theorem exists_squareSpace (h : IsSphere V G A₀ R F r) (ε : ℝ) :
    ∃ A : (cylinderData V G).SquareSpace (fun u t => pairNorm G (u t)) ε
        (Lp (ImaginaryForm 4) 2 T.cylinder.volume),
      ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ p ∂T.cylinder.volume,
        (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2 := by
  have h0 := AEEqFun.coeFn_zero (α := ℝ × EuclideanSpace ℝ (Fin 4)) (β := ℍ[ℝ] × (Fin 3 → ℍ[ℝ]))
    (μ := cylinderMeasure)
  let Γ : Submodule ℝ (SectionClass × Lp (ImaginaryForm 4) 2 T.cylinder.volume) :=
    { carrier := {z | (∀ᵐ p ∂cylinderMeasure, toQuaternion p.2 ∉ V → z.1 p = 0) ∧
        ∀ᵐ p ∂T.cylinder.volume, (imaginaryPair (z.2 p)).1 =
          Real.exp (ε * p.1) • readPair R r (ofClass z.1 p.1) p.2}
      add_mem' := by
        rintro ⟨u, y⟩ ⟨v, z⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
        have h5 := AEEqFun.coeFn_add u v
        rw [Prod.mk_add_mk]
        refine ⟨?_, ?_⟩
        · filter_upwards [h1, h3, h5] with p h1 h3 h5 hp
          exact h5.trans ((congrArg₂ _ (h1 hp) (h3 hp)).trans (add_zero _))
        · filter_upwards [h2, h4, h.quasiMeasurePreserving.ae h5, Lp.coeFn_add y z]
            with p h2 h4 h5 h6
          change (u + v) (p.1, linearIsometryEquivTuple (r p.2)) =
            u (p.1, linearIsometryEquivTuple (r p.2)) +
              v (p.1, linearIsometryEquivTuple (r p.2)) at h5
          rw [h6, Pi.add_apply, map_add, Submodule.coe_add, h2, h4, readPair_ofClass,
            readPair_ofClass, readPair_ofClass, h5, map_add, map_add, smul_add]
      zero_mem' := by
        refine ⟨?_, ?_⟩
        · filter_upwards [h0] with p h0 _ using h0
        · filter_upwards [h.quasiMeasurePreserving.ae h0, Lp.coeFn_zero (ImaginaryForm 4) 2
            T.cylinder.volume] with p h0 h1
          change (0 : SectionClass) (p.1, linearIsometryEquivTuple (r p.2)) = 0 at h0
          rw [Prod.fst_zero, Prod.snd_zero, h1, Pi.zero_apply, map_zero, readPair_ofClass, h0,
            map_zero, map_zero, smul_zero, Submodule.coe_zero]
      smul_mem' := by
        rintro c ⟨u, y⟩ ⟨h1, h2⟩
        have h3 := AEEqFun.coeFn_smul c u
        rw [Prod.smul_mk]
        refine ⟨?_, ?_⟩
        · filter_upwards [h1, h3] with p h1 h3 hp
          exact h3.trans ((congrArg _ (h1 hp)).trans (smul_zero c))
        · filter_upwards [h2, h.quasiMeasurePreserving.ae h3, Lp.coeFn_smul c y] with p h2 h3 h4
          change (c • u) (p.1, linearIsometryEquivTuple (r p.2)) =
            c • u (p.1, linearIsometryEquivTuple (r p.2)) at h3
          rw [h4, Pi.smul_apply, map_smul, Submodule.coe_smul, h2, readPair_ofClass,
            readPair_ofClass, h3, map_smul, map_smul, smul_comm] }
  have h₂ (y) : ∃ u, (u, y) ∈ Γ := h.exists_readPair_eq ε
    (Continuous.comp_aestronglyMeasurable (g := fun a : ImaginaryForm 4 => (imaginaryPair a).1)
      (by fun_prop) (Lp.aestronglyMeasurable y))
  have h₃ (u) (hu : (u, 0) ∈ Γ) : u = 0 := h.eq_zero (ε := ε) hu.1 (by
    filter_upwards [hu.2, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with p h1 h2
    rw [← h1, h2, Pi.zero_apply, map_zero]
    rfl)
  have h₄ (u y) (hu : (u, y) ∈ Γ) : (cylinderData V G).normSq (fun u t => pairNorm G (u t)) ε u =
      ENNReal.ofReal (‖y‖ ^ 2) := by
    have h5 := eLpNorm_nnreal_pow_eq_lintegral (μ := T.cylinder.volume) (f := y) (p := 2)
      two_ne_zero
    simp only [NNReal.coe_ofNat, ENNReal.rpow_ofNat, ENNReal.coe_ofNat] at h5
    rw [h.normSq_eq ε hu.1, ENNReal.ofReal_pow (norm_nonneg y), ofReal_norm, Lp.enorm_def, h5]
    refine lintegral_congr_ae ?_
    filter_upwards [hu.2] with p hp
    rw [← hp]
    exact congrArg (· ^ 2) (imaginaryPair.toLinearIsometry.enorm_map (y p))
  have h₁ (u) : (∃ y, (u, y) ∈ Γ) ↔
      u ∈ (cylinderData V G).squareIntegrable (fun u t => pairNorm G (u t)) ε := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨?_, (h₄ u y hy).trans_lt ENNReal.ofReal_lt_top⟩
      have h5 := h.ae_of_ae (P := fun p => (u p).1.re = 0 ∧ ∀ a, ((u p).2 a).re = 0) (by
        filter_upwards [hy.2, h.ae_mem] with p hp hpV
        rw [eq_comm, ← eq_inv_smul_iff₀ (Real.exp_pos _).ne', readPair_ofClass,
          ContinuousLinearEquiv.symm_apply_eq] at hp
        rw [← turn_turn (Matrix.nonsing_inv_mul _ (h.isReading.det_pos hpV).ne'.isUnit) (u _), hp]
        exact re_turn _ ((pairsIn imaginary (valuesIn 3 imaginary)).smul_mem _
          (imaginaryPair (y p)).2))
      filter_upwards [hy.1, h5] with p h6 h7
      by_cases hpV : toQuaternion p.2 ∈ V
      · exact ⟨(h7 hpV).1, (h7 hpV).2, fun h8 => (h8 hpV).elim⟩
      · rw [h6 hpV]
        exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    · intro hu
      have h5 := hu.1.mono fun _ hp => hp.2.2
      have h6 := hu.2
      rw [h.normSq_eq ε h5] at h6
      have h7 := h.aestronglyMeasurable_readPair ε u
      have h8 : MemLp (fun p : ℝ × X => Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2) 2
          T.cylinder.volume :=
        ⟨h7, (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top).2
          (by simpa using h6)⟩
      have h9 := ((imaginaryPart (n := 4)).comp
        (consForm 3 ℍ[ℝ]).toContinuousLinearEquiv.toContinuousLinearMap).comp_memLp' h8
      refine ⟨h9.toLp, h5, ?_⟩
      filter_upwards [h9.coeFn_toLp, h.quasiMeasurePreserving.ae hu.1] with p h10 h11
      have h12 := (pairsIn imaginary (valuesIn 3 imaginary)).smul_mem (Real.exp (ε * p.1))
        (show readPair R r (ofClass u p.1) p.2 ∈ _ from re_turn (R (r p.2)) ⟨h11.1, h11.2.1⟩)
      rw [h10]
      refine (congrArg (consForm 3 ℍ[ℝ]).symm (toForm_imaginaryPart
        (Fin.cases h12.1 h12.2))).trans ?_
      exact (consForm 3 ℍ[ℝ]).symm_apply_apply _
  obtain ⟨A, hA⟩ := SobolevData.exists_squareSpace Γ h₁ h₂ h₃ h₄
  exact ⟨A, fun u hu y => (hA u y).trans
    (and_iff_right ((A.mem_space_iff.1 hu).1.mono fun _ hp => hp.2.2))⟩

end IsSphere

end FurtherProofs.Orbifold
