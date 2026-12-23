/-
Regular instantons at gauge transforms and at translates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut

/-!
# Symmetries of the linearised equation

Gauge transformations and translations in time carry the linearised equation at a connection on the
cylinder to the linearised equation at its transform.  So they carry obstructions to obstructions,
and whether the linearised equation is onto together with some terms does not change.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.isObstruction_comp_translate`,
  `FurtherProofs.InstantonKnot.SliceTerm.isRegularWith_comp_translate_iff`: translates.
* `FurtherProofs.InstantonKnot.SliceTerm.isObstruction_conjForm`,
  `FurtherProofs.InstantonKnot.SliceTerm.isRegularWith_gaugeTransform_iff`: gauge transforms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

section Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A ψ : M → FormSpace} {u : M → ℍ[ℝ]}

omit [TopologicalSpace M] in
/-- Conjugation preserves inner products. -/
private theorem inner_conjForm {x : M} (hu : ‖u x‖ = 1) (a b : M → FormSpace) :
    ⟪conjForm u a x, conjForm u b x⟫ = ⟪a x, b x⟫ := by
  have h (p q : ℍ[ℝ]) : ⟪(u x)⁻¹ * p * u x, (u x)⁻¹ * q * u x⟫ = ⟪p, q⟫ :=
    LinearIsometry.inner_map_map
      (⟨LinearMap.mulRight ℝ (u x) ∘ₗ LinearMap.mulLeft ℝ (u x)⁻¹, fun p => by
        simp [hu]⟩ : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ]) p q
  simp only [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => h _ _

/-- Conjugates of smooth values. -/
private theorem isSmooth_conjForm (hu : u ∈ F.gaugeGroup) (h : F.values.IsSmooth ψ) :
    F.values.IsSmooth (conjForm u ψ) := by
  have h1 := (F.isParallelPairing_mul.tensor T.values).isSmooth
    ((F.isParallelPairing_mul.flip.tensor T.values).isSmooth h (inv_mem_gaugeGroup hu).1) hu.1
  exact (congrArg F.values.IsSmooth (funext fun x => PiLp.ext fun i => rfl)).mp h1

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M]

/-- Gauge transformations carry obstructions to obstructions if the derivative of the term is
equivariant. -/
private theorem Perturbation.IsObstruction.conjForm {P : Perturbation F} (hu : u ∈ F.gaugeGroup)
    (hP : ∀ a, F.IsConnection a →
      P.deriv (F.gaugeTransform u A) (conjForm u a) = conjForm u (P.deriv A a))
    (h : P.IsObstruction A ψ) : P.IsObstruction (F.gaugeTransform u A) (conjForm u ψ) := by
  have h0 := ne_zero_of_mem_gaugeGroup hu
  have hu' := inv_mem_gaugeGroup hu
  have hs := isSmooth_conjForm hu h.isSmooth
  refine ⟨hs, fun x i => ?_, ?_, fun {a} ha hc => ?_⟩
  · show ((u x)⁻¹ * ψ x i * u x).re = 0
    rw [PropertyP.re_mul_comm, mul_inv_cancel_left₀ (h0 x), h.re_eq_zero]
  · refine h.memLp.congr_norm hs.stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_conjForm (hu.2 x)]
  · have hb := ha.conjForm hu'
    have h1 : QuaternionBundle.conjForm u (QuaternionBundle.conjForm (fun x => (u x)⁻¹) a) = a :=
      funext fun x => PiLp.ext fun i => by
        show (u x)⁻¹ * ((u x)⁻¹⁻¹ * a x i * (u x)⁻¹) * u x = a x i
        simp [mul_assoc, h0 x]
    rw [← h.integral_eq_zero hb (hc.mono fun x hx hx' => hx (PiLp.ext fun i => by
      show (u x)⁻¹⁻¹ * a x i * (u x)⁻¹ = 0
      rw [hx']
      simp))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h2 := deformation_gaugeTransform (A := A) (hu.1.isSmoothAt x) (h0 x) (hb.1.isDiffAt x)
    have h3 := congrFun (hP _ hb) x
    rw [h1] at h2 h3
    beta_reduce
    rw [h2, h3, inner_add_right, inner_add_right, inner_conjForm (hu.2 x),
      inner_conjForm (hu.2 x)]

end Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {A a ψ : ℝ × N → FormSpace} {u : ℝ × N → ℍ[ℝ]}

namespace SliceTerm

variable {S : SliceTerm F} {𝓢 : Set (SliceTerm F)}

/-- Translations preserve the volume. -/
private theorem measurePreserving_translate (T : MetricFrame I N 3) (t : ℝ) :
    MeasurePreserving (translate N t) T.cylinder.volume T.cylinder.volume := by
  have h : (T.cylinder.volume.restrict univ).map (translate N t) =
      T.cylinder.volume.restrict univ := (T.isIdentification_translate t).map_restrict
  rw [Measure.restrict_univ] at h
  exact ⟨((Homeomorph.addRight t).prodCongr (Homeomorph.refl N)).continuous.measurable, h⟩

/-- Translations preserve integrals. -/
private theorem integral_translate (T : MetricFrame I N 3) (t : ℝ) (f : ℝ × N → ℝ) :
    ∫ p, f (translate N t p) ∂T.cylinder.volume = ∫ p, f p ∂T.cylinder.volume :=
  (measurePreserving_translate T t).integral_comp
    ((Homeomorph.addRight t).prodCongr (Homeomorph.refl N)).measurableEmbedding f

/-- **Translations carry obstructions to obstructions.** -/
theorem isObstruction_comp_translate (t : ℝ) (h : S.line.IsObstruction A ψ) :
    S.line.IsObstruction (A ∘ translate N t) (ψ ∘ translate N t) := by
  have hi := F.toMetricBundle.isIdentification_translate t
  refine ⟨MetricBundle.isSmooth_iff.2 fun p => (hi.values.isSmoothAt_comp_iff (mem_univ p)).2
    (h.isSmooth.isSmoothAt _), fun p => h.re_eq_zero _,
    h.memLp.comp_measurePreserving (measurePreserving_translate T t), fun {a} ha hc => ?_⟩
  set b := a ∘ translate N (-t)
  have hb : F.cylinder.IsConnection b := ha.comp_translate (-t)
  have hab : a = b ∘ translate N t :=
    funext fun p => congrArg a (Prod.ext (add_neg_cancel_right p.1 t).symm rfl)
  have key (p : ℝ × N) : F.cylinder.deformation (A ∘ translate N t) a p +
      S.line.deriv (A ∘ translate N t) a p = F.cylinder.deformation A b (translate N t p) +
        S.line.deriv A b (translate N t p) := by
    rw [hab]
    refine congrArg₂ (· + ·) ?_ rfl
    rw [deformation_eq, deformation_eq]
    exact congrArg (· + _) (Finset.sum_congr rfl fun k _ =>
      congrArg _ (hi.forms.deriv_comp (mem_univ p) (hb.1.isDiffAt _) k))
  simp only [key]
  exact (integral_translate T t fun p => ⟪ψ p, F.cylinder.deformation A b p +
    S.line.deriv A b p⟫).trans (h.integral_eq_zero hb (hc.comp_homeomorph
      ((Homeomorph.addRight (-t)).prodCongr (Homeomorph.refl N))))

/-- **Regular instantons at translates.** -/
theorem isRegularWith_comp_translate_iff (t : ℝ) :
    S.IsRegularWith 𝓢 (A ∘ translate N t) ↔ S.IsRegularWith 𝓢 A := by
  have h0 (t : ℝ) (a : ℝ × N → FormSpace) : (a ∘ translate N t) ∘ translate N (-t) = a :=
    funext fun p => congrArg a (Prod.ext (neg_add_cancel_right p.1 t) rfl)
  have key {A : ℝ × N → FormSpace} (t : ℝ) (h : S.IsRegularWith 𝓢 (A ∘ translate N t)) :
      S.IsRegularWith 𝓢 A := by
    intro ψ hψ h𝓢
    have h1 := h _ (isObstruction_comp_translate t hψ) fun R hR =>
      (integral_translate T t fun p => ⟪ψ p, R.line.toFun A p⟫).trans (h𝓢 R hR)
    rw [← h0 t ψ, h1]
    rfl
  exact ⟨key t, fun h => key (-t) (by rwa [h0])⟩

variable [T2Space N]

/-- The derivative of the term at a gauge transform. -/
theorem line_deriv_gaugeTransform (hA : F.cylinder.IsConnection A)
    (ha : F.cylinder.IsConnection a) (hu : u ∈ F.cylinder.gaugeGroup) :
    S.line.deriv (F.cylinder.gaugeTransform u A) (conjForm u a) =
      conjForm u (S.line.deriv A a) := by
  funext p
  have h1 := congrFun (S.deriv_gaugeTransform (hA.isConnectionPath_timeSlice.isConnection p.1)
    (ha.isConnectionPath_timeSlice.isConnection p.1) (slice_mem_gaugeGroup hu p.1)) p.2
  have h2 : timeSlice (conjForm u a) p.1 = conjForm (fun y => u (p.1, y)) (timeSlice a p.1) := rfl
  rw [line_deriv, timeSlice_gaugeTransform hu.1, h2, h1]
  refine PiLp.ext fun i => ?_
  show _ = (u p)⁻¹ * S.line.deriv A a p i * u p
  rw [line_deriv]
  refine Fin.cases ?_ (fun i => rfl) i
  show (0 : ℍ[ℝ]) = (u p)⁻¹ * 0 * u p
  rw [mul_zero, zero_mul]

/-- **Gauge transformations carry obstructions to obstructions.** -/
theorem isObstruction_conjForm (hA : F.cylinder.IsConnection A) (hu : u ∈ F.cylinder.gaugeGroup)
    (h : S.line.IsObstruction A ψ) :
    S.line.IsObstruction (F.cylinder.gaugeTransform u A) (conjForm u ψ) :=
  h.conjForm hu fun _ ha => line_deriv_gaugeTransform hA ha hu

/-- **Regular instantons at gauge transforms.** -/
theorem isRegularWith_gaugeTransform_iff (hA : F.cylinder.IsConnection A)
    (hu : u ∈ F.cylinder.gaugeGroup) :
    S.IsRegularWith 𝓢 (F.cylinder.gaugeTransform u A) ↔ S.IsRegularWith 𝓢 A := by
  have key {A : ℝ × N → FormSpace} {u : ℝ × N → ℍ[ℝ]} (hA : F.cylinder.IsConnection A)
      (hu : u ∈ F.cylinder.gaugeGroup)
      (h : S.IsRegularWith 𝓢 (F.cylinder.gaugeTransform u A)) : S.IsRegularWith 𝓢 A := by
    intro ψ hψ h𝓢
    have h0 := ne_zero_of_mem_gaugeGroup hu
    have h1 := h _ (isObstruction_conjForm hA hu hψ) fun R hR => by
      rw [← h𝓢 R hR]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have h2 : R.line.toFun (F.cylinder.gaugeTransform u A) x = conjForm u (R.line.toFun A) x :=
        PiLp.ext (Perturbation.toFun_gaugeTransform hA hu x)
      show ⟪conjForm u ψ x, _⟫ = _
      rw [h2, inner_conjForm (hu.2 x)]
    funext x
    refine PiLp.ext fun i => ?_
    have h2 : (u x)⁻¹ * ψ x i * u x = 0 := congrArg (fun a : FormSpace => a i) (congrFun h1 x)
    simpa [h0 x] using h2
  refine ⟨key hA hu, fun h => key (hA.gaugeTransform hu) (inv_mem_gaugeGroup hu) ?_⟩
  rwa [← gaugeTransform_mul hu (inv_mem_gaugeGroup hu),
    show u * (fun y => (u y)⁻¹) = 1 from funext fun y => mul_inv_cancel₀
      (ne_zero_of_mem_gaugeGroup hu y), gaugeTransform_one]

end SliceTerm

end FurtherProofs.InstantonKnot
