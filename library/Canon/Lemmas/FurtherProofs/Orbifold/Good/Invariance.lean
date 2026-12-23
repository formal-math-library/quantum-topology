/-
Regular instantons at gauge transforms and at translates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTransform
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut

/-!
# Symmetries of the linearised equation

Gauge transformations, and on the cylinder translations in time, carry the linearised equation at a
connection to the linearised equation at its transform.  So they carry obstructions to obstructions,
and whether the linearised equation is onto together with some terms does not change.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.isObstruction_comp_translate`,
  `FurtherProofs.Orbifold.SliceTerm.isRegularWith_comp_translate_iff`: translates.
* `FurtherProofs.Orbifold.Perturbation.IsObstruction.conjForm`,
  `FurtherProofs.Orbifold.SliceTerm.isRegularWith_gaugeTransform_iff`: gauge transforms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (timeSlice translate)
open FurtherProofs.InstantonKnot.QuaternionBundle (conjForm conjForm_smul)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

section Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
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

omit [I.Boundaryless] in
/-- **The deformation operator at a gauge transform.** -/
theorem QuaternionBundle.deformation_gaugeTransform {a : M → FormSpace} {x : M}
    (hu : F.IsSmoothAt u x) (h0 : u x ≠ 0) (ha : F.forms.IsDiffAt a x) :
    F.deformation (F.gaugeTransform u A) (conjForm u a) x = conjForm u (F.deformation A a) x := by
  refine PiLp.ext (Fin.cases (divergence_conjForm_add ha hu h0) fun i => ?_)
  refine (congrArg₂ (· + ·) (covExtDeriv_gaugeTransform ha hu h0 _ _)
    (covExtDeriv_gaugeTransform ha hu h0 _ _)).trans ?_
  rw [← add_mul, ← mul_add]
  rfl

omit [I.Boundaryless] in
/-- Forms are zero if their conjugates are. -/
theorem QuaternionBundle.eq_zero_of_conjForm (hu : u ∈ F.gaugeGroup) (h : conjForm u ψ = 0) :
    ψ = 0 := by
  funext x
  refine PiLp.ext fun i => ?_
  have h2 : (u x)⁻¹ * ψ x i * u x = 0 := congrArg (fun a : FormSpace => a i) (congrFun h x)
  simpa [ne_zero_of_mem_gaugeGroup hu x] using h2

/-- Conjugates of smooth values. -/
private theorem isSmooth_conjForm (hu : u ∈ F.gaugeGroup) (h : F.values.IsSmooth ψ) :
    F.values.IsSmooth (conjForm u ψ) := by
  have h1 := (F.isParallelPairing_mul.tensor T.values).isSmooth
    ((F.isParallelPairing_mul.flip.tensor T.values).isSmooth h (inv_mem_gaugeGroup hu).1) hu.1
  exact (congrArg F.values.IsSmooth (funext fun x => PiLp.ext fun i => rfl)).mp h1

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
   [T2Space M]

/-- **The derivative of a perturbation at a gauge transform.** -/
theorem Perturbation.ae_deriv_gaugeTransform {P : Perturbation F} {a : M → FormSpace}
    (hA : F.IsConnection A) (ha : F.IsConnection a) (h2 : eLpNorm a 2 T.volume ≠ ⊤)
    (hu : u ∈ F.gaugeGroup) : ∀ᵐ x ∂T.volume,
      P.deriv (F.gaugeTransform u A) (conjForm u a) x = conjForm u (P.deriv A a) x := by
  have hb := ha.conjForm hu
  have hn (x : M) : ‖conjForm u a x‖ₑ = ‖a x‖ₑ := by
    rw [enorm_eq_iff_norm_eq, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_conjForm (hu.2 x)]
  filter_upwards [ae_majorant_ne_top (P := P) ha.1 h2] with x hx
  have h3 := hasDerivAt_toFun (P := P) (hA.gaugeTransform hu) hb x (by simpa only [hn] using hx)
  have h4 (s : ℝ) : P.toFun (F.gaugeTransform u A + s • conjForm u a) x =
      conjForm u (P.toFun (A + s • a)) x := by
    rw [← conjForm_smul, ← gaugeTransform_add]
    exact PiLp.ext (toFun_gaugeTransform (hA.add (ha.const_smul s)) hu x)
  simp only [h4] at h3
  have h5 := hasDerivAt_toFun (P := P) hA ha x hx
  have h6 (i : Fin 4) : HasDerivAt (fun s : ℝ => (u x)⁻¹ * P.toFun (A + s • a) x i * u x)
      ((u x)⁻¹ * P.deriv A a x i * u x) 0 :=
    (((PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) i : _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt 0
      h5).const_mul _).mul_const _
  exact h3.unique ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.hasFDerivAt
    |>.comp_hasDerivAt 0 (hasDerivAt_pi.2 h6))

omit [T2Space M] in
/-- The products with the values of a perturbation do not change under gauge transformations. -/
theorem Perturbation.inner_conjForm_toFun {P : Perturbation F} (hA : F.IsConnection A)
    (hu : u ∈ F.gaugeGroup) (x : M) :
    ⟪conjForm u ψ x, P.toFun (F.gaugeTransform u A) x⟫ = ⟪ψ x, P.toFun A x⟫ := by
  have h2 : P.toFun (F.gaugeTransform u A) x = conjForm u (P.toFun A) x :=
    PiLp.ext (toFun_gaugeTransform hA hu x)
  rw [h2, inner_conjForm (hu.2 x)]

omit [T2Space M] in
/-- **Gauge transforms of solutions** are solutions. -/
theorem Perturbation.isSolution_gaugeTransform {P : Perturbation F}
    (hA : F.IsSolution P.toFun A) (hu : u ∈ F.gaugeGroup) :
    F.IsSolution P.toFun (F.gaugeTransform u A) where
  isConnection := hA.isConnection.gaugeTransform hu
  selfDualCurvature_add i x := by
    rw [selfDualCurvature_gaugeTransform (hA.isConnection.1.isDiffAt x) (hu.1.isSmoothAt x)
      (ne_zero_of_mem_gaugeGroup hu x), toFun_gaugeTransform hA.isConnection hu, ← add_mul,
      ← mul_add, hA.selfDualCurvature_add, mul_zero, zero_mul]

/-- **Gauge transformations carry obstructions to obstructions.** -/
theorem Perturbation.IsObstruction.conjForm {P : Perturbation F} (h : P.IsObstruction A ψ)
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) :
    P.IsObstruction (F.gaugeTransform u A) (conjForm u ψ) := by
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
    have h1 : InstantonKnot.QuaternionBundle.conjForm u
        (InstantonKnot.QuaternionBundle.conjForm (fun x => (u x)⁻¹) a) = a :=
      funext fun x => PiLp.ext fun i => by
        show (u x)⁻¹ * ((u x)⁻¹⁻¹ * a x i * (u x)⁻¹) * u x = a x i
        simp [mul_assoc, h0 x]
    have hbc := hc.mono (f' := InstantonKnot.QuaternionBundle.conjForm (fun x => (u x)⁻¹) a)
      fun x hx hx' => hx (PiLp.ext fun i => by
        show (u x)⁻¹⁻¹ * a x i * (u x)⁻¹ = 0
        rw [hx']
        simp)
    rw [← h.integral_eq_zero hb hbc]
    refine integral_congr_ae ?_
    filter_upwards [ae_deriv_gaugeTransform (P := P) hA hb (hb.1.memLp 2 hbc).eLpNorm_ne_top hu]
      with x h3
    have h2 := deformation_gaugeTransform (A := A) (hu.1.isSmoothAt x) (h0 x) (hb.1.isDiffAt x)
    rw [h1] at h2 h3
    beta_reduce
    rw [h2, h3, inner_add_right, inner_add_right, inner_conjForm (hu.2 x),
      inner_conjForm (hu.2 x)]

end Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {A a ψ : ℝ × N → FormSpace} {u : ℝ × N → ℍ[ℝ]}

namespace SliceTerm

variable {S : SliceTerm F} {𝓢 : Set (SliceTerm F)}

omit [CompactSpace N] in
/-- Translations preserve the volume. -/
private theorem measurePreserving_translate (T : MetricFrame I N 3) (t : ℝ) :
    MeasurePreserving (translate N t) T.cylinder.volume T.cylinder.volume := by
  have h : (T.cylinder.volume.restrict univ).map (translate N t) =
      T.cylinder.volume.restrict univ := (T.isIdentification_translate t).map_restrict
  rw [Measure.restrict_univ] at h
  exact ⟨((Homeomorph.addRight t).prodCongr (Homeomorph.refl N)).continuous.measurable, h⟩

omit [CompactSpace N] in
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

/-- **Regular instantons at gauge transforms.** -/
theorem isRegularWith_gaugeTransform_iff (hA : F.cylinder.IsConnection A)
    (hu : u ∈ F.cylinder.gaugeGroup) :
    S.IsRegularWith 𝓢 (F.cylinder.gaugeTransform u A) ↔ S.IsRegularWith 𝓢 A := by
  have key {A : ℝ × N → FormSpace} {u : ℝ × N → ℍ[ℝ]} (hA : F.cylinder.IsConnection A)
      (hu : u ∈ F.cylinder.gaugeGroup)
      (h : S.IsRegularWith 𝓢 (F.cylinder.gaugeTransform u A)) : S.IsRegularWith 𝓢 A :=
    fun ψ hψ h𝓢 => eq_zero_of_conjForm hu (h _ (hψ.conjForm hA hu) fun R hR =>
      (integral_congr_ae (ae_of_all _ (Perturbation.inner_conjForm_toFun hA hu))).trans (h𝓢 R hR))
  refine ⟨key hA hu, fun h => key (hA.gaugeTransform hu) (inv_mem_gaugeGroup hu) ?_⟩
  rwa [← gaugeTransform_mul hu (inv_mem_gaugeGroup hu),
    show u * (fun y => (u y)⁻¹) = 1 from funext fun y => mul_inv_cancel₀
      (ne_zero_of_mem_gaugeGroup hu y), gaugeTransform_one]

end SliceTerm

end FurtherProofs.Orbifold
