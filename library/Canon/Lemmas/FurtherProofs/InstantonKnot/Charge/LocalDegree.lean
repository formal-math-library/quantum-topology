/-
The change of the charge at a non-degenerate zero of a section.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.SimpleZero
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression

/-!
# The charge near a zero of a section

Let `w` be a section of a bundle of quaternion algebras over a four-manifold with a non-degenerate
zero, and let a connection be the transform of another one by `w / |w|` off a small neighbourhood of
the zero.  Then the charges near the zero differ by the sign of the Jacobian of `w`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.det_turn`: the gauges preserve the orientation of
  the fibres.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_setIntegral_chargeDensity_sub`: the change
  of the charge.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (quaternionBasis)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The determinant of `1`, two imaginary quaternions and their product. -/
theorem det_one_mul {a b : ℍ[ℝ]} (ha : a.re = 0) (hb : b.re = 0) :
    quaternionBasis.det ![1, a, b, a * b] = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  have h : quaternionBasis.toMatrix ![1, a, b, a * b] =
      !![1, 0, 0, (a * b).re; 0, a.imI, b.imI, (a * b).imI; 0, a.imJ, b.imJ, (a * b).imJ;
        0, a.imK, b.imK, (a * b).imK] := by
    ext i j
    rw [Basis.toMatrix_apply, PropertyP.coe_quaternionBasis_repr]
    fin_cases j <;> fin_cases i <;> simp [ha, hb]
  rw [Basis.det_apply, h, Matrix.det_succ_row_zero]
  simp only [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
    Quaternion.inner_def]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, ha, hb]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The gauges of a bundle of quaternion algebras preserve the orientation. -/
theorem QuaternionBundle.det_turn (F : QuaternionBundle T) (k : T.Index) (x : M)
    (w : Fin 4 → ℍ[ℝ]) :
    quaternionBasis.det (fun l => F.turn k x (w l)) = quaternionBasis.det w := by
  let L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] := (F.turn k x).toLinearEquiv
  obtain ⟨a, a0, a1, a2, a3⟩ : ∃ a : ℍ[ℝ], a.re = 0 ∧ a.imI = 1 ∧ a.imJ = 0 ∧ a.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨b, b0, b1, b2, b3⟩ : ∃ b : ℍ[ℝ], b.re = 0 ∧ b.imI = 0 ∧ b.imJ = 1 ∧ b.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  have h : ⇑quaternionBasis = ![1, a, b, a * b] := by
    funext l
    refine quaternionBasis.ext_elem fun i => ?_
    rw [Basis.repr_self, PropertyP.coe_quaternionBasis_repr]
    fin_cases l <;> fin_cases i <;> simp [a0, a1, a2, a3, b0, b1, b2, b3]
  have hn : ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 = 1 := by
    simp only [sq ‖_‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      Quaternion.inner_def]
    simp [a0, a1, a2, a3, b0, b1, b2, b3]
  have h1 : LinearMap.det L = 1 := by
    have h2 := quaternionBasis.det_comp L quaternionBasis
    rw [quaternionBasis.det_self, mul_one] at h2
    have h3 : L ∘ quaternionBasis =
        ![1, F.turn k x a, F.turn k x b, F.turn k x a * F.turn k x b] := by
      rw [h]
      funext l
      fin_cases l
      · exact F.turn_one k x
      · rfl
      · rfl
      · exact F.turn_mul k x a b
    rw [← h2, h3, det_one_mul ((F.re_turn k x a).trans a0) ((F.re_turn k x b).trans b0),
      (F.turn k x).norm_map, (F.turn k x).norm_map, (F.turn k x).inner_map_map, hn]
  have h2 := quaternionBasis.det_comp L w
  rwa [h1, one_mul] at h2

namespace QuaternionBundle

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {w : M → ℍ[ℝ]} {k : T.Index}

/-- A rotation does not change the determinant of four quaternions. -/
private theorem det_sum_turn_smul (k : T.Index) (x : M) (v : Fin 4 → ℍ[ℝ]) :
    quaternionBasis.det (fun i => ∑ j, T.turn k x i j • v j) = quaternionBasis.det v := by
  have h : quaternionBasis.toMatrix (fun i => ∑ j, T.turn k x i j • v j) =
      quaternionBasis.toMatrix v * (T.turn k x).transpose := by
    ext a i
    simp [Basis.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [Basis.det_apply, Basis.det_apply, h, Matrix.det_mul, Matrix.det_transpose,
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2, mul_one]

/-- The Jacobian of a section at a zero, in a gauge. -/
theorem det_frameDeriv_gaugeFrame {p : T.piece k} (hw : F.IsDiffAt w p) (h0 : w p = 0) :
    quaternionBasis.det (fun l => frameDeriv (T.gaugeFrame k) l (fun y => F.read k w y) p) =
      quaternionBasis.det fun l => F.deriv l w p := by
  have h1 : ∀ l, frameDeriv (T.gaugeFrame k) l (fun y : T.piece k => F.read k w y) p =
      ∑ m, T.turn k p l m • F.turn k p (F.deriv m w p) := fun l => by
    rw [T.frameDeriv_gaugeFrame k ((MetricBundle.isDiffAt_iff p.2).1 hw)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h2 : F.read k w p = 0 := by rw [MetricBundle.read, h0, map_zero]
    rw [MetricBundle.turn_deriv p.2 hw, h2, map_zero, add_zero]
  simp only [h1]
  exact (det_sum_turn_smul k p _).trans (F.det_turn k p _)

/-- Normalised sections are smooth away from the zeros. -/
theorem isSmoothAt_normalize {x : M} (hw : F.IsSmoothAt w x) (h0 : w x ≠ 0) :
    F.IsSmoothAt (fun y => ‖w y‖⁻¹ • w y) x := by
  have h1 : F.read (T.index x) w x ≠ 0 := (map_ne_zero_iff _ (F.turn _ _).injective).2 h0
  have h2 : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ‖F.read (T.index x) w y‖) x :=
    (contDiffAt_norm ℝ h1).contMDiffAt.comp x hw
  have h3 : (fun y => ‖F.read (T.index x) w y‖) = fun y => ‖w y‖ :=
    funext fun y => (F.turn _ y).norm_map _
  rw [h3] at h2
  exact MetricBundle.IsSmoothAt.smul (h2.inv₀ (norm_ne_zero_iff.2 h0)) hw

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

/-- Integrals over an open part of the domain of a gauge. -/
theorem setIntegral_image_val {S : Set (T.piece k)} (f : M → ℝ) :
    ∫ x in Subtype.val '' S, f x ∂T.volume = ∫ x in S, f x ∂frameVolume (T.gaugeFrame k) := by
  have h : MeasurableEmbedding (Subtype.val : T.piece k → M) :=
    .subtype_coe (T.isOpen_source k).measurableSet
  have h1 : Subtype.val '' S ⊆ T.source k := image_subset_iff.2 fun x _ => x.2
  rw [← Measure.restrict_restrict_of_subset h1, ← T.map_frameVolume_gaugeFrame k,
    h.setIntegral_map, preimage_image_eq _ Subtype.val_injective]

variable [T2Space M]

/-- **The change of the charge at a non-degenerate zero** of the section which turns one connection
into the other off a smaller neighbourhood. -/
theorem exists_setIntegral_chargeDensity_sub (hE : finrank ℝ E = 4) (hw : F.IsSmooth w) {p : M}
    (h0 : w p = 0) (hp : F.IsRegularAt w p) {O : Set M} (hO : O ∈ 𝓝 p) :
    ∃ (S : Set M) (r : ℝ), IsOpen S ∧ p ∈ S ∧ S ⊆ O ∧ 0 < r ∧ (∀ x ∈ S, w x = 0 → x = p) ∧
      ∀ ⦃A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]⦄, F.IsConnection A → F.IsConnection B → ∀ ρ < r, 
        0 < ρ → (∀ x ∈ S, ρ < ‖w x‖ → B x = F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A x) →
        ∫ x in S, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume =
          2 * Real.pi ^ 2 * SignType.sign (quaternionBasis.det fun l => F.deriv l w p) := by
  let k := T.index p
  let q : T.piece k := ⟨p, T.mem_source_index p⟩
  let v : T.piece k → ℍ[ℝ] := fun y => F.read k w y
  have hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v := fun y => contMDiffAt_subtype_iff.2 (hw.contMDiffAt y.2)
  have hv0 : ∀ y, v y = 0 ↔ w y = 0 := fun y => map_eq_zero_iff _ (F.turn k y).injective
  have hn : ∀ y, ‖v y‖ = ‖w y‖ := fun y => (F.turn k y).norm_map _
  have hp' : Function.Injective (mfderiv I 𝓘(ℝ, ℍ[ℝ]) v q) := by
    have h1 := mfderiv_comp (I' := I) q ((MetricBundle.isDiffAt_iff q.2).1 (hw.isDiffAt p))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    rw [mfderiv_opens_subtype_val] at h1
    exact (congrArg (fun L : E →L[ℝ] ℍ[ℝ] => Function.Injective L) h1).mpr
      ((MetricBundle.isRegularAt_iff q.2 (hw.isDiffAt p)).1 hp ((hv0 q).2 h0))
  obtain ⟨j, r, hr0, hq, hjO, hj, hj', hr⟩ := exists_ballCoordinates hv hE ((hv0 q).2 h0) hp'
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hO)
  have := T.sigmaCompactSpace_piece k
  refine ⟨Subtype.val '' j.source, r, (T.isOpen_source k).isOpenMap_subtype_val _ j.open_source,
    ⟨q, hq, rfl⟩, image_subset_iff.2 hjO, hr0, ?_, fun A B hA hB ρ hρ hρ0 hBA => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ hy0
    exact congrArg _ (j.injOn hy hq (by rw [hj y hy, hj q hq, (hv0 y).2 hy0, (hv0 q).2 h0]))
  · rw [setIntegral_image_val, ← det_frameDeriv_gaugeFrame (p := q) (hw.isDiffAt p) h0]
    have hA' := isConnection_iff.1 hA k
    have hB' := isConnection_iff.1 hB k
    simp only [← chargeDensity_localForm hA, ← chargeDensity_localForm hB]
    refine setIntegral_chargeDensity_sub_eq hj (T.isLocalFrameOn_gaugeFrame k) hv hj' hr hρ0 hρ
      (fun i => (hA' i).1) (fun i => (hA' i).2.1) (fun i => (hB' i).1) (fun i => (hB' i).2.1)
      (fun y hy hyρ i => ?_) hq
    rw [hn] at hyρ
    have hy0 : w y ≠ 0 := norm_pos_iff.1 (hρ0.trans hyρ)
    have h1 : F.localForm k B i y =
        F.localForm k (F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A) i y := by
      simp only [localForm, hBA y ⟨y, hy, rfl⟩ hyρ]
    have h2 : (fun y : T.piece k => F.read k (fun y => ‖w y‖⁻¹ • w y) y) =
        fun y => ‖v y‖⁻¹ • v y := funext fun y => by rw [hn]; exact map_smul _ _ _
    rw [h1, localForm_gaugeTransform (isSmoothAt_normalize (hw.isSmoothAt _) hy0).isDiffAt
      (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hy0)) hy0), h2]

end QuaternionBundle

end FurtherProofs.InstantonKnot
