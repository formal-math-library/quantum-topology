/-
One-forms and connections for another Riemannian metric on a manifold with frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Curvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Gradient
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Turn
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.ChartSystem

/-!
# One-forms for another metric

Let `G` be a field of matrices along a manifold with frames, and consider the metric for which the
combinations of the frames with the rows of `G` are orthonormal.  A one-form has other components
along the new frames, but it is smooth, a connection or the transform of a connection for one metric
if and only if it is for the other.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.components`: the components of a one-form along
  the new frames.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.inv`: the way back.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_components`: smooth one-forms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isConnection_components`: connections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.gaugeTransform_components`: their transforms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.curvature_stretch`: the curvature along the new
  frames.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.volume_stretch`: the volume.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} (G : T.Stretch)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace MetricFrame.Stretch

/-- The components along the new frames of the one-form with the components `a`. -/
def components (a : M → PiLp 2 fun _ : Fin n => V) (x : M) : PiLp 2 fun _ : Fin n => V :=
  WithLp.toLp 2 fun i => ∑ j, G.toFun x i j • a x j

/-- The components of a one-form along one vector of the new frames. -/
theorem components_apply (a : M → PiLp 2 fun _ : Fin n => V) (x : M) (i : Fin n) :
    G.components a x i = ∑ j, G.toFun x i j • a x j := rfl

/-- The matrices in a gauge. -/
def turned (k : T.Index) (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  T.turn k x * G.toFun x * (T.turn k x)ᵀ

/-- The matrices in a gauge are turned against those in the frames. -/
theorem turned_mul_turn (k : T.Index) (x : M) : G.turned k x * T.turn k x =
    T.turn k x * G.toFun x := by
  rw [turned, Matrix.mul_assoc, transpose_mul_of_mem (T.turn_mem k x), mul_one]

/-- The determinant is the same in every gauge. -/
theorem det_turned (k : T.Index) (x : M) : (G.turned k x).det = (G.toFun x).det := by
  rw [turned, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2, one_mul, mul_one]

/-- The matrices in a gauge are smooth. -/
theorem contMDiffOn_turned (k : T.Index) (i j : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => G.turned k x i j) (T.source k) := G.contMDiffOn k i j

/-- The way back to the first metric. -/
def inv : (T.stretch G).Stretch where
  toFun x := (G.toFun x)⁻¹
  det_pos x := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_pos.2 (G.det_pos x)
  contMDiffOn := fun (k : T.Index) i j => by
    have h1 (x : M) : (T.stretch G).turn k x * (G.toFun x)⁻¹ * ((T.stretch G).turn k x)ᵀ =
        (G.turned k x)⁻¹ := by
      refine (Matrix.inv_eq_right_inv ?_).symm
      have hR := transpose_mul_of_mem (T.turn_mem k x)
      have hR' : T.turn k x * (T.turn k x)ᵀ = 1 := T.turn_mul_transpose k x
      calc T.turn k x * G.toFun x * (T.turn k x)ᵀ * (T.turn k x * (G.toFun x)⁻¹ * (T.turn k x)ᵀ)
          = T.turn k x * G.toFun x * ((T.turn k x)ᵀ * T.turn k x) * (G.toFun x)⁻¹ *
              (T.turn k x)ᵀ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [hR, mul_one, Matrix.mul_nonsing_inv_cancel_right _ _ (G.det_pos x).ne'.isUnit, hR']
    simp only [h1]
    intro x hx
    have h2 : ContDiffAt ℝ ∞ (fun A : Fin n → Fin n → ℝ => (Matrix.of A)⁻¹ i j)
        (fun a b => G.turned k x a b) := by
      refine (PropertyP.contDiffOn_matrix_inv_apply (A := fun A : Fin n → Fin n → ℝ => Matrix.of A)
        (s := {A | (Matrix.of A).det ≠ 0}) (fun a b => ?_) (fun A hA => hA) i j).contDiffAt
        (IsOpen.mem_nhds ?_ ?_)
      · exact (contDiff_apply_apply ℝ ℝ a b).contDiffOn
      · exact isOpen_ne.preimage (continuous_id.matrix_det)
      · show (G.turned k x).det ≠ 0
        rw [det_turned]
        exact (G.det_pos x).ne'
    exact ContDiffAt.comp_contMDiffWithinAt (f := fun x a b => G.turned k x a b) h2
      (contMDiffWithinAt_pi_space.2 fun a => contMDiffWithinAt_pi_space.2 fun b =>
        G.contMDiffOn_turned k a b x hx)

/-- The way back to the first components. -/
theorem components_inv (a : M → PiLp 2 fun _ : Fin n => V) :
    G.inv.components (G.components a) = a := by
  funext x
  ext i : 1
  have h := sum_mul_smul (G.toFun x)⁻¹ (G.toFun x) (fun j => a x j) i
  rw [Matrix.nonsing_inv_mul _ (G.det_pos x).ne'.isUnit] at h
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h
  exact h.symm

/-- The fields of the new frames of a gauge. -/
theorem gaugeFrame_stretch (k : T.Index) (i : Fin n) (x : T.piece k) :
    (T.stretch G).gaugeFrame k i x = ∑ j, G.turned k x i j • T.gaugeFrame k j x := by
  have h := sum_mul_smul (G.turned k x) (T.turn k x) (fun j => T.frame j (x : M)) i
  rw [turned_mul_turn, sum_mul_smul] at h
  exact h

/-- The matrix of the new frame of a gauge in the old one. -/
theorem frameMatrix_gaugeFrame [FiniteDimensional ℝ E] (k : T.Index) (x : T.piece k) :
    frameMatrix (T.isLocalFrameOn_gaugeFrame k) ((T.stretch G).gaugeFrame k) x = G.turned k x := by
  ext i j
  exact (congrArg ((T.isLocalFrameOn_gaugeFrame k).coeff j x) (G.gaugeFrame_stretch k i x)).trans
    ((T.isLocalFrameOn_gaugeFrame k).coeff_sum_smul (mem_univ x) (G.turned k x i) j)

/-- The determinant of the matrices is continuous. -/
theorem continuous_det : Continuous fun x => (G.toFun x).det := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h0 : Continuous fun A : Fin n → Fin n → ℝ => (Matrix.of A).det := continuous_id.matrix_det
  have h1 : ContinuousAt (fun y i j => G.turned (T.index x) y i j) x :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      ((G.contMDiffOn_turned _ i j).contMDiffAt
        ((T.isOpen_source _).mem_nhds (T.mem_source_index x))).continuousAt
  refine (h0.continuousAt.comp h1).congr (Filter.Eventually.of_forall fun y => ?_)
  exact G.det_turned (T.index x) y

section Volume

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **The volume of the other metric.** -/
theorem volume_stretch : (T.stretch G).volume =
    T.volume.withDensity fun x => ENNReal.ofReal (G.toFun x).det⁻¹ := by
  have := T.countable_index
  have hcov : ⋃ k, T.source k = univ :=
    eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, T.mem_source_index x⟩
  have hm : Measurable fun x => ENNReal.ofReal (G.toFun x).det⁻¹ :=
    (G.continuous_det.measurable.inv).ennreal_ofReal
  refine (Measure.ext_iff_of_iUnion_eq_univ hcov).2 fun k => ?_
  have hs : MeasurableSet (T.source k) := (T.isOpen_source k).measurableSet
  have := T.sigmaCompactSpace_piece k
  obtain ⟨f, hf, h1, h2⟩ : ∃ f : Fin n → (x : T.piece k) → TangentSpace I x,
      IsLocalFrameOn I E ∞ f univ ∧
        (∀ x, frameMatrix (T.isLocalFrameOn_gaugeFrame k) f x = G.turned k x) ∧
          (frameVolume f).map Subtype.val = (T.stretch G).volume.restrict (T.source k) :=
    ⟨(T.stretch G).gaugeFrame k, (T.stretch G).isLocalFrameOn_gaugeFrame k,
      G.frameMatrix_gaugeFrame k, (T.stretch G).map_frameVolume_gaugeFrame k⟩
  have h3 (x : T.piece k) :
      frameRatio (T.isLocalFrameOn_gaugeFrame k) f x = (G.toFun x).det⁻¹ := by
    rw [frameRatio, h1, G.det_turned, abs_of_pos (G.det_pos x)]
  rw [← h2, frameVolume_eq_withDensity_frameRatio (T.isLocalFrameOn_gaugeFrame k) hf,
    restrict_withDensity hs, ← T.map_frameVolume_gaugeFrame k]
  simp only [h3]
  ext s hs
  rw [Measure.map_apply measurable_subtype_coe hs, withDensity_apply _ (measurable_subtype_coe hs),
    withDensity_apply _ hs, setLIntegral_map hs hm measurable_subtype_coe]

end Volume

end MetricFrame.Stretch

namespace MetricBundle

variable (F : MetricBundle T V)

/-- The covariant derivative along the new frames. -/
theorem gradient_stretch (f : M → V) : (F.stretch G).gradient f = G.components (F.gradient f) := by
  funext x
  ext i : 1
  exact F.deriv_stretch G i f x

variable [FiniteDimensional ℝ V] [CompleteSpace E] {a : M → PiLp 2 fun _ : Fin n => V} {x : M}

/-- The new components in a gauge. -/
theorem read_components (k : T.Index) (a : M → PiLp 2 fun _ : Fin n => V) (x : M) (i : Fin n) :
    (F.stretch G).forms.read k (G.components a) x i =
      ∑ j, G.turned k x i j • F.forms.read k a x j := by
  have h1 : (F.stretch G).forms.read k (G.components a) x i =
      ∑ j, T.turn k x i j • F.turn k x (∑ l, G.toFun x j l • a x l) := rfl
  have h2 (j : Fin n) : F.forms.read k a x j = ∑ l, T.turn k x j l • F.turn k x (a x l) := rfl
  simp only [h1, h2, map_sum, map_smul, ← sum_mul_smul, G.turned_mul_turn]

private theorem isSmoothAt_components_of (h : F.forms.IsSmoothAt a x) :
    (F.stretch G).forms.IsSmoothAt (G.components a) x := by
  have hk := T.mem_source_index x
  have h1 (i : Fin n) : ContMDiffAt I 𝓘(ℝ, V) ∞
      (fun y => (F.stretch G).forms.read (T.index x) (G.components a) y i) x := by
    simp only [read_components]
    exact contMDiffAt_finsetSum fun j _ =>
      ((G.contMDiffOn_turned _ i j).contMDiffAt ((T.isOpen_source _).mem_nhds hk)).smul
        ((PiLp.proj 2 (fun _ : Fin n => V) j :
          (PiLp 2 fun _ : Fin n => V) →L[ℝ] V).contMDiff.contMDiffAt.comp _ h)
  exact (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp _ (contMDiffAt_pi_space.2 h1)

/-- One-forms which are smooth at a point do not depend on the metric. -/
theorem isSmoothAt_components :
    (F.stretch G).forms.IsSmoothAt (G.components a) x ↔ F.forms.IsSmoothAt a x := by
  refine ⟨fun h => ?_, F.isSmoothAt_components_of G⟩
  have h1 := (F.stretch G).isSmoothAt_components_of G.inv h
  rw [G.components_inv] at h1
  exact h1

/-- **Smooth one-forms do not depend on the metric.** -/
theorem isSmooth_components :
    (F.stretch G).forms.IsSmooth (G.components a) ↔ F.forms.IsSmooth a := by
  rw [isSmooth_iff, isSmooth_iff]
  exact forall_congr' fun x => F.isSmoothAt_components G

end MetricBundle

namespace QuaternionBundle

variable (F : QuaternionBundle T) {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}

/-- **Transforms of a connection do not depend on the metric.** -/
theorem gaugeTransform_components (u : M → ℍ[ℝ]) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    (F.stretch G).gaugeTransform u (G.components A) = G.components (F.gaugeTransform u A) := by
  funext x
  ext i : 1
  have h : (F.stretch G).deriv i u x = ∑ j, G.toFun x i j • F.deriv j u x :=
    F.toMetricBundle.deriv_stretch G i u x
  simp only [gaugeTransform_apply, h, G.components_apply, smul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **Connections do not depend on the metric.** -/
theorem isConnection_components [CompleteSpace E] :
    (F.stretch G).IsConnection (G.components A) ↔ F.IsConnection A := by
  have h1 {T : MetricFrame I M n} (G : T.Stretch) {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : M}
      (h : ∀ i, (A x i).re = 0) (i : Fin n) : (G.components A x i).re = 0 := by
    have h2 (s : Finset (Fin n)) (f : Fin n → ℍ[ℝ]) (hf : ∀ i, (f i).re = 0) :
        (∑ i ∈ s, f i).re = 0 := by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Quaternion.re_add, ih, hf, add_zero]
    exact h2 _ _ fun j => by simp [h]
  refine and_congr (F.toMetricBundle.isSmooth_components G)
    (forall_congr' fun x => ⟨fun h => ?_, h1 G⟩)
  have h2 := h1 G.inv h
  rwa [G.components_inv] at h2

/-- The potentials along the new frames. -/
theorem potential_stretch (k : T.Index) (i : Fin n) (x : M) :
    (F.stretch G).potential k i x = ∑ j, G.toFun x i j • F.potential k j x := by
  let L : (ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := innerPart
      map_add' := fun _ _ => Quaternion.ext _ _ (add_zero 0).symm (add_div _ _ _) (add_div _ _ _)
        (add_div _ _ _)
      map_smul' := fun _ _ => Quaternion.ext _ _ (mul_zero _).symm (mul_div_assoc _ _ _)
        (mul_div_assoc _ _ _) (mul_div_assoc _ _ _) }
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun j _ => map_smul L _ _)

/-- **The connection in a gauge**, along the new frame. -/
theorem localForm_components (k : T.Index) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i : Fin n)
    (x : T.piece k) : (F.stretch G).localForm k (G.components A) i x =
      ∑ j, G.turned k x i j • F.localForm k A j x := by
  have h : (F.stretch G).localForm k (G.components A) i x =
      ∑ j, T.turn k x i j • ((F.stretch G).potential k j x +
        F.turn k x (∑ l, G.toFun x j l • A x l)) := rfl
  rw [h]
  simp only [localForm, potential_stretch, map_sum, map_smul, ← Finset.sum_add_distrib,
    ← smul_add, ← sum_mul_smul, G.turned_mul_turn]

end QuaternionBundle

section Curvature

variable {T : MetricFrame I M 4} (G : T.Stretch) (F : QuaternionBundle T)
  {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : M}

/-- **The curvature along the new frames.** -/
theorem QuaternionBundle.curvature_stretch [FiniteDimensional ℝ E] (hA : F.forms.IsSmoothAt A x)
    (i j : Fin 4) : (F.stretch G).curvature (G.components A) i j x =
      PropertyP.rotated (G.toFun x) (fun a b => F.curvature A a b x) i j := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set k := T.index x with hk
  set y : T.piece k := ⟨x, T.mem_source_index x⟩
  set Φ : Fin 4 → Fin 4 → ℍ[ℝ] := fun a b =>
    PropertyP.curvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) a b y
  have h1 : (F.stretch G).localForm k (G.components A) = PropertyP.formIn
      (T.isLocalFrameOn_gaugeFrame k) ((T.stretch G).gaugeFrame k) (F.localForm k A) :=
    funext fun i => funext fun (z : T.piece k) => (F.localForm_components G k A i z).trans
      (Finset.sum_congr rfl fun j _ => congrArg
        (fun S : Matrix (Fin 4) (Fin 4) ℝ => S i j • F.localForm k A j z)
          (G.frameMatrix_gaugeFrame k z).symm)
  have h2 (a b : Fin 4) : PropertyP.curvature ((T.stretch G).isLocalFrameOn_gaugeFrame k)
      ((F.stretch G).localForm k (G.components A)) a b y =
        PropertyP.rotated (G.turned k x) Φ a b := by
    refine (congrArg (fun B => PropertyP.curvature ((T.stretch G).isLocalFrameOn_gaugeFrame k) B a b
      y) h1).trans ((PropertyP.curvature_formIn (he := T.isLocalFrameOn_gaugeFrame k) (fun i =>
        ((isSmoothAt_forms_iff (x := y)).1 hA i).mdifferentiableAt (by simp)) a b).trans ?_)
    exact congrArg (fun S => PropertyP.rotated S Φ a b) (G.frameMatrix_gaugeFrame k y)
  have h3 : (F.stretch G).curvature (G.components A) i j x = (F.turn k x).symm
      (PropertyP.rotated (T.turn k x)ᵀ (PropertyP.rotated (G.turned k x) Φ) i j) := by
    refine congrArg _ (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_)
    exact congrArg _ (h2 a b)
  have h4 (a b : Fin 4) : F.curvature A a b x =
    (F.turn k x).symm (PropertyP.rotated (T.turn k x)ᵀ Φ a b) := rfl
  have h5 : (T.turn k x)ᵀ * G.turned k x = G.toFun x * (T.turn k x)ᵀ := by
    rw [MetricFrame.Stretch.turned, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      transpose_mul_of_mem (T.turn_mem k x), one_mul]
  rw [h3, PropertyP.rotated_rotated, h5, ← PropertyP.rotated_rotated]
  simp only [h4, PropertyP.rotated, map_sum, map_smul]

end Curvature

end FurtherProofs.InstantonKnot
