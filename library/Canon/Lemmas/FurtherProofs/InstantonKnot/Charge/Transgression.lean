/-
The difference of the densities of the charge of two connections is a divergence.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Integral

/-!
# Transgression of the charge

The densities of the charge of two connections differ by the divergence of a vector field.  So the
integral of the difference is zero if the connections differ in a compact set only.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.transgression`: the vector field.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.divergence_transgression`: its divergence.
* `FurtherProofs.InstantonKnot.QuaternionBundle.integral_mul_chargeDensity_sub`: the difference of
  the densities with a cut-off.
* `FurtherProofs.InstantonKnot.QuaternionBundle.integral_chargeDensity_sub_eq_zero`: changes in
  compact sets.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {k : T.Index}

variable (F A B) in
/-- The vector field whose divergence is the difference of the densities of the charge. -/
def transgression (x : M) : PiLp 2 fun _ : Fin 4 => ℝ :=
  WithLp.toLp 2 (PropertyP.wedgeField (fun i => B x i - A x i)
    fun i j => (2⁻¹ : ℝ) • (F.curvature A i j x + F.curvature B i j x) -
      (6⁻¹ : ℝ) • ⁅B x i - A x i, B x j - A x j⁆)

/-- The form `⟨a ∧ F⟩` and isometries of the values. -/
private theorem wedgeField_map (L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (a : Fin 4 → ℍ[ℝ])
    (F : Fin 4 → Fin 4 → ℍ[ℝ]) :
    PropertyP.wedgeField (fun i => L (a i)) (fun i j => L (F i j)) = PropertyP.wedgeField a F := by
  simp only [PropertyP.wedgeField, L.inner_map_map]

omit [FiniteDimensional ℝ E] in
/-- The difference of the forms of two connections in a gauge. -/
theorem localForm_sub (x : T.piece k) (i : Fin 4) :
    F.localForm k B i x - F.localForm k A i x =
      ∑ j, T.turn k x i j • F.turn k x (B x j - A x j) := by
  simp only [localForm, ← Finset.sum_sub_distrib, ← smul_sub, map_sub, add_sub_add_left_eq_sub]

variable [BoundarylessManifold I M]

/-- The transgression field in a gauge. -/
theorem read_transgression (hA : F.IsConnection A) (hB : F.IsConnection B) (x : T.piece k)
    (l : Fin 4) : (MetricBundle.trivial T ℝ).forms.read k (F.transgression A B) x l =
      PropertyP.transgression (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) (F.localForm k B) l
        x := by
  let a : Fin 4 → ℍ[ℝ] := fun i => B x i - A x i
  let G : Fin 4 → Fin 4 → ℍ[ℝ] := fun i j =>
    (2⁻¹ : ℝ) • (F.curvature A i j x + F.curvature B i j x) - (6⁻¹ : ℝ) • ⁅a i, a j⁆
  have hG : ∀ i j, F.turn k x (G j i) = -F.turn k x (G i j) := fun i j => by
    have h1 : ⁅a j, a i⁆ = -⁅a i, a j⁆ := by rw [Ring.lie_def, Ring.lie_def, neg_sub]
    rw [← map_neg]
    congr 1
    simp only [G, F.curvature_swap A j i, F.curvature_swap B j i, h1]
    module
  have h := wedgeField_turn (T.turn k x) hG (T.turn_mem k x) (fun i => F.turn k x (a i)) l
  rw [wedgeField_map] at h
  refine Eq.trans (b := ∑ m, T.turn k x l m * F.transgression A B x m) rfl (h.symm.trans ?_)
  have h1 : ∀ i, F.localForm k B i x - F.localForm k A i x =
      ∑ j, T.turn k x i j • F.turn k x (a j) := localForm_sub x
  simp only [PropertyP.transgression, h1, ← sum_turn_lie]
  congr 1
  funext i j
  simp only [← sum_turn_curvature (hA.1.isDiffAt _), ← sum_turn_curvature (hB.1.isDiffAt _), G,
    map_sub, map_smul, map_add, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.smul_sum, smul_comm (2⁻¹ : ℝ), smul_comm (6⁻¹ : ℝ)]

/-- The transgression field is smooth. -/
theorem isSmooth_transgression (hA : F.IsConnection A) (hB : F.IsConnection B) :
    (MetricBundle.trivial T ℝ).forms.IsSmooth (F.transgression A B) :=
  MetricBundle.isSmooth_forms_iff.2 fun k i x hx => by
    have h := PropertyP.contMDiff_transgression (T.isLocalFrameOn_gaugeFrame k)
      (fun i => ((isConnection_iff.1 hA k) i).1) (fun i => ((isConnection_iff.1 hB k) i).1) i
    refine ((contMDiffAt_subtype_iff (U := T.piece k) (x := ⟨x, hx⟩)).1 ?_).contMDiffWithinAt
    exact (h _).congr_of_eventuallyEq (.of_forall fun y => read_transgression hA hB y i)

/-- **Transgression**: the difference of the densities of the charge is a divergence. -/
theorem divergence_transgression (hA : F.IsConnection A) (hB : F.IsConnection B) (x : M) :
    (MetricBundle.trivial T ℝ).divergence (F.transgression A B) x =
      F.chargeDensity B x - F.chargeDensity A x := by
  let k := T.index x
  let y : T.piece k := ⟨x, T.mem_source_index x⟩
  have hA' := isConnection_iff.1 hA k
  have hB' := isConnection_iff.1 hB k
  have h := PropertyP.chargeDensity_sub (T.isLocalFrameOn_gaugeFrame k) (fun i => (hA' i).1)
    (fun i => (hA' i).2.1) (fun i => (hB' i).1) (fun i => (hB' i).2.1) y
  rw [chargeDensity_localForm hA, chargeDensity_localForm hB] at h
  refine (MetricBundle.divergence_trivial_piece (x := y)
    ((isSmooth_transgression hA hB).isDiffAt x)).trans (Eq.trans ?_ h.symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [read_transgression hA hB, smul_eq_mul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M]

/-- **Green's formula** for the difference of the densities of the charge. -/
theorem integral_mul_chargeDensity_sub (hA : F.IsConnection A) (hB : F.IsConnection B) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    ∫ x, φ x * (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume =
      -∫ x, ∑ i, frameDeriv T.frame i φ x * F.transgression A B x i ∂T.volume := by
  have h := (MetricBundle.trivial T ℝ).integral_inner_divergence (f := φ)
    (MetricBundle.isSmooth_trivial.2 hφ) (isSmooth_transgression hA hB) (.inl hc)
  have h1 : ∀ a b : ℝ, ⟪a, b⟫ = a * b := fun a b => mul_comm b a
  have h2 : ∀ x i, (MetricBundle.trivial T ℝ).gradient φ x i = frameDeriv T.frame i φ x :=
    fun x i => MetricBundle.deriv_trivial i φ x
  simpa only [divergence_transgression hA hB, PiLp.inner_apply, h1, h2] using h

/-- **A change of the connection in a compact set** does not change the charge. -/
theorem integral_chargeDensity_sub_eq_zero (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hc : HasCompactSupport fun x => B x - A x) :
    Integrable (fun x => F.chargeDensity B x - F.chargeDensity A x) T.volume ∧
      ∫ x, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume = 0 := by
  have h := MetricBundle.integral_divergence_trivial (isSmooth_transgression hA hB)
    (HasCompactSupport.intro hc fun x hx => by
      have h1 : ∀ i, B x i - A x i = 0 := fun i =>
        congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v i)
          (image_eq_zero_of_notMem_tsupport hx)
      ext l
      simp only [transgression, h1]
      exact PropertyP.wedgeField_zero_left _ l)
  rwa [funext (divergence_transgression hA hB)] at h

end FurtherProofs.InstantonKnot.QuaternionBundle
