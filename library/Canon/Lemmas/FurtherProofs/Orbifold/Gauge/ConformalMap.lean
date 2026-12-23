/-
Conformal changes of the metric of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One

/-!
# Conformal maps of bundles

A map of bundles lies over a conformal map if its matrices are multiples of rotations.  It is then
an isometry for another metric of the conformal class, and the curvatures correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_stretch`: the factor is smooth.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.curvature_eq_of_stretch`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.curvature_eq_of_conformal`: curvatures.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

open OrbifoldSpace
open FurtherProofs.InstantonKnot (formMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T : MetricFrame I X 4} {T' : MetricFrame I' X' 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X}
  {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin 4) (Fin 4) ℝ}
  {b : X' → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {c : X' → ℝ}

omit [I.Boundaryless] in
/-- The square of the factor is smooth. -/
private theorem isSmoothFunctionAt_sq (h : F'.IsBundleMap F j U B b)
    (hB : ∀ y ∈ j.source, B y * (B y)ᵀ = c y ^ 2 • 1) {x : X'} (hx : x ∈ j.source) :
    IsSmoothFunctionAt I' (fun y => c y ^ 2) x := by
  have key {x : X'} (hx : x ∈ j.source) : ∃ g : Cover I' X' → ℝ,
      ContMDiffAt I' 𝓘(ℝ) ∞ g (lift x) ∧
        (fun y => c y ^ 2) ∘ proj =ᶠ[𝓝[insert (lift x) regular] lift x] g := by
    obtain ⟨e, W, C, b', he⟩ := h.exists_lift hx
    set k := T.cover.index (lift (j x))
    set l := T'.cover.index (lift x)
    have hk : e (lift x) ∈ T.cover.source k := he.apply_lift ▸ T.cover.mem_source_index _
    refine ⟨fun y => ∑ a, T'.cover.pushMatrix T.cover e k l (e y) 0 a ^ 2, ?_, ?_⟩
    · exact .sum fun a _ => (he.contMDiffAt_pushMatrix he.lift_mem_source hk
        (T'.cover.mem_source_index _) 0 a).pow 2
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((e.isOpen_inter_preimage (T.cover.isOpen_source k)).mem_nhds
          ⟨he.lift_mem_source, hk⟩)] with y hy hye
      have h1 := InstantonKnot.MetricFrame.pushMatrix_eq (T' := T'.cover) l hye.2 (B := C y)
        fun i => (InstantonKnot.push_apply _ hye.1).trans (he.isBundleMap.mfderiv_frame i hye.1)
      have h2 : T'.cover.pushMatrix T.cover e k l (e y) *
          (T'.cover.pushMatrix T.cover e k l (e y))ᵀ = c (proj y) ^ 2 • 1 := by
        have h3 := hB _ (he.proj_mem_source hye.1)
        rw [← (he.apply_eq hye.1 hy).2.1] at h3
        rw [h1, e.left_inv hye.1, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (T.cover.turn k (e y))ᵀ,
          T.cover.transpose_mul_turn, one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (C y), h3]
        simp [T'.cover.turn_mul_transpose]
      have h3 := congrFun (congrFun h2 0) 0
      simpa [Matrix.mul_apply, sq] using h3.symm
  obtain ⟨g, hg, hs⟩ := key hx
  exact hg.congr_of_eventuallyEq (MetricBundle.eventuallyEq_of_exists
    (F := MetricBundle.trivial T' ℝ) ((j.open_source.eventually_mem hx).mono fun y hy => key hy) hg
      (hs.filter_mono (nhdsWithin_mono _ (subset_insert _ _))))

omit [I.Boundaryless] in
/-- **The factor between the lengths is smooth**: it gives another metric. -/
theorem exists_stretch (h : F'.IsBundleMap F j U B b) (hj : j.source = univ) (hc : ∀ y, 0 < c y)
    (hB : ∀ y, B y * (B y)ᵀ = c y ^ 2 • 1) : ∃ G : T'.Stretch, ∀ y, G.toFun y = (c y)⁻¹ • 1 := by
  have h1 : IsSmoothFunction I' fun y => c y ^ 2 := MetricBundle.isSmooth_trivial (T := T').1
    (MetricBundle.isSmooth_iff.2 fun y =>
      h.isSmoothFunctionAt_sq (fun y _ => hB y) (hj ▸ mem_univ y))
  have h2 : IsSmoothFunction I' fun y => (c y)⁻¹ := fun y => by
    have h3 : ContDiffAt ℝ ∞ (fun t => (√t)⁻¹) (c (proj y) ^ 2) :=
      (Real.contDiffAt_sqrt (pow_pos (hc _) 2).ne').inv (Real.sqrt_pos.2 (pow_pos (hc _) 2)).ne'
    refine (h3.contMDiffAt.comp y (h1 y)).congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp [Real.sqrt_sq (hc _).le]
  refine ⟨⟨fun y => (c y)⁻¹ • 1, fun y => ?_, fun k i l => ?_⟩, fun y => rfl⟩
  · rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_pos (inv_pos.2 (hc y)) _
  · refine (h2.contMDiffOn.mul (contMDiffOn_const (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i l))).congr
      fun y _ => ?_
    rw [mul_smul_comm, mul_one, smul_mul_assoc, T'.cover.turn_mul_transpose]
    rfl

omit [I.Boundaryless] in
/-- The matrices of a conformal map are multiples of rotations. -/
theorem smul_mem_specialOrthogonalGroup (h : F'.IsBundleMap F j U B b) (hT : T'.IsPositive T j)
    {y : X'} (hy : y ∈ j.source) {a : ℝ} (ha : 0 < a) (hB : B y * (B y)ᵀ = a ^ 2 • 1) :
    a⁻¹ • B y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have h1 : a⁻¹ • B y * (a⁻¹ • B y)ᵀ = 1 := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hB, smul_smul, smul_smul,
      ← sq, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, one_smul]
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h1, ?_⟩
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, mul_self_eq_one_iff] at h2
  refine h2.resolve_right fun h3 => ?_
  have h4 : 0 < (a⁻¹ • B y).det := by
    rw [Matrix.det_smul]
    exact mul_pos (pow_pos (inv_pos.2 ha) _) (h.det_pos hT hy)
  linarith

/-- **Curvatures correspond** if the matrices are rotations for another metric of the conformal
class. -/
theorem curvature_eq_of_stretch (h : F'.IsBundleMap F j U B b) {G : T'.Stretch} {a : X' → ℝ}
    (hG : ∀ y, G.toFun y = a y • 1)
    (hR : ∀ y ∈ j.source, a y • B y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : X'} (hx : x ∈ j.source)
    (hA : F.forms.IsSmoothAt A (j x)) (i m : Fin 4) :
    F'.curvature (fun y => formMap (B y) (U y).symm (A (j y)) + b y) i m x =
      (U x).symm (∑ k, ∑ l, (B x i k * B x m l) • F.curvature A k l (j x)) := by
  obtain ⟨G₁, hG₁⟩ : ∃ G₁ : T.Stretch, ∀ y, G₁.toFun y = 1 := ⟨1, fun _ => rfl⟩
  have hG' (y : X') : G.toFun y * B y = a y • B y * G₁.toFun (j y) := by
    rw [hG, hG₁, mul_one, Matrix.smul_mul, one_mul]
  have h0 := h.stretch G G₁ fun y _ => hG' y
  have h1 : (F.stretch G₁).forms.IsDiffAt (G₁.components A) (j x) := by
    have h2 := (MetricBundle.isSmoothAt_components G₁ F.toMetricBundle).2 hA
    exact ContMDiffAt.of_le h2 (by simp)
  have h2 := h0.curvature_eq hR hx h1 i m
  have h3 := funext fun y => components_eq (b := b) (U := U) (R := fun y => a y • B y) (hG' y) A
  have h4 := F'.curvature_stretch G
    (MetricBundle.IsSmoothAt.add (h.isSmoothAt_form hx hA) (h.isSmoothAt_shift hx)) i m
  have h5 := F.curvature_stretch G₁ hA
  rw [← h3, h4] at h2
  rw [PropertyP.rotated, hG] at h2
  simp only [h5, PropertyP.rotated, hG₁] at h2
  have h6 : a x ≠ 0 := fun h => (G.det_pos x).ne' (by simp [hG, h])
  refine smul_right_injective _ (pow_ne_zero 2 h6) ?_
  have h7 (k l : Fin 4) : a x * B x i k * (a x * B x m l) = a x ^ 2 * (B x i k * B x m l) := by ring
  simpa [Matrix.one_apply, h7, mul_smul, ← Finset.smul_sum, ← sq] using h2

/-- **Curvatures correspond** under conformal maps. -/
theorem curvature_eq_of_conformal (h : F'.IsBundleMap F j U B b) (hj : j.source = univ)
    (hc : ∀ y, 0 < c y) (hB : ∀ y, B y * (B y)ᵀ = c y ^ 2 • 1) (hT : T'.IsPositive T j)
    {A : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {x : X'} (hA : F.forms.IsSmoothAt A (j x))
    (i m : Fin 4) : F'.curvature (fun y => formMap (B y) (U y).symm (A (j y)) + b y) i m x =
      (U x).symm (∑ k, ∑ l, (B x i k * B x m l) • F.curvature A k l (j x)) := by
  obtain ⟨G, hG⟩ := h.exists_stretch hj hc hB
  exact h.curvature_eq_of_stretch hG
    (fun y hy => h.smul_mem_specialOrthogonalGroup hT hy (hc y) (hB y)) (hj ▸ mem_univ x) hA i m

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
