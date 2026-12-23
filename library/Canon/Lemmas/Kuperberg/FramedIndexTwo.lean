/-
The zero of index two of a framed Heegaard diagram: the continuation of the combing inside the
disc exists as soon as the projection has index two around the boundary circle.
-/
import Canon.Kuperberg.FramedDiagram
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The continuation of the combing inside the index-two disc

`Kuperberg.IsIndexTwoChart` asks for a continuous field of plane vectors on the closed unit disc
of a chart, with the centre as its only zero, which on the unit circle is the projection of the
first vector of the frame. For a framing such a field always exists when the projection has no
zero on the unit circle: the radial continuation `v ↦ ‖v‖ • P (v / ‖v‖)` of the boundary values
`P`. So this clause of the definition is a choice without consequences.

## Main results

* `Manifold.IsFraming.continuous_symm`: the coordinates of a tangent vector in a framing depend
  continuously on the vector.
* `Kuperberg.isIndexTwoChart_of_hasCombingIndex`: for a framing, a chart shows the singularity
  of index `2` as soon as it straightens the surface, the projection of the first vector of the
  frame has index `2` around its unit circle and its disc holds a pair of zeros of opposite
  types.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Manifold

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- The coordinates of a tangent vector in a framing `F` depend continuously on the vector: the
map `(p, w) ↦ (F p).symm w` from the tangent bundle to `ℝⁿ` is continuous. -/
theorem IsFraming.continuous_symm (h : IsFraming o F) :
    Continuous fun x : TangentBundle I M => (F x.1).symm x.2 := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀.1 with he
  have hx₀ : x₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀.1
  -- the matrix of the frame in the trivialisation
  let A : M → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun p =>
    LinearMap.toContinuousLinearMap ((e.linearMapAt ℝ p) ∘ₗ (F p).toLinearMap)
  have hA_apply : ∀ p ∈ e.baseSet, ∀ v, A p v = (e ⟨p, F p v⟩).2 := by
    intro p hp v
    simp only [A, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
      LinearEquiv.coe_coe]
    rw [e.coe_linearMapAt_of_mem hp]
  have hA_cont : ContinuousOn A e.baseSet := by
    rw [continuousOn_clm_apply]
    intro v
    have h1 : ContinuousOn (fun p : M => (e ⟨p, F p v⟩).2) e.baseSet := by
      have h2 : ContinuousOn (fun p : M => e (⟨p, F p v⟩ : TangentBundle I M)) e.baseSet := by
        refine e.continuousOn_toFun.comp (h.1.comp (Continuous.prodMk_left v)).continuousOn ?_
        intro p hp
        exact (e.mem_source).2 hp
      exact continuous_snd.comp_continuousOn h2
    exact h1.congr fun p hp => hA_apply p hp v
  have hA_unit : ∀ p ∈ e.baseSet, IsUnit (A p) := by
    intro p hp
    rw [ContinuousLinearMap.isUnit_iff_bijective]
    have hinj : Function.Injective (A p) := by
      intro v w hvw
      rw [hA_apply p hp, hA_apply p hp] at hvw
      have h3 : (e.linearEquivAt ℝ p hp) (F p v) = (e.linearEquivAt ℝ p hp) (F p w) := by
        simpa using hvw
      exact (F p).injective ((e.linearEquivAt ℝ p hp).injective h3)
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (A p).toLinearMap)).1 hinj⟩
  have hinv_cont : ContinuousOn (fun p => Ring.inverse (A p)) e.baseSet := by
    intro p hp
    obtain ⟨u, hu⟩ := hA_unit p hp
    have h4 : ContinuousAt Ring.inverse (A p) := hu ▸ NormedRing.inverse_continuousAt u
    exact h4.comp_continuousWithinAt (hA_cont p hp)
  have hkey : ∀ x : TangentBundle I M, x ∈ e.source →
      (F x.1).symm x.2 = Ring.inverse (A x.1) (e x).2 := by
    intro x hx
    have hp : x.1 ∈ e.baseSet := (e.mem_source).1 hx
    have h5 : A x.1 ((F x.1).symm x.2) = (e x).2 := by
      rw [hA_apply x.1 hp]
      simp
    have h6 : Ring.inverse (A x.1) (A x.1 ((F x.1).symm x.2)) =
        (Ring.inverse (A x.1) * A x.1) ((F x.1).symm x.2) := rfl
    rw [← h5, h6, Ring.inverse_mul_cancel _ (hA_unit x.1 hp)]
    rfl
  have hsrc : e.source ∈ 𝓝 x₀ := e.open_source.mem_nhds ((e.mem_source).2 hx₀)
  have hcont : ContinuousOn (fun x : TangentBundle I M => Ring.inverse (A x.1) (e x).2)
      e.source := by
    refine ContinuousOn.clm_apply ?_ (continuous_snd.comp_continuousOn e.continuousOn_toFun)
    exact hinv_cont.comp (FiberBundle.continuous_proj _ _).continuousOn
      fun x hx => (e.mem_source).1 hx
  exact ((hcont.continuousAt hsrc).congr
    (Filter.eventuallyEq_of_mem hsrc fun x hx => (hkey x hx).symm))

end Manifold

namespace Kuperberg

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- For a framing `F` and a smooth map `χ` from `ℝ³`, the frame coordinates of the image of a
fixed vector `w` under the differential of `χ` depend continuously on the point. -/
theorem continuous_frame_symm_mfderiv (hF : Manifold.IsFraming o F)
    (hχ : ContMDiff (𝓡 3) I ∞ χ) (w : EuclideanSpace ℝ (Fin 3)) :
    Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      (F (χ v)).symm (mfderiv (𝓡 3) I χ v w) := by
  have h1 : Continuous (tangentMap (𝓡 3) I χ) := ContMDiff.continuous_tangentMap hχ (by simp)
  have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
      (⟨v, w⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) := by
    have h3 : Continuous fun v : EuclideanSpace ℝ (Fin 3) =>
        (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm (v, w) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
        (Continuous.prodMk_left w)
    exact h3
  exact hF.continuous_symm.comp (h1.comp h2)

/-- A vector with an angle is not zero. -/
theorem IsAngle.ne_zero {x y a : ℝ} (h : IsAngle x y a) : (x, y) ≠ (0 : ℝ × ℝ) := by
  intro h0
  rw [Prod.mk_eq_zero] at h0
  have h2 := h.2
  rw [h0.1, h0.2] at h2
  simp at h2

/-- A unit vector of the plane of the first two coordinates of `ℝ³` is `(cos s, sin s, 0)` for
some `s`. -/
theorem exists_eq_cos_sin_zero_of_norm_eq_one {v : EuclideanSpace ℝ (Fin 3)} (hv2 : v 2 = 0)
    (hv : ‖v‖ = 1) : ∃ s : ℝ, v = !₂[Real.cos s, Real.sin s, 0] := by
  have h1 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have h2 : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hv2] at h2
    simpa using h2
  set z : ℂ := ⟨v 0, v 1⟩ with hz
  have hz1 : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simp [hz, h1]
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hz1
    simp at hz1
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · change v 0 = Real.cos (Complex.arg z)
    rw [Complex.cos_arg hz0, hz1, div_one]
  · change v 1 = Real.sin (Complex.arg z)
    rw [Complex.sin_arg, hz1, div_one]
  · simpa using hv2

/-- For a framing `F`, the chart `χ` shows the singularity of index `2` of the combing of a framed
diagram as soon as it straightens the surface, the projection of the first vector of the frame
has index `2` around its unit circle and the disc holds a pair of opposite types: a continuous
field on the closed disc with the
centre as its only zero and with the projection as its boundary values always exists, namely
the radial continuation `v ↦ ‖v‖ • P (v / ‖v‖)` of the boundary values `P`. -/
theorem isIndexTwoChart_of_hasCombingIndex (hF : Manifold.IsFraming o F)
    (h1 : IsSurfaceChart o h χ) (h3 : HasCombingIndex F χ 2) (h4 : IsOppositePair o F h χ) :
    IsIndexTwoChart o F h χ := by
  refine ⟨h1, ?_, h3, h4⟩
  set P : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ := fun v =>
    ((F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single 0 (1 : ℝ))) 0,
      (F (χ v)).symm (mfderiv (𝓡 3) I χ v (EuclideanSpace.single 1 (1 : ℝ))) 0) with hP
  have hPc : Continuous P :=
    ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
      (continuous_frame_symm_mfderiv hF h1.1 _)).prodMk
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp
        (continuous_frame_symm_mfderiv hF h1.1 _))
  have hPne : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → ‖v‖ = 1 → P v ≠ 0 := by
    intro v hv2 hv
    obtain ⟨s, rfl⟩ := exists_eq_cos_sin_zero_of_norm_eq_one hv2 hv
    obtain ⟨a, -, -, ha⟩ := h3
    exact (ha s).ne_zero
  obtain ⟨C, hC⟩ : ∃ C, ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ‖P v‖ ≤ C :=
    (isCompact_sphere 0 1).exists_bound_of_continuousOn hPc.continuousOn
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 → ‖‖v‖⁻¹ • v‖ = 1 := by
    intro v hv
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  refine ⟨fun v => ‖v‖ • P (‖v‖⁻¹ • v), ?_, ?_, ?_⟩
  · intro v _
    by_cases hv0 : v = 0
    · subst hv0
      apply ContinuousAt.continuousWithinAt
      have h4 : Tendsto (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ * C) (𝓝 0) (𝓝 0) := by
        have h5 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ * C := by fun_prop
        simpa using h5.tendsto 0
      have h6 : ∀ v : EuclideanSpace ℝ (Fin 3), ‖‖v‖ • P (‖v‖⁻¹ • v)‖ ≤ ‖v‖ * C := by
        intro v
        by_cases hv : v = 0
        · simp [hv]
        · rw [norm_smul, norm_norm]
          exact mul_le_mul_of_nonneg_left (hC _ (by simpa using hnorm v hv)) (norm_nonneg v)
      have h7 := squeeze_zero_norm h6 h4
      simpa [ContinuousAt] using h7
    · apply ContinuousAt.continuousWithinAt
      have h8 : ContinuousAt (fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖⁻¹ • v) v :=
        (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hv0)).smul continuousAt_id
      exact continuous_norm.continuousAt.smul (hPc.continuousAt.comp h8)
  · intro v hv
    constructor
    · intro h0
      by_contra hv0
      have h9 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
      have h10 : P (‖v‖⁻¹ • v) = 0 := by
        rcases smul_eq_zero.1 h0 with h11 | h11
        · exact absurd h11 h9
        · exact h11
      refine hPne (‖v‖⁻¹ • v) ?_ (hnorm v hv0) h10
      simp [hv.1]
    · rintro rfl
      simp
  · intro s
    have h12 : ‖(!₂[Real.cos s, Real.sin s, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp
    simp only [h12, inv_one, one_smul, hP]

end Kuperberg
